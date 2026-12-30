//! CEGAR loop: local search on the known clauses, and whenever all of them are
//! satisfied, ask the oracle for colour-1 K_7 sets and add their clauses.
//! Threads run different parameters and share every clause found.

use crate::mask::Mask;
use crate::model::Model;
use crate::oracle::{Limits, Oracle};
use crate::rng::Rng;
use crate::solver::{Scores, Solver};
use crate::verify::verify;
use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, PoisonError};
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub threads: usize,
    pub seconds: f64,
    pub seed: u64,
    /// Target share of colour 0 in fresh assignments.
    pub p0: f64,
    /// Share of variables never allowed below this as colour 0 (0 = off).
    pub min_p0: f64,
}

#[derive(Clone, Copy)]
struct Config {
    cb_up: f64,
    cb_down: f64,
    eps: f64,
    /// Flips between weight bumps (0 = plain probSAT).
    bump: u64,
    /// Flips without a satisfied state before restarting.
    patience: u64,
}

const fn cfg(cb_up: f64, cb_down: f64, eps: f64, bump: u64, patience: u64) -> Config {
    Config {
        cb_up,
        cb_down,
        eps,
        bump,
        patience,
    }
}

const PORTFOLIO: [Config; 7] = [
    cfg(3.0, 3.0, 1.0, 0, 2_000_000),
    cfg(2.5, 4.0, 1.0, 100, 4_000_000),
    cfg(4.0, 3.0, 1.0, 0, 1_000_000),
    cfg(3.0, 3.0, 1.0, 1000, 8_000_000),
    cfg(5.0, 4.0, 1.0, 20, 4_000_000),
    cfg(2.0, 5.0, 0.5, 0, 2_000_000),
    cfg(3.5, 3.5, 1.0, 300, 3_000_000),
];

/// Violating sets taken per oracle call, spread over the graph. Orbits repeat
/// and building a clause costs 35 class lookups, so more is wasted work.
const SAMPLE: Limits = Limits {
    total: 800,
    per_root: 80,
    per_edge: 3,
};
/// New clauses added per oracle call.
const ROUND_CAP: usize = 100;
/// Shared clauses at which a hunt stops (each thread holds its own copy).
const MAX_POOL: usize = 1_500_000;

#[derive(Default, Clone, Copy, Debug)]
pub struct Stats {
    pub flips: u64,
    pub oracle_calls: u64,
    pub oracle_seconds: f64,
    pub restarts: u64,
    /// Fewest distinct violated colour-1 clauses at a satisfied state.
    pub best_violated: usize,
    /// Fewest falsified clauses since the last added clause (diagnostic).
    pub best_unsat: usize,
}

pub struct Outcome {
    pub solution: Option<Mask>,
    pub up_clauses: usize,
    pub seed_clauses: usize,
    pub down_clauses: usize,
    pub stats: Vec<Stats>,
    pub setup_seconds: f64,
    pub seconds: f64,
}

#[derive(Default)]
struct Pool {
    list: Vec<Mask>,
    seen: HashSet<Mask>,
}

impl Pool {
    fn push(&mut self, c: Mask) {
        if self.seen.insert(c) {
            self.list.push(c);
        }
    }
}

pub fn random_ones(m: usize, p0: f64, rng: &mut Rng) -> Mask {
    let mut ones = Mask::default();
    for v in 0..m {
        if rng.unit() >= p0 {
            ones.set(v);
        }
    }
    ones
}

/// Distinct clauses of the found sets, shortest first.
fn clauses_of(model: &Model, sets: &[[u16; 4]]) -> Vec<Mask> {
    let set: HashSet<Mask> = sets.iter().map(|&s| Oracle::clause(model, s)).collect();
    let mut list: Vec<Mask> = set.into_iter().collect();
    list.sort_unstable_by_key(|c| (c.count(), *c));
    list
}

/// Short colour-1 clauses harvested from random assignments.
fn seed_pool(model: &Model, oracle: &mut Oracle, opts: &Options) -> Pool {
    let mut rng = Rng::new(opts.seed ^ 0x5EED);
    let mut pool = Pool::default();
    let t = Instant::now();
    for _ in 0..24 {
        if t.elapsed().as_secs_f64() > opts.seconds * 0.1 {
            break;
        }
        let ones = random_ones(model.m, opts.p0, &mut rng);
        let v = oracle.sample(model, &ones, SAMPLE, rng.below(model.q));
        for c in clauses_of(model, &v.sets).into_iter().take(100) {
            pool.push(c);
        }
    }
    pool
}

struct Shared<'a> {
    model: &'a Model,
    up: &'a [Mask],
    pool: Mutex<Pool>,
    found: Mutex<Option<Mask>>,
    stop: AtomicBool,
    started: Instant,
}

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

fn worker(shared: &Shared, opts: &Options, tid: usize) -> Result<Stats, String> {
    let model = shared.model;
    let c = PORTFOLIO[tid % PORTFOLIO.len()];
    let up_w = Scores::new(c.cb_up, c.eps);
    let down_w = Scores::new(c.cb_down, c.eps);
    let mut rng = Rng::new(opts.seed.wrapping_add(1 + tid as u64 * 7919));
    let mut solver = Solver::new(model.m, shared.up)?;
    let mut oracle = Oracle::new(model);
    solver.assign(random_ones(model.m, opts.p0, &mut rng));
    let mut stats = Stats {
        best_violated: usize::MAX,
        best_unsat: usize::MAX,
        ..Stats::default()
    };
    let mut imported = 0;
    let mut since_sat = 0u64;
    let mut sync = true;
    let min_zeros = (opts.min_p0 * model.m as f64) as usize;
    let mut next_report = 5.0;

    loop {
        if sync || stats.flips % 1024 == 0 || solver.num_unsat() == 0 {
            sync = false;
            if shared.stop.load(Ordering::Relaxed)
                || shared.started.elapsed().as_secs_f64() >= opts.seconds
            {
                break;
            }
            let pool = lock(&shared.pool);
            for &clause in &pool.list[imported..] {
                solver.add_down(clause);
            }
            imported = pool.list.len();
            drop(pool);
            if tid == 0 && shared.started.elapsed().as_secs_f64() >= next_report {
                next_report += 30.0;
                eprintln!(
                    "  t={:.0}s clauses={} flips={} oracle={} best_violated={}",
                    shared.started.elapsed().as_secs_f64(),
                    solver.num_down(),
                    stats.flips,
                    stats.oracle_calls,
                    shown(stats.best_violated),
                );
            }
        }
        if solver.num_unsat() == 0 {
            since_sat = 0;
            let t = Instant::now();
            let v = oracle.sample(model, &solver.ones, SAMPLE, rng.below(model.q));
            stats.oracle_calls += 1;
            stats.oracle_seconds += t.elapsed().as_secs_f64();
            if v.sets.is_empty() {
                verify(model, &solver.ones).map_err(|f| format!("oracle accepted {f:?}"))?;
                *lock(&shared.found) = Some(solver.ones);
                shared.stop.store(true, Ordering::Relaxed);
                break;
            }
            let fresh = clauses_of(model, &v.sets);
            if !v.truncated {
                stats.best_violated = stats.best_violated.min(fresh.len());
            }
            let mut pool = lock(&shared.pool);
            for clause in fresh.into_iter().take(ROUND_CAP) {
                pool.push(clause);
            }
            if pool.list.len() >= MAX_POOL {
                eprintln!("  clause pool reached {MAX_POOL}; stopping");
                shared.stop.store(true, Ordering::Relaxed);
            }
            drop(pool);
            sync = true;
            continue;
        }
        solver.step(&mut rng, &up_w, &down_w);
        solver.keep_zeros(min_zeros, &mut rng);
        stats.flips += 1;
        since_sat += 1;
        stats.best_unsat = stats.best_unsat.min(solver.num_unsat());
        if c.bump != 0 && stats.flips % c.bump == 0 {
            solver.bump();
        }
        if since_sat > c.patience {
            since_sat = 0;
            stats.restarts += 1;
            solver.reset_weights();
            let ones = if rng.below(2) == 0 {
                random_ones(model.m, opts.p0, &mut rng)
            } else {
                let mut ones = solver.ones;
                for _ in 0..model.m / 10 {
                    let v = rng.below(model.m);
                    if ones.has(v) {
                        ones.clear(v);
                    } else {
                        ones.set(v);
                    }
                }
                ones
            };
            solver.assign(ones);
        }
    }
    Ok(stats)
}

pub fn shown(best: usize) -> String {
    if best == usize::MAX {
        "-".into()
    } else {
        best.to_string()
    }
}

pub fn hunt(model: &Model, opts: &Options) -> Result<Outcome, String> {
    let started = Instant::now();
    let up = model.k5_clauses();
    let mut oracle = Oracle::new(model);
    let pool = seed_pool(model, &mut oracle, opts);
    let seed_clauses = pool.list.len();
    let setup_seconds = started.elapsed().as_secs_f64();
    eprintln!(
        "  setup {setup_seconds:.2}s: m={} colour0_clauses={} seed_colour1_clauses={seed_clauses}",
        model.m,
        up.len()
    );
    let shared = Shared {
        model,
        up: &up,
        pool: Mutex::new(pool),
        found: Mutex::new(None),
        stop: AtomicBool::new(false),
        started,
    };
    let stats = std::thread::scope(|s| {
        let handles: Vec<_> = (0..opts.threads.max(1))
            .map(|tid| {
                let shared = &shared;
                s.spawn(move || worker(shared, opts, tid))
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().map_err(|_| "worker panicked".to_string())?)
            .collect::<Result<Vec<Stats>, String>>()
    })?;
    let down_clauses = lock(&shared.pool).list.len();
    let solution = *lock(&shared.found);
    Ok(Outcome {
        solution,
        up_clauses: up.len(),
        seed_clauses,
        down_clauses,
        stats,
        setup_seconds,
        seconds: started.elapsed().as_secs_f64(),
    })
}
