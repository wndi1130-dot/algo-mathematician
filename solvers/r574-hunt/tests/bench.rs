#![forbid(unsafe_code)]
//! Phase timings. Run: cargo test --release --test bench -- --ignored --nocapture

use r574_hunt::hunt::random_ones;
use r574_hunt::mask::Mask;
use r574_hunt::model::{Group, Model};
use r574_hunt::oracle::Oracle;
use r574_hunt::rng::Rng;
use r574_hunt::solver::{Scores, Solver};
use std::collections::HashSet;
use std::time::Instant;

#[test]
#[ignore = "timing only"]
fn phases() -> Result<(), String> {
    let model = Model::new(859, Group::Pgl)?;
    let up = model.k5_clauses();
    let mut oracle = Oracle::new(&model);
    let mut solver = Solver::new(model.m, &up)?;
    let mut rng = Rng::new(1);
    let scores = Scores::new(3.0, 1.0);
    solver.assign(random_ones(model.m, 0.35, &mut rng));
    let mut seen: HashSet<Mask> = HashSet::new();
    let (mut t_step, mut t_oracle, mut t_clause, mut t_add) = (0.0, 0.0, 0.0, 0.0);
    let (mut flips, mut calls, mut lens) = (0u64, 0u64, 0u64);
    let start = Instant::now();
    let mut next = 2.0;
    while start.elapsed().as_secs_f64() < 12.0 {
        let t = Instant::now();
        while solver.num_unsat() != 0 && t.elapsed().as_secs_f64() < 1.0 {
            solver.step(&mut rng, &scores, &scores);
            solver.keep_zeros(43, &mut rng);
            flips += 1;
        }
        t_step += t.elapsed().as_secs_f64();
        if solver.num_unsat() == 0 {
            let t = Instant::now();
            let v = oracle.sample(
                &model,
                &solver.ones,
                r574_hunt::oracle::Limits {
                    total: 800,
                    per_root: 80,
                    per_edge: 3,
                },
                rng.below(model.q),
            );
            t_oracle += t.elapsed().as_secs_f64();
            calls += 1;
            let t = Instant::now();
            let fresh: HashSet<Mask> = v.sets.iter().map(|&s| Oracle::clause(&model, s)).collect();
            t_clause += t.elapsed().as_secs_f64();
            let t = Instant::now();
            for c in fresh.into_iter().take(100) {
                if seen.insert(c) {
                    lens += u64::from(c.count());
                    solver.add_down(c);
                }
            }
            t_add += t.elapsed().as_secs_f64();
        }
        if start.elapsed().as_secs_f64() >= next {
            next += 2.0;
            let s = solver.snapshot();
            println!(
                "t={:.0} clauses={} mean_len={:.1} tight={} unsat={} zeros={} flips={flips} calls={calls} | step {t_step:.2}s oracle {t_oracle:.2}s clause {t_clause:.2}s add {t_add:.2}s",
                start.elapsed().as_secs_f64(),
                solver.num_down(),
                lens as f64 / solver.num_down().max(1) as f64,
                s.4.len(),
                solver.num_unsat(),
                model.m as u32 - solver.ones.count(),
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "timing only"]
fn oracle_cost() -> Result<(), String> {
    let model = Model::new(857, Group::Pgl)?;
    let mut oracle = Oracle::new(&model);
    let mut rng = Rng::new(3);
    for p0 in [0.36, 0.30] {
        let ones = random_ones(model.m, p0, &mut rng);
        for limit in [1, 4000, usize::MAX] {
            let t = Instant::now();
            let n = oracle.find(&model, &ones, limit, 7).sets.len();
            println!(
                "t= p0={p0} zeros={} limit={limit} sets={n} {:.1}ms",
                model.m as u32 - ones.count(),
                1000.0 * t.elapsed().as_secs_f64()
            );
        }
    }
    let t = Instant::now();
    let mut x = 0;
    for a in 2..800 {
        for b in 2..800 {
            x += model.class_of4(857, 0, 801 + a % 50, b.max(2));
        }
    }
    println!(
        "t= class_of4 {:.1}ns ({x})",
        1e9 * t.elapsed().as_secs_f64() / (798.0 * 798.0)
    );
    Ok(())
}
