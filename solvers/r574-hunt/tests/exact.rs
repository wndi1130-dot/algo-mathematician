#![forbid(unsafe_code)]

use r574_hunt::hunt::{hunt, random_ones, Options};
use r574_hunt::mask::Mask;
use r574_hunt::model::{Group, Model};
use r574_hunt::oracle::{Limits, Oracle};
use r574_hunt::rng::Rng;
use r574_hunt::solver::{Scores, Solver};
use r574_hunt::verify::{verify, Fault};
use r574_hunt::witness;
use std::collections::HashSet;

const PUBLISHED: &str = include_str!("../../../witnesses/r574/R574_858_positive_control.json");

fn model(q: usize, g: Group) -> Model {
    match Model::new(q, g) {
        Ok(m) => m,
        Err(e) => panic!("{e}"),
    }
}

/// All k-subsets of 0..n.
fn subsets(n: usize, k: usize, mut f: impl FnMut(&[usize])) {
    let mut s: Vec<usize> = (0..k).collect();
    loop {
        f(&s);
        let Some(i) = (0..k).rev().find(|&i| s[i] < n - k + i) else {
            return;
        };
        s[i] += 1;
        for j in i + 1..k {
            s[j] = s[j - 1] + 1;
        }
    }
}

#[test]
fn class_counts() {
    assert_eq!(model(857, Group::Pgl).m, 143);
    assert_eq!(model(19, Group::Psl).m, 5);
    assert_eq!(model(23, Group::Psl).m, 5);
    assert_eq!(model(199, Group::Psl).m, 43);
    assert!(Model::new(857, Group::Psl).is_err());
    assert!(Model::new(861, Group::Pgl).is_err());
}

#[test]
fn class_is_symmetric_and_group_invariant() {
    let mut rng = Rng::new(7);
    for (q, g) in [
        (13, Group::Pgl),
        (23, Group::Pgl),
        (19, Group::Psl),
        (43, Group::Psl),
    ] {
        let m = model(q, g);
        for _ in 0..3000 {
            let mut p = Vec::new();
            while p.len() < 4 {
                let x = rng.below(q + 1);
                if !p.contains(&x) {
                    p.push(x);
                }
            }
            let c = m.class_of4(p[0], p[1], p[2], p[3]);
            assert_eq!(c, m.class_of4(p[1], p[0], p[2], p[3]));
            assert_eq!(c, m.class_of4(p[3], p[1], p[2], p[0]));
            assert_eq!(c, m.class_of4(p[0], p[2], p[1], p[3]));
            let (a, b, cc, d) = (rng.below(q), rng.below(q), rng.below(q), rng.below(q));
            let det = (a * d + q * q - b * cc) % q;
            if det == 0 || (g == Group::Psl && m.is_sq[det] == 0) {
                continue;
            }
            let map = |x: usize| {
                let (u, v) = if x == q { (1, 0) } else { (x, 1) };
                let (s, t) = ((a * u + b * v) % q, (cc * u + d * v) % q);
                if t == 0 {
                    q
                } else {
                    s * m.inv[t] as usize % q
                }
            };
            assert_eq!(
                c,
                m.class_of4(map(p[0]), map(p[1]), map(p[2]), map(p[3])),
                "q={q} {g:?} {p:?}"
            );
        }
    }
}

/// Clauses, oracle and verifier against every 5- and 7-subset of all q+1 points.
#[test]
fn matches_brute_force() {
    let cases = [
        (13, Group::Pgl),
        (19, Group::Pgl),
        (23, Group::Pgl),
        (19, Group::Psl),
        (23, Group::Psl),
    ];
    let mut oracle_hits = 0;
    let mut oracle_misses = 0;
    for (q, g) in cases {
        let m = model(q, g);
        let up = m.k5_clauses();
        let mut oracle = Oracle::new(&m);
        let mut rng = Rng::new(q as u64);
        let mut k5 = HashSet::new();
        subsets(q + 1, 5, |s| {
            k5.insert(m.set_mask(s));
        });
        let mut k7 = HashSet::new();
        subsets(q + 1, 7, |s| {
            k7.insert(m.set_mask(s));
        });
        for trial in 0..120 {
            let ones = random_ones(m.m, [0.1, 0.25, 0.4, 0.6][trial % 4], &mut rng);
            let bad5 = k5.iter().any(|c| c.and_not(&ones) == *c);
            let clause5 = up.iter().any(|c| c.and_not(&ones) == *c);
            assert_eq!(bad5, clause5, "K5 q={q} {g:?}");
            let brute7: HashSet<Mask> = k7
                .iter()
                .copied()
                .filter(|c| ones.contains_all(c))
                .collect();
            let v = oracle.find(&m, &ones, usize::MAX, trial);
            let got: HashSet<Mask> = v.sets.iter().map(|&s| Oracle::clause(&m, s)).collect();
            assert_eq!(got, brute7, "K7 q={q} {g:?} trial={trial}");
            let tight = Limits {
                total: 5,
                per_root: 2,
                per_edge: 1,
            };
            let s = oracle.sample(&m, &ones, tight, trial);
            assert_eq!(s.sets.is_empty(), brute7.is_empty(), "sample q={q} {g:?}");
            assert!(s
                .sets
                .iter()
                .all(|&x| brute7.contains(&Oracle::clause(&m, x))));
            if brute7.is_empty() {
                oracle_misses += 1;
            } else {
                oracle_hits += 1;
            }
            let want_ok = !bad5 && brute7.is_empty();
            assert_eq!(verify(&m, &ones).is_ok(), want_ok, "verify q={q} {g:?}");
        }
    }
    assert!(
        oracle_hits > 50 && oracle_misses > 50,
        "{oracle_hits}/{oracle_misses}"
    );
}

#[test]
fn incremental_state_matches_rebuild() {
    for (q, g) in [(19, Group::Pgl), (101, Group::Pgl), (103, Group::Psl)] {
        let m = model(q, g);
        let up = m.k5_clauses();
        let new = || match Solver::new(m.m, &up) {
            Ok(s) => s,
            Err(e) => panic!("{e}"),
        };
        let (mut s, mut rng) = (new(), Rng::new(q as u64 + 1));
        let mut added: Vec<Mask> = Vec::new();
        let scores = Scores::new(2.0, 1.0);
        s.assign(random_ones(m.m, 0.35, &mut rng));
        for step in 0..3000 {
            if step % 7 == 0 {
                let mut c = Mask::default();
                for _ in 0..1 + rng.below(12) {
                    c.set(rng.below(m.m));
                }
                added.push(c);
                s.add_down(c);
            }
            if step % 2 == 0 {
                s.flip(rng.below(m.m));
            } else {
                s.step(&mut rng, &scores, &scores);
            }
            assert!(s.watches_consistent(), "watch q={q} step={step}");
            if step % 17 == 0 {
                // Weights are all 1, so a fresh solver must agree exactly.
                let mut fresh = new();
                added.iter().for_each(|&c| fresh.add_down(c));
                fresh.assign(s.ones);
                assert_eq!(s.snapshot(), fresh.snapshot(), "q={q} step={step}");
            }
        }
        // Bumped weights must stay consistent with a rebuild too.
        for step in 0..500 {
            s.bump();
            s.step(&mut rng, &scores, &scores);
            assert!(s.watches_consistent());
            let before = s.snapshot();
            s.assign(s.ones);
            assert_eq!(before, s.snapshot(), "weighted q={q} step={step}");
        }
    }
}

#[test]
fn published_q857_is_accepted() {
    let (m, ones) = match witness::parse(PUBLISHED) {
        Ok(x) => x,
        Err(e) => panic!("{e}"),
    };
    assert_eq!((m.q, m.m, m.m as u32 - ones.count()), (857, 143, 51));
    assert!(m.k5_clauses().iter().all(|c| c.and_not(&ones) != *c));
    assert!(Oracle::new(&m)
        .find(&m, &ones, usize::MAX, 0)
        .sets
        .is_empty());
    assert_eq!(verify(&m, &ones), Ok(()));
    // Round trip through our own writer.
    let again = witness::parse(&witness::render(&m, &ones)).map(|x| x.1);
    assert_eq!(again, Ok(ones));
}

#[test]
fn planted_faults_in_q857_are_rejected() {
    let (m, ones) = match witness::parse(PUBLISHED) {
        Ok(x) => x,
        Err(e) => panic!("{e}"),
    };
    let mut to0 = ones;
    m.set_mask(&[857, 0, 1, 5, 9])
        .iter()
        .for_each(|c| to0.clear(c));
    assert!(matches!(verify(&m, &to0), Err(Fault::K5Colour0(_))));
    let mut to1 = ones;
    let planted = m.set_mask(&[857, 0, 1, 5, 9, 33, 70]);
    planted.iter().for_each(|c| to1.set(c));
    assert!(matches!(verify(&m, &to1), Err(Fault::K7Colour1(_))));
    let v = Oracle::new(&m).find(&m, &to1, usize::MAX, 0);
    assert!(v.sets.iter().any(|&s| Oracle::clause(&m, s) == planted));
}

#[test]
fn small_hunts_end_to_end() {
    for (q, g) in [(101, Group::Pgl), (103, Group::Psl)] {
        let m = model(q, g);
        let opts = Options {
            threads: 2,
            seconds: 60.0,
            seed: 1,
            p0: 0.35,
            min_p0: 0.30,
        };
        let r = match hunt(&m, &opts) {
            Ok(r) => r,
            Err(e) => panic!("{e}"),
        };
        let Some(sol) = r.solution else {
            panic!("no solution at q={q}");
        };
        assert_eq!(verify(&m, &sol), Ok(()));
        let parsed = witness::parse(&witness::render(&m, &sol)).map(|x| x.1);
        assert_eq!(parsed, Ok(sol));
    }
}
