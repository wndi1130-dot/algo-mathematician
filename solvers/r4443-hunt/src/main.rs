#![forbid(unsafe_code)]
//! Zero-unsafe, zero-dependency 3-color hypergraph Ramsey R(4,4,4;3) hunter & breeding extender.
//! Supports:
//!   1. `seed <seed.txt> <add_apex> <threads> <burst_flips> <rounds> <out_dir>`
//!      Warm-starts from a verified permutation-group coloring, adds `add_apex` fixed points,
//!      and runs He-Haotian / Jace-Hall breeding extension (top-K closest parents, 1-2% perturb).
//!   2. `scan <spec> <threads> <max_flips> <time_s> <out_dir>`
//!      Searches fresh odd-order affine / diagonal groups `m x AGL^(d)(1, F_q) + r` (q prime or p^2 for p=3 mod 4).
//!      Example spec: `1x53|4+0,1x101|4+0,1x109|12+0,2x53|4+0,2x49|16+4` (`m x q | idx + apexes`, idx = [F_q*:H]).
//!   3. `verify <witness.txt>`
//!      Zero-pruning exhaustive verifier over ALL C(n,4) 4-subsets + generator bijections + invariance.

use std::collections::HashMap;
use std::fs;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;
use std::time::Instant;

// ---------- RNG ----------
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).max(1)) }
    #[inline(always)]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    #[inline(always)]
    fn gen_range(&mut self, n: usize) -> usize {
        ((self.next_u64() as u128 * n as u128) >> 64) as usize
    }
    #[inline(always)]
    fn gen_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / ((1u64 << 53) as f64))
    }
}

fn is_prime(n: usize) -> bool {
    if n < 2 { return false; }
    let mut d = 2;
    while d * d <= n { if n % d == 0 { return false; } d += 1; }
    true
}

// ---------- Finite Field F_q (prime p, or p^2 with p ≡ 3 mod 4 using x^2 + 1 = 0) ----------
enum FieldKind { Prime(usize), Sq(usize) }

fn f_add(fk: &FieldKind, a: usize, b: usize) -> usize {
    match *fk {
        FieldKind::Prime(p) => (a + b) % p,
        FieldKind::Sq(p) => {
            let (a0, a1) = (a % p, a / p);
            let (b0, b1) = (b % p, b / p);
            ((a0 + b0) % p) + p * ((a1 + b1) % p)
        }
    }
}

fn f_mul(fk: &FieldKind, a: usize, b: usize) -> usize {
    match *fk {
        FieldKind::Prime(p) => (a * b) % p,
        FieldKind::Sq(p) => {
            let (a0, a1) = (a % p, a / p);
            let (b0, b1) = (b % p, b / p);
            // (a0 + a1 i)(b0 + b1 i) = (a0 b0 - a1 b1) + (a0 b1 + a1 b0) i
            let r0 = (a0 * b0 + p * p - a1 * b1) % p;
            let r1 = (a0 * b1 + a1 * b0) % p;
            r0 + p * r1
        }
    }
}

fn f_pow(fk: &FieldKind, mut a: usize, mut e: usize) -> usize {
    let mut acc = 1usize;
    while e > 0 {
        if (e & 1) == 1 { acc = f_mul(fk, acc, a); }
        a = f_mul(fk, a, a);
        e >>= 1;
    }
    acc
}

fn f_order(fk: &FieldKind) -> usize {
    match *fk {
        FieldKind::Prime(p) => p,
        FieldKind::Sq(p) => p * p,
    }
}

fn find_primitive_root(fk: &FieldKind) -> usize {
    let q = f_order(fk);
    let m = q - 1;
    let mut facs = Vec::new();
    let mut t = m;
    let mut d = 2;
    while d * d <= t {
        if t % d == 0 {
            facs.push(d);
            while t % d == 0 { t /= d; }
        }
        d += 1;
    }
    if t > 1 { facs.push(t); }
    for g in 2..q {
        if facs.iter().all(|&f| f_pow(fk, g, m / f) != 1) {
            return g;
        }
    }
    panic!("no primitive root found for q={q}");
}

/// Build generators for diagonal `copies x AGL^{(idx)}(1, F_q) + apexes` (idx = [F_q* : H]).
fn build_diag_group(copies: usize, q: usize, idx: usize, apexes: usize) -> (usize, Vec<Vec<usize>>, String) {
    let fk = if is_prime(q) {
        FieldKind::Prime(q)
    } else {
        let p = (q as f64).sqrt().round() as usize;
        assert!(p * p == q && is_prime(p) && p % 4 == 3, "q={q} must be prime or p^2 with p ≡ 3 mod 4");
        FieldKind::Sq(p)
    };
    assert!((q - 1) % idx == 0, "idx={idx} does not divide q-1={}", q - 1);
    let n = copies * q + apexes;
    let mut gens = Vec::new();
    match fk {
        FieldKind::Prime(p) => {
            let mut g = vec![0usize; n];
            for i in 0..n { g[i] = i; }
            for c in 0..copies {
                for x in 0..p { g[c * p + x] = c * p + (x + 1) % p; }
            }
            gens.push(g);
        }
        FieldKind::Sq(p) => {
            // Two additive generators: +1 and +i
            for add_e in [1usize, p] {
                let mut g = vec![0usize; n];
                for i in 0..n { g[i] = i; }
                for c in 0..copies {
                    for x in 0..q { g[c * q + x] = c * q + f_add(&fk, x, add_e); }
                }
                gens.push(g);
            }
        }
    }
    let prim = find_primitive_root(&fk);
    let h_gen = f_pow(&fk, prim, idx);
    if h_gen != 1 {
        let mut g = vec![0usize; n];
        for i in 0..n { g[i] = i; }
        for c in 0..copies {
            for x in 0..q { g[c * q + x] = c * q + f_mul(&fk, h_gen, x); }
        }
        gens.push(g);
    }
    let name = format!("{copies}x_AGL1_F{q}_idx{idx}+{apexes}inf");
    (n, gens, name)
}

// ---------- Orbit & Clause Model ----------
struct GroupModel {
    n: usize,
    name: String,
    gens: Vec<Vec<usize>>,
    m: usize,                       // number of triple orbits
    tri_orb: Vec<u32>,              // flat tri index -> orbit id (only for i<j<k)
    off_i: Vec<usize>,              // offset table for (i,j,k) with i<j<k
    orbs: Vec<Vec<[u16; 3]>>,
    clauses: Vec<[u32; 4]>,         // deduplicated 4-subset clauses [v0,v1,v2,v3]
    cl_len: Vec<u8>,                // len in 2..=4 (len=1 triggers immediate UNSAT)
    has_unit: bool,
}

#[inline(always)]
fn tri_idx(i: usize, j: usize, k: usize, n: usize, off_i: &[usize]) -> usize {
    // offset for (i, j) with i < j < k:
    // within fixed i, j runs i+1..n, each j has (n - 1 - j) triples.
    // count for j' in (i+1)..j is (j - i - 1)*(2*n - i - j - 2)/2
    let d = j - i - 1;
    let within_i = d * (2 * n - i - j - 2) / 2;
    off_i[i] + within_i + (k - j - 1)
}

fn build_off_i(n: usize) -> (Vec<usize>, usize) {
    let mut off_i = vec![0usize; n + 1];
    let mut cur = 0usize;
    for i in 0..n {
        off_i[i] = cur;
        let rem = n - 1 - i;
        if rem >= 2 { cur += rem * (rem - 1) / 2; }
    }
    off_i[n] = cur;
    (off_i, cur)
}

impl GroupModel {
    fn new(n: usize, gens: Vec<Vec<usize>>, name: String) -> Self {
        for (gi, g) in gens.iter().enumerate() {
            assert_eq!(g.len(), n, "gen {gi} wrong len");
            let mut seen = vec![false; n];
            for &x in g { assert!(x < n && !seen[x], "gen {gi} not bijection"); seen[x] = true; }
        }
        let (off_i, total_tri) = build_off_i(n);
        let mut tri_orb = vec![u32::MAX; total_tri];
        let mut orbs: Vec<Vec<[u16; 3]>> = Vec::new();
        let mut stack: Vec<[u16; 3]> = Vec::new();
        for a in 0..n {
            for b in (a + 1)..n {
                for c in (b + 1)..n {
                    let ti = tri_idx(a, b, c, n, &off_i);
                    if tri_orb[ti] != u32::MAX { continue; }
                    let oid = orbs.len() as u32;
                    let mut orb = vec![[a as u16, b as u16, c as u16]];
                    tri_orb[ti] = oid;
                    stack.push([a as u16, b as u16, c as u16]);
                    while let Some(u) = stack.pop() {
                        for g in &gens {
                            let mut v = [g[u[0] as usize] as u16, g[u[1] as usize] as u16, g[u[2] as usize] as u16];
                            if v[0] > v[1] { v.swap(0, 1); }
                            if v[1] > v[2] { v.swap(1, 2); }
                            if v[0] > v[1] { v.swap(0, 1); }
                            let vi = tri_idx(v[0] as usize, v[1] as usize, v[2] as usize, n, &off_i);
                            if tri_orb[vi] == u32::MAX {
                                tri_orb[vi] = oid;
                                orb.push(v);
                                stack.push(v);
                            }
                        }
                    }
                    orbs.push(orb);
                }
            }
        }
        let m = orbs.len();
        let mut clauses = Vec::new();
        let mut cl_len = Vec::new();
        let mut has_unit = false;
        if gens.is_empty() {
            // Fast O(C(n,4)) direct clause construction for trivial group {id}: zero HashMap overhead!
            let nc4 = if n >= 4 { n * (n - 1) * (n - 2) * (n - 3) / 24 } else { 0 };
            clauses.reserve(nc4);
            cl_len.reserve(nc4);
            for a in 0..n {
                for b in (a + 1)..n {
                    for c in (b + 1)..n {
                        let o1 = tri_orb[tri_idx(a, b, c, n, &off_i)];
                        for d in (c + 1)..n {
                            let o2 = tri_orb[tri_idx(a, b, d, n, &off_i)];
                            let o3 = tri_orb[tri_idx(a, c, d, n, &off_i)];
                            let o4 = tri_orb[tri_idx(b, c, d, n, &off_i)];
                            clauses.push([o1, o2, o3, o4]);
                            cl_len.push(4u8);
                        }
                    }
                }
            }
        } else {
            // Build deduplicated 4-subset clauses from triple-orbit representatives.
            let mut cl_set: HashMap<[u32; 4], u8> = HashMap::with_capacity(m * 32);
            for orb in &orbs {
                let [a, b, c] = [orb[0][0] as usize, orb[0][1] as usize, orb[0][2] as usize];
                for d in 0..n {
                    if d == a || d == b || d == c { continue; }
                    let mut pts = [a, b, c, d];
                    pts.sort_unstable();
                    let o1 = tri_orb[tri_idx(pts[0], pts[1], pts[2], n, &off_i)];
                    let o2 = tri_orb[tri_idx(pts[0], pts[1], pts[3], n, &off_i)];
                    let o3 = tri_orb[tri_idx(pts[0], pts[2], pts[3], n, &off_i)];
                    let o4 = tri_orb[tri_idx(pts[1], pts[2], pts[3], n, &off_i)];
                    let mut vs = [o1, o2, o3, o4];
                    vs.sort_unstable();
                    let mut u = [u32::MAX; 4];
                    let mut k = 0usize;
                    for i in 0..4 {
                        if i == 0 || vs[i] != vs[i - 1] {
                            u[k] = vs[i];
                            k += 1;
                        }
                    }
                    if k == 1 { has_unit = true; }
                    cl_set.entry(u).or_insert(k as u8);
                }
            }
            let mut pairs: Vec<([u32; 4], u8)> = cl_set.into_iter().collect();
            pairs.sort_unstable_by_key(|&(u, l)| (l, u));
            clauses.reserve(pairs.len());
            cl_len.reserve(pairs.len());
            for (u, l) in pairs {
                clauses.push(u);
                cl_len.push(l);
            }
        }
        Self { n, name, gens, m, tri_orb, off_i, orbs, clauses, cl_len, has_unit }
    }

    fn verify_exhaustive(&self, colors: &[u8]) -> Result<usize, [usize; 4]> {
        assert_eq!(colors.len(), self.m, "colors len {} != m={}", colors.len(), self.m);
        for (i, &c) in colors.iter().enumerate() {
            assert!(c <= 2, "invalid color {c} at orbit {i} (must be in 0..=2)");
        }
        let n = self.n;
        let mut checked = 0usize;
        for a in 0..n {
            for b in (a + 1)..n {
                for c in (b + 1)..n {
                    let c0 = colors[self.tri_orb[tri_idx(a, b, c, n, &self.off_i)] as usize];
                    for d in (c + 1)..n {
                        checked += 1;
                        if colors[self.tri_orb[tri_idx(a, b, d, n, &self.off_i)] as usize] == c0
                            && colors[self.tri_orb[tri_idx(a, c, d, n, &self.off_i)] as usize] == c0
                            && colors[self.tri_orb[tri_idx(b, c, d, n, &self.off_i)] as usize] == c0
                        {
                            return Err([a, b, c, d]);
                        }
                    }
                }
            }
        }
        Ok(checked)
    }

    fn map_parent_colors(&self, parent: &GroupModel, parent_colors: &[u8], rng: &mut Rng) -> (Vec<u8>, Vec<usize>) {
        let mut child_cols = vec![0u8; self.m];
        let mut new_orbs = Vec::new();
        for (oid, orb) in self.orbs.iter().enumerate() {
            let [a, b, c] = [orb[0][0] as usize, orb[0][1] as usize, orb[0][2] as usize];
            if a < parent.n && b < parent.n && c < parent.n {
                let poid = parent.tri_orb[tri_idx(a, b, c, parent.n, &parent.off_i)] as usize;
                child_cols[oid] = parent_colors[poid];
            } else {
                child_cols[oid] = (rng.next_u64() % 3) as u8;
                new_orbs.push(oid);
            }
        }
        (child_cols, new_orbs)
    }

    fn map_parent_clone(&self, parent: &GroupModel, parent_colors: &[u8], clone_v: usize, rng: &mut Rng) -> (Vec<u8>, Vec<usize>) {
        // W2 Blow-Up / Apex-Clone Warm Start: map new vertex `parent.n` -> `clone_v` for all triples
        // not containing BOTH `clone_v` and `parent.n`. Every 4-set avoiding `{clone_v, parent.n}`
        // automatically has ZERO monochromatic K4^(3) violations! Only ~21 twin-pair orbits need coloring.
        assert_eq!(self.n, parent.n + 1, "clone requires add_apex == 1");
        let v_new = parent.n;
        let mut child_cols = vec![0u8; self.m];
        let mut twin_orbs = Vec::new();
        for (oid, orb) in self.orbs.iter().enumerate() {
            let [a, b, c] = [orb[0][0] as usize, orb[0][1] as usize, orb[0][2] as usize];
            if a < v_new && b < v_new && c < v_new {
                let poid = parent.tri_orb[tri_idx(a, b, c, parent.n, &parent.off_i)] as usize;
                child_cols[oid] = parent_colors[poid];
            } else {
                // Exactly one of a,b,c is v_new (since a < b < c <= v_new, c == v_new)
                if a == clone_v || b == clone_v {
                    child_cols[oid] = (rng.next_u64() % 3) as u8;
                    twin_orbs.push(oid);
                } else {
                    let mut pts = [a, b, clone_v];
                    pts.sort_unstable();
                    let poid = parent.tri_orb[tri_idx(pts[0], pts[1], pts[2], parent.n, &parent.off_i)] as usize;
                    child_cols[oid] = parent_colors[poid];
                }
            }
        }
        (child_cols, twin_orbs)
    }

    fn greedy_polish_new_orbs(&self, solver: &ThreeColSolver, assign: &mut [u8], new_orbs: &[usize], rng: &mut Rng) -> usize {
        if new_orbs.is_empty() { return 0; }
        let nc = solver.cl_len.len();
        let mut cnt = vec![[0u8; 3]; nc];
        let mut brk = vec![0u32; solver.m * 3];
        let mut unsat = Vec::with_capacity(nc / 8 + 64);
        let mut pos = vec![u32::MAX; nc];
        solver.init_state(assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
        let mut order = new_orbs.to_vec();
        for _sweep in 0..3 {
            for i in (1..order.len()).rev() {
                let j = rng.gen_range(i + 1);
                order.swap(i, j);
            }
            for &v in &order {
                let cur_c = assign[v] as usize;
                let mut best_c = cur_c as u8;
                let mut best_u = unsat.len();
                for alt in 0..3u8 {
                    if alt as usize == cur_c { continue; }
                    solver.set_color(v, alt, assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
                    if unsat.len() < best_u {
                        best_u = unsat.len();
                        best_c = alt;
                    }
                }
                solver.set_color(v, best_c, assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
            }
        }
        unsat.len()
    }
}

// ---------- 3-Color Incremental PAWS-probSAT Solver ----------
struct ThreeColSolver {
    m: usize,
    cl_vars: Vec<[u32; 4]>,
    cl_len: Vec<u8>,
    occ_off: Vec<usize>,
    occ_cl: Vec<u32>,
}

impl ThreeColSolver {
    fn new(model: &GroupModel) -> Self {
        let m = model.m;
        let nc = model.clauses.len();
        let mut counts = vec![0usize; m];
        for ci in 0..nc {
            let l = model.cl_len[ci] as usize;
            for j in 0..l { counts[model.clauses[ci][j] as usize] += 1; }
        }
        let mut occ_off = vec![0usize; m + 1];
        for v in 0..m { occ_off[v + 1] = occ_off[v] + counts[v]; }
        let mut occ_cl = vec![0u32; occ_off[m]];
        let mut cur = occ_off[..m].to_vec();
        for ci in 0..nc {
            let l = model.cl_len[ci] as usize;
            for j in 0..l {
                let v = model.clauses[ci][j] as usize;
                occ_cl[cur[v]] = ci as u32;
                cur[v] += 1;
            }
        }
        Self { m, cl_vars: model.clauses.clone(), cl_len: model.cl_len.clone(), occ_off, occ_cl }
    }

    fn clause_anchored_kick(&self, assign: &mut [u8], k_flips: usize, rng: &mut Rng) {
        if k_flips == 0 { return; }
        let mut bad_vars: Vec<usize> = Vec::new();
        for ci in 0..self.cl_len.len() {
            let l = self.cl_len[ci] as usize;
            let cv = &self.cl_vars[ci];
            let c0 = assign[cv[0] as usize];
            let mut mono = true;
            for j in 1..l {
                if assign[cv[j] as usize] != c0 { mono = false; break; }
            }
            if mono {
                for j in 0..l { bad_vars.push(cv[j] as usize); }
            }
        }
        if bad_vars.is_empty() { return; }
        for _ in 0..k_flips {
            let v = if (rng.next_u64() % 4) != 0 {
                bad_vars[rng.gen_range(bad_vars.len())]
            } else {
                // 1-hop neighbor in a clause touching a bad var
                let u = bad_vars[rng.gen_range(bad_vars.len())];
                let sl = &self.occ_cl[self.occ_off[u]..self.occ_off[u + 1]];
                if sl.is_empty() { u } else {
                    let cj = sl[rng.gen_range(sl.len())] as usize;
                    self.cl_vars[cj][rng.gen_range(self.cl_len[cj] as usize)] as usize
                }
            };
            assign[v] = (assign[v] + 1 + (rng.next_u64() as u8 % 2)) % 3;
        }
    }

    fn init_state(&self, assign: &[u8], cnt: &mut [[u8; 3]], brk: &mut [u32], unsat: &mut Vec<u32>, pos: &mut [u32]) {
        brk.fill(0);
        unsat.clear();
        pos.fill(u32::MAX);
        for ci in 0..self.cl_len.len() {
            let l = self.cl_len[ci];
            let cv = &self.cl_vars[ci];
            let mut c3 = [0u8; 3];
            for j in 0..(l as usize) { c3[assign[cv[j] as usize] as usize] += 1; }
            cnt[ci] = c3;
            for col in 0..3usize {
                if c3[col] == l {
                    pos[ci] = unsat.len() as u32;
                    unsat.push(ci as u32);
                } else if c3[col] == l - 1 {
                    for j in 0..(l as usize) {
                        let u = cv[j] as usize;
                        if assign[u] as usize != col { brk[u * 3 + col] += 1; break; }
                    }
                }
            }
        }
    }

    #[inline(always)]
    fn set_color(&self, v: usize, new_c: u8, assign: &mut [u8], cnt: &mut [[u8; 3]], brk: &mut [u32], unsat: &mut Vec<u32>, pos: &mut [u32]) {
        let old_c = assign[v];
        if old_c == new_c { return; }
        let oc = old_c as usize;
        let nc = new_c as usize;
        assign[v] = new_c;
        let slice = &self.occ_cl[self.occ_off[v]..self.occ_off[v + 1]];
        for &cj_u in slice {
            let cj = cj_u as usize;
            let l = self.cl_len[cj];
            let mut c3 = cnt[cj];
            let prev_o = c3[oc];
            let prev_n = c3[nc];
            // Only boundary transitions matter (prev_o >= l-1 or prev_n >= l-2)
            if prev_o >= l - 1 || prev_n >= l - 2 {
                let cv = &self.cl_vars[cj];
                let lu = l as usize;
                // Undo old_c contribution
                if prev_o == l {
                    let p = pos[cj] as usize;
                    let last = *unsat.last().unwrap();
                    unsat[p] = last; pos[last as usize] = p as u32; unsat.pop(); pos[cj] = u32::MAX;
                    // Now c3[oc] == l-1 and unique non-oc var is v -> brk[v*3 + oc]++
                    brk[v * 3 + oc] += 1;
                } else if prev_o == l - 1 {
                    // Previously some u != v had assign[u] != oc; find it (before updating? v already changed to nc != oc!)
                    // Wait: we changed assign[v] to nc, so for prev_o == l-1, v had old_c == oc, so u != v!
                    for j in 0..lu {
                        let u = cv[j] as usize;
                        if u != v && assign[u] as usize != oc { brk[u * 3 + oc] -= 1; break; }
                    }
                }
                // Apply new_c contribution
                if prev_n == l - 1 {
                    // Previously v was the unique non-nc var (old_c != nc) -> remove brk[v*3 + nc], push unsat
                    brk[v * 3 + nc] -= 1;
                    pos[cj] = unsat.len() as u32;
                    unsat.push(cj as u32);
                } else if prev_n == l - 2 {
                    // Now c3[nc] == l-1, so find unique u != v with assign[u] != nc
                    for j in 0..lu {
                        let u = cv[j] as usize;
                        if assign[u] as usize != nc { brk[u * 3 + nc] += 1; break; }
                    }
                }
            }
            c3[oc] = prev_o - 1;
            c3[nc] = prev_n + 1;
            cnt[cj] = c3;
        }
    }

    fn run_probsat_paws(
        &self,
        init_assign: &[u8],
        max_flips: usize,
        seed: u64,
        cb: f64,
        eps: f64,
        use_paws: bool,
        wp: usize,
        time_limit_s: f64,
        stop: &AtomicBool,
    ) -> (Vec<u8>, usize, usize) {
        let t0 = Instant::now();
        let nc = self.cl_len.len();
        let mut rng = Rng::new(seed);
        let mut assign = init_assign.to_vec();
        let mut cnt = vec![[0u8; 3]; nc];
        let mut brk = vec![0u32; self.m * 3];
        let mut unsat: Vec<u32> = Vec::with_capacity(nc / 8 + 64);
        let mut pos = vec![u32::MAX; nc];
        let mut cw = if use_paws { vec![1.0f32; nc] } else { Vec::new() };
        let mut brk_w = [0.0f64; 512];
        for b in 0..512 { brk_w[b] = (b as f64 + eps).powf(-cb); }

        self.init_state(&assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
        let mut best_u = unsat.len();
        let mut best_a = assign.clone();
        if best_u == 0 {
            stop.store(true, Ordering::Relaxed);
            return (best_a, 0, 0);
        }
        let mut flips_done = 0usize;
        let mut steps_since_smooth = 0usize;

        for flip in 1..=max_flips {
            flips_done = flip;
            if flip & 8191 == 0 {
                if stop.load(Ordering::Relaxed) || t0.elapsed().as_secs_f64() > time_limit_s { break; }
            }
            let ci = unsat[rng.gen_range(unsat.len())] as usize;
            let l = self.cl_len[ci] as usize;
            let cv = &self.cl_vars[ci];
            let bad_col = assign[cv[0] as usize]; // all vars in unsat ci share bad_col
            let alt1 = (bad_col + 1) % 3;
            let alt2 = (bad_col + 2) % 3;

            let mut cands_v = [0usize; 8];
            let mut cands_c = [0u8; 8];
            let mut weights = [0.0f64; 8];
            let mut n_cand = 0usize;
            let mut zero_cnt = 0usize;
            let mut zero_pick = 0usize;
            let mut sum_w = 0.0f64;

            for j in 0..l {
                let v = cv[j] as usize;
                for &nc_c in &[alt1, alt2] {
                    cands_v[n_cand] = v;
                    cands_c[n_cand] = nc_c;
                    let b_val = if !use_paws {
                        let bi = brk[v * 3 + nc_c as usize] as usize;
                        if bi == 0 {
                            zero_cnt += 1;
                            if rng.gen_range(zero_cnt) == 0 { zero_pick = n_cand; }
                        }
                        if bi < 512 { brk_w[bi] } else { (bi as f64 + eps).powf(-cb) }
                    } else {
                        let bi_raw = brk[v * 3 + nc_c as usize];
                        if bi_raw == 0 {
                            zero_cnt += 1;
                            if rng.gen_range(zero_cnt) == 0 { zero_pick = n_cand; }
                            1.0
                        } else {
                            let mut bf = 0.0f64;
                            let sl = &self.occ_cl[self.occ_off[v]..self.occ_off[v + 1]];
                            for &cj_u in sl {
                                let cj = cj_u as usize;
                                if cnt[cj][nc_c as usize] == self.cl_len[cj] - 1 {
                                    bf += cw[cj] as f64;
                                }
                            }
                            (bf + eps).powf(-cb)
                        }
                    };
                    weights[n_cand] = b_val;
                    sum_w += b_val;
                    n_cand += 1;
                }
            }

            let pick = if zero_cnt > 0 {
                zero_pick
            } else {
                let mut r = rng.gen_f64() * sum_w;
                let mut p = n_cand - 1;
                for k in 0..n_cand { r -= weights[k]; if r <= 0.0 { p = k; break; } }
                p
            };
            self.set_color(cands_v[pick], cands_c[pick], &mut assign, &mut cnt, &mut brk, &mut unsat, &mut pos);

            let cur = unsat.len();
            if cur == 0 {
                stop.store(true, Ordering::Relaxed);
                return (assign, 0, flip);
            }
            // Exact 2-flip polish when cur <= 2
            if cur <= 2 && (flip & 3) == 0 {
                let c0 = unsat[0] as usize;
                let l0 = self.cl_len[c0] as usize;
                let cv0 = self.cl_vars[c0];
                let bc0 = assign[cv0[0] as usize];
                for j1 in 0..l0 {
                    let v1 = cv0[j1] as usize;
                    for d1 in 1..3u8 {
                        let nc1 = (bc0 + d1) % 3;
                        self.set_color(v1, nc1, &mut assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
                        if unsat.is_empty() {
                            stop.store(true, Ordering::Relaxed);
                            return (assign, 0, flip);
                        }
                        if unsat.len() <= 3 {
                            let c1 = unsat[0] as usize;
                            let l1 = self.cl_len[c1] as usize;
                            let cv1 = self.cl_vars[c1];
                            let bc1 = assign[cv1[0] as usize];
                            for j2 in 0..l1 {
                                let v2 = cv1[j2] as usize;
                                if v2 == v1 { continue; }
                                for d2 in 1..3u8 {
                                    let nc2 = (bc1 + d2) % 3;
                                    if brk[v2 * 3 + nc2 as usize] == 0 {
                                        self.set_color(v2, nc2, &mut assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
                                        if unsat.is_empty() {
                                            stop.store(true, Ordering::Relaxed);
                                            return (assign, 0, flip);
                                        }
                                        self.set_color(v2, bc1, &mut assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
                                    }
                                }
                            }
                        }
                        self.set_color(v1, bc0, &mut assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
                    }
                }
            }
            if cur < best_u {
                best_u = cur;
                best_a.copy_from_slice(&assign);
            }
            if use_paws {
                steps_since_smooth += 1;
                if wp > 0 && steps_since_smooth >= wp {
                    steps_since_smooth = 0;
                    for &u in &unsat { cw[u as usize] = (cw[u as usize] + 1.0).min(12.0); }
                    if (rng.next_u64() % 4) == 0 {
                        for w in cw.iter_mut() { if *w > 1.0 { *w -= 1.0; } }
                    }
                }
            }
        }
        (best_a, best_u, flips_done)
    }
}

fn load_seed_txt(path: &str) -> (GroupModel, Vec<u8>) {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
    let mut n = 0usize;
    let mut gens = Vec::new();
    let mut colors = Vec::new();
    let mut name = path.to_string();
    for line in txt.lines() {
        let l = line.trim();
        if let Some(v) = l.strip_prefix("n=") { n = v.parse().unwrap(); }
        else if let Some(v) = l.strip_prefix("group=") { name = v.to_string(); }
        else if let Some(v) = l.strip_prefix("gen=") {
            gens.push(v.split(',').map(|s| s.parse::<usize>().unwrap()).collect());
        } else if let Some(v) = l.strip_prefix("colors=") {
            colors = v.split(',').map(|s| {
                let c: u8 = s.parse().unwrap();
                assert!(c <= 2, "invalid color {c} in witness file (must be 0, 1, or 2)");
                c
            }).collect();
        }
    }
    let mdl = GroupModel::new(n, gens, name);
    assert_eq!(colors.len(), mdl.m, "seed colors len {} != m={}", colors.len(), mdl.m);
    (mdl, colors)
}

fn save_witness(model: &GroupModel, colors: &[u8], out_dir: &str) -> String {
    let _ = fs::create_dir_all(out_dir);
    let path = format!("{out_dir}\\R4443_n{}_{}.txt", model.n, model.name);
    let mut out = format!(
        "target=R4443\nn={}\nlower_bound_R4443={}\ngroup={}\nm={}\nclauses={}\n",
        model.n, model.n + 1, model.name, model.m, model.clauses.len()
    );
    for g in &model.gens {
        out.push_str("gen=");
        out.push_str(&g.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
        out.push('\n');
    }
    out.push_str("colors=");
    out.push_str(&colors.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
    out.push('\n');
    fs::write(&path, &out).unwrap();
    path
}

fn parse_group_spec(spec: &str) -> (usize, usize, usize, usize) {
    // format: <copies>x<q>|<idx>+<apexes>
    let (left, right) = spec.split_once('|').expect("spec needs '|'");
    let (c_s, q_s) = left.split_once('x').expect("spec needs 'x'");
    let (idx_s, ap_s) = right.split_once('+').expect("spec needs '+'");
    (c_s.parse().unwrap(), q_s.parse().unwrap(), idx_s.parse().unwrap(), ap_s.parse().unwrap())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage:\n  r4443-hunt seed <seed.txt> <add_apex> <threads> <burst_flips> <rounds> <out_dir>\n  r4443-hunt seed-free <seed.txt> <add_apex> <threads> <burst_flips> <rounds> <out_dir>\n  r4443-hunt lift <near.txt> <subgroup_spec> <threads> <burst_flips> <rounds> <out_dir>\n  r4443-hunt scan <spec,...> <threads> <max_flips> <time_s> <out_dir>\n  r4443-hunt stats <witness.txt> [parent.txt]\n  r4443-hunt verify <witness.txt>");
        std::process::exit(2);
    }
    match args[1].as_str() {
        "verify" => {
            let (mdl, cols) = load_seed_txt(&args[2]);
            let t0 = Instant::now();
            match mdl.verify_exhaustive(&cols) {
                Ok(checked) => println!("EXHAUSTIVE_PASS n={} R(4,4,4;3)>={} m={} checked={checked} ({:.2}s)", mdl.n, mdl.n + 1, mdl.m, t0.elapsed().as_secs_f64()),
                Err(q4) => { eprintln!("FAIL mono K4^(3): {q4:?}"); std::process::exit(1); }
            }
        }
        "stats" => {
            let (mdl, cols) = load_seed_txt(&args[2]);
            let checked = mdl.verify_exhaustive(&cols).expect("witness invalid");
            let mut tri_cnt = [0usize; 3];
            let mut v_tri_cnt = vec![[0usize; 3]; mdl.n];
            let total_tri = mdl.tri_orb.len();
            for a in 0..mdl.n {
                for b in (a + 1)..mdl.n {
                    for c in (b + 1)..mdl.n {
                        let col = cols[mdl.tri_orb[tri_idx(a, b, c, mdl.n, &mdl.off_i)] as usize] as usize;
                        tri_cnt[col] += 1;
                        v_tri_cnt[a][col] += 1;
                        v_tri_cnt[b][col] += 1;
                        v_tri_cnt[c][col] += 1;
                    }
                }
            }
            let solver = ThreeColSolver::new(&mdl);
            let nc = solver.cl_len.len();
            let mut cnt = vec![[0u8; 3]; nc];
            let mut brk = vec![0u32; solver.m * 3];
            let mut unsat = Vec::new();
            let mut pos = vec![u32::MAX; nc];
            solver.init_state(&cols, &mut cnt, &mut brk, &mut unsat, &mut pos);
            let mut free_hist = [0usize; 3];
            for v in 0..mdl.m {
                let c = cols[v] as usize;
                let mut free_alts = 0usize;
                for alt in 0..3usize {
                    if alt != c && brk[v * 3 + alt] == 0 { free_alts += 1; }
                }
                free_hist[free_alts] += 1;
            }
            let mut orb_sizes: HashMap<usize, usize> = HashMap::new();
            for orb in &mdl.orbs { *orb_sizes.entry(orb.len()).or_insert(0) += 1; }
            let mut orb_sz_vec: Vec<(usize, usize)> = orb_sizes.into_iter().collect();
            orb_sz_vec.sort_unstable();
            let expected = total_tri as f64 / 3.0;
            let max_dev_pct = tri_cnt.iter().map(|&x| ((x as f64 - expected).abs() / expected) * 100.0).fold(0.0f64, f64::max);
            println!("=== WITNESS STRUCTURAL INVARIANTS ===");
            println!("file={} n={} R(4,4,4;3)>={} group={} gens={} orbits={} total_tri={} checked4={}",
                args[2], mdl.n, mdl.n + 1, mdl.name, mdl.gens.len(), mdl.m, total_tri, checked);
            println!("color_counts={:?} shares=[{:.4}%, {:.4}%, {:.4}%] max_dev_from_1/3={:.4}%",
                tri_cnt,
                100.0 * tri_cnt[0] as f64 / total_tri as f64,
                100.0 * tri_cnt[1] as f64 / total_tri as f64,
                100.0 * tri_cnt[2] as f64 / total_tri as f64,
                max_dev_pct);
            println!("rigidity_free_alt_colors: locked(0_free)={} ({:.2}%) single(1_free)={} ({:.2}%) slack(2_free)={} ({:.2}%)",
                free_hist[0], 100.0 * free_hist[0] as f64 / mdl.m as f64,
                free_hist[1], 100.0 * free_hist[1] as f64 / mdl.m as f64,
                free_hist[2], 100.0 * free_hist[2] as f64 / mdl.m as f64);
            println!("orbit_size_histogram={:?}", orb_sz_vec);
            if args.len() >= 4 {
                let (par, pcols) = load_seed_txt(&args[3]);
                assert!(par.n <= mdl.n, "parent n={} > child n={}", par.n, mdl.n);
                let mut same_tri = 0usize;
                let mut diff_tri = 0usize;
                for a in 0..par.n {
                    for b in (a + 1)..par.n {
                        for c in (b + 1)..par.n {
                            let pc = pcols[par.tri_orb[tri_idx(a, b, c, par.n, &par.off_i)] as usize];
                            let cc = cols[mdl.tri_orb[tri_idx(a, b, c, mdl.n, &mdl.off_i)] as usize];
                            if pc == cc { same_tri += 1; } else { diff_tri += 1; }
                        }
                    }
                }
                let p_tot = same_tri + diff_tri;
                println!("parent_coadaptation (parent n={} -> child n={}): preserved={}/{} ({:.2}%) flipped={}/{} ({:.2}%)",
                    par.n, mdl.n, same_tri, p_tot, 100.0 * same_tri as f64 / p_tot as f64,
                    diff_tri, p_tot, 100.0 * diff_tri as f64 / p_tot as f64);
            }
        }
        "seed" | "seed-free" => {
            let free_mode = args[1] == "seed-free";
            let (parent, pcols) = load_seed_txt(&args[2]);
            let add_apex: usize = args[3].parse().unwrap();
            let threads: usize = args[4].parse().unwrap();
            let burst_flips: usize = args[5].parse().unwrap();
            let rounds: usize = args[6].parse().unwrap();
            let out_dir = &args[7];

            let new_n = parent.n + add_apex;
            let new_gens = if free_mode {
                Vec::new()
            } else {
                let mut ng_all = Vec::new();
                for g in &parent.gens {
                    let mut ng = g.clone();
                    for k in 0..add_apex { ng.push(parent.n + k); }
                    ng_all.push(ng);
                }
                ng_all
            };
            let new_name = if free_mode {
                format!("free_id_n{new_n}_plus{add_apex}")
            } else {
                format!("ext_n{new_n}_plus{add_apex}")
            };
            eprintln!(">>> VERIFYING PARENT n={} m={} ...", parent.n, parent.m);
            assert!(parent.verify_exhaustive(&pcols).is_ok(), "parent seed invalid!");
            let t_build = Instant::now();
            let child = GroupModel::new(new_n, new_gens, new_name);
            eprintln!(">>> CHILD n={} (R(4,4,4;3)>={}) m={} clauses={} has_unit={} (built {:.2}s)",
                child.n, child.n + 1, child.m, child.clauses.len(), child.has_unit, t_build.elapsed().as_secs_f64());
            if child.has_unit { eprintln!("UNSAT immediately (unit clause)"); return; }
            let solver = ThreeColSolver::new(&child);

            let mut rng = Rng::new(20261230_107u64.wrapping_add(new_n as u64 * 997));
            let mut pool: Vec<(usize, Vec<u8>)> = Vec::new();
            let mut clone_seeds: Vec<(usize, usize, Vec<u8>)> = Vec::new();
            if add_apex == 1 {
                let mut fixed_pts: Vec<usize> = Vec::new();
                for v in 0..parent.n {
                    if parent.gens.iter().all(|g| g[v] == v) {
                        fixed_pts.push(v);
                    }
                }
                for &fv in fixed_pts.iter().take(16) {
                    let (mut st, twin_orbs) = child.map_parent_clone(&parent, &pcols, fv, &mut rng);
                    let u0 = child.greedy_polish_new_orbs(&solver, &mut st, &twin_orbs, &mut rng);
                    clone_seeds.push((u0, fv, st));
                }
                clone_seeds.sort_by_key(|x| x.0);
                if let Some((u0, fv, _)) = clone_seeds.first() {
                    eprintln!(">>> APEX-CLONE INIT: tried {} fixed apexes, top3={:?} (best clone_v={} u0={u0})",
                        clone_seeds.len(),
                        clone_seeds.iter().take(3).map(|x| (x.1, x.0)).collect::<Vec<_>>(),
                        fv);
                }
                for (u0, _, st) in clone_seeds.iter() {
                    pool.push((*u0, st.clone()));
                }
            }
            for k in 0..4 {
                let (mut st, new_orbs) = child.map_parent_colors(&parent, &pcols, &mut rng);
                let u0 = child.greedy_polish_new_orbs(&solver, &mut st, &new_orbs, &mut rng);
                if k == 0 {
                    eprintln!(">>> GREEDY APEX INIT: new_orbs={} initial_unsat={u0}", new_orbs.len());
                }
                pool.push((u0, st));
            }
            pool.sort_by_key(|x| x.0);
            pool.truncate(16);
            let stop = AtomicBool::new(false);
            let global_best = Mutex::new((pool[0].0, pool[0].1.clone()));
            let start_all = Instant::now();
            let mut stagnant_rounds = 0usize;
            let mut prev_global_best = pool[0].0;

            for round in 1..=rounds {
                if stop.load(Ordering::Relaxed) { break; }
                let batch_results = Mutex::new(Vec::<(usize, Vec<u8>, usize)>::new());
                let mut starts: Vec<(Vec<u8>, u64, f64, bool)> = Vec::with_capacity(threads);
                let gb_snap = global_best.lock().unwrap().1.clone();
                let scale = 1 + stagnant_rounds * 2;
                let anchor_kicks: [usize; 8] = [0, 2, 5, 10, 18, 30, 0, 4];
                for tid in 0..threads {
                    // Explore distinct apex-clone basins across rounds 1..3 before focusing on pool!
                    let mut st = if round <= 3 && !clone_seeds.is_empty() && ((round - 1) * threads + tid) < clone_seeds.len() {
                        clone_seeds[(round - 1) * threads + tid].2.clone()
                    } else if tid == 0 && stagnant_rounds < 3 {
                        gb_snap.clone()
                    } else {
                        let parent_idx = (tid + round) % pool.len().min(10);
                        pool[parent_idx].1.clone()
                    };
                    if round > 2 || (round == 2 && tid >= 2) {
                        let k = (anchor_kicks[tid % anchor_kicks.len()] * scale).min(80);
                        if k > 0 {
                            solver.clause_anchored_kick(&mut st, k, &mut rng);
                        }
                    }
                    // Hot-to-cold cb ladder: hot lanes escape 3-clause canyons, cold lanes polish to 0!
                    let cb = if stagnant_rounds >= 2 {
                        match tid % 4 { 0 => 3.75, 1 => 3.15, 2 => 2.75, _ => 3.45 }
                    } else {
                        match tid % 4 { 0 => 3.8, 1 => 3.65, 2 => 3.35, _ => 3.95 }
                    };
                    // Gentle clause-weighting on lane 3 when stagnant to push out of 2..4 clause canyons!
                    let paws = stagnant_rounds >= 1 && (tid % 4 == 3);
                    starts.push((st, rng.next_u64(), cb, paws));
                }
                std::thread::scope(|s| {
                    for (tid, (st, sd, cb, paws)) in starts.into_iter().enumerate() {
                        let sr = &solver; let br = &batch_results; let sp = &stop; let gb = &global_best;
                        s.spawn(move || {
                            let eps = if tid % 2 == 0 { 0.5 } else { 1.0 };
                            let wp = if paws { 2500 } else { 0 };
                            let (ba, bu, fl) = sr.run_probsat_paws(&st, burst_flips, sd, cb, eps, paws, wp, 180.0, sp);
                            if bu == 0 {
                                let mut g = gb.lock().unwrap();
                                *g = (0, ba.clone());
                            }
                            br.lock().unwrap().push((bu, ba, fl));
                        });
                    }
                });
                let mut res = batch_results.into_inner().unwrap();
                res.sort_by_key(|x| x.0);
                let r_best = res[0].0;
                let r_med = res[res.len() / 2].0;
                let total_fl: usize = res.iter().map(|x| x.2).sum();
                let dt = start_all.elapsed().as_secs_f64();
                eprintln!("[round {round:3}/{rounds} stag={stagnant_rounds}] best={r_best} med={r_med} top3={:?} flips={total_fl} elapsed={dt:.1}s",
                    res.iter().take(3).map(|x| x.0).collect::<Vec<_>>());
                if let Some((_, win_a, _)) = res.iter().find(|x| x.0 == 0) {
                    match child.verify_exhaustive(win_a) {
                        Ok(checked) => {
                            let wp = save_witness(&child, win_a, out_dir);
                            println!("=== R(4,4,4;3) BREAKTHROUGH SAVED: {wp} (n={} => R(4,4,4;3)>={}, checked={checked}) ===", child.n, child.n + 1);
                            return;
                        }
                        Err(q4) => panic!("BUG: invalid R4443 witness: {q4:?}"),
                    }
                }
                for (bu, ba, _) in res.into_iter().take(6) {
                    let mut g = global_best.lock().unwrap();
                    if bu < g.0 { *g = (bu, ba.clone()); }
                    drop(g);
                    let mut nearest_idx = None;
                    let mut nearest_dist = usize::MAX;
                    for (pi, (_, p)) in pool.iter().enumerate() {
                        let diff: usize = p.iter().zip(ba.iter()).filter(|(x, y)| x != y).count();
                        if diff < nearest_dist { nearest_dist = diff; nearest_idx = Some(pi); }
                    }
                    if nearest_dist >= 12 {
                        pool.push((bu, ba));
                    } else if let Some(pi) = nearest_idx {
                        if bu < pool[pi].0 {
                            pool[pi] = (bu, ba);
                        }
                    }
                }
                let cur_gb = global_best.lock().unwrap().0;
                if cur_gb < prev_global_best {
                    prev_global_best = cur_gb;
                    stagnant_rounds = 0;
                } else {
                    stagnant_rounds += 1;
                }
                pool.sort_by_key(|x| x.0);
                pool.truncate(16);
                if pool.len() < 4 {
                    let (mut st, new_orbs) = child.map_parent_colors(&parent, &pcols, &mut rng);
                    let u0 = child.greedy_polish_new_orbs(&solver, &mut st, &new_orbs, &mut rng);
                    pool.push((u0, st));
                }
            }
            let gb = global_best.into_inner().unwrap();
            eprintln!("SUMMARY seed ext n={} best_unsat={}", child.n, gb.0);
        }
        "lift" => {
            let (parent, pcols) = load_seed_txt(&args[2]);
            let (copies, q, idx, ap) = parse_group_spec(&args[3]);
            let threads: usize = args[4].parse().unwrap();
            let burst_flips: usize = args[5].parse().unwrap();
            let rounds: usize = args[6].parse().unwrap();
            let out_dir = &args[7];
            let (new_n, new_gens, new_name) = build_diag_group(copies, q, idx, ap);
            assert!(new_n >= parent.n, "target n={new_n} < parent n={}", parent.n);
            let child = GroupModel::new(new_n, new_gens, new_name);
            eprintln!(">>> LIFT {} (n={}, m={}) -> {} (n={}, m={}, clauses={}, unit={})",
                parent.name, parent.n, parent.m, child.name, child.n, child.m, child.clauses.len(), child.has_unit);
            if child.has_unit { eprintln!("UNSAT immediately"); return; }
            let solver = ThreeColSolver::new(&child);
            let mut rng = Rng::new(20261231_116u64.wrapping_add(new_n as u64 * 1009));
            let (mut base_st, new_orbs) = child.map_parent_colors(&parent, &pcols, &mut rng);
            let _ = child.greedy_polish_new_orbs(&solver, &mut base_st, &new_orbs, &mut rng);
            let mut cnt = vec![[0u8; 3]; solver.cl_len.len()];
            let mut brk = vec![0u32; solver.m * 3];
            let mut unsat = Vec::new();
            let mut pos = vec![u32::MAX; solver.cl_len.len()];
            solver.init_state(&base_st, &mut cnt, &mut brk, &mut unsat, &mut pos);
            let init_u = unsat.len();
            eprintln!(">>> LIFTED NEAR-CRYSTAL INITIAL UNSAT = {init_u} / {} ({:.4}% satisfied)",
                solver.cl_len.len(), 100.0 * (1.0 - init_u as f64 / solver.cl_len.len() as f64));
            let mut pool: Vec<(usize, Vec<u8>)> = vec![(init_u, base_st)];
            let stop = AtomicBool::new(false);
            let global_best = Mutex::new((init_u, pool[0].1.clone()));
            let start_all = Instant::now();
            for round in 1..=rounds {
                if stop.load(Ordering::Relaxed) { break; }
                let batch_results = Mutex::new(Vec::<(usize, Vec<u8>, usize)>::new());
                let mut starts: Vec<(Vec<u8>, u64, f64)> = Vec::with_capacity(threads);
                let kick_table: [usize; 8] = [0, 2, 6, 14, 30, 60, 0, 10];
                let max_kick = (child.m / 20).max(1);
                for tid in 0..threads {
                    let pidx = tid % pool.len().min(6);
                    let mut st = pool[pidx].1.clone();
                    let n_pert = if round == 1 && tid < 3 { 0 } else { kick_table[tid % 8].min(max_kick) };
                    for _ in 0..n_pert {
                        let v = rng.gen_range(child.m);
                        st[v] = (st[v] + 1 + (rng.next_u64() as u8 % 2)) % 3;
                    }
                    let cb = match tid % 8 { 0 => 3.5, 1 => 3.65, 2 => 3.8, 3 => 3.9, 4 => 4.1, 5 => 3.4, 6 => 3.7, _ => 4.3 };
                    starts.push((st, rng.next_u64(), cb));
                }
                std::thread::scope(|s| {
                    for (tid, (st, sd, cb)) in starts.into_iter().enumerate() {
                        let sr = &solver; let br = &batch_results; let sp = &stop; let gb = &global_best;
                        s.spawn(move || {
                            let eps = if tid % 2 == 0 { 0.5 } else { 1.0 };
                            let (ba, bu, fl) = sr.run_probsat_paws(&st, burst_flips, sd, cb, eps, false, 0, 120.0, sp);
                            if bu == 0 { *gb.lock().unwrap() = (0, ba.clone()); }
                            br.lock().unwrap().push((bu, ba, fl));
                        });
                    }
                });
                let mut res = batch_results.into_inner().unwrap();
                res.sort_by_key(|x| x.0);
                let dt = start_all.elapsed().as_secs_f64();
                eprintln!("[lift round {round:2}/{rounds}] best={} med={} top3={:?} elapsed={dt:.1}s",
                    res[0].0, res[res.len()/2].0, res.iter().take(3).map(|x| x.0).collect::<Vec<_>>());
                if let Some((_, win_a, _)) = res.iter().find(|x| x.0 == 0) {
                    match child.verify_exhaustive(win_a) {
                        Ok(checked) => {
                            let wp = save_witness(&child, win_a, out_dir);
                            println!("=== R(4,4,4;3) LIFT BREAKTHROUGH SAVED: {wp} (n={} => R(4,4,4;3)>={}, checked={checked}) ===", child.n, child.n + 1);
                            return;
                        }
                        Err(q4) => panic!("BUG: invalid lifted witness: {q4:?}"),
                    }
                }
                for (bu, ba, _) in res.into_iter().take(6) {
                    let mut g = global_best.lock().unwrap();
                    if bu < g.0 { *g = (bu, ba.clone()); }
                    drop(g);
                    if pool.iter().all(|(_, p)| p.iter().zip(ba.iter()).filter(|(x, y)| x != y).count() >= 10) {
                        pool.push((bu, ba));
                    } else if bu < pool[0].0 {
                        pool[0] = (bu, ba);
                    }
                }
                pool.sort_by_key(|x| x.0);
                pool.truncate(12);
            }
            let gb = global_best.into_inner().unwrap();
            eprintln!("SUMMARY lift {} best_unsat={}", child.name, gb.0);
            if gb.0 <= 200 {
                let _ = fs::create_dir_all(out_dir);
                let p = format!("{out_dir}\\NEAR_n{}_{}_u{}.txt", child.n, child.name, gb.0);
                let mut out = format!("target=R4443_NEAR\nn={}\nunsat={}\ngroup={}\nm={}\n", child.n, gb.0, child.name, child.m);
                for g in &child.gens {
                    out.push_str("gen=");
                    out.push_str(&g.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
                    out.push('\n');
                }
                out.push_str("colors=");
                out.push_str(&gb.1.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
                out.push('\n');
                let _ = fs::write(&p, out);
                eprintln!("SAVED NEAR-CRYSTAL: {p}");
            }
        }
        "scan" => {
            let specs: Vec<&str> = args[2].split(',').collect();
            let threads: usize = args[3].parse().unwrap();
            let max_flips: usize = args[4].parse().unwrap();
            let time_s: f64 = args[5].parse().unwrap();
            let out_dir = &args[6];
            for sp in specs {
                let (copies, q, idx, ap) = parse_group_spec(sp);
                let (n, gens, name) = build_diag_group(copies, q, idx, ap);
                let mdl = GroupModel::new(n, gens, name);
                eprintln!("\n>>> SCAN {sp}: {} n={n} (R(4,4,4;3)>={}) m={} clauses={} has_unit={}",
                    mdl.name, n + 1, mdl.m, mdl.clauses.len(), mdl.has_unit);
                if mdl.has_unit { eprintln!("  UNSAT immediately (unit clause)"); continue; }
                let solver = ThreeColSolver::new(&mdl);
                let stop = AtomicBool::new(false);
                let win = Mutex::new(None::<Vec<u8>>);
                let best_pair = Mutex::new((usize::MAX, Vec::<u8>::new()));
                std::thread::scope(|s| {
                    for tid in 0..threads {
                        let sr = &solver; let st = &stop; let wn = &win; let bp_m = &best_pair;
                        let m = mdl.m;
                        s.spawn(move || {
                            let mut rng = Rng::new((n as u64) * 1_000_003 + (tid as u64) * 7919 + 42);
                            let init_a: Vec<u8> = (0..m).map(|_| (rng.next_u64() % 3) as u8).collect();
                            let cb = match tid % 8 { 0 => 3.4, 1 => 3.6, 2 => 3.75, 3 => 3.85, 4 => 3.5, 5 => 3.7, 6 => 3.9, _ => 3.3 };
                            let eps = if tid % 3 == 2 { 1.0 } else { 0.5 };
                            let (ba, bu, fl) = sr.run_probsat_paws(&init_a, max_flips, rng.next_u64(), cb, eps, false, 0, time_s, st);
                            eprintln!("  [t{tid} cb={cb} eps={eps}] best={bu} flips={fl}");
                            let mut bp = bp_m.lock().unwrap();
                            if bu < bp.0 { *bp = (bu, ba.clone()); }
                            drop(bp);
                            if bu == 0 {
                                let mut w = wn.lock().unwrap();
                                if w.is_none() { *w = Some(ba); }
                            }
                        });
                    }
                });
                if let Some(sol) = win.into_inner().unwrap() {
                    match mdl.verify_exhaustive(&sol) {
                        Ok(checked) => {
                            let wp = save_witness(&mdl, &sol, out_dir);
                            println!("=== R(4,4,4;3) GROUP WIN: {wp} (n={n} => R(4,4,4;3)>={}, checked={checked}) ===", n + 1);
                        }
                        Err(q4) => panic!("BUG: invalid witness {q4:?}"),
                    }
                } else {
                    let (bu, ba) = best_pair.into_inner().unwrap();
                    eprintln!("SUMMARY {sp} best={bu}");
                    if bu <= 150 && !ba.is_empty() {
                        let _ = fs::create_dir_all(out_dir);
                        let p = format!("{out_dir}\\NEAR_n{}_{}_u{}.txt", mdl.n, mdl.name, bu);
                        let mut out = format!("target=R4443_NEAR\nn={}\nunsat={}\ngroup={}\nm={}\n", mdl.n, bu, mdl.name, mdl.m);
                        for g in &mdl.gens {
                            out.push_str("gen=");
                            out.push_str(&g.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
                            out.push('\n');
                        }
                        out.push_str("colors=");
                        out.push_str(&ba.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","));
                        out.push('\n');
                        let _ = fs::write(&p, out);
                        eprintln!("  SAVED NEAR-CRYSTAL: {p}");
                    }
                }
            }
        }
        _ => panic!("unknown cmd"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diag_2x_f49_idx16_3inf_matches_1162_orbits() {
        let (n, gens, name) = build_diag_group(2, 49, 16, 3);
        assert_eq!(n, 101);
        let mdl = GroupModel::new(n, gens, name);
        assert_eq!(mdl.m, 1162, "expected 1162 orbits for 2x AGL^(16)(1,F_49)+3");
        assert!(!mdl.has_unit);
    }

    #[test]
    fn incremental_brk_matches_naive() {
        let (n, gens, name) = build_diag_group(1, 13, 4, 1);
        let mdl = GroupModel::new(n, gens, name);
        let solver = ThreeColSolver::new(&mdl);
        let nc = solver.cl_len.len();
        let mut rng = Rng::new(9999);
        let mut assign: Vec<u8> = (0..solver.m).map(|_| (rng.next_u64() % 3) as u8).collect();
        let mut cnt = vec![[0u8; 3]; nc];
        let mut brk = vec![0u32; solver.m * 3];
        let mut unsat = Vec::new();
        let mut pos = vec![u32::MAX; nc];
        solver.init_state(&assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
        for _ in 0..300 {
            let v = rng.gen_range(solver.m);
            let new_c = (rng.next_u64() % 3) as u8;
            solver.set_color(v, new_c, &mut assign, &mut cnt, &mut brk, &mut unsat, &mut pos);
            // Naive recompute
            let mut cnt2 = vec![[0u8; 3]; nc];
            let mut brk2 = vec![0u32; solver.m * 3];
            let mut unsat2 = Vec::new();
            let mut pos2 = vec![u32::MAX; nc];
            solver.init_state(&assign, &mut cnt2, &mut brk2, &mut unsat2, &mut pos2);
            assert_eq!(cnt, cnt2);
            assert_eq!(brk, brk2);
            assert_eq!(unsat.len(), unsat2.len());
        }
    }

    #[test]
    fn trivial_group_fast_path_matches_general() {
        let n = 8usize;
        let fast = GroupModel::new(n, Vec::new(), "fast".into());
        let id_gen = (0..n).collect::<Vec<_>>();
        let gen = GroupModel::new(n, vec![id_gen], "general".into());
        assert_eq!(fast.m, gen.m);
        assert_eq!(fast.m, 56);
        assert_eq!(fast.clauses.len(), 70);
        assert_eq!(gen.clauses.len(), 70);
        let mut a = fast.clauses.clone();
        let mut b = gen.clauses.clone();
        a.sort_unstable();
        b.sort_unstable();
        assert_eq!(a, b);
    }

    #[test]
    fn verify_rejects_planted_mono_k4() {
        let mdl = GroupModel::new(5, Vec::new(), "neg_k4".into());
        // Only {1,2,3,4} is monochromatic (color 0): last 4-subset tested!
        let cols = vec![1, 2, 1, 2, 1, 2, 0, 0, 0, 0];
        assert_eq!(mdl.verify_exhaustive(&cols), Err([1, 2, 3, 4]));
    }

    #[test]
    #[should_panic(expected = "invalid color 3")]
    fn verify_rejects_color_out_of_range() {
        let mdl = GroupModel::new(4, Vec::new(), "neg_col3".into());
        let _ = mdl.verify_exhaustive(&[3, 0, 1, 2]);
    }
}
