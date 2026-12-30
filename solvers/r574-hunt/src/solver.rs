//! Incremental weighted probSAT for monotone clause sets.
//!
//! "up" clauses (colour-0 K_5, at most 5 variables) need some variable = 1.
//! "down" clauses (colour-1 K_7, at most 35 variables) need some variable = 0.
//! Down clauses can be added at any time. A down clause with two or more false
//! variables is only *watched* on two of them; with fewer it sits in the
//! `tight` list. Most flips therefore never touch it.

use crate::mask::Mask;
use crate::rng::Rng;

const NONE: u32 = u32::MAX;

/// Set of clause ids with O(1) insert, remove and random pick.
#[derive(Default, Clone)]
struct IdSet {
    items: Vec<u32>,
    at: Vec<u32>,
}

impl IdSet {
    fn grow(&mut self, n: usize) {
        self.at.resize(n, NONE);
    }
    fn clear(&mut self) {
        self.items.clear();
        self.at.fill(NONE);
    }
    #[inline]
    fn insert(&mut self, c: usize) {
        self.at[c] = self.items.len() as u32;
        self.items.push(c as u32);
    }
    #[inline]
    fn remove(&mut self, c: usize) {
        let i = self.at[c] as usize;
        self.at[c] = NONE;
        if let Some(last) = self.items.pop() {
            if last as usize != c {
                self.items[i] = last;
                self.at[last as usize] = i as u32;
            }
        }
    }
}

struct Up {
    vars: [u8; 5],
    len: u8,
    ones: u8,
    /// XOR of the true variables: the critical one when `ones == 1`.
    xor: u8,
    weight: u32,
}

struct Down {
    mask: Mask,
    /// Watched variables and their positions in the watch lists (slack only).
    watch: [u8; 2],
    at: [u32; 2],
    weight: u32,
    tight_at: u32,
}

pub struct Solver {
    pub m: usize,
    /// Variables currently 1.
    pub ones: Mask,
    up: Vec<Up>,
    occ: Vec<Vec<u32>>,
    down: Vec<Down>,
    watch: Vec<Vec<u32>>,
    tight: Vec<u32>,
    tight_mask: Vec<Mask>,
    /// Weight of down clauses that break if v goes 0 -> 1.
    brk_up: Vec<u64>,
    /// Weight of up clauses that break if v goes 1 -> 0.
    brk_down: Vec<u64>,
    unsat_up: IdSet,
    unsat_down: IdSet,
}

impl Solver {
    pub fn new(m: usize, up_clauses: &[Mask]) -> Result<Self, String> {
        let mut up = Vec::with_capacity(up_clauses.len());
        let mut occ = vec![Vec::new(); m];
        for (ci, c) in up_clauses.iter().enumerate() {
            let mut vars = [0u8; 5];
            let mut len = 0usize;
            for v in c.iter() {
                if len == 5 || v >= m {
                    return Err(format!("bad colour-0 clause {c:?}"));
                }
                vars[len] = v as u8;
                len += 1;
                occ[v].push(ci as u32);
            }
            if len == 0 {
                return Err("empty colour-0 clause".into());
            }
            up.push(Up {
                vars,
                len: len as u8,
                ones: 0,
                xor: 0,
                weight: 1,
            });
        }
        let mut unsat_up = IdSet::default();
        unsat_up.grow(up.len());
        let mut s = Solver {
            m,
            ones: Mask::default(),
            up,
            occ,
            down: Vec::new(),
            watch: vec![Vec::new(); m],
            tight: Vec::new(),
            tight_mask: Vec::new(),
            brk_up: vec![0; m],
            brk_down: vec![0; m],
            unsat_up,
            unsat_down: IdSet::default(),
        };
        s.assign(Mask::default());
        Ok(s)
    }

    pub fn num_down(&self) -> usize {
        self.down.len()
    }

    pub fn num_unsat(&self) -> usize {
        self.unsat_up.items.len() + self.unsat_down.items.len()
    }

    /// Add a colour-1 clause under the current assignment.
    pub fn add_down(&mut self, mask: Mask) {
        let c = self.down.len();
        self.down.push(Down {
            mask,
            watch: [0; 2],
            at: [0; 2],
            weight: 1,
            tight_at: NONE,
        });
        self.unsat_down.grow(c + 1);
        self.place(c);
    }

    /// Put a detached down clause where the assignment says it belongs.
    fn place(&mut self, c: usize) {
        let zeros = self.down[c].mask.and_not(&self.ones);
        let mut it = zeros.iter();
        match (it.next(), it.next()) {
            (Some(a), Some(b)) => self.watch_on(c, a, b),
            (z, _) => {
                let w = u64::from(self.down[c].weight);
                self.down[c].tight_at = self.tight.len() as u32;
                self.tight.push(c as u32);
                self.tight_mask.push(self.down[c].mask);
                match z {
                    Some(v) => self.brk_up[v] += w,
                    None => self.unsat_down.insert(c),
                }
            }
        }
    }

    fn watch_on(&mut self, c: usize, a: usize, b: usize) {
        for (side, v) in [a, b].into_iter().enumerate() {
            self.down[c].watch[side] = v as u8;
            self.down[c].at[side] = self.watch[v].len() as u32;
            self.watch[v].push(c as u32);
        }
    }

    /// Replace the assignment and rebuild all incremental state.
    pub fn assign(&mut self, ones: Mask) {
        self.ones = ones;
        self.brk_up.fill(0);
        self.brk_down.fill(0);
        self.unsat_up.clear();
        self.unsat_down.clear();
        for (ci, c) in self.up.iter_mut().enumerate() {
            c.ones = 0;
            c.xor = 0;
            for &v in &c.vars[..c.len as usize] {
                if ones.has(v as usize) {
                    c.ones += 1;
                    c.xor ^= v;
                }
            }
            match c.ones {
                0 => self.unsat_up.insert(ci),
                1 => self.brk_down[c.xor as usize] += u64::from(c.weight),
                _ => {}
            }
        }
        for w in &mut self.watch {
            w.clear();
        }
        self.tight.clear();
        self.tight_mask.clear();
        for c in 0..self.down.len() {
            self.down[c].tight_at = NONE;
            self.place(c);
        }
    }

    pub fn flip(&mut self, v: usize) {
        if self.ones.has(v) {
            self.flip_down(v);
        } else {
            self.flip_up(v);
        }
    }

    fn flip_up(&mut self, v: usize) {
        self.ones.set(v);
        for &ci in &self.occ[v] {
            let ci = ci as usize;
            let c = &mut self.up[ci];
            c.ones += 1;
            c.xor ^= v as u8;
            if c.ones == 1 {
                self.unsat_up.remove(ci);
                self.brk_down[v] += u64::from(c.weight);
            } else if c.ones == 2 {
                self.brk_down[(c.xor ^ v as u8) as usize] -= u64::from(c.weight);
            }
        }
        // Tight clauses holding v had v as their only false variable.
        for (i, mask) in self.tight_mask.iter().enumerate() {
            if mask.has(v) {
                let c = self.tight[i] as usize;
                self.brk_up[v] -= u64::from(self.down[c].weight);
                self.unsat_down.insert(c);
            }
        }
        let mut list = std::mem::take(&mut self.watch[v]);
        for &c in &list {
            let c = c as usize;
            let side = usize::from(self.down[c].watch[1] == v as u8);
            let other = self.down[c].watch[1 - side] as usize;
            let mut zeros = self.down[c].mask.and_not(&self.ones);
            zeros.clear(other);
            if let Some(n) = zeros.iter().next() {
                self.down[c].watch[side] = n as u8;
                self.down[c].at[side] = self.watch[n].len() as u32;
                self.watch[n].push(c as u32);
            } else {
                // `other` is the only false variable left: becomes tight.
                let i = self.down[c].at[1 - side] as usize;
                self.watch[other].swap_remove(i);
                if let Some(&moved) = self.watch[other].get(i) {
                    let m = &mut self.down[moved as usize];
                    let s = usize::from(m.watch[1] == other as u8);
                    m.at[s] = i as u32;
                }
                self.down[c].tight_at = self.tight.len() as u32;
                self.tight.push(c as u32);
                self.tight_mask.push(self.down[c].mask);
                self.brk_up[other] += u64::from(self.down[c].weight);
            }
        }
        list.clear();
        self.watch[v] = list;
    }

    fn flip_down(&mut self, v: usize) {
        self.ones.clear(v);
        for &ci in &self.occ[v] {
            let ci = ci as usize;
            let c = &mut self.up[ci];
            c.ones -= 1;
            c.xor ^= v as u8;
            if c.ones == 0 {
                self.brk_down[v] -= u64::from(c.weight);
                self.unsat_up.insert(ci);
            } else if c.ones == 1 {
                self.brk_down[c.xor as usize] += u64::from(c.weight);
            }
        }
        let mut i = 0;
        while i < self.tight.len() {
            if !self.tight_mask[i].has(v) {
                i += 1;
                continue;
            }
            let c = self.tight[i] as usize;
            let w = u64::from(self.down[c].weight);
            let mut others = self.tight_mask[i].and_not(&self.ones);
            others.clear(v);
            match others.iter().next() {
                None => {
                    // v is now the single false variable.
                    self.unsat_down.remove(c);
                    self.brk_up[v] += w;
                    i += 1;
                }
                Some(u) => {
                    self.brk_up[u] -= w;
                    self.tight.swap_remove(i);
                    self.tight_mask.swap_remove(i);
                    if let Some(&moved) = self.tight.get(i) {
                        self.down[moved as usize].tight_at = i as u32;
                    }
                    self.down[c].tight_at = NONE;
                    self.watch_on(c, u, v);
                }
            }
        }
    }

    /// One probSAT step on a random falsified clause. `up_w[b]`/`down_w[b]`
    /// is the preference for a flip that breaks weight `b`.
    pub fn step(&mut self, rng: &mut Rng, up_w: &Scores, down_w: &Scores) {
        let nu = self.unsat_up.items.len();
        let n = nu + self.unsat_down.items.len();
        if n == 0 {
            return;
        }
        let k = rng.below(n);
        let mut vars = [0usize; Mask::CAPACITY];
        let mut score = [0.0f64; Mask::CAPACITY];
        let mut len = 0;
        let mut sum = 0.0;
        let mut push = |v: usize, s: f64| {
            vars[len] = v;
            sum += s;
            score[len] = sum;
            len += 1;
        };
        if k < nu {
            let c = &self.up[self.unsat_up.items[k] as usize];
            for &v in &c.vars[..c.len as usize] {
                push(v as usize, up_w.get(self.brk_up[v as usize]));
            }
        } else {
            let c = &self.down[self.unsat_down.items[k - nu] as usize];
            for v in c.mask.iter() {
                push(v, down_w.get(self.brk_down[v]));
            }
        }
        let r = rng.unit() * sum;
        let pick = score[..len].partition_point(|&s| s <= r).min(len - 1);
        self.flip(vars[pick]);
    }

    /// Turn cheap variables back to 0 while fewer than `min` are 0, so the
    /// search stays near the colour balance the clauses can live with.
    pub fn keep_zeros(&mut self, min: usize, rng: &mut Rng) {
        while (self.m - self.ones.count() as usize) < min.min(self.m) {
            let mut best: Option<usize> = None;
            let mut seen = 0;
            while seen < 8 {
                let v = rng.below(self.m);
                if !self.ones.has(v) {
                    continue;
                }
                seen += 1;
                if best.is_none_or(|b| self.brk_down[v] < self.brk_down[b]) {
                    best = Some(v);
                }
            }
            if let Some(v) = best {
                self.flip_down(v);
            }
        }
    }

    /// Raise the weight of every falsified clause (they are in no break score,
    /// so nothing else needs updating).
    pub fn bump(&mut self) {
        for &c in &self.unsat_up.items {
            self.up[c as usize].weight += 1;
        }
        for &c in &self.unsat_down.items {
            self.down[c as usize].weight += 1;
        }
    }

    pub fn reset_weights(&mut self) {
        self.up.iter_mut().for_each(|c| c.weight = 1);
        self.down.iter_mut().for_each(|c| c.weight = 1);
    }

    /// Canonical snapshot of the incremental state, for invariant tests.
    pub fn snapshot(&self) -> (Vec<u64>, Vec<u64>, Vec<u32>, Vec<u32>, Vec<u32>) {
        let sorted = |v: &[u32]| {
            let mut v = v.to_vec();
            v.sort_unstable();
            v
        };
        (
            self.brk_up.clone(),
            self.brk_down.clone(),
            sorted(&self.unsat_up.items),
            sorted(&self.unsat_down.items),
            sorted(&self.tight),
        )
    }

    /// Every slack clause must be watched on two false variables.
    pub fn watches_consistent(&self) -> bool {
        self.down.iter().enumerate().all(|(c, d)| {
            d.tight_at != NONE
                || (d.watch[0] != d.watch[1]
                    && (0..2).all(|s| {
                        let v = d.watch[s] as usize;
                        d.mask.has(v)
                            && !self.ones.has(v)
                            && self.watch[v].get(d.at[s] as usize) == Some(&(c as u32))
                    }))
        })
    }
}

/// Table of `(eps + break)^-cb`.
pub struct Scores {
    table: Vec<f64>,
    cb: f64,
    eps: f64,
}

impl Scores {
    pub fn new(cb: f64, eps: f64) -> Self {
        let table = (0..4096).map(|b| (b as f64 + eps).powf(-cb)).collect();
        Scores { table, cb, eps }
    }

    #[inline(always)]
    pub fn get(&self, brk: u64) -> f64 {
        match self.table.get(brk as usize) {
            Some(&s) => s,
            None => (brk as f64 + self.eps).powf(-self.cb),
        }
    }
}
