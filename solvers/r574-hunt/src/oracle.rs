//! Exact search for colour-1 K_7^(4) through {inf,0,1}.
//!
//! For a < b < c < d the set {inf,0,1,a,b,c,d} is monochromatic iff
//! every {inf,0,1,x} is (vertex), every {inf,0,1,x,y} is (edge), every
//! {inf,0,1,x,y,z} is (triple) and {a,b,c,d} is.
//!
//! The maps fixing {inf,0,1} as a set (S3 in PGL, C3 in PSL) permute a,b,c,d
//! without changing the clause, so only sets whose smallest point `a` is also
//! the smallest of all their images are enumerated. For each such `a` the
//! triples {a,b,c} are kept as bitsets, built when first needed.

use crate::mask::Mask;
use crate::model::{Group, Model};

pub struct Oracle {
    words: usize,
    /// `pair[x*q+y]` = classes of {inf,0,x,y}, {inf,1,x,y}, {0,1,x,y}.
    pair: Vec<[u16; 3]>,
    /// The images of x under maps sending inf, 0, 1 to infinity: x, 1/x, 1/(x-1).
    img: [Vec<u32>; 3],
    /// Set when that map has non-square determinant (PSL only).
    flip: [u8; 3],
    /// Smallest image of x under the maps fixing {inf,0,1}.
    low: Vec<u32>,
    adj: Vec<u64>,
    colour1: Vec<bool>,
    /// Position of b among the neighbours of the current `a`.
    local: Vec<u32>,
    tri: Vec<u64>,
    built: Vec<bool>,
}

/// Caps for a search that only needs a varied sample. Any set at all is still
/// reported whenever one exists, provided every cap is at least 1.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub total: usize,
    /// Sets sharing the smallest point a.
    pub per_root: usize,
    /// Sets sharing the two smallest points a, b.
    pub per_edge: usize,
}

pub struct Violations {
    /// Canonical sets {a,b,c,d} found (an orbit can appear many times).
    pub sets: Vec<[u16; 4]>,
    /// True when a limit hid part of the search.
    pub truncated: bool,
}

/// For a pair (x,y) and each map: image of x, 1/(image y - image x), table half.
type Frame = [(usize, usize, usize); 3];

impl Oracle {
    pub fn new(model: &Model) -> Self {
        let q = model.q;
        let mut pair = vec![[0u16; 3]; q * q];
        for a in 2..q {
            for b in a + 1..q {
                pair[a * q + b] = [
                    model.class_of4(q, 0, a, b) as u16,
                    model.class_of4(q, 1, a, b) as u16,
                    model.class_of4(0, 1, a, b) as u16,
                ];
            }
        }
        let mut img = [vec![0u32; q], vec![0u32; q], vec![0u32; q]];
        let mut low = vec![0u32; q];
        for x in 2..q {
            img[0][x] = x as u32;
            img[1][x] = model.inv[x];
            img[2][x] = model.inv[x - 1];
            let i = model.inv[x] as usize;
            let j = model.inv[q + 1 - x] as usize; // 1/(1-x)
            let k = (q + 1 - i) % q; // (x-1)/x
            let l = (q + 1 - j) % q; // x/(x-1)
            let smallest = match model.group {
                Group::Pgl => x.min(i).min(q + 1 - x).min(j).min(k).min(l),
                Group::Psl => x.min(j).min(k),
            };
            low[x] = smallest as u32;
        }
        // x -> 1/x and x -> 1/(x-1) both have determinant -1.
        let minus_one_nonsquare = (model.group == Group::Psl && model.is_sq[q - 1] == 0) as u8;
        let words = q.div_ceil(64);
        Oracle {
            words,
            pair,
            img,
            flip: [0, minus_one_nonsquare, minus_one_nonsquare],
            low,
            adj: vec![0; q * words],
            colour1: vec![false; 2 * q],
            local: vec![0; q],
            tri: Vec::new(),
            built: Vec::new(),
        }
    }

    #[inline(always)]
    fn frame(&self, model: &Model, x: usize, y: usize) -> Frame {
        let mut frame = [(0, 0, 0); 3];
        for (t, slot) in frame.iter_mut().enumerate() {
            let px = self.img[t][x] as usize;
            let d = model.sub(self.img[t][y] as usize, px);
            let half = match model.group {
                Group::Pgl => model.q,
                Group::Psl => (model.is_sq[d] ^ self.flip[t]) as usize * model.q,
            };
            *slot = (px, model.inv[d] as usize, half);
        }
        frame
    }

    /// Are {inf,x,y,z}, {0,x,y,z} and {1,x,y,z} all colour 1?
    #[inline(always)]
    fn triple(&self, model: &Model, frame: &Frame, z: usize) -> bool {
        frame.iter().enumerate().all(|(t, &(px, inv_d, half))| {
            let lam = model.sub(self.img[t][z] as usize, px) * inv_d % model.q;
            self.colour1[half + lam]
        })
    }

    /// Bitset of neighbour `b` of `a`: all c completing {a,b,c} to a K_6.
    fn build(&mut self, model: &Model, a: usize, b: usize, near: &[u64]) {
        let row = self.local[b] as usize;
        if self.built[row] {
            return;
        }
        self.built[row] = true;
        let w = self.words;
        let frame = self.frame(model, a, b);
        for k in (b >> 6)..w {
            let mut x = near[k] & self.adj[b * w + k];
            let mut out = 0u64;
            while x != 0 {
                let bit = x.trailing_zeros();
                x &= x - 1;
                let ok = self.triple(model, &frame, (k << 6) + bit as usize);
                out |= (ok as u64) << bit;
            }
            self.tri[row * w + k] = out;
        }
    }

    /// All colour-1 K_7 sets, stopping after `limit`; see `sample`.
    pub fn find(&mut self, model: &Model, ones: &Mask, limit: usize, start: usize) -> Violations {
        let limits = Limits {
            total: limit,
            per_root: usize::MAX,
            per_edge: usize::MAX,
        };
        self.sample(model, ones, limits, start)
    }

    /// All colour-1 K_7 sets (one or more per orbit) for the colouring `ones`
    /// (bit set = colour 1), within `limits`. `start` rotates the order
    /// of the smallest point so truncated searches sample different regions.
    pub fn sample(
        &mut self,
        model: &Model,
        ones: &Mask,
        limits: Limits,
        start: usize,
    ) -> Violations {
        let q = model.q;
        let w = self.words;
        for (flag, &c) in self.colour1.iter_mut().zip(&model.cls) {
            *flag = (c as usize) < model.m && ones.has(c as usize);
        }
        let verts: Vec<usize> = (2..q).filter(|&x| ones.has(model.base_class(x))).collect();
        self.adj.fill(0);
        for (i, &a) in verts.iter().enumerate() {
            for &b in &verts[i + 1..] {
                let p = self.pair[a * q + b];
                if p.iter().all(|&c| ones.has(c as usize)) {
                    self.adj[a * w + (b >> 6)] |= 1 << (b & 63);
                }
            }
        }

        let mut found = Violations {
            sets: Vec::new(),
            truncated: false,
        };
        let roots: Vec<usize> = verts
            .iter()
            .copied()
            .filter(|&x| self.low[x] as usize == x)
            .collect();
        let mut near = vec![0u64; w];
        let mut row_b = vec![0u64; w];
        for step in 0..roots.len() {
            let a = roots[(start + step) % roots.len()];
            near.fill(0);
            let mut neighbours = 0;
            for b in Words::new(&self.adj[a * w..(a + 1) * w]) {
                if self.low[b] as usize >= a {
                    near[b >> 6] |= 1 << (b & 63);
                    self.local[b] = neighbours;
                    neighbours += 1;
                }
            }
            self.tri.clear();
            self.tri.resize(neighbours as usize * w, 0);
            self.built.clear();
            self.built.resize(neighbours as usize, false);
            let root_end = found.sets.len().saturating_add(limits.per_root);
            'root: for b in Words::new(&near) {
                let edge_end = found.sets.len().saturating_add(limits.per_edge);
                self.build(model, a, b, &near);
                let rb = self.local[b] as usize * w;
                row_b.copy_from_slice(&self.tri[rb..rb + w]);
                'edge: for c in Words::new(&row_b) {
                    self.build(model, a, c, &near);
                    let rc = self.local[c] as usize * w;
                    let frame = self.frame(model, b, c);
                    for k in (c >> 6)..w {
                        let mut x = row_b[k] & self.tri[rc + k];
                        while x != 0 {
                            let d = (k << 6) + x.trailing_zeros() as usize;
                            x &= x - 1;
                            if self.triple(model, &frame, d) && self.colour1[model.key4(a, b, c, d)]
                            {
                                if found.sets.len() >= limits.total {
                                    found.truncated = true;
                                    return found;
                                }
                                if found.sets.len() >= root_end {
                                    found.truncated = true;
                                    break 'root;
                                }
                                if found.sets.len() >= edge_end {
                                    found.truncated = true;
                                    break 'edge;
                                }
                                found.sets.push([a as u16, b as u16, c as u16, d as u16]);
                            }
                        }
                    }
                }
            }
        }
        found
    }

    /// Clause "these classes are not all 1" of the set {inf,0,1,a,b,c,d}.
    pub fn clause(model: &Model, set: [u16; 4]) -> Mask {
        let [a, b, c, d] = set.map(usize::from);
        model.set_mask(&[model.q, 0, 1, a, b, c, d])
    }
}

/// Set bits of a word slice, increasing.
struct Words<'a> {
    words: &'a [u64],
    w: usize,
    x: u64,
}

impl<'a> Words<'a> {
    fn new(words: &'a [u64]) -> Self {
        let x = words.first().copied().unwrap_or(0);
        Words { words, w: 0, x }
    }
}

impl Iterator for Words<'_> {
    type Item = usize;

    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        while self.x == 0 {
            self.w += 1;
            self.x = *self.words.get(self.w)?;
        }
        let bit = self.x.trailing_zeros() as usize;
        self.x &= self.x - 1;
        Some((self.w << 6) + bit)
    }
}
