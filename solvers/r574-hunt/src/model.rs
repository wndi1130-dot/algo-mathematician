//! Orbit classes of 4-subsets of P^1(F_q), points 0..q-1 finite and `q` = infinity.

use crate::mask::Mask;
use std::collections::HashSet;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Group {
    Pgl,
    /// Requires q = 3 (mod 4), where PSL(2,q) is 3-homogeneous.
    Psl,
}

impl Group {
    pub fn name(self) -> &'static str {
        match self {
            Group::Pgl => "pgl",
            Group::Psl => "psl",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "pgl" => Ok(Group::Pgl),
            "psl" => Ok(Group::Psl),
            _ => Err(format!("unknown group '{s}' (pgl|psl)")),
        }
    }
}

pub struct Model {
    pub group: Group,
    pub q: usize,
    /// Number of classes (boolean variables).
    pub m: usize,
    pub inv: Vec<u32>,
    /// 1 for non-zero squares.
    pub is_sq: Vec<u8>,
    /// `cls[s * q + lam]`, lam in 2..q; s = squareness of the triple invariant.
    /// For PGL both halves are identical.
    pub cls: Vec<u16>,
}

pub fn is_prime(n: usize) -> bool {
    n >= 2 && (2..).take_while(|d| d * d <= n).all(|d| n % d != 0)
}

const PERMS: [[usize; 4]; 24] = [
    [0, 1, 2, 3],
    [0, 1, 3, 2],
    [0, 2, 1, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
    [0, 3, 2, 1],
    [1, 0, 2, 3],
    [1, 0, 3, 2],
    [1, 2, 0, 3],
    [1, 2, 3, 0],
    [1, 3, 0, 2],
    [1, 3, 2, 0],
    [2, 0, 1, 3],
    [2, 0, 3, 1],
    [2, 1, 0, 3],
    [2, 1, 3, 0],
    [2, 3, 0, 1],
    [2, 3, 1, 0],
    [3, 0, 1, 2],
    [3, 0, 2, 1],
    [3, 1, 0, 2],
    [3, 1, 2, 0],
    [3, 2, 0, 1],
    [3, 2, 1, 0],
];

fn find(p: &mut [usize], mut x: usize) -> usize {
    while p[x] != x {
        p[x] = p[p[x]];
        x = p[x];
    }
    x
}

impl Model {
    pub fn new(q: usize, group: Group) -> Result<Self, String> {
        if !is_prime(q) || !(11..=4093).contains(&q) {
            return Err(format!("q={q} must be a prime in 11..=4093"));
        }
        if group == Group::Psl && q % 4 != 3 {
            return Err(format!("PSL needs q = 3 (mod 4), got q={q}"));
        }
        let mut inv = vec![0u32; q];
        inv[1] = 1;
        for i in 2..q {
            inv[i] = ((q - (q / i) * inv[q % i] as usize % q) % q) as u32;
        }
        let mut is_sq = vec![0u8; q];
        for i in 1..q {
            is_sq[i * i % q] = 1;
        }
        let mut model = Model {
            group,
            q,
            m: 0,
            inv,
            is_sq,
            cls: vec![u16::MAX; 2 * q],
        };
        model.build_classes()?;
        Ok(model)
    }

    /// Homogeneous 2x2 determinant of two points.
    #[inline(always)]
    pub fn det(&self, u: usize, v: usize) -> usize {
        let q = self.q;
        if u == q {
            1
        } else if v == q {
            q - 1
        } else {
            self.sub(u, v)
        }
    }

    #[inline(always)]
    pub fn sub(&self, a: usize, b: usize) -> usize {
        if a >= b {
            a - b
        } else {
            a + self.q - b
        }
    }

    /// Index into `cls` of the ordered quadruple of distinct points.
    #[inline(always)]
    pub fn key4(&self, a: usize, b: usize, c: usize, d: usize) -> usize {
        let q = self.q;
        let (ac, bc) = (self.det(a, c), self.det(b, c));
        let num = ac * self.det(b, d) % q;
        let den = self.det(a, d) * bc % q;
        let lam = num * self.inv[den] as usize % q;
        let s = match self.group {
            Group::Pgl => 1,
            Group::Psl => {
                // Triple invariant -det(a,c) det(b,c) det(a,b), up to squares.
                let t = self.det(a, b) * ac % q * bc % q;
                self.is_sq[(q - t) % q] as usize
            }
        };
        s * q + lam
    }

    #[inline(always)]
    pub fn class_of4(&self, a: usize, b: usize, c: usize, d: usize) -> usize {
        self.cls[self.key4(a, b, c, d)] as usize
    }

    fn build_classes(&mut self) -> Result<(), String> {
        let q = self.q;
        let nonsq = (2..q)
            .find(|&x| self.is_sq[x] == 0)
            .ok_or_else(|| "no quadratic non-residue".to_string())?;
        let mut parent: Vec<usize> = (0..2 * q).collect();
        for lam in 2..q {
            for s in 0..2usize {
                let w = if s == 1 { 1 } else { nonsq };
                let pts = [q, 0, w, w * lam % q];
                let me = s * q + lam;
                if self.group == Group::Pgl {
                    let (x, y) = (find(&mut parent, me), find(&mut parent, q + lam));
                    parent[x.max(y)] = x.min(y);
                }
                for p in &PERMS {
                    let k = self.key4(pts[p[0]], pts[p[1]], pts[p[2]], pts[p[3]]);
                    let (x, y) = (find(&mut parent, me), find(&mut parent, k));
                    parent[x.max(y)] = x.min(y);
                }
            }
        }
        let mut id_of_root = vec![u16::MAX; 2 * q];
        let mut m = 0usize;
        // Numbered in order of the smallest cross ratio (square half first).
        for s in [1usize, 0] {
            for lam in 2..q {
                let root = find(&mut parent, s * q + lam);
                if id_of_root[root] == u16::MAX {
                    id_of_root[root] = m as u16;
                    m += 1;
                }
                self.cls[s * q + lam] = id_of_root[root];
            }
        }
        if m > Mask::CAPACITY {
            return Err(format!("q={q}: {m} classes exceed {}", Mask::CAPACITY));
        }
        self.m = m;
        Ok(())
    }

    /// Class of {inf, 0, 1, x}.
    #[inline(always)]
    pub fn base_class(&self, x: usize) -> usize {
        self.cls[self.q + x] as usize
    }

    /// Classes of all 4-subsets of `pts`.
    pub fn set_mask(&self, pts: &[usize]) -> Mask {
        let mut mask = Mask::default();
        let n = pts.len();
        for i in 0..n {
            for j in i + 1..n {
                for k in j + 1..n {
                    for l in k + 1..n {
                        mask.set(self.class_of4(pts[i], pts[j], pts[k], pts[l]));
                    }
                }
            }
        }
        mask
    }

    /// Every colour-0 K_5 clause ("these classes are not all 0"), from the
    /// canonical sets {inf,0,1,a,b}. Duplicates and supersets are removed.
    pub fn k5_clauses(&self) -> Vec<Mask> {
        let q = self.q;
        let mut set = HashSet::new();
        for a in 2..q {
            for b in a + 1..q {
                set.insert(self.set_mask(&[q, 0, 1, a, b]));
            }
        }
        let mut all: Vec<Mask> = set.into_iter().collect();
        all.sort_unstable_by_key(|c| (c.count(), *c));
        let mut kept: Vec<Mask> = Vec::with_capacity(all.len());
        for c in all {
            let n = c.count();
            // `kept` is sorted by size, so only the shorter prefix can subsume.
            let shorter = kept.partition_point(|k| k.count() < n);
            if !kept[..shorter].iter().any(|k| c.contains_all(k)) {
                kept.push(c);
            }
        }
        kept
    }
}
