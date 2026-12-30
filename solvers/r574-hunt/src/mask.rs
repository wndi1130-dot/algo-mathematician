//! 256-bit set of class indices.

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Mask(pub [u64; 4]);

impl Mask {
    pub const CAPACITY: usize = 256;

    #[inline(always)]
    pub fn set(&mut self, i: usize) {
        self.0[(i >> 6) & 3] |= 1u64 << (i & 63);
    }

    #[inline(always)]
    pub fn clear(&mut self, i: usize) {
        self.0[(i >> 6) & 3] &= !(1u64 << (i & 63));
    }

    #[inline(always)]
    pub fn has(&self, i: usize) -> bool {
        (self.0[(i >> 6) & 3] >> (i & 63)) & 1 == 1
    }

    #[inline(always)]
    pub fn and_not(&self, o: &Mask) -> Mask {
        Mask([
            self.0[0] & !o.0[0],
            self.0[1] & !o.0[1],
            self.0[2] & !o.0[2],
            self.0[3] & !o.0[3],
        ])
    }

    #[inline(always)]
    pub fn contains_all(&self, o: &Mask) -> bool {
        o.and_not(self) == Mask::default()
    }

    #[inline(always)]
    pub fn count(&self) -> u32 {
        self.0.iter().map(|w| w.count_ones()).sum()
    }

    /// Indices in increasing order.
    #[inline(always)]
    pub fn iter(&self) -> Bits {
        Bits {
            words: self.0,
            w: 0,
        }
    }
}

pub struct Bits {
    words: [u64; 4],
    w: usize,
}

impl Iterator for Bits {
    type Item = usize;

    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        while self.w < 4 {
            let x = self.words[self.w];
            if x != 0 {
                self.words[self.w] = x & (x - 1);
                return Some((self.w << 6) + x.trailing_zeros() as usize);
            }
            self.w += 1;
        }
        None
    }
}
