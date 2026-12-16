//! xoshiro128** with 32-bit-only operations so the GPU kernel can reproduce it
//! bit for bit (WGSL has no 64-bit integers).

/// lowbias32 integer hash (Chris Wellons).
#[inline]
pub const fn mix32(mut x: u32) -> u32 {
    x ^= x >> 16;
    x = x.wrapping_mul(0x7feb_352d);
    x ^= x >> 15;
    x = x.wrapping_mul(0x846c_a68b);
    x ^= x >> 16;
    x
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rng {
    s: [u32; 4],
}

impl Rng {
    /// Independent stream for game number `game` of a run seeded with `seed`.
    pub fn for_game(seed: u32, game: u64) -> Self {
        let lo = game as u32;
        let hi = (game >> 32) as u32;
        let mut x = mix32(seed ^ mix32(lo ^ mix32(hi ^ 0x9e37_79b9)));
        let mut s = [0u32; 4];
        for v in &mut s {
            x = x.wrapping_add(0x9e37_79b9);
            *v = mix32(x);
        }
        if s == [0; 4] {
            s[0] = 1;
        }
        Rng { s }
    }

    #[inline]
    pub fn next_u32(&mut self) -> u32 {
        let s = &mut self.s;
        let result = s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = s[1] << 9;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = s[3].rotate_left(11);
        result
    }

    /// Uniform-ish value in `0..n` (modulo bias is below n / 2^32, negligible here).
    #[inline]
    pub fn below(&mut self, n: u32) -> u32 {
        self.next_u32() % n
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn streams_differ_and_repeat() {
        let mut a = Rng::for_game(1, 0);
        let mut b = Rng::for_game(1, 1);
        let mut a2 = Rng::for_game(1, 0);
        let xa: Vec<u32> = (0..8).map(|_| a.next_u32()).collect();
        let xb: Vec<u32> = (0..8).map(|_| b.next_u32()).collect();
        let xa2: Vec<u32> = (0..8).map(|_| a2.next_u32()).collect();
        assert_ne!(xa, xb);
        assert_eq!(xa, xa2);
    }

    #[test]
    fn below_is_roughly_uniform() {
        let mut r = Rng::for_game(7, 7);
        let mut hist = [0u32; 10];
        for _ in 0..100_000 {
            hist[r.below(10) as usize] += 1;
        }
        for h in hist {
            assert!((9_500..10_500).contains(&h), "{hist:?}");
        }
    }
}
