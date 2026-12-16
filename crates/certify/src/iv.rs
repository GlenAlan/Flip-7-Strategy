//! Intervals of non-negative reals with outward rounding.
//!
//! Every quantity in both checks is a probability or an expected number of rounds, so it
//! is non-negative, and every operation is a sum of products of a non-negative integer
//! weight and a non-negative value, a division by a positive integer, a maximum or a
//! minimum, or `1 - x` for a probability `x`. Each floating-point operation is done in
//! the default round-to-nearest mode and its result then moved one float outward: down
//! for a lower bound, up for an upper bound. If `s` is the float nearest to a real `e`,
//! the float just below `s` is below `e` and the float just above `s` is above `e` (if
//! `e` lay at or beyond either neighbour, that neighbour would be at least as near). So
//! the lower end of every result is at most the exact result of the same operations on
//! the lower ends, which is at most the true value, and likewise for the upper end.

/// A closed interval `[lo, hi]` with `0 <= lo <= hi`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
#[repr(C)]
pub struct Iv {
    pub lo: f64,
    pub hi: f64,
}

/// The float just below `x`, or `0` when `x` is `0` (a valid lower bound because every
/// exact result here is non-negative). `x` must be finite and non-negative.
#[inline(always)]
pub fn down(x: f64) -> f64 {
    debug_assert!(x.is_finite() && x >= 0.0, "{x}");
    if x > 0.0 { f64::from_bits(x.to_bits() - 1) } else { 0.0 }
}

/// The float just above `x`. `x` must be finite and non-negative (`-0` counts as `+0`).
#[inline(always)]
pub fn up(x: f64) -> f64 {
    debug_assert!(x.is_finite() && x >= 0.0, "{x}");
    f64::from_bits((x + 0.0).to_bits() + 1)
}

impl Iv {
    pub const ZERO: Iv = Iv { lo: 0.0, hi: 0.0 };

    /// The single number `x` (exactly representable).
    pub const fn point(x: f64) -> Iv {
        Iv { lo: x, hi: x }
    }

    #[inline(always)]
    pub fn max(self, o: Iv) -> Iv {
        Iv { lo: self.lo.max(o.lo), hi: self.hi.max(o.hi) }
    }

    #[inline(always)]
    pub fn min(self, o: Iv) -> Iv {
        Iv { lo: self.lo.min(o.lo), hi: self.hi.min(o.hi) }
    }

    /// `{1 - x : x in self}` for a probability: clipped to `[0, 1]`, which still holds the
    /// true value because a probability lies in `[0, 1]`.
    pub fn one_minus(self) -> Iv {
        let lo = if self.hi >= 1.0 { 0.0 } else { down(1.0 - self.hi) };
        let hi = if self.lo <= 0.0 { 1.0 } else { up(1.0 - self.lo).min(1.0) };
        Iv { lo, hi }
    }

    /// `{1 + x : x in self}`.
    pub fn one_plus(self) -> Iv {
        Iv { lo: down(1.0 + self.lo), hi: up(1.0 + self.hi) }
    }

    /// Does `self` lie inside `o`?
    pub fn inside(self, o: Iv) -> bool {
        o.lo <= self.lo && self.hi <= o.hi
    }

    pub fn contains(self, x: f64) -> bool {
        self.lo <= x && x <= self.hi
    }

    pub fn width(self) -> f64 {
        self.hi - self.lo
    }

    /// The interval `[c - r, c + r]`, rounded outward (clipped at 0).
    pub fn around(c: f64, r: f64) -> Iv {
        let lo = c - r;
        let lo = if lo > 0.0 { down(lo) } else { 0.0 };
        Iv { lo, hi: up(c + r) }
    }
}

/// A running sum of `w * v` with non-negative integer weights `w`.
///
/// On x86-64 both ends live in one SSE2 register and are rounded outward together:
/// adding `(-1, +1)` to the two bit patterns steps a positive lower end to the float
/// below and the upper end to the float above, and a maximum with 0 then turns the one
/// bad case, a lower end of exactly 0 (whose step gives a NaN), back into 0. That is the
/// same rounding as [`down`] and [`up`].
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy)]
pub struct Acc(std::arch::x86_64::__m128d);

#[cfg(target_arch = "x86_64")]
mod simd {
    use super::Iv;
    use std::arch::x86_64::{
        __m128d, _mm_add_epi64, _mm_castpd_si128, _mm_castsi128_pd, _mm_loadu_pd, _mm_max_pd, _mm_set_epi64x, _mm_setzero_pd,
        _mm_storeu_pd,
    };

    /// Both ends of an interval moved one float outward (see [`super::Acc`]).
    #[inline(always)]
    pub fn outward(x: __m128d) -> __m128d {
        // SAFETY: SSE2 is part of x86-64.
        unsafe { _mm_max_pd(_mm_castsi128_pd(_mm_add_epi64(_mm_castpd_si128(x), _mm_set_epi64x(1, -1))), _mm_setzero_pd()) }
    }

    #[inline(always)]
    pub fn load(v: &Iv) -> __m128d {
        // SAFETY: SSE2 is part of x86-64, and `Iv` is `repr(C)`: two adjacent f64s.
        unsafe { _mm_loadu_pd((v as *const Iv).cast::<f64>()) }
    }

    #[inline(always)]
    pub fn store(x: __m128d) -> Iv {
        let mut v = Iv::ZERO;
        // SAFETY: as in `load`.
        unsafe { _mm_storeu_pd((&mut v as *mut Iv).cast::<f64>(), x) };
        v
    }
}

#[cfg(target_arch = "x86_64")]
impl Default for Acc {
    fn default() -> Self {
        // SAFETY: SSE2 is part of x86-64.
        Acc(unsafe { std::arch::x86_64::_mm_setzero_pd() })
    }
}

#[cfg(target_arch = "x86_64")]
impl Acc {
    #[inline(always)]
    pub fn add(&mut self, w: u32, v: Iv) {
        use std::arch::x86_64::{_mm_add_pd, _mm_mul_pd, _mm_set1_pd};
        // SAFETY: SSE2 is part of x86-64.
        unsafe {
            let p = simd::outward(_mm_mul_pd(_mm_set1_pd(w as f64), simd::load(&v)));
            self.0 = simd::outward(_mm_add_pd(self.0, p));
        }
    }

    /// The sum of two running sums (so that a long sum can run as two independent
    /// chains: the bounds stay valid in any order of addition).
    #[inline(always)]
    pub fn merge(self, o: Acc) -> Acc {
        // SAFETY: SSE2 is part of x86-64.
        Acc(simd::outward(unsafe { std::arch::x86_64::_mm_add_pd(self.0, o.0) }))
    }

    /// The sum divided by a positive integer.
    #[inline(always)]
    pub fn div(self, c: u32) -> Iv {
        use std::arch::x86_64::{_mm_div_pd, _mm_set1_pd};
        // SAFETY: SSE2 is part of x86-64.
        simd::store(simd::outward(unsafe { _mm_div_pd(self.0, _mm_set1_pd(c as f64)) }))
    }
}

/// The portable version of the same arithmetic.
#[cfg(not(target_arch = "x86_64"))]
#[derive(Clone, Copy, Default)]
pub struct Acc {
    lo: f64,
    hi: f64,
}

#[cfg(not(target_arch = "x86_64"))]
impl Acc {
    #[inline(always)]
    pub fn add(&mut self, w: u32, v: Iv) {
        let w = w as f64;
        self.lo = down(self.lo + down(w * v.lo));
        self.hi = up(self.hi + up(w * v.hi));
    }

    #[inline(always)]
    pub fn merge(self, o: Acc) -> Acc {
        Acc { lo: down(self.lo + o.lo), hi: up(self.hi + o.hi) }
    }

    #[inline(always)]
    pub fn div(self, c: u32) -> Iv {
        let c = c as f64;
        Iv { lo: down(self.lo / c), hi: up(self.hi / c) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rounding_is_outward() {
        // 0.1 + 0.2 is not exact in binary: the bounds must straddle the exact sum.
        let mut a = Acc::default();
        a.add(1, Iv::point(0.1));
        a.add(1, Iv::point(0.2));
        let s = a.div(1);
        assert!(s.lo < s.hi);
        // The exact sum of the two floats 0.1 and 0.2 lies strictly between the bounds.
        // Check in exact integer arithmetic: scale by 2^56.
        let exact = |x: f64| (x * (1u64 << 56) as f64) as u128;
        let sum = exact(0.1) + exact(0.2);
        assert!(exact(s.lo) <= sum && sum <= exact(s.hi));
        // Thirds: 1/3 is not a float.
        let mut one = Acc::default();
        one.add(1, Iv::point(1.0));
        let t = one.div(3);
        assert!(t.lo < 1.0 / 3.0 && 1.0 / 3.0 < t.hi);
        // Exactly: both ends are multiples of 2^-54 in [1/4, 1/2), so compare 3 * end
        // with 1 as integers scaled by 2^54.
        let scaled = |x: f64| (x * (1u64 << 54) as f64) as u128;
        assert!(3 * scaled(t.lo) < 1u128 << 54 && 3 * scaled(t.hi) > 1u128 << 54);
    }

    #[test]
    fn zero_stays_valid() {
        assert_eq!(down(0.0), 0.0);
        assert!(up(0.0) > 0.0);
        assert!(up(-0.0) > 0.0);
        let x = Iv::point(1.0).one_minus();
        assert_eq!(x.lo, 0.0);
        assert!(x.hi >= 0.0);
    }

    /// The register version rounds exactly as `down` and `up` do.
    #[test]
    fn register_rounding_matches_the_scalar_rule() {
        let mut x = 0x2545_f491_4f6c_dd1du64;
        for i in 0..100_000 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let a = (x >> 11) as f64 / (1u64 << 53) as f64 * if i % 3 == 0 { 1e-300 } else { 1.0 };
            let b = ((x >> 3) % 1000) as f64 / 7.0;
            let w = (x % 13) as u32;
            let mut acc = Acc::default();
            acc.add(1, Iv { lo: a, hi: a + b });
            acc.add(w, Iv { lo: b, hi: b + a });
            let got = acc.div(7);
            let lo = down(down(down(0.0 + down(1.0 * a)) + down(w as f64 * b)) / 7.0);
            let hi = up(up(up(0.0 + up(1.0 * (a + b))) + up(w as f64 * (b + a))) / 7.0);
            assert_eq!((got.lo, got.hi), (lo, hi), "{a} {b} {w}");
        }
        let mut z = Acc::default();
        z.add(3, Iv::ZERO);
        let zz = z.div(5);
        assert_eq!(zz.lo, 0.0);
        assert!(zz.hi > 0.0);
    }
}
