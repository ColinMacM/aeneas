//@ [!lean] skip
//! Exact representations must come from the typed constant, not printed digits.

pub fn decimal32() -> f32 {
    0.1_f32
}

pub fn decimal64() -> f64 {
    0.1_f64
}

pub fn tiny64() -> f64 {
    5e-324_f64
}

pub fn signed_zero() -> f64 {
    -0.0_f64
}

pub fn negate32(x: f32) -> f32 {
    -x
}

pub fn negate64(x: f64) -> f64 {
    -x
}

pub fn compare32(x: f32, y: f32) -> (bool, bool, bool, bool, bool, bool) {
    (x == y, x != y, x < y, x <= y, x > y, x >= y)
}

pub fn compare64(x: f64, y: f64) -> (bool, bool, bool, bool, bool, bool) {
    (x == y, x != y, x < y, x <= y, x > y, x >= y)
}

pub fn neighbors32(bits: u32) -> (u32, u32) {
    let x = f32::from_bits(bits);
    (x.next_down().to_bits(), x.next_up().to_bits())
}

pub fn neighbors64(bits: u64) -> (u64, u64) {
    let x = f64::from_bits(bits);
    (x.next_down().to_bits(), x.next_up().to_bits())
}

pub fn signed32(x: f32, sign: f32) -> f32 {
    x.copysign(sign)
}

pub fn signed64(x: f64, sign: f64) -> f64 {
    x.copysign(sign)
}

pub fn clamp32(x: f32, lo: f32, hi: f32) -> f32 {
    x.clamp(lo, hi)
}

pub fn clamp64(x: f64, lo: f64, hi: f64) -> f64 {
    x.clamp(lo, hi)
}

pub fn constants() -> (f64, f64, f64, f64, f64) {
    use core::f64::consts::{FRAC_PI_2, FRAC_PI_4, SQRT_2};
    (
        f64::EPSILON,
        f64::MIN_POSITIVE,
        FRAC_PI_2,
        FRAC_PI_4,
        SQRT_2,
    )
}

#[derive(Clone, PartialEq)]
pub struct Reading(pub f32, pub f64);
