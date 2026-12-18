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
