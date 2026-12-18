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
