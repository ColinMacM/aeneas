module
public import Aeneas.Std.FloatBits
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Core.Cmp

@[expose] public section
namespace Aeneas.Std

/-! Bit-preserving operations specified by Rust's primitive float methods.
Do not implement `min` or `max` by an arbitrary deterministic choice between
opposite zeros or NaNs. Those functions require a separate semantics. -/

namespace FloatBits

/-- Moving up through negative numbers decreases the encoded magnitude.
Both signs of zero go to the least positive subnormal. Keep the payload of
every NaN, and leave positive infinity fixed. -/
def successor {n : Nat} (x sign infinity : BitVec n) : BitVec n :=
  let magnitude := x &&& (~~~sign)
  if infinity < magnitude || x == infinity then x
  else if magnitude == 0 then 1
  else if x == magnitude then x + 1 else x - 1

def copySign {n : Nat} (x y sign : BitVec n) : BitVec n :=
  (x &&& (~~~sign)) ||| (y &&& sign)

end FloatBits

namespace F64

@[rust_fun "core::f64::{f64}::abs" -canFail]
def abs (x : F64) : F64 := ⟨x.bits &&& 0x7fffffffffffffff#64⟩

@[rust_fun "core::f64::{f64}::is_nan" -canFail]
def isNan (x : F64) : Bool := x.key.isNone

@[rust_const "core::f64::consts::PI"]
def pi : F64 := ⟨0x400921fb54442d18#64⟩

example : (abs ⟨0xfff8000000000123#64⟩).bits = 0x7ff8000000000123#64 := by decide
example : (abs ⟨0x8000000000000000#64⟩).bits = 0 := by decide
example : (isNan ⟨0x7ff0000000000000#64⟩) = false := by decide
example : (isNan ⟨0xfff0000000000001#64⟩) = true := by decide

@[rust_fun "core::f64::{f64}::to_bits" -canFail]
def toBits (x : F64) : U64 := ⟨x.bits⟩

@[rust_fun "core::f64::{f64}::from_bits" -canFail]
def fromBits (x : U64) : F64 := ⟨x.bv⟩

@[rust_fun "core::f64::{f64}::copysign" -canFail]
def copysign (x y : F64) : F64 := ⟨FloatBits.copySign x.bits y.bits 0x8000000000000000#64⟩

@[rust_fun "core::f64::{f64}::next_up" -canFail]
def nextUp (x : F64) : F64 :=
  ⟨FloatBits.successor x.bits 0x8000000000000000#64 0x7ff0000000000000#64⟩

@[rust_fun "core::f64::{f64}::next_down" -canFail]
def nextDown (x : F64) : F64 := x.neg.nextUp.neg

@[rust_fun "core::f64::{f64}::clamp"]
def clamp (x lo hi : F64) : Result F64 :=
  if lo.le hi then .ok (if x.lt lo then lo else if x.gt hi then hi else x)
  else .fail .panic

@[rust_fun "core::clone::impls::{core::clone::Clone<f64>}::clone"]
def clone (x : F64) : Result F64 := .ok x

@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<f64, f64>}::eq"]
def partialEq (x y : F64) : Result Bool := .ok (x.eq y)

@[rust_const "core::f64::{f64}::EPSILON"]
def epsilon : F64 := ⟨0x3cb0000000000000#64⟩
@[rust_const "core::f64::{f64}::MIN_POSITIVE"]
def minPositive : F64 := ⟨0x0010000000000000#64⟩
@[rust_const "core::f64::consts::FRAC_PI_2"]
def halfPi : F64 := ⟨0x3ff921fb54442d18#64⟩
@[rust_const "core::f64::consts::FRAC_PI_4"]
def quarterPi : F64 := ⟨0x3fe921fb54442d18#64⟩
@[rust_const "core::f64::consts::SQRT_2"]
def sqrtTwo : F64 := ⟨0x3ff6a09e667f3bcd#64⟩

@[simp] theorem from_to (x : F64) : fromBits (toBits x) = x := rfl
@[simp] theorem to_from (x : U64) : toBits (fromBits x) = x := rfl

theorem copySign_bits (x y : F64) :
    (copysign x y).bits.msb = y.bits.msb ∧
    (copysign x y).bits.extractLsb' 0 63 = x.bits.extractLsb' 0 63 := by
  simp only [copysign, FloatBits.copySign, BitVec.msb_or, BitVec.msb_and,
    BitVec.extractLsb'_or, BitVec.extractLsb'_and]
  change ((x.bits.msb && false) || (y.bits.msb && true)) = y.bits.msb ∧
    (x.bits.extractLsb' 0 63 &&& BitVec.allOnes 63 ||| y.bits.extractLsb' 0 63 &&& 0#63) = _
  rw [BitVec.and_allOnes]
  simp

end F64

namespace F32

@[rust_fun "core::f32::{f32}::abs" -canFail]
def abs (x : F32) : F32 := ⟨x.bits &&& 0x7fffffff#32⟩

@[rust_fun "core::f32::{f32}::is_nan" -canFail]
def isNan (x : F32) : Bool := x.key.isNone

@[rust_const "core::f32::consts::PI"]
def pi : F32 := ⟨0x40490fdb#32⟩

@[rust_fun "core::f32::{f32}::to_bits" -canFail]
def toBits (x : F32) : U32 := ⟨x.bits⟩

@[rust_fun "core::f32::{f32}::from_bits" -canFail]
def fromBits (x : U32) : F32 := ⟨x.bv⟩

@[rust_fun "core::f32::{f32}::copysign" -canFail]
def copysign (x y : F32) : F32 := ⟨FloatBits.copySign x.bits y.bits 0x80000000#32⟩

@[rust_fun "core::f32::{f32}::next_up" -canFail]
def nextUp (x : F32) : F32 := ⟨FloatBits.successor x.bits 0x80000000#32 0x7f800000#32⟩

@[rust_fun "core::f32::{f32}::next_down" -canFail]
def nextDown (x : F32) : F32 := x.neg.nextUp.neg

@[rust_fun "core::f32::{f32}::clamp"]
def clamp (x lo hi : F32) : Result F32 :=
  if lo.le hi then .ok (if x.lt lo then lo else if x.gt hi then hi else x)
  else .fail .panic

@[rust_fun "core::clone::impls::{core::clone::Clone<f32>}::clone"]
def clone (x : F32) : Result F32 := .ok x

@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<f32, f32>}::eq"]
def partialEq (x y : F32) : Result Bool := .ok (x.eq y)

@[simp] theorem from_to (x : F32) : fromBits (toBits x) = x := rfl
@[simp] theorem to_from (x : U32) : toBits (fromBits x) = x := rfl

theorem copySign_bits (x y : F32) :
    (copysign x y).bits.msb = y.bits.msb ∧
    (copysign x y).bits.extractLsb' 0 31 = x.bits.extractLsb' 0 31 := by
  simp only [copysign, FloatBits.copySign, BitVec.msb_or, BitVec.msb_and,
    BitVec.extractLsb'_or, BitVec.extractLsb'_and]
  change ((x.bits.msb && false) || (y.bits.msb && true)) = y.bits.msb ∧
    (x.bits.extractLsb' 0 31 &&& BitVec.allOnes 31 ||| y.bits.extractLsb' 0 31 &&& 0#31) = _
  rw [BitVec.and_allOnes]
  simp

end F32
end Aeneas.Std
