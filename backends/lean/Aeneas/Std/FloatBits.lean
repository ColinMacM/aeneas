module

@[expose] public section
namespace Aeneas.Std

/-! Rust floating-point storage, independent of the host's floating-point
implementation. Equality of the encodings is *not* IEEE numerical equality:
zeros have a sign bit and NaNs can have a payload. No comparison or arithmetic
instances are derived from bit-vector operations. -/

/-- An IEEE binary32 encoding, including non-finite values. -/
structure F32 where
  bits : BitVec 32

/-- An IEEE binary64 encoding, including non-finite values. -/
structure F64 where
  bits : BitVec 64

/- Within each sign the unsigned exponent/fraction field increases with
magnitude, all the way through infinity. A payload beyond infinity is a
NaN, which has no rank. Negating the integer rank identifies the two zeros
but does not discard the sign of the stored encoding. -/
namespace FloatBits

def rank {n : Nat} (bits : BitVec n) (sign infinity : Nat) : Option Int :=
  let magnitude := bits.toNat % sign
  if magnitude > infinity then none
  else some (if bits.toNat < sign then (magnitude : Int) else -(magnitude : Int))

def ordered (op : Int → Int → Bool) (a b : Option Int) : Bool :=
  match a, b with
  | some x, some y => op x y
  | _, _ => false

end FloatBits
open FloatBits

namespace F32

def neg (x : F32) : F32 := ⟨x.bits ^^^ 0x80000000#32⟩
def key (x : F32) := rank x.bits 0x80000000 0x7f800000
def eq (x y : F32) := ordered (· == ·) x.key y.key
def ne (x y : F32) := !(eq x y)
def lt (x y : F32) := ordered (fun a b => decide (a < b)) x.key y.key
def le (x y : F32) := ordered (fun a b => decide (a ≤ b)) x.key y.key
def gt (x y : F32) := lt y x
def ge (x y : F32) := le y x

theorem neg_neg (x : F32) : neg (neg x) = x := by
  cases x; simp [neg, BitVec.xor_assoc]

end F32

namespace F64

def neg (x : F64) : F64 := ⟨x.bits ^^^ 0x8000000000000000#64⟩
def key (x : F64) := rank x.bits 0x8000000000000000 0x7ff0000000000000
def eq (x y : F64) := ordered (· == ·) x.key y.key
def ne (x y : F64) := !(eq x y)
def lt (x y : F64) := ordered (fun a b => decide (a < b)) x.key y.key
def le (x y : F64) := ordered (fun a b => decide (a ≤ b)) x.key y.key
def gt (x y : F64) := lt y x
def ge (x y : F64) := le y x

theorem neg_neg (x : F64) : neg (neg x) = x := by
  cases x; simp [neg, BitVec.xor_assoc]

end F64

end Aeneas.Std
