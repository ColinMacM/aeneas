module
public import Aeneas.Std.FloatBits

@[expose] public section
namespace Aeneas.Std

/-! IEEE binary32 and binary64 arithmetic with round-to-nearest, ties-to-even.
The target uses the default-NaN convention: every arithmetic NaN, including
one produced from a signaling NaN, is the positive quiet NaN with zero payload
(0x7fc00000 or 0x7ff8000000000000). Rust permits other NaN signs and payloads;
this is one deterministic choice, not a claim about every Rust target. -/

namespace FloatBits

structure BinaryFormat where
  expBits : Nat
  fracBits : Nat

def binary32 : BinaryFormat := ⟨8, 23⟩
def binary64 : BinaryFormat := ⟨11, 52⟩

namespace BinaryFormat

variable (f : BinaryFormat)

def sign : Nat := 1 <<< (f.expBits + f.fracBits)
def infinity : Nat := f.sign - (1 <<< f.fracBits)
def nan : Nat := f.infinity + (1 <<< (f.fracBits - 1))

/-- Number of least subnormal units in 1, i.e. 2^(bias + fraction bits - 1). -/
def scale : Nat := 1 <<< ((1 <<< (f.expBits - 1)) + f.fracBits - 2)

/-- Exact magnitude of a finite operand in least subnormal units. The lowest
normal binade and the subnormals have the same spacing. -/
def units (magnitude : Nat) : Nat :=
  let e := magnitude >>> f.fracBits
  if e == 0 then magnitude
  else
    let hidden := 1 <<< f.fracBits
    (hidden + magnitude % hidden) <<< (e - 1)

/-- Floor log₂, with zero mapped to zero and the result capped at 2^bits - 1.
Binary search keeps kernel reduction shallow even for a 4,196-bit product. -/
def highBit (m : Nat) : (bits : Nat) → Nat
  | 0 => 0
  | b + 1 =>
    let step := 1 <<< b
    if m < (1 <<< step) then highBit m b
    else step + highBit (m >>> step) b

/-- Round the exact magnitude `num / den` in least subnormal units (`den > 0`).
The integer part determines the spacing, but the remainder must include *all*
discarded bits, including the fractional part. Adding the rounded significand
with its hidden bit to the shifted exponent handles the subnormal boundary and
carries into the next binade, including a carry to infinity. -/
def round (num den : Nat) : Nat :=
  let q := num / den
  let shift := highBit (q >>> f.fracBits) f.expBits
  let mantissa := q >>> shift
  let step := den <<< shift
  let twiceRem := 2 * (num - mantissa * step)
  let up := twiceRem > step || (twiceRem == step && mantissa % 2 == 1)
  min f.infinity ((shift <<< f.fracBits) + mantissa + up.toNat)

def signed (negative : Bool) (magnitude : Nat) : Nat :=
  if negative then f.sign + magnitude else magnitude

variable {n : Nat}

def binary (x y : BitVec n) (op : Bool → Nat → Bool → Nat → Nat) : BitVec n :=
  let a := x.toNat % f.sign
  let b := y.toNat % f.sign
  BitVec.ofNat n (if a > f.infinity || b > f.infinity then f.nan else op x.msb a y.msb b)

def add (x y : BitVec n) : BitVec n :=
  f.binary x y fun sx a sy b =>
    -- Opposite finite values cancel to +0; -0 + -0 retains its sign.
    if sx != sy && a == b then if a == f.infinity then f.nan else 0
    else if a == f.infinity then f.signed sx a
    else if b == f.infinity then f.signed sy b
    else
      let u := f.units a
      let v := f.units b
      let sum := if sx == sy then u + v else if a < b then v - u else u - v
      f.signed (if a < b then sy else sx) (f.round sum 1)

def mul (x y : BitVec n) : BitVec n :=
  f.binary x y fun sx a sy b =>
    if a == f.infinity || b == f.infinity then
      if a == 0 || b == 0 then f.nan else f.signed (sx != sy) f.infinity
    else f.signed (sx != sy) (f.round (f.units a * f.units b) f.scale)

def div (x y : BitVec n) : BitVec n :=
  f.binary x y fun sx a sy b =>
    if (a == 0 && b == 0) || (a == f.infinity && b == f.infinity) then f.nan
    else if a == f.infinity || b == 0 then f.signed (sx != sy) f.infinity
    else if b == f.infinity then f.signed (sx != sy) 0
    else f.signed (sx != sy) (f.round (f.units a * f.scale) (f.units b))

def ofInt (x : Int) : BitVec n :=
  BitVec.ofNat n (f.signed (decide (x < 0)) (f.round (x.natAbs * f.scale) 1))

end BinaryFormat
end FloatBits
open FloatBits

namespace F32

def add (x y : F32) : F32 := ⟨binary32.add x.bits y.bits⟩
def sub (x y : F32) : F32 := add x y.neg
def mul (x y : F32) : F32 := ⟨binary32.mul x.bits y.bits⟩
def div (x y : F32) : F32 := ⟨binary32.div x.bits y.bits⟩
def ofInt (x : Int) : F32 := ⟨binary32.ofInt x⟩

end F32

namespace F64

def add (x y : F64) : F64 := ⟨binary64.add x.bits y.bits⟩
def sub (x y : F64) : F64 := add x y.neg
def mul (x y : F64) : F64 := ⟨binary64.mul x.bits y.bits⟩
def div (x y : F64) : F64 := ⟨binary64.div x.bits y.bits⟩
def ofInt (x : Int) : F64 := ⟨binary64.ofInt x⟩

end F64

-- Halfway additions round to even in both directions; one more low bit breaks the tie.
example : F32.add ⟨0x3f800000#32⟩ ⟨0x33800000#32⟩ = ⟨0x3f800000#32⟩ := by rfl
example : F64.add ⟨0x3ff0000000000001#64⟩ ⟨0x3ca0000000000000#64⟩ =
    ⟨0x3ff0000000000002#64⟩ := by rfl
example : F64.add ⟨0x3ff0000000000000#64⟩ ⟨0x3ca0000000000001#64⟩ =
    ⟨0x3ff0000000000001#64⟩ := by rfl

-- Cancellation, signed zeros, gradual underflow and rounding up to a normal.
example : F32.add ⟨0x80000000#32⟩ ⟨0x80000000#32⟩ = ⟨0x80000000#32⟩ := by rfl
example : F64.sub ⟨0x8000000000000000#64⟩ ⟨0x8000000000000000#64⟩ = ⟨0#64⟩ := by rfl
example : F32.sub ⟨0x007fffff#32⟩ ⟨0x00800000#32⟩ = ⟨0x80000001#32⟩ := by rfl
example : F64.mul ⟨1#64⟩ ⟨0xbfe0000000000000#64⟩ = ⟨0x8000000000000000#64⟩ := by rfl
example : F64.div ⟨3#64⟩ ⟨0x4000000000000000#64⟩ = ⟨2#64⟩ := by rfl
example : F64.div ⟨1#64⟩ ⟨1#64⟩ = ⟨0x3ff0000000000000#64⟩ := by rfl
example : F32.mul ⟨0x00800000#32⟩ ⟨0x3f7fffff#32⟩ = ⟨0x00800000#32⟩ := by rfl

-- The same repeating quotient rounds in different directions at the two precisions.
example : F32.div ⟨0x3f800000#32⟩ ⟨0x40400000#32⟩ = ⟨0x3eaaaaab#32⟩ := by rfl
example : F64.div ⟨0x3ff0000000000000#64⟩ ⟨0x4008000000000000#64⟩ =
    ⟨0x3fd5555555555555#64⟩ := by rfl

-- Overflow by rounding, signed infinities and invalid operations.
example : F64.add ⟨0x7fefffffffffffff#64⟩ ⟨0x7c90000000000000#64⟩ =
    ⟨0x7ff0000000000000#64⟩ := by rfl
example : F64.mul ⟨0xffefffffffffffff#64⟩ ⟨0x7fefffffffffffff#64⟩ =
    ⟨0xfff0000000000000#64⟩ := by rfl
example : F32.div ⟨0x3f800000#32⟩ ⟨0x80000000#32⟩ = ⟨0xff800000#32⟩ := by rfl
example : F64.div ⟨1#64⟩ ⟨0xfff0000000000000#64⟩ = ⟨0x8000000000000000#64⟩ := by rfl
example : F32.sub ⟨0x7f800000#32⟩ ⟨0x7f800000#32⟩ = ⟨0x7fc00000#32⟩ := by rfl
example : F64.mul ⟨0xfff0000000000000#64⟩ ⟨0#64⟩ = ⟨0x7ff8000000000000#64⟩ := by rfl
example : F32.div ⟨0#32⟩ ⟨0#32⟩ = ⟨0x7fc00000#32⟩ := by rfl
example : F64.div ⟨0x7ff0000000000000#64⟩ ⟨0xfff0000000000000#64⟩ =
    ⟨0x7ff8000000000000#64⟩ := by rfl
example : F32.add ⟨1#32⟩ ⟨0xff800001#32⟩ = ⟨0x7fc00000#32⟩ := by rfl

-- Integer conversion rounds once at the destination precision, including overflow.
example : F32.ofInt 16777217 = ⟨0x4b800000#32⟩ := by rfl
-- Rounding through binary64 first would lose the +1 and create a false tie.
example : F32.ofInt (2^63 + 2^39 + 1) = ⟨0x5f000001#32⟩ := by rfl
example : F64.ofInt (-9007199254740995) = ⟨0xc340000000000002#64⟩ := by rfl
example : F32.ofInt (2^128 - 1) = ⟨0x7f800000#32⟩ := by rfl

end Aeneas.Std
