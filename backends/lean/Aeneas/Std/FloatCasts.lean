module
public import Aeneas.Std.FloatArithmetic
public import Aeneas.Std.Scalar.Core

@[expose] public section
namespace Aeneas.Std

namespace FloatBits

/-- Rust `as` discards the fractional magnitude before applying the sign.
Subnormals round to zero. Infinity saturates; a NaN of either sign maps to zero. -/
def truncate (raw fraction exponent : Nat) (lo hi : Int) : Int :=
  let unit := 2 ^ fraction
  let expLimit := 2 ^ exponent
  let field := raw / unit % expLimit
  let mantissa := raw % unit
  let negative := raw ≥ unit * expLimit
  if field = expLimit - 1 then
    if mantissa != 0 then 0 else if negative then lo else hi
  else if field < expLimit / 2 - 1 then 0
  else
    let shift := field - (expLimit / 2 - 1)
    let magnitude := ((unit + mantissa) <<< shift) >>> fraction
    if negative then max lo (-(magnitude : Int)) else min hi (magnitude : Int)

def signed (ty : IScalarTy) (raw fraction exponent : Nat) : IScalar ty :=
  let top := (2 : Int) ^ (ty.numBits - 1)
  ⟨BitVec.ofInt _ (truncate raw fraction exponent (-top) (top - 1))⟩

def unsigned (ty : UScalarTy) (raw fraction exponent : Nat) : UScalar ty :=
  ⟨BitVec.ofInt _ (truncate raw fraction exponent 0 (2 ^ ty.numBits - 1))⟩

end FloatBits

namespace F64

def fromSigned {ty} (x : IScalar ty) := ofInt x.val
def fromUnsigned {ty} (x : UScalar ty) := ofInt x.val
def toSigned (ty : IScalarTy) (x : F64) := FloatBits.signed ty x.bits.toNat 52 11
def toUnsigned (ty : UScalarTy) (x : F64) := FloatBits.unsigned ty x.bits.toNat 52 11

example : (toSigned .I32 ⟨0xbff8000000000000#64⟩).val = -1 := by decide
example : (toSigned .I32 ⟨0x7ff0000000000000#64⟩).val = 2147483647 := by decide
example : (toSigned .I32 ⟨0xfff0000000000000#64⟩).val = -2147483648 := by decide
example : (toUnsigned .U128 ⟨0xfff8000000000123#64⟩).val = 0 := by decide
example : (toSigned .I8 ⟨0x4060000000000000#64⟩).val = 127 := by decide

end F64

namespace F32

def fromSigned {ty} (x : IScalar ty) := ofInt x.val
def fromUnsigned {ty} (x : UScalar ty) := ofInt x.val
def toSigned (ty : IScalarTy) (x : F32) := FloatBits.signed ty x.bits.toNat 23 8
def toUnsigned (ty : UScalarTy) (x : F32) := FloatBits.unsigned ty x.bits.toNat 23 8

example : (toUnsigned .U32 ⟨0xc0400000#32⟩).val = 0 := by decide
example : (toUnsigned .U8 ⟨0x7f7fffff#32⟩).val = 255 := by decide
example : (toSigned .I16 ⟨0x007fffff#32⟩).val = 0 := by decide
example : (toSigned .I32 ⟨0x40600000#32⟩).val = 3 := by decide

end F32
end Aeneas.Std
