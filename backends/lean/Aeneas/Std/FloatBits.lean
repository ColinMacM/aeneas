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

end Aeneas.Std
