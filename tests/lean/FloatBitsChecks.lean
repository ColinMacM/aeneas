import FloatBits

/-! These equalities reduce in the kernel. They exercise the emitted literals,
not the host language's decimal parser or a numerical tolerance. -/
namespace float_bits

example : decimal32 = .ok ⟨0x3dcccccd#32⟩ := by rfl
example : decimal64 = .ok ⟨0x3fb999999999999a#64⟩ := by rfl
example : tiny64 = .ok ⟨1#64⟩ := by rfl
example : signed_zero = .ok ⟨0x8000000000000000#64⟩ := by rfl

-- A signaling NaN stays a signaling NaN with the same payload under negation.
example : negate32 ⟨0x7f800001#32⟩ = .ok ⟨0xff800001#32⟩ := by rfl
example : negate64 ⟨0x8000000000000000#64⟩ = .ok ⟨0#64⟩ := by rfl

example : compare32 ⟨0x80000000#32⟩ ⟨0#32⟩ =
    .ok (true, false, false, true, false, true) := by rfl
example : compare32 ⟨0x7fc00001#32⟩ ⟨0x7fc00001#32⟩ =
    .ok (false, true, false, false, false, false) := by rfl
example : compare64 ⟨0xfff0000000000000#64⟩ ⟨0xffefffffffffffff#64⟩ =
    .ok (false, true, true, true, false, false) := by rfl
example : compare64 ⟨1#64⟩ ⟨0x8000000000000001#64⟩ =
    .ok (false, true, false, false, true, true) := by rfl
example : compare64 ⟨0x7ff0000000000000#64⟩ ⟨0xfff0000000000001#64⟩ =
    .ok (false, true, false, false, false, false) := by rfl

open Aeneas.Std

-- Both signed zeros have the same neighbors. Negative subnormals approach
-- negative zero, and infinities saturate only in the outward direction.
example : neighbors32 ⟨0x80000000#32⟩ = .ok (⟨0x80000001#32⟩, ⟨1#32⟩) := by
  simp only [neighbors32, lift, bind_ok]; rfl
example : neighbors32 ⟨0x80000001#32⟩ = .ok (⟨0x80000002#32⟩, ⟨0x80000000#32⟩) := by
  simp only [neighbors32, lift, bind_ok]; rfl
example : neighbors64 ⟨0#64⟩ = .ok (⟨0x8000000000000001#64⟩, ⟨1#64⟩) := by
  simp only [neighbors64, lift, bind_ok]; rfl
example : neighbors64 ⟨0x7ff0000000000000#64⟩ =
    .ok (⟨0x7fefffffffffffff#64⟩, ⟨0x7ff0000000000000#64⟩) := by
  simp only [neighbors64, lift, bind_ok]; rfl
example : neighbors64 ⟨0xfff0000000000000#64⟩ =
    .ok (⟨0xfff0000000000000#64⟩, ⟨0xffefffffffffffff#64⟩) := by
  simp only [neighbors64, lift, bind_ok]; rfl
example : neighbors64 ⟨0x7ff0000000000001#64⟩ =
    .ok (⟨0x7ff0000000000001#64⟩, ⟨0x7ff0000000000001#64⟩) := by
  simp only [neighbors64, lift, bind_ok]; rfl
example : signed32 ⟨0x7fc00001#32⟩ ⟨0x80000000#32⟩ = .ok ⟨0xffc00001#32⟩ := by
  rfl
example : signed64 ⟨0x8000000000000001#64⟩ ⟨0#64⟩ = .ok ⟨1#64⟩ := by
  rfl

example : clamp32 ⟨0#32⟩ ⟨0x3f800000#32⟩ ⟨0#32⟩ = .fail .panic := by
  rfl
example : clamp64 ⟨0#64⟩ ⟨0#64⟩ ⟨0x7ff8000000000000#64⟩ = .fail .panic := by
  rfl
example : clamp64 ⟨0x7ff8000000000042#64⟩ ⟨0#64⟩ ⟨0#64⟩ =
    .ok ⟨0x7ff8000000000042#64⟩ := by
  rfl
example : constants = .ok (⟨0x3cb0000000000000#64⟩, ⟨0x0010000000000000#64⟩,
    ⟨0x3ff921fb54442d18#64⟩, ⟨0x3fe921fb54442d18#64⟩, ⟨0x3ff6a09e667f3bcd#64⟩) := by
  rfl

end float_bits
