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

end float_bits
