import FloatBits

/-! These equalities reduce in the kernel. They exercise the emitted literals,
not the host language's decimal parser or a numerical tolerance. -/
namespace float_bits

example : decimal32 = .ok ⟨0x3dcccccd#32⟩ := by rfl
example : decimal64 = .ok ⟨0x3fb999999999999a#64⟩ := by rfl
example : tiny64 = .ok ⟨1#64⟩ := by rfl
example : signed_zero = .ok ⟨0x8000000000000000#64⟩ := by rfl

end float_bits
