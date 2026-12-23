module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Scalar field weight bounds

These inequalities give the polynomial weight comparisons used in Section 9.4.
-/

public section

namespace NLW

/-- The fourth-order field weight at scale `H` and frequency `lam`. -/
@[expose] def d4 (H lam : ℝ) : ℝ := 1 + (H ^ 5 * lam) ^ 4

private theorem cube_le_one_add_fourth {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 ≤ 1 + x ^ 4 := by
  rcases le_total x 1 with h | h
  · exact (pow_le_one₀ hx h).trans (le_add_of_nonneg_right (pow_nonneg hx _))
  · calc
      x ^ 3 = x ^ 3 * 1 := (mul_one _).symm
      _ ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left h (pow_nonneg hx _)
      _ = x ^ 4 := (pow_succ x 3).symm
      _ ≤ 1 + x ^ 4 := le_add_of_nonneg_left zero_le_one

/-- The field weight controls the scaled third spatial derivative. -/
theorem scaled_cube_le_d4 {H lam : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hlam : 1 ≤ lam) :
    H ^ 20 * lam ^ 3 ≤ d4 H lam := by
  have hx : 0 ≤ H ^ 5 * lam := mul_nonneg (pow_nonneg hH.le _) (zero_le_one.trans hlam)
  calc
    H ^ 20 * lam ^ 3 = H ^ 5 * (H ^ 5 * lam) ^ 3 := by ring
    _ ≤ 1 * (H ^ 5 * lam) ^ 3 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hH.le hH₁) (pow_nonneg hx _)
    _ ≤ d4 H lam := by rw [one_mul, d4]; exact cube_le_one_add_fourth hx

/-- Twice the field weight controls the scaled third derivative with the time multiplier. -/
theorem scaled_cube_mul_add_inv_le_two_d4 {H lam : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hlam : 1 ≤ lam) :
    H ^ 20 * lam ^ 3 * (lam + H⁻¹) ≤ 2 * d4 H lam := by
  have hx : 0 ≤ H ^ 5 * lam := mul_nonneg (pow_nonneg hH.le _) (zero_le_one.trans hlam)
  have hinv : H ^ 20 * lam ^ 3 * H⁻¹ ≤ d4 H lam := by
    calc
      H ^ 20 * lam ^ 3 * H⁻¹ = (H ^ 4 * (H ^ 5 * lam) ^ 3) * (H * H⁻¹) := by ring
      _ = H ^ 4 * (H ^ 5 * lam) ^ 3 := by rw [mul_inv_cancel₀ hH.ne', mul_one]
      _ ≤ 1 * (H ^ 5 * lam) ^ 3 :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hH.le hH₁) (pow_nonneg hx _)
      _ ≤ d4 H lam := by rw [one_mul, d4]; exact cube_le_one_add_fourth hx
  have hfreq : H ^ 20 * lam ^ 3 * lam ≤ d4 H lam := by
    calc
      H ^ 20 * lam ^ 3 * lam = (H ^ 5 * lam) ^ 4 := by ring
      _ ≤ d4 H lam := le_add_of_nonneg_left zero_le_one
  rw [mul_add, two_mul]
  exact add_le_add hfreq hinv

/-- Increasing the frequency by a factor of at most `A` costs at most `A ^ 4`. -/
theorem d4_le_mul_d4 {H lam μ A : ℝ} (hlam : 0 ≤ lam) (hle : lam ≤ A * μ) (hA : 1 ≤ A) :
    d4 H lam ≤ A ^ 4 * d4 H μ := by
  have hfour : Even (4 : ℕ) := ⟨2, rfl⟩
  calc
    d4 H lam = 1 + (H ^ 5) ^ 4 * lam ^ 4 := by rw [d4, mul_pow]
    _ ≤ A ^ 4 + (H ^ 5) ^ 4 * (A * μ) ^ 4 :=
      add_le_add (one_le_pow₀ hA)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam hle 4) (hfour.pow_nonneg _))
    _ = A ^ 4 * d4 H μ := by unfold d4; ring

end NLW
