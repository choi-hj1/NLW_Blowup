module

public import NLW.Angular.ModulationL2

import Mathlib.Tactic.Linarith

/-! # Normalization of physical Fourier shifts -/

public section

namespace NLW

/-- A nonzero integer multiple of a physical shift of norm greater than `4 * R`
has normalized Fourier frequency of norm greater than `3 * (R / (2 * Real.pi))`. -/
theorem three_mul_div_two_pi_lt_norm_normalized_shift
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} {l : ℤ} {w : X} (hl : l ≠ 0) (hw : 4 * R < ‖w‖) (hR : 0 < R) :
    3 * (R / (2 * Real.pi)) < ‖(2 * Real.pi)⁻¹ • (l : ℝ) • w‖ := by
  have hl_abs : 1 ≤ |(l : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hl
  have hw_norm : ‖w‖ ≤ ‖(l : ℝ) • w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hl_abs (norm_nonneg w)
  have hscale : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have hshift : 3 * R < ‖(l : ℝ) • w‖ :=
    (show 3 * R < 4 * R by linarith only [hR]).trans (hw.trans_le hw_norm)
  rw [norm_smul_of_nonneg hscale.le, div_eq_mul_inv, ← mul_assoc,
    mul_comm ((2 * Real.pi)⁻¹)]
  exact mul_lt_mul_of_pos_right hshift hscale

/-- The normalized frequency gives the physical oscillatory exponential of the
integer multiple of the shift. -/
theorem l2ModulationPhase_normalized_shift
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (l : ℤ) (w x : X) :
    l2ModulationPhase ((2 * Real.pi)⁻¹ • (l : ℝ) • w) x =
      Complex.exp (Complex.I * (inner ℝ ((l : ℝ) • w) x : ℂ)) := by
  rw [l2ModulationPhase, real_inner_smul_left, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, mul_comm Complex.I]

end NLW
