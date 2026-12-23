module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Radial geometry along a light line

The signed radial velocity is nondecreasing at nonzero points of the line, even across a
passage through the origin. Its complement is the angular factor used in the light-ray estimate.
-/

public section

namespace NLW

open scoped InnerProductSpace

/-- The straight spatial trajectory with position `x₀` at time zero and velocity `e`. -/
@[expose] def lightLine (x₀ e : Space) (T : ℝ) : Space := x₀ + T • e

/-- The radial direction at `x`, normalized to have unit length when `x` is nonzero. -/
@[expose] noncomputable def radialDirection (x : Space) : Space := ‖x‖⁻¹ • x

/-- The angular factor `1 - e · ω` for the straight trajectory. -/
@[expose] noncomputable def lightLineZ (x₀ e : Space) (T : ℝ) : ℝ :=
  1 - ⟪e, radialDirection (lightLine x₀ e T)⟫_ℝ

/-- The normalized radial direction has unit length away from the origin. -/
theorem norm_radialDirection {x : Space} (hx : x ≠ 0) : ‖radialDirection x‖ = 1 :=
  norm_smul_inv_norm hx

/-- The radial direction at a nonzero point gives a supporting inequality for the norm. -/
theorem inner_sub_radialDirection_le {x : Space} (hx : x ≠ 0) (y : Space) :
    ⟪y - x, radialDirection x⟫_ℝ ≤ ‖y‖ - ‖x‖ := by
  have hs : ⟪x, radialDirection x⟫_ℝ = ‖x‖ := by
    rw [radialDirection, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
  rw [inner_sub_left, hs]
  apply sub_le_sub_right
  simpa only [norm_radialDirection hx, mul_one] using real_inner_le_norm y (radialDirection x)

/-- The derivative of the radius is the signed radial component of the line velocity. -/
theorem hasDerivAt_norm_lightLine {x₀ e : Space} {T : ℝ} (hT : lightLine x₀ e T ≠ 0) :
    HasDerivAt (fun t ↦ ‖lightLine x₀ e t‖)
      ⟪e, radialDirection (lightLine x₀ e T)⟫_ℝ T := by
  have hline : HasDerivAt (lightLine x₀ e) e T := by
    unfold lightLine
    simpa only [one_smul] using HasDerivAt.const_add x₀ ((hasDerivAt_id' T).smul_const e)
  have hnorm : ‖lightLine x₀ e T‖ ≠ 0 := norm_ne_zero_iff.mpr hT
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    radialDirection, real_inner_smul_right, div_eq_inv_mul, real_inner_comm e] using
    hline.norm_sq.sqrt (pow_ne_zero 2 hnorm)

/-- In terms of the angular factor, the radial velocity is exactly `1 - z`. -/
theorem hasDerivAt_norm_lightLine_one_sub_z {x₀ e : Space} {T : ℝ}
    (hT : lightLine x₀ e T ≠ 0) :
    HasDerivAt (fun t ↦ ‖lightLine x₀ e t‖) (1 - lightLineZ x₀ e T) T := by
  simpa only [lightLineZ, sub_sub_cancel] using hasDerivAt_norm_lightLine hT

/-- The signed radial velocity is nondecreasing between any two nonzero points on the line. -/
theorem monotoneOn_lightLine_radialVelocity (x₀ e : Space) :
    MonotoneOn (fun t ↦ ⟪e, radialDirection (lightLine x₀ e t)⟫_ℝ)
      {t | lightLine x₀ e t ≠ 0} := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have hdiff (a b : ℝ) : lightLine x₀ e a - lightLine x₀ e b = (a - b) • e := by
    rw [lightLine, lightLine, add_sub_add_left_eq_sub, sub_smul]
  have hslope := inner_sub_radialDirection_le hs (lightLine x₀ e t)
  have htslope := inner_sub_radialDirection_le ht (lightLine x₀ e s)
  rw [hdiff, real_inner_smul_left] at hslope htslope
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hst)).mp
  linarith only [hslope, htslope]

/-- The angular factor is nonincreasing on the set of times with nonzero position. -/
theorem antitoneOn_lightLineZ (x₀ e : Space) :
    AntitoneOn (lightLineZ x₀ e) {t | lightLine x₀ e t ≠ 0} := by
  intro s hs t ht hst
  exact sub_le_sub_left (monotoneOn_lightLine_radialVelocity x₀ e hs ht hst) 1

/-- For a unit-speed light line, the angular factor is between zero and two. -/
theorem lightLineZ_mem_Icc {x₀ e : Space} {T : ℝ} (he : ‖e‖ = 1)
    (hT : lightLine x₀ e T ≠ 0) : lightLineZ x₀ e T ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨hlower, hupper⟩ := real_inner_mem_Icc_of_norm_eq_one he (norm_radialDirection hT)
  constructor
  · exact sub_nonneg.mpr hupper
  · change 1 - ⟪e, radialDirection (lightLine x₀ e T)⟫_ℝ ≤ 2
    change -1 ≤ ⟪e, radialDirection (lightLine x₀ e T)⟫_ℝ at hlower
    linarith only [hlower]

end NLW

end
