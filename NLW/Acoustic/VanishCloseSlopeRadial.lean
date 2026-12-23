module

public import NLW.Acoustic.VanishCloseSlopeFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Hessian of the hyperbolic radius

Section 7.5. In the similarity variable the hyperbolic radius `ρ` has differential `y / (|y| (1 -
|y|²))`, of unit length, and covariant Hessian `coth ρ (h - dρ ⊗ dρ)` with `coth ρ = 1 / |y|`.

* `hasFDerivAt_pathCoreGradient`: the derivative of the differential.
* `kleinHess_pathCoreGradient`: the covariant Hessian.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NLW

/-- The derivative of an affine line. -/
theorem hasDerivAt_snd_line (y x : Space) : HasDerivAt (fun s : ℝ ↦ y + s • x) x 0 := by
  have h := HasDerivAt.const_add y (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) x)
  rwa [one_smul] at h

theorem hasFDerivAt_pathCoreGradient {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) :
    DifferentiableAt ℝ pathCoreGradient y ∧ ∀ x : Space,
      fderiv ℝ pathCoreGradient y x = ((1 - ‖y‖ ^ 2)⁻¹ * ‖y‖⁻¹) • x +
        ((2 * ((1 - ‖y‖ ^ 2)⁻¹) ^ 2 * ‖y‖⁻¹ - (1 - ‖y‖ ^ 2)⁻¹ * (‖y‖⁻¹) ^ 3) * ⟪y, x⟫_ℝ) • y := by
  have hs := (one_sub_norm_sq_pos hy).ne'
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
  have hd : DifferentiableAt ℝ (fun y : Space ↦ (1 - ‖y‖ ^ 2)⁻¹ * ‖y‖⁻¹) y := by
    have hN : DifferentiableAt ℝ (fun y : Space ↦ ‖y‖) y := differentiableAt_id.norm ℝ hy₀
    exact (((hN.pow 2).const_sub 1).inv hs).mul (hN.inv hn)
  have hdiff : DifferentiableAt ℝ pathCoreGradient y := hd.smul differentiableAt_id
  refine ⟨hdiff, fun x ↦ ?_⟩
  have hY := hasDerivAt_snd_line y x
  have hy₂ : y + (0 : ℝ) • x = y := by rw [zero_smul, add_zero]
  -- the norm along the line
  have hsq : HasDerivAt (fun s : ℝ ↦ ‖y + s • x‖ ^ 2) (2 * ⟪y, x⟫_ℝ) 0 := by
    have h := hY.norm_sq
    rwa [hy₂] at h
  have hN : HasDerivAt (fun s : ℝ ↦ ‖y + s • x‖) (‖y‖⁻¹ * ⟪y, x⟫_ℝ) 0 := by
    have h := HasDerivAt.sqrt hsq (by rw [hy₂]; exact pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _), hy₂] at h
    refine h.congr_deriv ?_
    field_simp
  have hi₁ : HasDerivAt (fun s : ℝ ↦ (1 - ‖y + s • x‖ ^ 2)⁻¹)
      (2 * ⟪y, x⟫_ℝ * ((1 - ‖y‖ ^ 2)⁻¹) ^ 2) 0 := by
    have h := HasDerivAt.inv (HasDerivAt.const_sub 1 hsq) (by rw [hy₂]; exact hs)
    simp only [hy₂] at h
    refine h.congr_deriv ?_
    rw [neg_neg, div_eq_mul_inv, inv_pow]
  have hi₂ : HasDerivAt (fun s : ℝ ↦ ‖y + s • x‖⁻¹) (-(‖y‖⁻¹ * ⟪y, x⟫_ℝ) * (‖y‖⁻¹) ^ 2) 0 := by
    have h := HasDerivAt.inv hN (by rw [hy₂]; exact hn)
    simp only [hy₂] at h
    refine h.congr_deriv ?_
    rw [div_eq_mul_inv, inv_pow]
  have h₁ := HasDerivAt.smul (HasDerivAt.mul hi₁ hi₂) hY
  have h₂ : HasDerivAt (fun s : ℝ ↦ pathCoreGradient (y + s • x))
      (fderiv ℝ pathCoreGradient y x) 0 := by
    have h := hdiff.hasFDerivAt
    rw [← hy₂] at h
    have h' := h.comp_hasDerivAt (0 : ℝ) hY
    rwa [hy₂] at h'
  rw [h₂.unique h₁]
  simp only [Pi.mul_apply, hy₂]
  congr 1
  congr 1
  ring

theorem pathCoreGradient_symm {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) (u v : Space) :
    ⟪fderiv ℝ pathCoreGradient y u, v⟫_ℝ = ⟪u, fderiv ℝ pathCoreGradient y v⟫_ℝ := by
  rw [(hasFDerivAt_pathCoreGradient hy₀ hy).2, (hasFDerivAt_pathCoreGradient hy₀ hy).2]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u y]
  ring

/-- The covariant Hessian of the hyperbolic radius is `coth ρ (h - dρ ⊗ dρ)`. -/
theorem kleinHess_pathCoreGradient {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) (p q : Space) :
    kleinHess (fderiv ℝ pathCoreGradient y) y (pathCoreGradient y) p q =
      ‖y‖⁻¹ * (kleinPair y p q -
        kleinPair y (pathCoreGradient y) p * kleinPair y (pathCoreGradient y) q) := by
  have hs := (one_sub_norm_sq_pos hy).ne'
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
  have h₁ : ⟪kleinDual y p, kleinDual y q⟫_ℝ =
      (1 - ‖y‖ ^ 2) ^ 2 * (⟪p, q⟫_ℝ - (2 - ‖y‖ ^ 2) * (⟪y, p⟫_ℝ * ⟪y, q⟫_ℝ)) := by
    simp only [kleinDual, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, real_inner_comm y p]
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [kleinHess, (hasFDerivAt_pathCoreGradient hy₀ hy).2, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_base_kleinDual, inner_base_kleinDual, h₁]
  simp only [kleinPair, pathCoreGradient, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq]
  field_simp
  ring

end NLW
