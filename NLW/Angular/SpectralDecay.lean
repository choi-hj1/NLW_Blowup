module

public import NLW.Angular.LaplacianCommute
public import NLW.Angular.LegendreBound
public import NLW.Angular.ZonalLaplace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum

/-! # Rapid decay of the Legendre coefficients of smooth data -/

public section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace NLW

/-- The ambient extension of the spherical Laplacian preserves smoothness. -/
theorem contDiff_sphericalLaplaceAt {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sphericalLaplaceAt f) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have h₁ := hf.fderiv_right (m := ∞) (by simp)
  have h₂ := h₁.fderiv_right (m := ∞) (by simp)
  have heq : Laplacian.laplacian f =
      fun x => ∑ i, fderiv ℝ (fderiv ℝ f) x (e i) (e i) := by
    funext x
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hL : ContDiff ℝ ∞ (Laplacian.laplacian f) := by
    rw [heq]
    exact ContDiff.sum fun _ _ => (h₂.clm_apply contDiff_const).clm_apply contDiff_const
  exact (hL.sub ((h₂.clm_apply contDiff_id).clm_apply contDiff_id)).sub
    (contDiff_const.mul (h₁.clm_apply contDiff_id))

/-- Every power of the ambient spherical Laplacian preserves smoothness. -/
theorem contDiff_iterate_sphericalLaplaceAt {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ ((sphericalLaplaceAt^[j]) f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_sphericalLaplaceAt ih

/-- The Legendre kernel sends a uniform bound on sphere values of the input
to the same bound on the zonal integral. -/
theorem abs_zonalIntegral_legendre_le {f : Space → ℝ} {M : ℝ}
    (hM : ∀ w : UnitSphere, |f (w : Space)| ≤ M) (l : ℕ) {x : Space} (hx : ‖x‖ = 1) :
    |zonalIntegral (legendre l) f x| ≤ M := by
  have hbound (w : UnitSphere) : ‖legendre l (inner ℝ x (w : Space)) * f (w : Space)‖ ≤ M := by
    have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    have hinner := abs_real_inner_le_norm x (w : Space)
    rw [hx, hw, one_mul] at hinner
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ 1 * |f (w : Space)| :=
        mul_le_mul_of_nonneg_right (abs_legendre_le_one l hinner) (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hM w
  unfold zonalIntegral
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := sphereProb) (Filter.Eventually.of_forall hbound)

/-- Moving powers of the spherical Laplacian onto the input multiplies
each Legendre mode by the corresponding power of its negative eigenvalue. -/
theorem zonalIntegral_legendre_iterate_sphericalLaplaceAt (l j : ℕ) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Space} (hx : ‖x‖ = 1) :
    zonalIntegral (legendre l) ((sphericalLaplaceAt^[j]) f) x =
      (-((l : ℝ) * ((l : ℝ) + 1))) ^ j * zonalIntegral (legendre l) f x := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ j ih =>
    rw [Function.iterate_succ_apply',
      ← sphericalLaplaceAt_zonalIntegral (contDiff_legendre l) (contDiff_iterate_sphericalLaplaceAt hf j) hx,
      sphericalLaplaceAt_zonalIntegral_legendre l (contDiff_iterate_sphericalLaplaceAt hf j),
      ih, pow_succ', mul_assoc]

/-- Bounds for the input and for its Laplacian power of order `j` give a uniform
bound on the Legendre coefficients weighted by `(1 + l)^j`. -/
theorem abs_zonalIntegral_legendre_mul_pow_le {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) {A B : ℝ}
    (hA : ∀ w : UnitSphere, |f (w : Space)| ≤ A)
    (hB : ∀ w : UnitSphere, |(sphericalLaplaceAt^[j]) f (w : Space)| ≤ B)
    (l : ℕ) {x : Space} (hx : ‖x‖ = 1) :
    |zonalIntegral (legendre l) f x| * (1 + (l : ℝ)) ^ j ≤ max A B := by
  by_cases hl : l = 0
  · subst l
    simpa only [Nat.cast_zero, add_zero, one_pow, mul_one] using
      (abs_zonalIntegral_legendre_le hA 0 hx).trans (le_max_left A B)
  have hl₁ : 1 ≤ (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl
  have hEig : 1 + (l : ℝ) ≤ (l : ℝ) * ((l : ℝ) + 1) := by
    rw [add_comm 1]
    exact le_mul_of_one_le_left (add_nonneg (Nat.cast_nonneg _) zero_le_one) hl₁
  have hpos : 0 ≤ (l : ℝ) * ((l : ℝ) + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  have h := abs_zonalIntegral_legendre_le hB l hx
  rw [zonalIntegral_legendre_iterate_sphericalLaplaceAt l j hf hx, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg hpos, mul_comm] at h
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (Nat.cast_nonneg l)) hEig _)
    (abs_nonneg _)).trans (h.trans (le_max_right A B))

private theorem exists_abs_bound_on_sphere {f : Space → ℝ} (hf : Continuous f) :
    ∃ B : ℝ, ∀ w : UnitSphere, |f (w : Space)| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Space) 1).bddAbove_image hf.abs.continuousOn
  exact ⟨B, fun w => hB (mem_image_of_mem _ w.property)⟩

/-- Smooth data have rapid Legendre spectral decay uniformly over all unit centers. -/
theorem exists_bound_zonalIntegral_legendre_mul_pow {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (x : UnitSphere),
      |zonalIntegral (legendre l) f (x : Space)| * (1 + (l : ℝ)) ^ j ≤ C := by
  obtain ⟨A, hA⟩ := exists_abs_bound_on_sphere hf.continuous
  obtain ⟨B, hB⟩ := exists_abs_bound_on_sphere (contDiff_iterate_sphericalLaplaceAt hf j).continuous
  exact ⟨max 0 (max A B), le_max_left _ _, fun l x =>
    (abs_zonalIntegral_legendre_mul_pow_le hf j hA hB l
      (mem_sphere_zero_iff_norm.mp x.property)).trans (le_max_right _ _)⟩

end NLW
