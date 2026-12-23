module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Inverting a compact perturbation

An injective compact perturbation of a continuous linear equivalence is surjective.
A pointwise lower estimate for the perturbed map gives the corresponding bound
for its continuous linear inverse.
-/

public section

namespace NLW

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An injective compact perturbation of a continuous linear equivalence is surjective. -/
theorem surjective_add_compact_of_injective [CompleteSpace X]
    (L : X ≃L[ℝ] Y) (K : X →L[ℝ] Y)
    (hK : IsCompactOperator K) (hinj : Function.Injective ((L : X →L[ℝ] Y) + K)) :
    Function.Surjective ((L : X →L[ℝ] Y) + K) := by
  let T : X →L[ℝ] X := -((L.symm : Y →L[ℝ] X).comp K)
  have hT : IsCompactOperator T :=
    (hK.clm_comp (L.symm : Y →L[ℝ] X)).neg
  have hfactor (x : X) : L ((1 - T) x) = ((L : X →L[ℝ] Y) + K) x := by
    change L (x - -L.symm (K x)) = L x + K x
    rw [sub_neg_eq_add, map_add, L.apply_symm_apply]
  have hres : (1 : ℝ) ∈ resolventSet ℝ T := by
    rcases hT.hasEigenvalue_or_mem_resolventSet (μ := 1) one_ne_zero with he | hr
    · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
      have hTx : T x = x := by
        exact hx.apply_eq_smul.trans (one_smul ℝ x)
      have hxzero : (1 - T : X →L[ℝ] X) x = 0 := by
        change x - T x = 0
        exact sub_eq_zero.mpr hTx.symm
      have hAx : ((L : X →L[ℝ] Y) + K) x = 0 := by
        rw [← hfactor, hxzero, map_zero]
      exact (hx.2 (hinj (hAx.trans (map_zero _).symm))).elim
    · exact hr
  have hunit : IsUnit (1 - T) := by
    simpa only [spectrum.mem_resolventSet_iff, map_one] using hres
  have hsurj := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2
  intro y
  obtain ⟨x, hx⟩ := hsurj (L.symm y)
  exact ⟨x, by rw [← hfactor, hx, L.apply_symm_apply]⟩

/-- A pointwise lower bound for a real continuous linear map implies injectivity. -/
theorem injective_of_norm_le_mul_norm {A : X →L[ℝ] Y} {C : ℝ}
    (hbound : ∀ x, ‖x‖ ≤ C * ‖A x‖) : Function.Injective A := by
  intro x y hxy
  have hzero := hbound (x - y)
  rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at hzero
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

variable [CompleteSpace X] [CompleteSpace Y]

/-- The continuous linear equivalence with forward map L + K, constructed from injectivity. -/
noncomputable def compactPerturbationEquiv (L : X ≃L[ℝ] Y) (K : X →L[ℝ] Y)
    (hK : IsCompactOperator K) (hinj : Function.Injective ((L : X →L[ℝ] Y) + K)) :
    X ≃L[ℝ] Y :=
  ContinuousLinearEquiv.ofBijective ((L : X →L[ℝ] Y) + K)
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (surjective_add_compact_of_injective L K hK hinj))

/-- The equivalence for the compact perturbation acts by the perturbed map. -/
@[simp]
theorem compactPerturbationEquiv_apply (L : X ≃L[ℝ] Y) (K : X →L[ℝ] Y)
    (hK : IsCompactOperator K) (hinj : Function.Injective ((L : X →L[ℝ] Y) + K)) (x : X) :
    compactPerturbationEquiv L K hK hinj x = ((L : X →L[ℝ] Y) + K) x := by
  unfold compactPerturbationEquiv
  exact congrFun (ContinuousLinearEquiv.coeFn_ofBijective ((L : X →L[ℝ] Y) + K) _ _) x

/-- The inverse solves the perturbed equation for each right-hand side. -/
@[simp]
theorem add_compact_apply_compactPerturbationEquiv_symm (L : X ≃L[ℝ] Y) (K : X →L[ℝ] Y)
    (hK : IsCompactOperator K) (hinj : Function.Injective ((L : X →L[ℝ] Y) + K)) (y : Y) :
    ((L : X →L[ℝ] Y) + K) ((compactPerturbationEquiv L K hK hinj).symm y) = y := by
  rw [← compactPerturbationEquiv_apply L K hK hinj]
  exact (compactPerturbationEquiv L K hK hinj).apply_symm_apply y

/-- Applying the inverse to the perturbed image recovers the original vector. -/
@[simp]
theorem compactPerturbationEquiv_symm_apply_add_compact (L : X ≃L[ℝ] Y) (K : X →L[ℝ] Y)
    (hK : IsCompactOperator K) (hinj : Function.Injective ((L : X →L[ℝ] Y) + K)) (x : X) :
    (compactPerturbationEquiv L K hK hinj).symm (((L : X →L[ℝ] Y) + K) x) = x := by
  rw [← compactPerturbationEquiv_apply L K hK hinj]
  exact (compactPerturbationEquiv L K hK hinj).symm_apply_apply x

/-- The pointwise lower estimate for the perturbed map bounds its inverse on each vector. -/
theorem norm_compactPerturbationEquiv_symm_apply_le (L : X ≃L[ℝ] Y) (K : X →L[ℝ] Y)
    (hK : IsCompactOperator K) (hinj : Function.Injective ((L : X →L[ℝ] Y) + K))
    {C : ℝ} (hbound : ∀ x, ‖x‖ ≤ C * ‖((L : X →L[ℝ] Y) + K) x‖) (y : Y) :
    ‖(compactPerturbationEquiv L K hK hinj).symm y‖ ≤ C * ‖y‖ := by
  simpa only [add_compact_apply_compactPerturbationEquiv_symm] using
    hbound ((compactPerturbationEquiv L K hK hinj).symm y)

/-- A lower bound with constant C gives an inverse with operator norm at most C. -/
theorem opNorm_compactPerturbationEquiv_symm_le (L : X ≃L[ℝ] Y) (K : X →L[ℝ] Y)
    (hK : IsCompactOperator K) (hinj : Function.Injective ((L : X →L[ℝ] Y) + K))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖x‖ ≤ C * ‖((L : X →L[ℝ] Y) + K) x‖) :
    ‖((compactPerturbationEquiv L K hK hinj).symm : Y →L[ℝ] X)‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC
    (norm_compactPerturbationEquiv_symm_apply_le L K hK hinj hbound)

end NLW
