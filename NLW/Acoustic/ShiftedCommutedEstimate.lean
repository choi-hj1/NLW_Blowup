module

public import NLW.Acoustic.ShiftedPeriodicEnergySpace

import all NLW.Acoustic.ShiftedPeriodicEnergySpace

/-! # Commuted torus estimates on the periodic energy space

Section 5.5 and Theorem 3(i). The shifted problem is differentiated here only along the torus
directions, because these preserve the Dirichlet condition. On the energy space of
`ShiftedPeriodicEnergySpace` the torus translations are linear isometric automorphisms
(`periodicDirichletTranslate`), and the form is translation covariant
(`periodicEnergyForm_translate`). This file proves:

* the exact commuted equation for a torus difference
  (`periodicEnergyForm_translate_sub`): the difference `τ u - u` solves the
  same problem with the translated source minus the source, plus the form of
  the *coefficient difference* applied to `τ u`;
* the corresponding difference estimate from an order-zero stability estimate
  (`norm_periodicDirichletTranslate_sub_le`), with constants depending only on
  the stability constant, the norm of the form map and the coefficient
  differences;
* the specialization to `L²` sources and the Lipschitz (difference-quotient)
  form along an angle line;
* the iterated version for an arbitrary word of torus shifts, with the
  recursively commuted functional (`periodicEnergyForm_iteratedDifference`,
  `norm_periodicEnergyIteratedDifference_cons_le`).

The order-zero input here is a stability estimate in the dual norm of the
energy space. The coefficient-difference term pairs first derivatives of the
field with first derivatives of the test, so it is in general not an `L²`
source; an `L²`-source paired inequality alone does not control it.
-/

public section

open Function MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

namespace NLW

section Commuted

variable {I : Type*} [Fintype I] (d : I → (ℝ × ℝ) × Space) (R : ℝ)

local notation "V" => (periodicDirichletEnergy d R : Type _)
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R)

noncomputable section

local instance shiftedCommutedEstimateInst1 : NormedAddCommGroup V := inferInstance
local instance shiftedCommutedEstimateInst2 : NormedSpace ℝ V := inferInstance
local instance shiftedCommutedEstimateInst3 : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance shiftedCommutedEstimateInst4 : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance shiftedCommutedEstimateInst5 : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  inferInstance
local instance shiftedCommutedEstimateInst6 : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  inferInstance

/-- The inverse torus translation as a continuous linear map on the energy space. -/
@[expose] def periodicDirichletTranslateInvCLM (θ : OuterTorus) : V →L[ℝ] V :=
  (periodicDirichletTranslate d R θ).symm.toLinearIsometry.toContinuousLinearMap

theorem periodicDirichletTranslateInvCLM_apply (θ : OuterTorus) (v : V) :
    periodicDirichletTranslateInvCLM d R θ v = (periodicDirichletTranslate d R θ).symm v := rfl

/-- Commuted equation for one torus difference (Section 5.5, tangential slots). -/
theorem periodicEnergyForm_translate_sub (A : PeriodicEnergyCoefficients I R)
    (θ : OuterTorus) {u : V} {ℓ : V →L[ℝ] ℝ} (hu : periodicEnergyForm d R A u = ℓ) :
    periodicEnergyForm d R A (periodicDirichletTranslate d R θ u - u) =
      ℓ.comp (periodicDirichletTranslateInvCLM d R θ) - ℓ +
        periodicEnergyForm d R (A - periodicEnergyCoefficientTranslate R θ A)
          (periodicDirichletTranslate d R θ u) := by
  ext v
  have h1 := periodicEnergyForm_translate d R θ A u ((periodicDirichletTranslate d R θ).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply, hu] at h1
  simp only [map_sub, hu]
  change periodicEnergyForm d R A (periodicDirichletTranslate d R θ u) v - ℓ v =
    ℓ ((periodicDirichletTranslate d R θ).symm v) - ℓ v +
      (periodicEnergyForm d R A (periodicDirichletTranslate d R θ u) v -
        periodicEnergyForm d R (periodicEnergyCoefficientTranslate R θ A)
          (periodicDirichletTranslate d R θ u) v)
  rw [h1]
  ring

/-- Section 5.5, one tangential difference: from the order-zero stability estimate `h0`, the torus
difference of a weak solution is bounded by the difference of the source functional and the
coefficient difference. -/
theorem norm_periodicDirichletTranslate_sub_le (A : PeriodicEnergyCoefficients I R)
    (θ : OuterTorus) {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ w : V, ‖w‖ ≤ C * ‖periodicEnergyForm d R A w‖)
    {u : V} {ℓ : V →L[ℝ] ℝ} (hu : periodicEnergyForm d R A u = ℓ) :
    ‖periodicDirichletTranslate d R θ u - u‖ ≤
      C * (‖ℓ.comp (periodicDirichletTranslateInvCLM d R θ) - ℓ‖ +
        ‖periodicEnergyForm d R‖ * ‖A - periodicEnergyCoefficientTranslate R θ A‖ * ‖u‖) := by
  refine (h0 _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [periodicEnergyForm_translate_sub d R A θ hu]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine ((periodicEnergyForm d R (A - periodicEnergyCoefficientTranslate R θ A)).le_opNorm
    _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right ((periodicEnergyForm d R).le_opNorm _) (norm_nonneg _)

theorem norm_periodicEnergySourceTest_le (g : S₂) :
    ‖periodicEnergySourceTest d R g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun v ↦ ?_
  change ‖inner ℝ g (v.val none)‖ ≤ ‖g‖ * ‖v‖
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg g))
  exact PiLp.norm_apply_le v.val none

/-- The commuted source functional of an `L²` source is the test of the
translated source difference. -/
theorem norm_periodicEnergySourceTest_comp_sub_le (θ : OuterTorus) (f : S₂) :
    ‖(periodicEnergySourceTest d R f).comp (periodicDirichletTranslateInvCLM d R θ) -
        periodicEnergySourceTest d R f‖ ≤ ‖periodicEnergySourceTranslate R θ f - f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have h := periodicEnergySourceTest_translate d R θ f ((periodicDirichletTranslate d R θ).symm w)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  have e : ((periodicEnergySourceTest d R f).comp (periodicDirichletTranslateInvCLM d R θ) -
      periodicEnergySourceTest d R f) w =
        periodicEnergySourceTest d R (periodicEnergySourceTranslate R θ f - f) w := by
    change periodicEnergySourceTest d R f ((periodicDirichletTranslate d R θ).symm w) -
      periodicEnergySourceTest d R f w = _
    rw [← h]
    change inner ℝ (periodicEnergySourceTranslate R θ f) (w.val none) -
      inner ℝ f (w.val none) = inner ℝ (periodicEnergySourceTranslate R θ f - f) (w.val none)
    rw [inner_sub_left]
  rw [e]
  exact ((periodicEnergySourceTest d R _).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (norm_periodicEnergySourceTest_le d R _) (norm_nonneg _))

/-- Section 5.5 with an `L²` source: one torus difference of the weak solution is bounded by the
source difference and the coefficient difference. -/
theorem norm_periodicDirichletTranslate_sub_le_of_source (A : PeriodicEnergyCoefficients I R)
    (θ : OuterTorus) {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ w : V, ‖w‖ ≤ C * ‖periodicEnergyForm d R A w‖)
    {u : V} {f : S₂} (hu : ∀ v, periodicEnergyForm d R A u v = periodicEnergySourceTest d R f v) :
    ‖periodicDirichletTranslate d R θ u - u‖ ≤
      C * (‖periodicEnergySourceTranslate R θ f - f‖ +
        ‖periodicEnergyForm d R‖ * ‖A - periodicEnergyCoefficientTranslate R θ A‖ * ‖u‖) := by
  have hu' : periodicEnergyForm d R A u = periodicEnergySourceTest d R f :=
    ContinuousLinearMap.ext hu
  refine (norm_periodicDirichletTranslate_sub_le d R A θ hC h0 hu').trans ?_
  gcongr
  exact norm_periodicEnergySourceTest_comp_sub_le d R θ f

/-- Section 5.5, first tangential derivative in difference-quotient form (used for Theorem 3(i)).
This bounds a single increment at one fixed `η`: the hypotheses `hf` and `hA` (source and
coefficient increment bounds) are assumed at that same `η`, and the constant `C * (Lf + ‖form‖ * LA
* ‖u‖)` depends on `C`, `Lf`, `LA` and on `‖u‖`. It is not a Lipschitz bound for the whole angle
orbit unless `hf` and `hA` hold for all `η` with the same `Lf` and `LA`. -/
theorem norm_periodicDirichletAngleTranslate_sub_le (A : PeriodicEnergyCoefficients I R)
    (η : ℝ × ℝ) {C Lf LA : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ w : V, ‖w‖ ≤ C * ‖periodicEnergyForm d R A w‖)
    {u : V} {f : S₂} (hu : ∀ v, periodicEnergyForm d R A u v = periodicEnergySourceTest d R f v)
    (hf : ‖periodicEnergySourceTranslate R (periodicEnergyCover (η, 0)).1 f - f‖ ≤ Lf * ‖η‖)
    (hA : ‖A - periodicEnergyCoefficientTranslate R (periodicEnergyCover (η, 0)).1 A‖ ≤
      LA * ‖η‖) :
    ‖periodicDirichletAngleTranslate d R η u - u‖ ≤
      C * (Lf + ‖periodicEnergyForm d R‖ * LA * ‖u‖) * ‖η‖ := by
  refine (norm_periodicDirichletTranslate_sub_le_of_source d R A _ hC h0 hu).trans ?_
  have hF : 0 ≤ ‖periodicEnergyForm d R‖ := norm_nonneg _
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
  have h2 : ‖periodicEnergyForm d R‖ *
      ‖A - periodicEnergyCoefficientTranslate R (periodicEnergyCover (η, 0)).1 A‖ * ‖u‖ ≤
        ‖periodicEnergyForm d R‖ * (LA * ‖η‖) * ‖u‖ := by gcongr
  calc C * (‖periodicEnergySourceTranslate R (periodicEnergyCover (η, 0)).1 f - f‖ +
        ‖periodicEnergyForm d R‖ *
          ‖A - periodicEnergyCoefficientTranslate R (periodicEnergyCover (η, 0)).1 A‖ * ‖u‖)
      ≤ C * (Lf * ‖η‖ + ‖periodicEnergyForm d R‖ * (LA * ‖η‖) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hf h2) hC
    _ = C * (Lf + ‖periodicEnergyForm d R‖ * LA * ‖u‖) * ‖η‖ := by ring

/-- Iterated torus difference along a word of shifts, innermost shift last. -/
@[expose] def periodicEnergyIteratedDifference (u : V) : List OuterTorus → V
  | [] => u
  | θ :: θs => periodicDirichletTranslate d R θ (periodicEnergyIteratedDifference u θs) -
      periodicEnergyIteratedDifference u θs

/-- The recursively commuted source functional of an iterated torus
difference. Each step adds the translated-minus-original source and the form
of the coefficient difference applied to the translated lower difference. -/
@[expose] def periodicEnergyCommutedSource (A : PeriodicEnergyCoefficients I R) (u : V)
    (ℓ : V →L[ℝ] ℝ) : List OuterTorus → V →L[ℝ] ℝ
  | [] => ℓ
  | θ :: θs => (periodicEnergyCommutedSource A u ℓ θs).comp
      (periodicDirichletTranslateInvCLM d R θ) - periodicEnergyCommutedSource A u ℓ θs +
        periodicEnergyForm d R (A - periodicEnergyCoefficientTranslate R θ A)
          (periodicDirichletTranslate d R θ (periodicEnergyIteratedDifference d R u θs))

/-- Commuted equation at every order (Section 5.5, induction over tangential words): the iterated
torus difference of a weak solution solves the problem with the recursively commuted source. -/
theorem periodicEnergyForm_iteratedDifference (A : PeriodicEnergyCoefficients I R)
    {u : V} {ℓ : V →L[ℝ] ℝ} (hu : periodicEnergyForm d R A u = ℓ) (θs : List OuterTorus) :
    periodicEnergyForm d R A (periodicEnergyIteratedDifference d R u θs) =
      periodicEnergyCommutedSource d R A u ℓ θs := by
  induction θs with
  | nil => exact hu
  | cons θ θs ih => exact periodicEnergyForm_translate_sub d R A θ ih

/-- Section 5.5, commuted estimate at order `k + 1` (with (5.40) at order zero, for Theorem 3(i)):
each further torus difference is controlled, through the order-zero stability constant only, by the
difference of the commuted source and the coefficient difference times the lower-order difference.
-/
theorem norm_periodicEnergyIteratedDifference_cons_le (A : PeriodicEnergyCoefficients I R)
    {C : ℝ} (hC : 0 ≤ C) (h0 : ∀ w : V, ‖w‖ ≤ C * ‖periodicEnergyForm d R A w‖)
    {u : V} {ℓ : V →L[ℝ] ℝ} (hu : periodicEnergyForm d R A u = ℓ)
    (θ : OuterTorus) (θs : List OuterTorus) :
    ‖periodicEnergyIteratedDifference d R u (θ :: θs)‖ ≤
      C * (‖(periodicEnergyCommutedSource d R A u ℓ θs).comp
          (periodicDirichletTranslateInvCLM d R θ) - periodicEnergyCommutedSource d R A u ℓ θs‖ +
        ‖periodicEnergyForm d R‖ * ‖A - periodicEnergyCoefficientTranslate R θ A‖ *
          ‖periodicEnergyIteratedDifference d R u θs‖) :=
  norm_periodicDirichletTranslate_sub_le d R A θ hC h0
    (periodicEnergyForm_iteratedDifference d R A hu θs)

end

end Commuted

end NLW
