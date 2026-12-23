module

public import NLW.Acoustic.ShiftedCommutedEstimate

import all NLW.Acoustic.ShiftedPeriodicEnergySpace

/-! # Commuted torus estimates with radial divergence sources

`ShiftedCommutedEstimate` proves the exact commuted equation for torus differences. Its
coefficient-difference term pairs first derivatives of the field with first derivatives of the test,
so in general it is not an `L²` source. As in Section 5.5, tangential and radial derivatives are
distinguished. For Theorem 3(i) this file proves:

* every form term is written as a *slot source*: an `L²` field in each jet slot
  tested against the corresponding slot of the test
  (`periodicEnergyForm_eq_inner_flux`). The coefficient-difference term is the
  slot source of the flux `periodicEnergyFlux`, bounded by the `L∞` size of the
  coefficient difference (`norm_periodicEnergyFlux_le`);
* the commuted equation becomes an equation with a slot source
  (`periodicEnergyForm_translate_sub_slot`), and translations of slot sources
  are slot sources of translated fields;
* in the tangential test slots the unperturbed operator commutes exactly with
  torus translations. When the coefficients of these test columns are torus
  invariant, the commutator has no tangential part, so the commuted source
  stays of the form `L²` value source plus radial derivative of an `L²` field;
* the single analytic hypothesis is the paired inequality for such radial
  divergence sources. From it the commuted estimate follows at every
  tangential order (`norm_periodicEnergyIteratedDifference_cons_le_of_radial`).

The identification of the energy-space tangential differences with weak
derivatives on the Euclidean charts of `ShiftedNormalRegularity` is not
carried out here.
-/

public section

open Function MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

namespace NLW

section CommutedRadial

variable {I : Type*} [Fintype I] (d : I → (ℝ × ℝ) × Space) (R : ℝ)

local notation "V" => (periodicDirichletEnergy d R : Type _)
local notation "W" => PeriodicEnergySlots I R
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R)
local notation "S∞" => Lp ℝ ∞ (periodicEnergyMeasure R)

noncomputable section

local instance shiftedCommutedRadialInst1 : NormedAddCommGroup V := inferInstance
local instance shiftedCommutedRadialInst2 : NormedSpace ℝ V := inferInstance
local instance shiftedCommutedRadialInst3 : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance shiftedCommutedRadialInst4 : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance

/-- The test functional of a slot source: the `none` slot is tested against
the field and each `some j` slot against the `j`-th first derivative. -/
@[expose] def periodicEnergySlotSource (s : W) : V →L[ℝ] ℝ :=
  (innerSL ℝ s).comp (periodicDirichletEnergy d R).subtypeL

theorem periodicEnergySlotSource_apply (s : W) (v : V) :
    periodicEnergySlotSource d R s v = inner ℝ s v.val := rfl

theorem norm_periodicEnergySlotSource_le (s : W) : ‖periodicEnergySlotSource d R s‖ ≤ ‖s‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg s) fun v ↦ ?_
  rw [periodicEnergySlotSource_apply]
  exact norm_inner_le_norm _ _

/-- The flux of a coefficient array applied to a jet: its `j`-th slot is
`∑ i, D i j * x i`. -/
@[expose] def periodicEnergyFlux (D : PeriodicEnergyCoefficients I R) (x : W) : W :=
  WithLp.toLp 2 fun j ↦ ∑ i,
    (ContinuousLinearMap.mul ℝ ℝ).holderL (periodicEnergyMeasure R) ∞ 2 2 (D i j) (x i)

theorem periodicEnergyFormEntry_eq_inner (i j : Option I) (a : S∞) (u v : V) :
    periodicEnergyFormEntry d R i j a u v = inner ℝ
      ((ContinuousLinearMap.mul ℝ ℝ).holderL (periodicEnergyMeasure R) ∞ 2 2 a (u.val i))
        (v.val j) := by
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing (periodicEnergyMeasure R) 2 2
    ((ContinuousLinearMap.mul ℝ ℝ).holder 2 a (u.val i)) (v.val j) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.mul_apply',
    RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

/-- Every form term is the slot source of the flux of the field (Section 5.5). -/
theorem periodicEnergyForm_eq_inner_flux (D : PeriodicEnergyCoefficients I R) (u v : V) :
    periodicEnergyForm d R D u v = inner ℝ (periodicEnergyFlux R D u.val) v.val := by
  simp only [periodicEnergyForm, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, periodicEnergyFormEntry_eq_inner]
  rw [PiLp.inner_apply]
  simp only [periodicEnergyFlux, PiLp.toLp_apply, sum_inner]
  exact Finset.sum_comm

theorem periodicEnergyFlux_apply_of_column (D : PeriodicEnergyCoefficients I R) (x : W)
    (j : Option I) (h : ∀ i, D i j = 0) : periodicEnergyFlux R D x j = 0 := by
  simp only [periodicEnergyFlux, PiLp.toLp_apply, h, map_zero]
  exact Finset.sum_eq_zero fun _ _ ↦ rfl

theorem norm_periodicEnergyFlux_apply_le (D : PeriodicEnergyCoefficients I R) (x : W)
    (j : Option I) : ‖periodicEnergyFlux R D x j‖ ≤ (∑ i, ‖D i j‖) * ‖x‖ := by
  simp only [periodicEnergyFlux, PiLp.toLp_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [ContinuousLinearMap.holderL_apply_apply]
  refine ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (D i j) (x i)).trans ?_
  have h1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have h2 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  calc ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖D i j‖ * ‖x i‖ ≤ 1 * ‖D i j‖ * ‖x‖ := by gcongr
    _ = ‖D i j‖ * ‖x‖ := by ring

/-- The flux is bounded by the total `L∞` size of the coefficient array. -/
theorem norm_periodicEnergyFlux_le (D : PeriodicEnergyCoefficients I R) (x : W) :
    ‖periodicEnergyFlux R D x‖ ≤ (∑ j, ∑ i, ‖D i j‖) * ‖x‖ := by
  have h0 : ∀ j ∈ (Finset.univ : Finset (Option I)), 0 ≤ (∑ i, ‖D i j‖) * ‖x‖ :=
    fun j _ ↦ by positivity
  have hsq : ‖periodicEnergyFlux R D x‖ ^ 2 ≤ ((∑ j, ∑ i, ‖D i j‖) * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (Finset.sum_sq_le_sq_sum_of_nonneg h0)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_periodicEnergyFlux_apply_le R D x j) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Commuting a slot source with a torus translation translates the slot field. -/
theorem periodicEnergySlotSource_comp_translateInv (θ : OuterTorus) (s : W) :
    (periodicEnergySlotSource d R s).comp (periodicDirichletTranslateInvCLM d R θ) =
      periodicEnergySlotSource d R (periodicEnergySlotTranslate R θ s) := by
  ext v
  change inner ℝ s (periodicEnergySlotTranslate R (-θ) v.val) =
    inner ℝ (periodicEnergySlotTranslate R θ s) v.val
  conv_rhs => rw [← slotTranslate_neg R (-θ) v.val, neg_neg]
  exact ((periodicEnergySlotTranslate R θ).inner_map_map _ _).symm

/-- Commuted equation with slot sources (Section 5.5): the torus difference solves the problem whose
source is the translated slot source difference plus the flux of the coefficient difference applied
to the translated field. -/
theorem periodicEnergyForm_translate_sub_slot (A : PeriodicEnergyCoefficients I R)
    (θ : OuterTorus) {u : V} {s : W}
    (hu : periodicEnergyForm d R A u = periodicEnergySlotSource d R s) :
    periodicEnergyForm d R A (periodicDirichletTranslate d R θ u - u) =
      periodicEnergySlotSource d R (periodicEnergySlotTranslate R θ s - s +
        periodicEnergyFlux R (A - periodicEnergyCoefficientTranslate R θ A)
          (periodicDirichletTranslate d R θ u).val) := by
  rw [periodicEnergyForm_translate_sub d R A θ hu, periodicEnergySlotSource_comp_translateInv]
  ext v
  change periodicEnergySlotSource d R _ v - periodicEnergySlotSource d R s v +
    periodicEnergyForm d R _ _ v = _
  simp only [periodicEnergySlotSource_apply, periodicEnergyForm_eq_inner_flux, inner_add_left,
    inner_sub_left]

/-- Radial form of the commuted source: if the slot source vanishes in the
tangential slots `T` and the coefficients of the tangential test columns are
invariant under the shift, the commuted source vanishes in the slots `T`. -/
theorem periodicEnergyCommuted_tangential_eq_zero (A : PeriodicEnergyCoefficients I R)
    (θ : OuterTorus) {T : Set I}
    (hA : ∀ i, ∀ j ∈ T, periodicEnergyCoefficientTranslate R θ A i (some j) = A i (some j))
    {s : W} (hs : ∀ j ∈ T, s (some j) = 0) (x : W) :
    ∀ j ∈ T, (periodicEnergySlotTranslate R θ s - s +
      periodicEnergyFlux R (A - periodicEnergyCoefficientTranslate R θ A) x) (some j) = 0 := by
  intro j hj
  have h1 : periodicEnergyFlux R (A - periodicEnergyCoefficientTranslate R θ A) x (some j) = 0 :=
    periodicEnergyFlux_apply_of_column R _ x _ fun i ↦ by
      simp only [Pi.sub_apply, hA i j hj, sub_self]
  have h2 : periodicEnergySlotTranslate R θ s (some j) = 0 := by
    change Lp.compMeasurePreserving _ (measurePreserving_periodicEnergyShift R θ)
      (s (some j)) = 0
    rw [hs j hj]
    exact map_zero _
  rw [PiLp.add_apply, PiLp.sub_apply, h1, h2, hs j hj, sub_zero, add_zero]

/-- **Commuted estimate with radial divergence sources** (Section 5.5; Theorem 3(i)). The hypothesis
`h0` is the paired inequality for sources consisting of an `L²` value source and radial derivatives
of `L²` fields (slots outside `T`). With tangential test columns invariant under the shift, one
torus difference of the solution is bounded by the source difference and the coefficient difference.
-/
theorem norm_periodicDirichletTranslate_sub_le_of_radial (A : PeriodicEnergyCoefficients I R)
    (θ : OuterTorus) {T : Set I} {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ (w : V) (s : W), (∀ j ∈ T, s (some j) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R s → ‖w‖ ≤ C * ‖s‖)
    (hA : ∀ i, ∀ j ∈ T, periodicEnergyCoefficientTranslate R θ A i (some j) = A i (some j))
    {u : V} {s : W} (hs : ∀ j ∈ T, s (some j) = 0)
    (hu : periodicEnergyForm d R A u = periodicEnergySlotSource d R s) :
    ‖periodicDirichletTranslate d R θ u - u‖ ≤
      C * (‖periodicEnergySlotTranslate R θ s - s‖ +
        (∑ j, ∑ i, ‖(A - periodicEnergyCoefficientTranslate R θ A) i j‖) * ‖u‖) := by
  refine (h0 _ _ (periodicEnergyCommuted_tangential_eq_zero R A θ hA hs _)
    (periodicEnergyForm_translate_sub_slot d R A θ hu)).trans ?_
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) hC
  refine (norm_periodicEnergyFlux_le R _ _).trans (le_of_eq ?_)
  congr 1
  exact (periodicDirichletTranslate d R θ).norm_map u

/-- The recursively commuted slot source of an iterated torus difference. -/
@[expose] def periodicEnergyCommutedSlotSource (A : PeriodicEnergyCoefficients I R) (u : V)
    (s : W) : List OuterTorus → W
  | [] => s
  | θ :: θs => periodicEnergySlotTranslate R θ (periodicEnergyCommutedSlotSource A u s θs) -
      periodicEnergyCommutedSlotSource A u s θs +
        periodicEnergyFlux R (A - periodicEnergyCoefficientTranslate R θ A)
          (periodicDirichletTranslate d R θ (periodicEnergyIteratedDifference d R u θs)).val

/-- Commuted equation at every tangential order with slot sources. -/
theorem periodicEnergyForm_iteratedDifference_slot (A : PeriodicEnergyCoefficients I R)
    {u : V} {s : W} (hu : periodicEnergyForm d R A u = periodicEnergySlotSource d R s)
    (θs : List OuterTorus) :
    periodicEnergyForm d R A (periodicEnergyIteratedDifference d R u θs) =
      periodicEnergySlotSource d R (periodicEnergyCommutedSlotSource d R A u s θs) := by
  induction θs with
  | nil => exact hu
  | cons θ θs ih => exact periodicEnergyForm_translate_sub_slot d R A θ ih

/-- At every tangential order the commuted source has no tangential slots. -/
theorem periodicEnergyCommutedSlotSource_tangential_eq_zero (A : PeriodicEnergyCoefficients I R)
    {T : Set I} (u : V) {s : W} (hs : ∀ j ∈ T, s (some j) = 0) (θs : List OuterTorus)
    (hA : ∀ θ ∈ θs, ∀ i, ∀ j ∈ T,
      periodicEnergyCoefficientTranslate R θ A i (some j) = A i (some j)) :
    ∀ j ∈ T, periodicEnergyCommutedSlotSource d R A u s θs (some j) = 0 := by
  induction θs with
  | nil => exact hs
  | cons θ θs ih =>
    exact periodicEnergyCommuted_tangential_eq_zero R A θ (hA θ (List.mem_cons_self ..))
      (ih fun θ' h ↦ hA θ' (List.mem_cons_of_mem _ h)) _

/-- **Commuted estimate at every tangential order** (Section 5.5; Theorem 3(i)). From the single
paired inequality `h0` for radial divergence sources, each further torus difference is bounded by
the difference of the commuted slot source and the coefficient difference times the lower
difference. -/
theorem norm_periodicEnergyIteratedDifference_cons_le_of_radial
    (A : PeriodicEnergyCoefficients I R) {T : Set I} {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ (w : V) (s : W), (∀ j ∈ T, s (some j) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R s → ‖w‖ ≤ C * ‖s‖)
    {u : V} {s : W} (hs : ∀ j ∈ T, s (some j) = 0)
    (hu : periodicEnergyForm d R A u = periodicEnergySlotSource d R s)
    (θ : OuterTorus) (θs : List OuterTorus)
    (hA : ∀ θ' ∈ θ :: θs, ∀ i, ∀ j ∈ T,
      periodicEnergyCoefficientTranslate R θ' A i (some j) = A i (some j)) :
    ‖periodicEnergyIteratedDifference d R u (θ :: θs)‖ ≤
      C * (‖periodicEnergySlotTranslate R θ (periodicEnergyCommutedSlotSource d R A u s θs) -
          periodicEnergyCommutedSlotSource d R A u s θs‖ +
        (∑ j, ∑ i, ‖(A - periodicEnergyCoefficientTranslate R θ A) i j‖) *
          ‖periodicEnergyIteratedDifference d R u θs‖) :=
  norm_periodicDirichletTranslate_sub_le_of_radial d R A θ hC h0 (hA θ (List.mem_cons_self ..))
    (periodicEnergyCommutedSlotSource_tangential_eq_zero d R A u hs θs
      fun θ' h ↦ hA θ' (List.mem_cons_of_mem _ h))
    (periodicEnergyForm_iteratedDifference_slot d R A hu θs)

/-- The paired inequality for radial divergence sources follows from a
stability estimate in the dual norm, so the hypothesis `h0` above is no
stronger than the order-zero input of `ShiftedCommutedEstimate`. -/
theorem radialPaired_of_dualStability (A : PeriodicEnergyCoefficients I R) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : V, ‖w‖ ≤ C * ‖periodicEnergyForm d R A w‖) (T : Set I) :
    ∀ (w : V) (s : W), (∀ j ∈ T, s (some j) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R s → ‖w‖ ≤ C * ‖s‖ := by
  intro w s _ hw
  refine (h w).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [hw]
  exact norm_periodicEnergySlotSource_le d R s

/-- An `L²` source tested against the value is the slot source concentrated
in the `none` slot. -/
theorem periodicEnergySlotSource_single [DecidableEq I] (f : S₂) :
    periodicEnergySlotSource d R (PiLp.single 2 (none : Option I) f) =
      periodicEnergySourceTest d R f := by
  ext v
  change inner ℝ (PiLp.single 2 (none : Option I) f) v.val = inner ℝ f (v.val none)
  rw [PiLp.inner_apply, Fintype.sum_eq_single none (fun j hj ↦ by
    rw [PiLp.single_eq_of_ne 2 hj, inner_zero_left]), PiLp.single_eq_same]

theorem periodicEnergySlotTranslate_single [DecidableEq I] (θ : OuterTorus) (f : S₂) :
    periodicEnergySlotTranslate R θ (PiLp.single 2 (none : Option I) f) -
        PiLp.single 2 none f =
      PiLp.single 2 none (periodicEnergySourceTranslate R θ f - f) := by
  apply PiLp.ext
  intro j
  rw [PiLp.sub_apply]
  change Lp.compMeasurePreserving _ (measurePreserving_periodicEnergyShift R θ)
    ((PiLp.single 2 (none : Option I) f : W) j) - (PiLp.single 2 (none : Option I) f : W) j = _
  cases j with
  | none =>
    rw [PiLp.single_eq_same, PiLp.single_eq_same]
    rfl
  | some j =>
    rw [PiLp.single_eq_of_ne 2 (Option.some_ne_none j), PiLp.single_eq_of_ne 2
      (Option.some_ne_none j), map_zero, sub_zero]

/-- **First tangential order with an `L²` source** (Section 5.5, Theorem 3(i)): from the radial
paired inequality, one torus difference of the weak solution is bounded by the source difference and
the coefficient difference, provided the tangential test columns are invariant under the shift. -/
theorem norm_periodicDirichletTranslate_sub_le_of_radial_source [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : OuterTorus) {T : Set I} {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ (w : V) (s : W), (∀ j ∈ T, s (some j) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R s → ‖w‖ ≤ C * ‖s‖)
    (hA : ∀ i, ∀ j ∈ T, periodicEnergyCoefficientTranslate R θ A i (some j) = A i (some j))
    {u : V} {f : S₂} (hu : periodicEnergyForm d R A u = periodicEnergySourceTest d R f) :
    ‖periodicDirichletTranslate d R θ u - u‖ ≤
      C * (‖periodicEnergySourceTranslate R θ f - f‖ +
        (∑ j, ∑ i, ‖(A - periodicEnergyCoefficientTranslate R θ A) i j‖) * ‖u‖) := by
  have hs : ∀ j ∈ T, (PiLp.single 2 (none : Option I) f) (some j) = 0 :=
    fun j _ ↦ PiLp.single_eq_of_ne (β := fun _ : Option I ↦ S₂) 2 (Option.some_ne_none j) f
  have h := norm_periodicDirichletTranslate_sub_le_of_radial d R A θ hC h0 hA hs
    (hu.trans (periodicEnergySlotSource_single d R f).symm)
  rwa [periodicEnergySlotTranslate_single, PiLp.norm_single] at h

end

end CommutedRadial

end NLW
