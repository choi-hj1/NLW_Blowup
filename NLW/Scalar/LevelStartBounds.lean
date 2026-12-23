module

public import NLW.Scalar.LevelCutoffConsistency
public import NLW.Scalar.LevelDelay
public import NLW.Scalar.AdjointVariableCoercivity

import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelTimeCutoff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Gap transitions and strict lower endpoints for weighted level tests -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

/-- Left edge of the transition at a scheduled metric-frequency gap. -/
@[expose] def levelTransitionLo (K width : ℕ → ℝ) (i : ℕ) : ℝ :=
  K i - min (width i / 2) (K i / 4)

/-- Right edge of the transition at a scheduled metric-frequency gap. -/
@[expose] def levelTransitionHi (K width : ℕ → ℝ) (i : ℕ) : ℝ :=
  K i + min (width i / 2) (K i / 4)

/-- The closed transition lies strictly inside the certified gap and the
metric range used to compare with the ordinary Fourier annulus. -/
theorem levelTransition_bounds {K width : ℕ → ℝ} {i : ℕ}
    (hK : 0 < K i) (hw : 0 < width i) :
    K i / 2 < levelTransitionLo K width i ∧
    levelTransitionLo K width i < K i ∧
    K i < levelTransitionHi K width i ∧ levelTransitionHi K width i < 2 * K i ∧
    Icc (levelTransitionLo K width i) (levelTransitionHi K width i) ⊆
      Ioo (K i - 4 * width i) (K i + 4 * width i) := by
  have hp : 0 < min (width i / 2) (K i / 4) :=
    lt_min (half_pos hw) (div_pos hK (by norm_num))
  have hK' := min_le_right (width i / 2) (K i / 4)
  have hw' := min_le_left (width i / 2) (K i / 4)
  unfold levelTransitionLo levelTransitionHi
  refine ⟨by linarith only [hK, hK'], by linarith only [hp],
    by linarith only [hp], by linarith only [hK, hK'], ?_⟩
  intro k hk
  exact ⟨by linarith only [hw, hw', hk.1], by linarith only [hw, hw', hk.2]⟩

/-- Each cutoff transition maps into its smaller ordinary Fourier annulus.
At level `i + 1` this applies to both indices `i` and `i + 1`. -/
theorem levelTransition_mem_annulus {K width : ℕ → ℝ} {Cb k l : ℝ} {i : ℕ}
    (hK : 1 ≤ K i) (hw : 0 < width i)
    (hcompare : K i / 2 < k → k < 2 * K i →
      10 * K i / Cb < l ∧ l < Cb * K i / 10)
    (hk : k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i)) :
    k ∈ Ioo (K i - 4 * width i) (K i + 4 * width i) ∧
      l ∈ Ioo (10 * K i / Cb) (Cb * K i / 10) := by
  obtain ⟨hlo, _, _, hhi, hgap⟩ := levelTransition_bounds (zero_lt_one.trans_le hK) hw
  exact ⟨hgap hk, hcompare (hlo.trans_le hk.1) (hk.2.trans_lt hhi)⟩

/-- The midpoint between the half-center and the start of the cutoff ramp. -/
@[expose] def levelEstimateStart (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  (A i / 2 + (A i - Real.sqrt (A i))) / 2

/-- The barycentric lower endpoint lies strictly between the half-center
and the cutoff ramp. -/
theorem levelEstimateStart_mem_Ioo {A : ℕ → ℝ} {i : ℕ} (hA : 4 < A i) :
    levelEstimateStart A i ∈ Ioo (A i / 2) (A i - Real.sqrt (A i)) := by
  have hp : 0 < A i / 2 := by linarith only [hA]
  have hs : Real.sqrt (A i) < A i / 2 := by
    apply (Real.sqrt_lt' hp).2
    nlinarith only [mul_pos hp (sub_pos.mpr hA)]
  unfold levelEstimateStart
  exact ⟨by linarith only [hs], by linarith only [hs]⟩

/-- The delay recursion places each earlier transition before the half-center
of the current level, with ten units of spare time. -/
theorem levelTransition_end_lt_halfCenter {A t : ℕ → ℝ}
    (hA : ∀ i, 4 < A i) (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 < A (i + 1) / 2) {k i : ℕ} (hki : k < i) :
    A k + t k + 10 < A i / 2 := by
  have hmono : Monotone A := (strictMono_nat_of_lt_succ fun j ↦ by
    linarith only [hgap j, ht j, hA (j + 1)]).monotone
  exact (hgap k).trans_le (div_le_div_of_nonneg_right
    (hmono (Nat.succ_le_of_lt hki)) (by norm_num))

/-- Smallness of the scale at the half-center persists on the whole half-line
used for the variable-shift estimate. -/
theorem sourceScheduleScale_lt_of_levelEstimateStart {A : ℕ → ℝ}
    {h δ η a : ℝ} {i : ℕ} (hh : 0 < h) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hA : 4 < A i) (hlog : Real.log (1 / η) < levelDelayLog h δ (A i / 2))
    (ha : levelEstimateStart A i ≤ a) : sourceScheduleScale h δ a < η := by
  have htime := (levelEstimateStart_mem_Ioo hA).1.le.trans ha
  have hL : levelDelayLog h δ (A i / 2) ≤ levelDelayLog h δ a := by
    rw [levelDelayLog_eq hh, levelDelayLog_eq hh]
    exact add_le_add (mul_le_mul_of_nonneg_left htime hδ) le_rfl
  have hHp : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
  have hs := hlog.trans_le hL
  rw [one_div, Real.log_inv, levelDelayLog, Real.log_inv, neg_lt_neg_iff] at hs
  exact (Real.log_lt_log_iff hHp hη).mp hs

/-- The last activation gives all of the curvature at level `i + 1` on
the half-line starting at the barycentric endpoint. -/
theorem deriv_deriv_smoothLevel_of_levelEstimateStart {A t : ℕ → ℝ} {γ ν a : ℝ}
    {i : ℕ} (hA : ∀ i, 4 < A i) (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 < A (i + 1) / 2)
    (ha : levelEstimateStart A i ≤ a) :
    deriv (deriv (smoothLevel γ ν A t (i + 1))) a =
      ν * deriv (deriv (levelActivation (t i))) (a - A i) := by
  rw [deriv_deriv_smoothLevel, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  intro k hk
  apply deriv_deriv_levelActivation_eq_zero (ht k)
  have hsep := levelTransition_end_lt_halfCenter hA ht hgap (Finset.mem_range.mp hk)
  have htime := (levelEstimateStart_mem_Ioo (hA i)).1.le.trans ha
  linarith only [hsep, htime]

/-- Fix smooth widths before choosing the centers, with any prescribed
positive bounds on the individual increment curvatures. -/
theorem exists_levelEstimate_widths (τ : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hτ : ∀ i, 0 < τ i) :
    ∃ t : ℕ → ℝ, (∀ i, 0 < t i) ∧ ∀ i x,
      (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ i := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_deriv_deriv_levelActivation_le
  have hν : 0 < δ / 32 := div_pos hδ (by norm_num)
  let t (i : ℕ) := (δ / 32) * C / τ i + 1
  have ht (i : ℕ) : 0 < t i := add_pos (div_pos (mul_pos hν hC) (hτ i)) zero_lt_one
  refine ⟨t, ht, fun i x ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (hbound (t i) x (ht i)) hν.le).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (ht i)]
  change _ < τ i * ((δ / 32) * C / τ i + 1)
  rw [mul_add, mul_div_cancel₀ _ (hτ i).ne', mul_one]
  exact lt_add_of_pos_right _ (hτ i)

private theorem transition_lo_nonneg {K width : ℕ → ℝ} {i : ℕ}
    (hK : 0 < K i) (hw : 0 < width i) : 0 ≤ levelTransitionLo K width i :=
  (half_pos hK).le.trans (levelTransition_bounds hK hw).1.le

private theorem transition_lo_lt_hi {K width : ℕ → ℝ} {i : ℕ}
    (hK : 0 < K i) (hw : 0 < width i) : levelTransitionLo K width i < levelTransitionHi K width i :=
  (levelTransition_bounds hK hw).2.1.trans (levelTransition_bounds hK hw).2.2.1

/-- The conjugated difference is a compact smooth test in the enlarged
ball. At positive levels its support lies strictly after the chosen endpoint. -/
theorem physicalLevelWeightedTest_transition_test
    {d R c γ ν : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {K width A t : ℕ → ℝ} {w : ST → ℝ}
    (hd : 0 < d) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hA : ∀ i, 4 < A i) (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 < A (i + 1) / 2)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) (j : ℕ) :
    let v := physicalLevelCutoffDifference d H g (levelTransitionLo K width)
      (levelTransitionHi K width) A j w
    let u := physicalLevelWeightedTest (smoothLevel γ ν A t j) v
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ T ×ˢ Metric.closedBall x₀ (R + d) ∧
      (∀ i, j = i + 1 → tsupport u ⊆ Prod.fst ⁻¹' Ioi (levelEstimateStart A i)) := by
  intro v u
  obtain ⟨hs, hcomp, hsup⟩ := physicalLevelWeightedTest_cutoffDifference_test
    hd hT hH hHp hg hc hEll (fun i ↦ transition_lo_nonneg (hK i) (hwid i))
    (fun i ↦ transition_lo_lt_hi (hK i) (hwid i)) (contDiff_smoothLevel γ ν A t j)
    hw hwc hws j
  refine ⟨hs, hcomp, hsup, ?_⟩
  intro i hji
  subst j
  have hgap' (k : ℕ) : A k + t k + 10 ≤ A (k + 1) - Real.sqrt (A (k + 1)) :=
    (hgap k).le.trans ((levelEstimateStart_mem_Ioo (hA (k + 1))).1.le.trans
      (levelEstimateStart_mem_Ioo (hA (k + 1))).2.le)
  have horder := monotone_smoothStageStart ht hgap' (Nat.le_succ i)
  have hpos (k : ℕ) : 0 < A k := by linarith only [hA k]
  exact (tsupport_physicalLevelWeightedTest_cutoffDifference_late d H
    (smoothLevel γ ν A t (i + 1)) g (levelTransitionLo K width)
    (levelTransitionHi K width) A i w (hpos i) (hpos (i + 1)) horder).trans
      (preimage_mono fun a ha ↦ (levelEstimateStart_mem_Ioo (hA i)).2.trans_le ha)

/-- The real physical test in the complex Cartesian coordinates of the scalar
adjoint estimates. -/
@[expose] def levelCoordinateTest (u : ST → ℝ) (x : CT) : ℂ :=
  (u (levelPhysicalCoordinates x) : ℂ)

private theorem levelCoordinateTest_support (u : ST → ℝ) :
    tsupport (levelCoordinateTest u) ⊆ levelPhysicalCoordinates ⁻¹' tsupport u := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage levelPhysicalCoordinates.continuous)
  intro x hx
  exact subset_tsupport _ (fun h ↦ hx (Complex.ofReal_eq_zero.mpr h))

/-- A real physical test gives an admissible scalar adjoint test on any
Cartesian spatial region containing its enlarged physical ball. -/
theorem isAdjointTest_levelCoordinateTest {u : ST → ℝ} {x₀ : Space} {R : ℝ}
    {T : Set ℝ} {U : Set (Fin 3 → ℝ)} (hT : T ⊆ Ioi (0 : ℝ))
    (hball : ∀ x : CT, (levelPhysicalCoordinates x).2 ∈ Metric.closedBall x₀ R → x.2 ∈ U)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ T ×ˢ Metric.closedBall x₀ R) :
    IsAdjointTest U (levelCoordinateTest u) := by
  have hcompact : HasCompactSupport (u ∘ levelPhysicalCoordinates) :=
    huc.comp_homeomorph levelPhysicalCoordinates.toHomeomorph
  refine ⟨Complex.ofRealCLM.contDiff.comp (hu.comp levelPhysicalCoordinates.contDiff),
    hcompact.of_isClosed_subset (isClosed_tsupport _) ?_, ?_⟩
  · apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    exact subset_tsupport _ (fun h ↦ hx (Complex.ofReal_eq_zero.mpr h))
  · intro x hx
    have hm := hus (levelCoordinateTest_support u hx)
    exact ⟨hT hm.1, hball x hm.2⟩

/-- On the earlier half-line the actual shift for level `i + 1` has the paper range and the required
derivative bound. -/
theorem levelEstimate_shift_bounds {A t : ℕ → ℝ} {b γ δ τ : ℝ} {i : ℕ}
    (hδ : 0 ≤ δ) (hA : ∀ i, 4 < A i) (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 < A (i + 1) / 2)
    (hcurv : ∀ x, (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ) :
    let shift := fun a ↦ b + deriv (smoothLevel γ (δ / 32) A t (i + 1)) a
    ContDiff ℝ 1 shift ∧
      (∀ a ≥ levelEstimateStart A i, shift a ∈ Icc (b + γ) (b + γ + (i + 1 : ℕ) * (δ / 32))) ∧
      ∀ a ≥ levelEstimateStart A i, |deriv shift a| ≤ τ := by
  intro shift
  have hν : 0 ≤ δ / 32 := div_nonneg hδ (by norm_num)
  refine ⟨(contDiff_const.add ((contDiff_infty_iff_deriv.mp
    (contDiff_smoothLevel γ (δ / 32) A t (i + 1))).2)).of_le (by simp), ?_, ?_⟩
  · intro a _
    obtain ⟨hl, hr⟩ := deriv_smoothLevel_mem_Icc hν A t (i + 1) a
    exact ⟨add_le_add le_rfl hl, (add_le_add le_rfl hr).trans_eq (add_assoc _ _ _).symm⟩
  · intro a ha
    change |deriv (b + deriv (smoothLevel γ (δ / 32) A t (i + 1)) ·) a| ≤ τ
    rw [deriv_const_add, deriv_deriv_smoothLevel_of_levelEstimateStart hA ht hgap ha,
      abs_mul, abs_of_nonneg hν]
    exact (hcurv (a - A i)).le

/-- The variable-shift estimate for the actual conjugated midpoint difference.
The frozen estimate is the scalar adjoint input on the full shift interval.
The width and center can be chosen after its positive thresholds are fixed. -/
theorem AdjointProfiles.level_succ_large_coercivity_of_constant
    {P : ℝ} (F : AdjointProfiles 3 P)
    {δ Ωε J b γ η C₀ : ℝ} {Ω : Fin 2 → ℝ}
    (U : Set (Fin 3 → ℝ)) (i : ℕ) (hδ : 0 < δ)
    (hF : F.EnergyBounds δ Ω Ωε J) (hη : 0 < η) (hC₀ : 0 < C₀)
    (frozen : ∀ h > 0, ∀ θ c,
      c ∈ Icc (b + γ) (b + γ + (i + 1 : ℕ) * (δ / 32)) → ∀ w : CT → ℂ,
      IsAdjointTest U w → (∀ x ∈ tsupport w, carrierScale h δ x.1 < η) →
      adjointLargeNorm (carrierScale h δ) w ≤
        C₀ * (scalarL2Norm (F.operator δ Ω Ωε h θ c w) +
          adjointLowNorm (carrierScale h δ) w)) :
    ∃ τ > (0 : ℝ), ∀ {h d R c : ℝ} {x₀ : Space} {T : Set ℝ}
      {K width A t : ℕ → ℝ} {w : ST → ℝ} (θ : Fin 2 → AddCircle P),
      0 < h → 0 < d → IsCompact T → T ⊆ Ioi 0 →
      (∀ x : CT, (levelPhysicalCoordinates x).2 ∈ Metric.closedBall x₀ (R + d) → x.2 ∈ U) →
      (∀ k, 0 < K k) → (∀ k, 0 < width k) → (∀ k, 4 < A k) → (∀ k, 0 < t k) →
      (∀ k, A k + t k + 10 < A (k + 1) / 2) →
      Real.log (1 / η) < levelDelayLog h δ (A i / 2) →
      (∀ x, (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ) →
      0 < c →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤
        ∑ k, ∑ l, F.b δ Ω Ωε h θ k l (levelPhysicalCoordinates.symm z) * ξ k * ξ l) →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R →
      let H := sourceScheduleScale h δ
      let g := fun k l ↦ F.b δ Ω Ωε h θ k l ∘ levelPhysicalCoordinates.symm
      let f := smoothLevel γ (δ / 32) A t (i + 1)
      let v := physicalLevelCutoffDifference d H g (levelTransitionLo K width)
        (levelTransitionHi K width) A (i + 1) w
      let u := levelCoordinateTest (physicalLevelWeightedTest f v)
      adjointLargeNorm H u ≤ 6 * C₀ *
        (scalarL2Norm (F.variableOperator δ Ω Ωε h θ (fun a ↦ b + deriv f a) u) +
          adjointLowNorm H u) := by
  obtain ⟨_, _, hτ, estimate⟩ := F.large_variable_coercivity_of_constant U hF hC₀ frozen
  refine ⟨_, hτ, ?_⟩
  intro h d R c x₀ T K width A t w θ hh hd hT hTime hball hK hwid hA ht hgap hlog hcurv
    hc hEll hw hwc hws H g f v u
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hg (k l : Fin 3) : ContDiff ℝ ∞ (g k l) :=
    (hF.smooth_metric h hh θ k l).comp levelPhysicalCoordinates.symm.contDiff
  obtain ⟨hu, huc, hus, hlate⟩ := physicalLevelWeightedTest_transition_test
    (γ := γ) (ν := δ / 32) hd hT hH hHp hg hc hEll hK hwid hA ht hgap hw hwc hws (i + 1)
  have htest : IsAdjointTest U u := isAdjointTest_levelCoordinateTest hTime hball hu huc hus
  have htail (x : CT) (hx : x ∈ tsupport u) : levelEstimateStart A i ≤ x.1 :=
    (show levelEstimateStart A i < x.1 from hlate i rfl (levelCoordinateTest_support _ hx)).le
  obtain ⟨hs, hsrange, hsderiv⟩ := levelEstimate_shift_bounds (b := b) (γ := γ)
    hδ.le hA ht hgap hcurv
  exact estimate h hh θ (levelEstimateStart A i) (fun a ↦ b + deriv f a)
    hs hsrange hsderiv u htest htail (fun x hx ↦
      sourceScheduleScale_lt_of_levelEstimateStart hh hδ.le hη (hA i) hlog (htail x hx))

/-- At level zero the shift is constant, so the basic adjoint estimate
applies directly to the conjugated difference with no late-time threshold. -/
theorem AdjointProfiles.level_zero_basic_coercivity
    {P : ℝ} (F : AdjointProfiles 3 P)
    {δ Ωε J b γ C h d R c : ℝ} {Ω : Fin 2 → ℝ} {θ : Fin 2 → AddCircle P}
    {U : Set (Fin 3 → ℝ)} {x₀ : Space} {T : Set ℝ} {K width A t : ℕ → ℝ}
    {w : ST → ℝ}
    (hF : F.EnergyBounds δ Ω Ωε J) (hh : 0 < h)
    (basic : ∀ u : CT → ℂ, IsAdjointTest U u →
      adjointBracketNorm u + adjointTruncatedTimeNorm (carrierScale h δ) u ≤
        C * scalarL2Norm (F.operator δ Ω Ωε h θ (b + γ) u))
    (hd : 0 < d) (hT : IsCompact T) (hTime : T ⊆ Ioi 0)
    (hball : ∀ x : CT, (levelPhysicalCoordinates x).2 ∈ Metric.closedBall x₀ (R + d) → x.2 ∈ U)
    (hK : ∀ k, 0 < K k) (hwid : ∀ k, 0 < width k) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤
      ∑ k, ∑ l, F.b δ Ω Ωε h θ k l (levelPhysicalCoordinates.symm z) * ξ k * ξ l)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) :
    let H := sourceScheduleScale h δ
    let g := fun k l ↦ F.b δ Ω Ωε h θ k l ∘ levelPhysicalCoordinates.symm
    let f := smoothLevel γ (δ / 32) A t 0
    let v := physicalLevelCutoffDifference d H g (levelTransitionLo K width)
      (levelTransitionHi K width) A 0 w
    let u := levelCoordinateTest (physicalLevelWeightedTest f v)
    adjointBracketNorm u + adjointTruncatedTimeNorm H u ≤
      C * scalarL2Norm (F.variableOperator δ Ω Ωε h θ (fun a ↦ b + deriv f a) u) := by
  intro H g f v u
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hg (k l : Fin 3) : ContDiff ℝ ∞ (g k l) :=
    (hF.smooth_metric h hh θ k l).comp levelPhysicalCoordinates.symm.contDiff
  obtain ⟨hu, huc, hus⟩ := physicalLevelWeightedTest_cutoffDifference_test
    hd hT hH hHp hg hc hEll (fun i ↦ transition_lo_nonneg (hK i) (hwid i))
    (fun i ↦ transition_lo_lt_hi (hK i) (hwid i)) (contDiff_smoothLevel γ (δ / 32) A t 0)
    hw hwc hws 0
  have hshift : (fun a ↦ b + deriv f a) = fun _ ↦ b + γ := by
    funext a
    simp only [f, deriv_smoothLevel, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
  rw [hshift, AdjointProfiles.variableOperator, scalarTimeShiftedOperator_const]
  exact basic u (isAdjointTest_levelCoordinateTest hTime hball hu huc hus)

/-- For the explicit gap transitions, conjugation preserves the physical
source and comparisons use the same Fourier pairs as the weighted inverse. -/
theorem physicalLevelTransition_conjugation_testPairs
    {d R c b γ δ a₀ : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ} {w : ST → ℝ}
    (hd : 0 < d) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i) (hδ : 0 ≤ δ)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) (j : ℕ) :
    let lo := levelTransitionLo K width
    let hi := levelTransitionHi K width
    let f := smoothLevel γ (δ / 32) A t j
    let v := physicalLevelCutoffDifference d H g lo hi A j w
    let u := physicalLevelWeightedTest f v
    let q := physicalLevelTestPairs H A (levelPhysicalCutoffKernels d H g lo hi) w
    let Q := fun z : ST ↦ Real.exp (-f z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2)
    let μ := sourceTailMeasure a₀
    physicalLevelVariableShiftOperator B g V b (deriv f) u =
      physicalLevelWeightedTest f (physicalLevelOperator B g V b v) ∧
      (∀ z : ST, Q z = WithLp.toLp 2
        (japaneseBracket z.2 • weightedLevelTestFourier u z,
          min 1 (H z.1 * japaneseBracket z.2) • weightedLevelTestFourier
            (physicalLevelWeightedTest f (physicalLevelTimeDerivative v)) z)) ∧
      lpNorm (fun z ↦ (Q z).fst) 2 μ + lpNorm (fun z ↦ (Q z).snd) 2 μ ≤
        (1 + (|γ| + j * (δ / 32))) *
          (lpNorm (fun z ↦ (physicalLevelCutoffPair H u z).fst) 2 μ +
            lpNorm (fun z ↦ (physicalLevelCutoffPair H u z).snd) 2 μ) :=
  physicalLevelCutoffDifference_conjugation_testPairs hd hT hH hHp hB hg hc hEll
    (fun i ↦ transition_lo_nonneg (hK i) (hwid i))
    (fun i ↦ transition_lo_lt_hi (hK i) (hwid i)) (div_nonneg hδ (by norm_num))
    hw hwc hws b a₀ j

/-- The recursive choice of the starting times (compare (9.5)) realizes the strict support slack and
the scale and curvature bounds at every positive level. -/
theorem exists_levelEstimate_delays (K D C η τ extra : ℕ → ℝ)
    {h δ γ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hC : ∀ i, 1 ≤ C i) (hη : ∀ i, 0 < η i) (hτ : ∀ i, 0 < τ i) :
    ∃ t A : ℕ → ℝ, (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧
      Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
      (∀ i, A i + t i + 10 < A (i + 1) / 2) ∧
      (∀ i, extra i < A i / 2 ∧ levelEstimateStart A i < A i - Real.sqrt (A i)) ∧
      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
        (max (Real.log (1 / η i)) (4 * Real.log (10 ^ 6 * C i))) <
          levelDelayLog h δ (A i / 2)) ∧
      (∀ i, C i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
      (∀ i x, (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ i) ∧
      ∀ i a, levelEstimateStart A i ≤ a →
        sourceScheduleScale h δ a < η i ∧
          |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i := by
  obtain ⟨t, ht, hcurv⟩ := exists_levelEstimate_widths τ hδ hτ
  obtain ⟨A, hA, hmono, _, hlim, hgap, _, hextra, hlog, hcost⟩ :=
    exists_level_delays K D C η t extra hh hδ hC ht
  refine ⟨t, A, ht, hA, hmono, hlim, hgap, fun i ↦ ⟨hextra i,
    (levelEstimateStart_mem_Ioo (hA i)).2⟩, hlog, hcost, hcurv, ?_⟩
  intro i a ha
  have hlogη := ((le_max_left (Real.log (1 / η i)) _).trans (le_max_right _ _)).trans_lt (hlog i)
  refine ⟨sourceScheduleScale_lt_of_levelEstimateStart hh hδ.le (hη i) (hA i) hlogη ha, ?_⟩
  rw [deriv_deriv_smoothLevel_of_levelEstimateStart hA ht hgap ha, abs_mul,
    abs_of_nonneg (div_nonneg hδ.le (by norm_num))]
  exact hcurv i (a - A i)

private theorem fderiv_level_ofReal {u : CT → ℝ} {x : CT}
    (hu : DifferentiableAt ℝ u x) (d : CT) :
    fderiv ℝ (Complex.ofRealCLM ∘ u) x d = Complex.ofRealCLM (fderiv ℝ u x d) := by
  rw [Complex.ofRealCLM.fderiv_comp_left hu, ContinuousLinearMap.comp_apply]

private theorem scalarTransport_level_ofReal {B : Fin 3 → CT → ℝ} {u : CT → ℝ}
    (hB : ∀ i, Differentiable ℝ (B i)) (hu : Differentiable ℝ u) :
    scalarTransport B (Complex.ofRealCLM ∘ u) =
      Complex.ofRealCLM ∘ scalarTransport B u := by
  funext x
  rw [scalarTransport_apply (fun i ↦ hB i x) (Complex.ofRealCLM.comp_differentiableAt (hu x))]
  simp only [Function.comp_apply, scalarTransport_apply (fun i ↦ hB i x) (hu x),
    map_add, map_sum, map_smul, fderiv_level_ofReal (hu x)]

private theorem scalarDivergence_level_ofReal {g : Fin 3 → Fin 3 → CT → ℝ} {u : CT → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hu : ContDiff ℝ ∞ u) :
    scalarDivergenceOperator g (Complex.ofRealCLM ∘ u) =
      Complex.ofRealCLM ∘ scalarDivergenceOperator g u := by
  let flux (i : Fin 3) := ∑ j, g i j • fun y ↦ fderiv ℝ u y (scalarSpatialDirection j)
  have hflux (i : Fin 3) (x : CT) : DifferentiableAt ℝ (flux i) x := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
    exact DifferentiableAt.sum fun j _ ↦
      ((hg i j).differentiable (by simp) x).smul
        ((hd.clm_apply (contDiff_const (c := scalarSpatialDirection j))).differentiable (by simp) x)
  have he (i : Fin 3) :
      (∑ j, g i j • fun y ↦ fderiv ℝ (Complex.ofRealCLM ∘ u) y (scalarSpatialDirection j)) =
        Complex.ofRealCLM ∘ flux i := by
    funext y
    simp only [flux, Function.comp_apply, Finset.sum_apply, Pi.smul_apply',
      map_sum, map_smul, fderiv_level_ofReal (hu.differentiable (by simp) y)]
  funext x
  simp only [scalarDivergenceOperator, Function.comp_apply, Pi.neg_apply,
    Finset.sum_apply, he, fderiv_level_ofReal (hflux _ x), map_neg, map_sum, flux]

/-- The Cartesian operator used in the variable-shift estimate on a
complexified test is the complexification of the physical shifted operator. -/
theorem scalarTimeShiftedOperator_levelCoordinateTest
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {q : ℝ → ℝ} {u : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hq : ContDiff ℝ ∞ q) (hu : ContDiff ℝ ∞ u) (b : ℝ) :
    scalarTimeShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i j ↦ g i j ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates)
      (fun a ↦ b + q a) (levelCoordinateTest u) =
    levelCoordinateTest (physicalLevelVariableShiftOperator B g V b q u) := by
  let e := levelPhysicalCoordinates
  let v := u ∘ e
  let B' := fun i ↦ B i ∘ e
  let g' := fun i j ↦ g i j ∘ e
  let c := fun x : CT ↦ b + q x.1
  let S (v : CT → ℝ) := scalarTransport B' v + c • v
  let S' (v : CT → ℂ) := scalarTransport B' v + c • v
  have hb (i : Fin 3) : ContDiff ℝ ∞ (B' i) := (hB i).comp e.contDiff
  have hg' (i j : Fin 3) : ContDiff ℝ ∞ (g' i j) := (hg i j).comp e.contDiff
  have hv : ContDiff ℝ ∞ v := hu.comp e.contDiff
  have hS : Differentiable ℝ (S v) :=
    (differentiable_scalarTransport hb hv).add
      ((contDiff_const.add (hq.comp contDiff_fst)).differentiable (by simp)
        |>.smul (hv.differentiable (by simp)))
  have hcomm {v₁ : CT → ℝ} (hv₁ : Differentiable ℝ v₁) :
      S' (Complex.ofRealCLM ∘ v₁) = Complex.ofRealCLM ∘ S v₁ := by
    unfold S S'
    rw [scalarTransport_level_ofReal (fun j ↦ (hb j).differentiable (by simp)) hv₁]
    funext x
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply', map_add, map_smul]
  funext x
  change (S' (S' (Complex.ofRealCLM ∘ v))) x +
    scalarDivergenceOperator g' (Complex.ofRealCLM ∘ v) x +
      V (e x) • Complex.ofRealCLM (v x) =
    Complex.ofRealCLM (physicalLevelVariableShiftOperator B g V b q u (e x))
  rw [hcomm (hv.differentiable (by simp)), hcomm hS, scalarDivergence_level_ofReal hg' hv,
    physicalLevelVariableShiftOperator_eq_square hB hq hu]
  simp only [e, ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply]
  change Complex.ofRealCLM (S (S v) x) + Complex.ofRealCLM (scalarDivergenceOperator g' v x) +
      V (e x) • Complex.ofRealCLM (v x) =
    Complex.ofRealCLM (S (S v) x + scalarDivergenceOperator g' v x + V (e x) • v x)
  simp only [map_add, map_smul]

/-- Exact conjugation in the Cartesian expression used by the scalar
variable-shift coercivity theorem, including the curvature of the weight. -/
theorem scalarTimeShiftedOperator_weightedLevelCoordinateTest
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {f : ℝ → ℝ} {v : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) (b : ℝ) :
    scalarTimeShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i j ↦ g i j ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates)
      (fun a ↦ b + deriv f a) (levelCoordinateTest (physicalLevelWeightedTest f v)) =
    levelCoordinateTest (physicalLevelWeightedTest f (physicalLevelOperator B g V b v)) := by
  have htest : ContDiff ℝ ∞ (physicalLevelWeightedTest f v) :=
    (hf.neg.exp.comp contDiff_fst).mul hv
  rw [scalarTimeShiftedOperator_levelCoordinateTest hB hg
    (contDiff_infty_iff_deriv.mp hf).2 htest,
    physicalLevelVariableShiftOperator_weightedTest hB hg hf hv]

end NLW
