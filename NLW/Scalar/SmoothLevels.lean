module

public import NLW.Scalar.GapSubsequence
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Smooth time levels

The successive weights in (2.25) use the primitive of a dilated smooth step. Their delays separate
the transition intervals, and the sum is locally finite. The index of the first increment is zero.
-/

public section

open Filter Set
open scoped Topology BigOperators Interval ContDiff

namespace NLW

/-- The activation is the primitive, based at zero, of a smooth step of width `t`. -/
@[expose] noncomputable def levelActivation (t x : ℝ) : ℝ :=
  ∫ y in 0..x, Real.smoothTransition (y / t)

private theorem contDiff_activationStep (t : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ Real.smoothTransition (x / t)) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const t)

/-- The derivative of the activation is the dilated Mathlib smooth step. -/
theorem hasDerivAt_levelActivation (t x : ℝ) :
    HasDerivAt (levelActivation t) (Real.smoothTransition (x / t)) x := by
  have hc := (contDiff_activationStep t).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The activation is smooth on the entire real line. -/
theorem contDiff_levelActivation (t : ℝ) : ContDiff ℝ ∞ (levelActivation t) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x ↦ (hasDerivAt_levelActivation t x).differentiableAt, ?_⟩
  rw [show deriv (levelActivation t) =
    (fun x ↦ Real.smoothTransition (x / t)) from funext fun x ↦
      (hasDerivAt_levelActivation t x).deriv]
  exact contDiff_activationStep t

/-- The activation vanishes through the beginning of the transition. -/
theorem levelActivation_eq_zero {t x : ℝ} (ht : 0 < t) (hx : x ≤ 0) :
    levelActivation t x = 0 := by
  rw [levelActivation, intervalIntegral.integral_symm x 0]
  have h : (∫ y in x..0, Real.smoothTransition (y / t)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_le hx] at hy
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy.2 ht.le)
  rw [h, neg_zero]

/-- The derivative is between zero and one. -/
theorem deriv_levelActivation_mem_Icc (t x : ℝ) :
    deriv (levelActivation t) x ∈ Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_levelActivation t x).deriv]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The derivative vanishes through the beginning of the transition. -/
theorem deriv_levelActivation_eq_zero {t x : ℝ} (ht : 0 < t) (hx : x ≤ 0) :
    deriv (levelActivation t) x = 0 := by
  rw [(hasDerivAt_levelActivation t x).deriv]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx ht.le)

/-- The derivative equals one at and beyond the end of the transition. -/
theorem deriv_levelActivation_eq_one {t x : ℝ} (ht : 0 < t) (hx : t ≤ x) :
    deriv (levelActivation t) x = 1 := by
  rw [(hasDerivAt_levelActivation t x).deriv]
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ ht).2 (by simpa using hx))

/-- The activation is nonnegative everywhere for a positive width. -/
theorem levelActivation_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ levelActivation t x := by
  by_cases hx : x ≤ 0
  · rw [levelActivation_eq_zero ht hx]
  · have hm := monotone_of_deriv_nonneg
      (fun y ↦ (hasDerivAt_levelActivation t y).differentiableAt)
      (fun y ↦ (deriv_levelActivation_mem_Icc t y).1)
    simpa only [levelActivation_eq_zero ht (le_refl 0)] using hm (le_of_not_ge hx)

/-- Beyond the transition the activation grows linearly with slope one. -/
theorem levelActivation_eq_add_sub {t x : ℝ} (ht : 0 < t) (hx : t ≤ x) :
    levelActivation t x = levelActivation t t + (x - t) := by
  have hc := (contDiff_activationStep t).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t x)
  have htail : (∫ y in t..x, Real.smoothTransition (y / t)) = x - t := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) ?_]
    simp
    intro y hy
    rw [uIcc_of_le hx] at hy
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ ht).2 (by simpa using hy.1))
  rw [htail] at hsplit
  exact hsplit.symm

private theorem deriv_smoothTransition_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  have hmax : IsLocalMax Real.smoothTransition x :=
    Eventually.of_forall fun y ↦
      Real.smoothTransition.one_of_one_le hx ▸ Real.smoothTransition.le_one y
  exact hmax.deriv_eq_zero

private theorem deriv_smoothTransition_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  have hmin : IsLocalMin Real.smoothTransition x :=
    Eventually.of_forall fun y ↦
      Real.smoothTransition.zero_of_nonpos hx ▸ Real.smoothTransition.nonneg y
  exact hmin.deriv_eq_zero

private theorem deriv_deriv_levelActivation (t x : ℝ) :
    deriv (deriv (levelActivation t)) x = deriv Real.smoothTransition (x / t) / t := by
  rw [show deriv (levelActivation t) =
    (fun y ↦ Real.smoothTransition (y / t)) from funext fun y ↦
      (hasDerivAt_levelActivation t y).deriv]
  have hstep : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (x / t)) (x / t) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  simpa only [div_eq_mul_inv, one_mul, Function.comp_def, id_eq] using
    (hstep.comp x ((hasDerivAt_id x).div_const t)).deriv

/-- The second derivative vanishes from the end of the transition onward. -/
theorem deriv_deriv_levelActivation_eq_zero {t x : ℝ} (ht : 0 < t) (hx : t ≤ x) :
    deriv (deriv (levelActivation t)) x = 0 := by
  rw [deriv_deriv_levelActivation, deriv_smoothTransition_eq_zero_of_one_le, zero_div]
  exact (le_div_iff₀ ht).2 (by simpa using hx)

/-- A single constant controls the second derivative of every positive-width activation
with inverse-width scaling. -/
theorem exists_abs_deriv_deriv_levelActivation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t x : ℝ, 0 < t →
      |deriv (deriv (levelActivation t)) x| ≤ C / t := by
  have hc := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.abs.continuousOn
    (K := Icc (0 : ℝ) 1)
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t x ht
  rw [deriv_deriv_levelActivation, abs_div, abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  by_cases hy : x / t ∈ Icc (0 : ℝ) 1
  · exact (hM (mem_image_of_mem _ hy)).trans (le_max_right _ _)
  · have hz : deriv Real.smoothTransition (x / t) = 0 := by
      by_cases h : x / t ≤ 0
      · exact deriv_smoothTransition_eq_zero_of_nonpos h
      · exact deriv_smoothTransition_eq_zero_of_one_le
          (le_of_not_ge fun h' ↦ hy ⟨le_of_not_ge h, h'⟩)
    rw [hz, abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- The `j`th level adds exactly the activations with indices strictly less than `j`. -/
@[expose] noncomputable def smoothLevel (γ ν : ℝ) (A t : ℕ → ℝ) (j : ℕ) (a : ℝ) : ℝ :=
  γ * a + ν * ∑ i ∈ Finset.range j, levelActivation (t i) (a - A i)

/-- The zeroth level is the baseline. -/
theorem smoothLevel_zero (γ ν : ℝ) (A t : ℕ → ℝ) (a : ℝ) :
    smoothLevel γ ν A t 0 a = γ * a := by
  simp only [smoothLevel, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]

/-- A successor adds one translated and scaled activation. -/
theorem smoothLevel_succ (γ ν : ℝ) (A t : ℕ → ℝ) (j : ℕ) (a : ℝ) :
    smoothLevel γ ν A t (j + 1) a =
      smoothLevel γ ν A t j a + ν * levelActivation (t j) (a - A j) := by
  simp only [smoothLevel, Finset.sum_range_succ, mul_add, add_assoc]

/-- Each finite level is smooth. -/
theorem contDiff_smoothLevel (γ ν : ℝ) (A t : ℕ → ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (smoothLevel γ ν A t j) := by
  change ContDiff ℝ ∞ (fun a ↦ γ * a + ν *
    ∑ i ∈ Finset.range j, levelActivation (t i) (a - A i))
  simpa only [Finset.sum_apply, Function.comp_def, id_eq] using
    ((contDiff_const (c := γ)).mul contDiff_id).add
      ((contDiff_const (c := ν)).mul (ContDiff.sum fun i (_ : i ∈ Finset.range j) ↦
        (contDiff_levelActivation (t i)).comp (contDiff_id.sub (contDiff_const (c := A i)))))

private theorem hasDerivAt_shift (u : ℝ → ℝ) {d a : ℝ}
    (hu : HasDerivAt u (deriv u (a - d)) (a - d)) :
    HasDerivAt (fun x ↦ u (x - d)) (deriv u (a - d)) a := by
  simpa only [mul_one, Function.comp_def, id_eq] using hu.comp a ((hasDerivAt_id a).sub_const d)

private theorem differentiable_levelActivation (t : ℝ) : Differentiable ℝ (levelActivation t) :=
  fun x ↦ (hasDerivAt_levelActivation t x).differentiableAt

/-- Differentiating a level gives the sum of the translated activation derivatives. -/
theorem deriv_smoothLevel (γ ν : ℝ) (A t : ℕ → ℝ) (j : ℕ) (a : ℝ) :
    deriv (smoothLevel γ ν A t j) a =
      γ + ν * ∑ i ∈ Finset.range j, deriv (levelActivation (t i)) (a - A i) := by
  have hsum := HasDerivAt.fun_sum (u := Finset.range j) fun i _ ↦
    hasDerivAt_shift (levelActivation (t i)) (d := A i)
      (differentiable_levelActivation (t i) (a - A i)).hasDerivAt
  change deriv (fun x ↦ γ * x + ν * ∑ i ∈ Finset.range j, levelActivation (t i) (x - A i)) a = _
  simpa only [mul_one, id_eq] using
    (((hasDerivAt_id a).const_mul γ).fun_add (hsum.const_mul ν)).deriv

/-- The second derivative is the scaled sum of translated activation curvatures. -/
theorem deriv_deriv_smoothLevel (γ ν : ℝ) (A t : ℕ → ℝ) (j : ℕ) (a : ℝ) :
    deriv (deriv (smoothLevel γ ν A t j)) a =
      ν * ∑ i ∈ Finset.range j, deriv (deriv (levelActivation (t i))) (a - A i) := by
  simp_rw [show deriv (smoothLevel γ ν A t j) = _ from funext (deriv_smoothLevel γ ν A t j)]
  have hsum := HasDerivAt.fun_sum (u := Finset.range j) fun i _ ↦
    hasDerivAt_shift (deriv (levelActivation (t i))) (d := A i)
      ((contDiff_infty_iff_deriv.mp (contDiff_levelActivation (t i))).2.differentiable
        (by simp) (a - A i)).hasDerivAt
  exact ((hsum.const_mul ν).const_add γ).deriv

/-- The level derivative lies between the baseline slope and the fully activated slope. -/
theorem deriv_smoothLevel_mem_Icc {γ ν : ℝ} (hν : 0 ≤ ν) (A t : ℕ → ℝ) (j : ℕ) (a : ℝ) :
    deriv (smoothLevel γ ν A t j) a ∈ Icc γ (γ + j * ν) := by
  rw [deriv_smoothLevel]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hν (Finset.sum_nonneg fun i _ ↦
      (deriv_levelActivation_mem_Icc (t i) (a - A i)).1))
  · have hs : (∑ i ∈ Finset.range j, deriv (levelActivation (t i)) (a - A i)) ≤ j := by
      simpa using Finset.sum_le_sum (s := Finset.range j)
        (fun i _ ↦ (deriv_levelActivation_mem_Icc (t i) (a - A i)).2)
    rw [mul_comm (j : ℝ) ν]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hs hν) γ

/-- Adding an increment leaves the slope unchanged through its activation time. -/
theorem deriv_smoothLevel_succ_eq_of_le {γ ν : ℝ} {A t : ℕ → ℝ} {j : ℕ} {a : ℝ}
    (ht : 0 < t j) (ha : a ≤ A j) :
    deriv (smoothLevel γ ν A t (j + 1)) a = deriv (smoothLevel γ ν A t j) a := by
  simp only [deriv_smoothLevel, Finset.sum_range_succ,
    deriv_levelActivation_eq_zero ht (sub_nonpos.mpr ha), add_zero]

/-- A gap of ten between consecutive transition intervals puts every earlier
right endpoint strictly before every later left endpoint, with the same margin. -/
theorem transition_right_add_ten_le_left {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    {i j : ℕ} (hij : i < j) : A i + t i + 10 ≤ A j - Real.sqrt (A j) := by
  have hmono : Monotone (fun k ↦ A k - Real.sqrt (A k)) :=
    monotone_nat_of_le_succ fun k ↦
      (show A k - Real.sqrt (A k) ≤ A k + t k + 10 by
        linarith only [Real.sqrt_nonneg (A k), ht k]).trans (hgap k)
  exact (hgap i).trans (hmono (Nat.succ_le_of_lt hij))

/-- On the half-line starting at the last transition's left endpoint, the level
curvature is exactly that of the final increment. -/
theorem deriv_deriv_smoothLevel_succ_of_left_le {γ ν : ℝ} {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    {j : ℕ} {a : ℝ} (ha : A j - Real.sqrt (A j) ≤ a) :
    deriv (deriv (smoothLevel γ ν A t (j + 1))) a =
      ν * deriv (deriv (levelActivation (t j))) (a - A j) := by
  rw [deriv_deriv_smoothLevel, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  intro i hi
  apply deriv_deriv_levelActivation_eq_zero (ht i)
  have hsep := transition_right_add_ten_le_left ht hgap (Finset.mem_range.mp hi)
  linarith only [ha, hsep]

/-- Stage widths and delays can be chosen to meet all curvature and gap-scale
requirements, with arbitrary extra lower bounds on the left endpoints. -/
theorem exists_smooth_level_delays (γ : ℝ) (K threshold b τ : ℕ → ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hK : ∀ i, 0 ≤ K i)
    (hthreshold : ∀ i, 0 < threshold i) (hτ : ∀ i, 0 < τ i) :
    ∃ t A : ℕ → ℝ, (∀ i, 0 < t i) ∧ (∀ i, 0 < A i) ∧ StrictMono A ∧
      Tendsto A atTop atTop ∧ Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      (∀ i, b i ≤ A i - Real.sqrt (A i)) ∧
      (∀ i x, (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ i) ∧
      ∀ i a, A i - Real.sqrt (A i) ≤ a →
        K i ≤ (δ * a + Real.log (1 / h)) ^ (1 / 16 : ℝ) ∧
        h * Real.exp (-δ * a) < threshold i ∧
        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_deriv_deriv_levelActivation_le
  have hν : 0 < δ / 32 := div_pos hδ (by norm_num)
  let t (i : ℕ) := (δ / 32) * C / τ i + 1
  have ht (i : ℕ) : 0 < t i := add_pos (div_pos (mul_pos hν hC) (hτ i)) zero_lt_one
  have hsmall (i : ℕ) (x : ℝ) : (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ i := by
    refine (mul_le_mul_of_nonneg_left (hbound (t i) x (ht i)) hν.le).trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (ht i)]
    change _ < τ i * ((δ / 32) * C / τ i + 1)
    rw [mul_add, mul_div_cancel₀ _ (hτ i).ne', mul_one]
    exact lt_add_of_pos_right _ (hτ i)
  obtain ⟨A, hA, hmono, hlim, hleft, hgap, hb, hscale⟩ :=
    exists_gap_transition_delays K t threshold b hh hδ ht hthreshold
  refine ⟨t, A, ht, hA, hmono, hlim, hleft, hgap, hb, hsmall, ?_⟩
  intro i a ha
  obtain ⟨hpow, hH⟩ := hscale i a ha
  refine ⟨?_, hH, ?_⟩
  · have hroot := Real.rpow_le_rpow (pow_nonneg (hK i) _) hpow (by norm_num : 0 ≤ (1 / 16 : ℝ))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (hK i), show
      ((16 : ℕ) : ℝ) * (1 / 16 : ℝ) = 1 by norm_num, Real.rpow_one] at hroot
  · rw [deriv_deriv_smoothLevel_succ_of_left_le ht hgap ha, abs_mul, abs_of_pos hν]
    exact hsmall i (a - A i)

/-- The limit level uses the pointwise sum of the translated activations.
Delays tending to infinity make the sum finite near each point. -/
@[expose] noncomputable def smoothLevelLimit (γ ν : ℝ) (A t : ℕ → ℝ) (a : ℝ) : ℝ :=
  γ * a + ν * ∑' i, levelActivation (t i) (a - A i)

/-- If all later activation times are at least `B`, every level from `j`
onward agrees with the limit throughout the half-line up to `B`. -/
theorem smoothLevel_eventually_eqOn_Iic {γ ν : ℝ} {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) {B : ℝ} {j : ℕ} (hB : ∀ i ≥ j, B ≤ A i) :
    ∀ k ≥ j, EqOn (smoothLevel γ ν A t k) (smoothLevelLimit γ ν A t) (Iic B) := by
  intro k hk a ha
  unfold smoothLevel smoothLevelLimit
  rw [tsum_eq_sum (s := Finset.range k)]
  intro i hi
  have hik : k ≤ i := Nat.le_of_not_gt (fun h ↦ hi (Finset.mem_range.mpr h))
  exact levelActivation_eq_zero (ht i) (sub_nonpos.mpr (ha.trans (hB i (hk.trans hik))))

/-- Every left half-line has a finite level from which the sequence is constant there. -/
theorem smoothLevel_locally_stabilizes (γ ν : ℝ) {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (B : ℝ) :
    ∃ j, ∀ k ≥ j, EqOn (smoothLevel γ ν A t k) (smoothLevelLimit γ ν A t) (Iic B) := by
  obtain ⟨j, hj⟩ := eventually_atTop.1 (hA.eventually_ge_atTop B)
  exact ⟨j, smoothLevel_eventually_eqOn_Iic ht (fun i hi ↦ hj i hi)⟩

/-- The locally finite sum is the pointwise limit of the finite levels. -/
theorem tendsto_smoothLevel (γ ν : ℝ) {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (a : ℝ) :
    Tendsto (fun j ↦ smoothLevel γ ν A t j a) atTop (𝓝 (smoothLevelLimit γ ν A t a)) := by
  obtain ⟨j, hj⟩ := smoothLevel_locally_stabilizes γ ν ht hA a
  exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨j, fun k hk ↦ hj k hk le_rfl |>.symm⟩)

/-- The limit is smooth because on a neighborhood of each point a finite level represents it. -/
theorem contDiff_smoothLevelLimit (γ ν : ℝ) {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) :
    ContDiff ℝ ∞ (smoothLevelLimit γ ν A t) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  obtain ⟨j, hj⟩ := smoothLevel_locally_stabilizes γ ν ht hA (a + 1)
  exact (contDiff_smoothLevel γ ν A t j).contDiffAt.congr_of_eventuallyEq
    ((gt_mem_nhds (lt_add_of_pos_right a zero_lt_one)).mono fun _ hx ↦
      (hj j le_rfl hx.le).symm)

/-- Nonnegative increments make the levels pointwise nondecreasing. -/
theorem monotone_smoothLevel {γ ν : ℝ} (hν : 0 ≤ ν) {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (a : ℝ) : Monotone (fun j ↦ smoothLevel γ ν A t j a) :=
  monotone_nat_of_le_succ fun j ↦ by
    rw [smoothLevel_succ]
    exact le_add_of_nonneg_right (mul_nonneg hν (levelActivation_nonneg (ht j) _))

/-- Every finite level is bounded above by the limit. -/
theorem smoothLevel_le_limit {γ ν : ℝ} (hν : 0 ≤ ν) {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (j : ℕ) (a : ℝ) :
    smoothLevel γ ν A t j a ≤ smoothLevelLimit γ ν A t a := by
  obtain ⟨k, hk⟩ := smoothLevel_locally_stabilizes γ ν ht hA a
  exact (monotone_smoothLevel hν ht a (le_max_left j k)).trans_eq
    (hk (max j k) (le_max_right j k) le_rfl)

/-- Positive increments give superlinear growth at positive infinity. -/
theorem tendsto_smoothLevelLimit_div_atTop {γ ν : ℝ} (hν : 0 < ν) {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) :
    Tendsto (fun a ↦ smoothLevelLimit γ ν A t a / a) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  obtain ⟨j, hj⟩ := exists_nat_gt ((m - γ) / (ν / 2))
  have hcoeff : m ≤ γ + ν * (j : ℝ) / 2 := by
    have h := (div_lt_iff₀ (half_pos hν)).1 hj
    linarith only [h]
  have he (i : ℕ) : ∀ᶠ a : ℝ in atTop, a / 2 ≤ levelActivation (t i) (a - A i) := by
    filter_upwards [eventually_ge_atTop (max (A i + t i) (2 * (A i + t i)))] with a ha
    have h1 := (le_max_left (A i + t i) (2 * (A i + t i))).trans ha
    have h2 := (le_max_right (A i + t i) (2 * (A i + t i))).trans ha
    rw [levelActivation_eq_add_sub (ht i) (by linarith only [h1])]
    linarith only [h2, levelActivation_nonneg (ht i) (t i)]
  have hall : ∀ᶠ a : ℝ in atTop,
      ∀ i ∈ Finset.range j, a / 2 ≤ levelActivation (t i) (a - A i) :=
    (Finset.eventually_all _).2 fun i _ ↦ he i
  filter_upwards [eventually_ge_atTop (1 : ℝ), hall] with a ha hactive
  apply (le_div_iff₀ (zero_lt_one.trans_le ha)).2
  have hs : (j : ℝ) * (a / 2) ≤ ∑ i ∈ Finset.range j, levelActivation (t i) (a - A i) := by
    simpa using Finset.sum_le_sum hactive
  calc
    m * a ≤ (γ + ν * (j : ℝ) / 2) * a :=
      mul_le_mul_of_nonneg_right hcoeff (zero_le_one.trans ha)
    _ ≤ smoothLevel γ ν A t j a := by
      unfold smoothLevel
      have hh := mul_le_mul_of_nonneg_left hs hν.le
      linarith only [hh]
    _ ≤ smoothLevelLimit γ ν A t a := smoothLevel_le_limit hν.le ht hA j a

end NLW
