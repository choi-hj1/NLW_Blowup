module

public import NLW.Scalar.CoefficientDelay

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recursion for the delays in the weighted estimate

Transition index `i` corresponds to level `i + 1` of the paper. The constants `D` and the
reconstruction weights are indexed starting at level zero.
-/

public section

open Filter
open scoped BigOperators

namespace NLW

/-- The logarithmic scale used in the level delays. -/
@[expose] noncomputable def levelDelayLog (h δ a : ℝ) : ℝ :=
  Real.log (sourceScheduleScale h δ a)⁻¹

/-- The reconstruction weight at stage `j`. -/
@[expose] noncomputable def levelReconstructionWeight (D : ℕ → ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (j + 2) / D j

/-- The partial sum of inverse squared reconstruction weights through stage `n`. -/
@[expose] noncomputable def levelReconstructionSum (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (levelReconstructionWeight D j)⁻¹ ^ 2

/-- At stage zero the squared partial sum is the inverse fourth power of the
initial reconstruction weight. -/
theorem levelReconstructionSum_zero_sq (D : ℕ → ℝ) :
    (levelReconstructionSum D 0) ^ 2 = (levelReconstructionWeight D 0)⁻¹ ^ 4 := by
  simp only [levelReconstructionSum, Nat.zero_add, Finset.sum_range_one, ← pow_mul]

/-- The delay logarithm grows with slope `δ`. -/
theorem levelDelayLog_eq {h : ℝ} (hh : 0 < h) (δ a : ℝ) :
    levelDelayLog h δ a = δ * a + Real.log h⁻¹ :=
  log_inv_sourceScheduleScale hh a

/-- Making the initial scale small enforces the stage-zero logarithmic bound
and any prescribed positive upper bound on the initial scale. -/
theorem exists_level_delay_initial_scale (D : ℕ → ℝ) (δ : ℝ) {h₀ : ℝ}
    (hh₀ : 0 < h₀) :
    ∃ h, 0 < h ∧ h < h₀ ∧ h < 1 ∧
      (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 := by
  let x := max ((levelReconstructionSum D 0) ^ 2) (max (-Real.log h₀) 0) + 1
  have hx₀ : 0 < x := by
    dsimp only [x]
    linarith only [le_max_right (-Real.log h₀) (0 : ℝ),
      le_max_right ((levelReconstructionSum D 0) ^ 2) (max (-Real.log h₀) 0)]
  have hxs : (levelReconstructionSum D 0) ^ 2 ≤ x := by
    dsimp only [x]
    linarith only [le_max_left ((levelReconstructionSum D 0) ^ 2) (max (-Real.log h₀) 0)]
  have hxh : -Real.log h₀ < x := by
    dsimp only [x]
    linarith only [le_max_left (-Real.log h₀) (0 : ℝ),
      le_max_right ((levelReconstructionSum D 0) ^ 2) (max (-Real.log h₀) 0)]
  refine ⟨Real.exp (-x), Real.exp_pos _, ?_, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx₀), ?_⟩
  · exact (Real.lt_log_iff_exp_lt hh₀).mp (by linarith only [hxh])
  · rw [levelDelayLog_eq (Real.exp_pos _), mul_zero, zero_add, Real.log_inv, Real.log_exp,
      neg_neg]
    exact hxs

private theorem exists_level_delay_center {h δ C : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hC : 1 ≤ C) (b q : ℝ) :
    ∃ A : ℝ, 4 < A ∧ b < A / 2 ∧ q < levelDelayLog h δ (A / 2) ∧
      C * Real.sqrt (levelDelayLog h δ A) / A < (10 ^ 6 : ℝ)⁻¹ := by
  let u := |Real.log h⁻¹| + δ
  let v := C * 10 ^ 6
  let m := max (max 2 b) (max ((q - Real.log h⁻¹) / δ) (u * v ^ 2))
  let A := 2 * (m + 1)
  have hA : 4 < A := by
    dsimp only [A]
    have hm : 2 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
    linarith only [hm]
  have hb : b < A / 2 := by
    dsimp only [A]
    have hm : b ≤ m := (le_max_right _ _).trans (le_max_left _ _)
    linarith only [hm]
  have hq : (q - Real.log h⁻¹) / δ < A / 2 := by
    dsimp only [A]
    have hm : (q - Real.log h⁻¹) / δ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [hm]
  have hq' : q < levelDelayLog h δ (A / 2) := by
    rw [levelDelayLog_eq hh]
    have hm := (div_lt_iff₀ hδ).mp hq
    linarith only [hm]
  have huv : u * v ^ 2 < A := by
    have hu : 0 ≤ u := add_nonneg (abs_nonneg _) hδ.le
    have hm : u * v ^ 2 ≤ max (max 2 b) (max ((q - Real.log h⁻¹) / δ) (u * v ^ 2)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [A]
    linarith only [hm, mul_nonneg hu (sq_nonneg v)]
  have hL : levelDelayLog h δ A ≤ u * A := by
    rw [levelDelayLog_eq hh]
    have hlog : Real.log h⁻¹ ≤ |Real.log h⁻¹| * A :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hA]))
    dsimp only [u]
    linarith only [hlog, add_mul |Real.log h⁻¹| δ A]
  have hApos : 0 < A := by linarith only [hA]
  have hv : 0 < v := mul_pos (zero_lt_one.trans_le hC) (by norm_num)
  have hroot : Real.sqrt (levelDelayLog h δ A) < A / v := by
    apply (Real.sqrt_lt' (div_pos hApos hv)).mpr
    apply hL.trans_lt
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hv)]
    calc
      u * A * v ^ 2 = u * v ^ 2 * A := by ring
      _ < A * A := mul_lt_mul_of_pos_right huv hApos
      _ = A ^ 2 := (sq A).symm
  refine ⟨A, hA, hb, hq', (div_lt_iff₀ hApos).mpr ?_⟩
  calc
    C * Real.sqrt (levelDelayLog h δ A) < C * (A / v) :=
      mul_lt_mul_of_pos_left hroot (zero_lt_one.trans_le hC)
    _ = (10 ^ 6 : ℝ)⁻¹ * A := by
      dsimp only [v]
      field_simp

/-- The recursion chooses centers whose half-times already meet every
logarithmic requirement and every additional lower bound. The centers and the
left endpoints both diverge. -/
theorem exists_level_delays (K D C hShift t b : ℕ → ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hC : ∀ i, 1 ≤ C i) (ht : ∀ i, 0 < t i) :
    ∃ A : ℕ → ℝ, (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
      (∀ i, A i + t i + 10 < A (i + 1) / 2) ∧
      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
      (∀ i, b i < A i / 2) ∧
      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
        (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * C i))) <
        levelDelayLog h δ (A i / 2)) ∧
      ∀ i, C i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹ := by
  let q (i : ℕ) := max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
    (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * C i)))
  choose next hnext using fun (i : ℕ) (r : ℝ) ↦
    exists_level_delay_center hh hδ (hC i) (max (b i) r) (q i)
  let A : ℕ → ℝ := Nat.rec (next 0 0) (fun i prev ↦ next (i + 1) (prev + t i + 10))
  have hA (i : ℕ) : 4 < A i ∧ b i < A i / 2 ∧ q i < levelDelayLog h δ (A i / 2) ∧
      C i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹ := by
    cases i with
    | zero =>
        obtain ⟨hp, hb, hq, hr⟩ := hnext 0 0
        exact ⟨hp, (le_max_left _ _).trans_lt hb, hq, hr⟩
    | succ i =>
        obtain ⟨hp, hb, hq, hr⟩ := hnext (i + 1) (A i + t i + 10)
        exact ⟨hp, (le_max_left _ _).trans_lt hb, hq, hr⟩
  have hgap (i : ℕ) : A i + t i + 10 < A (i + 1) / 2 :=
    (le_max_right _ _).trans_lt (hnext (i + 1) (A i + t i + 10)).2.1
  have hhalf (i : ℕ) : A i / 2 ≤ A i - Real.sqrt (A i) := by
    have hpos : 0 < A i := by linarith only [(hA i).1]
    have hs : Real.sqrt (A i) ≤ A i / 2 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith only [mul_nonneg hpos.le (sub_nonneg.mpr (hA i).1.le)]
    linarith only [hs]
  let B (i : ℕ) := A i - Real.sqrt (A i)
  have hBA (i : ℕ) : B i ≤ A i := sub_le_self _ (Real.sqrt_nonneg _)
  have hgrow (i : ℕ) : B i + 1 ≤ B (i + 1) := by
    linarith only [hBA i, hgap i, hhalf (i + 1), ht i]
  have hnat (i : ℕ) : (i : ℝ) ≤ B i := by
    induction i with
    | zero => rw [Nat.cast_zero]; linarith only [hhalf 0, (hA 0).1]
    | succ i ih => rw [Nat.cast_succ]; exact (add_le_add ih le_rfl).trans (hgrow i)
  have hB : Tendsto B atTop atTop := tendsto_atTop_mono hnat tendsto_natCast_atTop_atTop
  refine ⟨A, fun i ↦ (hA i).1, strictMono_nat_of_lt_succ ?_,
    tendsto_atTop_mono hBA hB, hB, hgap, hhalf,
    fun i ↦ (hA i).2.1, fun i ↦ (hA i).2.2.1, fun i ↦ (hA i).2.2.2⟩
  intro i
  linarith only [hgap i, hhalf (i + 1), hBA (i + 1), ht i]

private theorem levelDelayLog_mono {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) :
    Monotone (levelDelayLog h δ) := by
  intro a a' haa'
  rw [levelDelayLog_eq hh, levelDelayLog_eq hh]
  exact add_le_add (mul_le_mul_of_nonneg_left haa' hδ) le_rfl

/-- The half-center threshold implies the left-endpoint hypothesis used by the
smooth schedule's source estimate. -/
theorem level_delay_threshold_time {h δ A K : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hhalf : A / 2 ≤ A - Real.sqrt A) (hK : K ^ 16 ≤ levelDelayLog h δ (A / 2)) :
    (K ^ 16 - Real.log h⁻¹) / δ ≤ A - Real.sqrt A := by
  have h := hK.trans (levelDelayLog_mono hh hδ.le hhalf)
  rw [levelDelayLog_eq hh] at h
  apply (div_le_iff₀ hδ).mpr
  linarith only [h]

/-- A squared partial-sum bound on the logarithmic scale pays for reconstruction
on that slice, including the initial stage. -/
theorem level_reconstruction_bound {D : ℕ → ℝ} {n : ℕ} {L : ℝ}
    (hD : 1 ≤ D 0) (hL : (levelReconstructionSum D n) ^ 2 ≤ L) :
    L ^ (-(1 / 2) : ℝ) * levelReconstructionSum D n ≤ 1 := by
  have hs : 0 < levelReconstructionSum D n := by
    unfold levelReconstructionSum
    apply Finset.sum_pos'
    · exact fun j _ ↦ sq_nonneg _
    · refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
      have hweight : 0 < levelReconstructionWeight D 0 := by
        unfold levelReconstructionWeight
        exact div_pos (by positivity) (zero_lt_one.trans_le hD)
      exact sq_pos_of_pos (inv_pos.mpr hweight)
  have hLp : 0 < L := (sq_pos_of_pos hs).trans_le hL
  have hr : levelReconstructionSum D n ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq hs.le]
    exact Real.sqrt_le_sqrt hL
  rw [Real.rpow_neg hLp.le, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ (Real.sqrt L)⁻¹ * Real.sqrt L :=
      mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hLp).ne'

/-- The logarithmic requirements propagate from the center's half-time to the
whole stage half-line. On the transition interval the square-root cost also
stays below the prescribed error budget, with radius `sqrt A`. -/
theorem level_delay_stage_bounds {D : ℕ → ℝ} {n : ℕ} {h δ A K C hShift : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hD : 1 ≤ D 0) (hK : 0 ≤ K)
    (hC : 1 ≤ C) (hShift_pos : 0 < hShift) (hA : 4 < A)
    (hhalf : A / 2 ≤ A - Real.sqrt A)
    (hlog : max (max (K ^ 16) ((levelReconstructionSum D (n + 1)) ^ 2))
        (max (Real.log (1 / hShift)) (4 * Real.log (10 ^ 6 * C))) <
        levelDelayLog h δ (A / 2))
    (hcost : C * Real.sqrt (levelDelayLog h δ A) / A < (10 ^ 6 : ℝ)⁻¹)
    {a : ℝ} (ha : A - Real.sqrt A ≤ a) :
    K ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
    sourceScheduleScale h δ a < hShift ∧
    C * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
    C * sourceScheduleScale h δ a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
    levelDelayLog h δ a ^ (-(1 / 2) : ℝ) * levelReconstructionSum D (n + 1) ≤ 1 ∧
    (a ≤ A → C * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt A) ^ 2 <
      (10 ^ 6 : ℝ)⁻¹) := by
  have hL := hlog.trans_le (levelDelayLog_mono hh hδ.le (hhalf.trans ha))
  have hpow : K ^ (16 : ℕ) < levelDelayLog h δ a :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hL
  have hsum : (levelReconstructionSum D (n + 1)) ^ 2 ≤ levelDelayLog h δ a :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hL).le
  have hshift : Real.log (1 / hShift) < levelDelayLog h δ a :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hdecay : 4 * Real.log (10 ^ 6 * C) < levelDelayLog h δ a :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  have hH : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
  have hLpos : 0 < levelDelayLog h δ a := (pow_nonneg hK _).trans_lt hpow
  have hlogH : Real.log (sourceScheduleScale h δ a) = -levelDelayLog h δ a := by
    rw [levelDelayLog, Real.log_inv, neg_neg]
  have hHle : sourceScheduleScale h δ a ≤ 1 := by
    rw [← Real.exp_zero, ← Real.exp_log hH, Real.exp_le_exp, hlogH]
    exact neg_nonpos.mpr hLpos.le
  have hquarter : C * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ := by
    have hCpos : 0 < C := zero_lt_one.trans_le hC
    have hprod : 0 < 10 ^ 6 * C := mul_pos (by norm_num) hCpos
    have he : Real.log (sourceScheduleScale h δ a) * (1 / 4) <
        Real.log ((10 ^ 6 * C)⁻¹) := by
      rw [hlogH, Real.log_inv]
      calc
        _ = -(levelDelayLog h δ a / 4) := by ring
        _ < -Real.log (10 ^ 6 * C) := neg_lt_neg
          ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
            (by simpa only [mul_comm (Real.log _) (4 : ℝ)] using hdecay))
    rw [Real.rpow_def_of_pos hH]
    calc
      _ < C * (10 ^ 6 * C)⁻¹ := mul_lt_mul_of_pos_left
        ((Real.lt_log_iff_exp_lt (inv_pos.mpr hprod)).mp he) hCpos
      _ = (10 ^ 6 : ℝ)⁻¹ := by field_simp
  refine ⟨?_, ?_, hquarter, ?_, level_reconstruction_bound hD hsum, ?_⟩
  · have hr := Real.rpow_le_rpow (pow_nonneg hK 16) hpow.le (by norm_num : 0 ≤ (1 / 16 : ℝ))
    simpa only [one_div, ← Nat.cast_ofNat (R := ℝ),
      Real.pow_rpow_inv_natCast hK (by decide : (16 : ℕ) ≠ 0)] using hr
  · apply (Real.log_lt_log_iff hH hShift_pos).mp
    rw [hlogH]
    rw [one_div, Real.log_inv] at hshift
    linarith only [hshift]
  · have hr := Real.rpow_le_rpow_of_exponent_ge hH hHle (by norm_num : (1 / 4 : ℝ) ≤ 2)
    rw [Real.rpow_two] at hr
    exact (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hC)).trans_lt hquarter
  · intro haA
    have hApos : 0 < A := by linarith only [hA]
    rw [Real.sq_sqrt hApos.le]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (levelDelayLog_mono hh hδ.le haA))
        (zero_le_one.trans hC)) hApos.le).trans_lt hcost

/-- The reconstruction bound holds at the actual active count on every
nonnegative time slice, including before the first transition. -/
theorem level_reconstruction_bound_at_active_count {A t D : ℕ → ℝ} {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hD : 1 ≤ D 0) (ht : ∀ i, 0 < t i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0)
    (hlater : ∀ i, (levelReconstructionSum D (i + 1)) ^ 2 ≤
      levelDelayLog h δ (A i - Real.sqrt (A i)))
    {a : ℝ} (ha : 0 ≤ a) :
    levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
      levelReconstructionSum D
        (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a).card ≤ 1 := by
  apply level_reconstruction_bound hD
  generalize hn : (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a).card = n
  cases n with
  | zero => exact hzero.trans (levelDelayLog_mono hh hδ ha)
  | succ i =>
      have hi : i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a := by
        rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hgap) a, Finset.mem_range, hn]
        exact Nat.lt_succ_self i
      exact (hlater i).trans (levelDelayLog_mono hh hδ (mem_sourceActiveLevels.mp hi))

/-- The squared reconstruction weights cancel the squared slice constants,
leaving a geometric budget of `1 / 12`. -/
theorem hasSum_level_reconstruction_weights {D : ℕ → ℝ} (hD : ∀ j, 1 ≤ D j) :
    HasSum (fun j ↦ levelReconstructionWeight D j ^ 2 * D j ^ 2) (1 / 12 : ℝ) := by
  have hgeom := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (1 / 16 : ℝ)
  have hm : (1 / 16 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 12 := by norm_num
  rw [hm] at hgeom
  convert hgeom using 1
  funext j
  have hDj : D j ≠ 0 := (zero_lt_one.trans_le (hD j)).ne'
  rw [levelReconstructionWeight, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hDj), pow_add,
    mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
  norm_num [mul_comm]

/-- Smooth transition widths can be fixed before the delay recursion. On a
stage half-line the ten-unit gaps reduce the level curvature to the final
increment, so these widths meet the same bound there. -/
theorem exists_level_delay_widths (γ : ℝ) (τ : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hτ : ∀ i, 0 < τ i) :
    ∃ t : ℕ → ℝ, (∀ i, 0 < t i) ∧
      ∀ (A : ℕ → ℝ), (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
        ∀ i a, A i - Real.sqrt (A i) ≤ a →
          |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_deriv_deriv_levelActivation_le
  have hν : 0 < δ / 32 := div_pos hδ (by norm_num)
  let t (i : ℕ) := (δ / 32) * C / τ i + 1
  have ht (i : ℕ) : 0 < t i := add_pos (div_pos (mul_pos hν hC) (hτ i)) zero_lt_one
  refine ⟨t, ht, fun A hgap i a ha ↦ ?_⟩
  rw [deriv_deriv_smoothLevel_succ_of_left_le ht hgap ha, abs_mul, abs_of_pos hν]
  refine (mul_le_mul_of_nonneg_left (hbound (t i) (a - A i) (ht i)) hν.le).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (ht i)]
  change _ < τ i * ((δ / 32) * C / τ i + 1)
  rw [mul_add, mul_div_cancel₀ _ (hτ i).ne', mul_one]
  exact lt_add_of_pos_right _ (hτ i)

/-- With the widths fixed, the level-delay recursion also meets the coefficient
moment bounds on a tail and the reconstruction bound at the actual stage count
for every nonnegative time. The additional lower bounds are enforced at the
half-centers. -/
theorem exists_level_delays_with_coefficient_delay
    (K D C hShift t b M : ℕ → ℝ) (c a₀ : ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hC : ∀ i, 1 ≤ C i) (hD : 1 ≤ D 0)
    (ht : ∀ i, 0 < t i)
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0) :
    ∃ (A : ℕ → ℝ) (aₛ : ℝ),
      ∃ hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
      a₀ ≤ aₛ ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      (∀ i, A i + t i + 10 < A (i + 1) / 2) ∧
      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
      (∀ i, b i < A i / 2) ∧
      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
        (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * C i))) <
        levelDelayLog h δ (A i / 2)) ∧
      (∀ i, C i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
      (∀ a, 0 ≤ a →
        levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
          levelReconstructionSum D
            (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a).card ≤ 1) ∧
      ∀ a, aₛ ≤ a →
        let i := (sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a).card
        let n := 365 + i
        let H := sourceScheduleScale h δ a
        (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
          H ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1 := by
  obtain ⟨aₛ, d, haₛ, hcoeff⟩ := exists_coefficient_delay_bounds c M a₀ hh hδ
  obtain ⟨A, hA, hmono, hlim, hB, hgap, hhalf, hb, hlog, hcost⟩ :=
    exists_level_delays K D C hShift t (fun i ↦ max (b i) (d i)) hh hδ hC ht
  have hgap' (i : ℕ) : A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)) :=
    (hgap i).le.trans (hhalf (i + 1))
  refine ⟨A, aₛ, hB, haₛ, hA, hmono, hlim, hgap, hhalf,
    (fun i ↦ (le_max_left _ _).trans_lt (hb i)), hlog, hcost, ?_, ?_⟩
  · intro a ha
    apply level_reconstruction_bound_at_active_count hh hδ.le hD ht hB hgap' hzero
      (fun i ↦ ?_) ha
    have hs : (levelReconstructionSum D (i + 1)) ^ 2 ≤
        levelDelayLog h δ (A i / 2) :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (hlog i)).le
    exact hs.trans (levelDelayLog_mono hh hδ.le (hhalf i))
  · exact hcoeff _ hB (monotone_smoothStageStart ht hgap')
      (fun i ↦ ((le_max_right _ _).trans_lt (hb i)).le.trans (hhalf i))

end NLW
