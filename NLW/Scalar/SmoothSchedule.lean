module

public import NLW.Scalar.SmoothLevels
public import NLW.Scalar.SourceSchedule
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Smooth threshold schedules

The first increment has index zero. A stage starts at the left endpoint of
its transition interval, and its smooth increment vanishes up to its center.
-/

public section

open Filter MeasureTheory Set

namespace NLW

/-- The increment of the smooth schedule, with the paper's coefficient. -/
@[expose] noncomputable def smoothStageIncrement (A t : ℕ → ℝ) (δ : ℝ)
    (i : ℕ) (a : ℝ) : ℝ :=
  (δ / 32) * levelActivation (t i) (a - A i)

/-- Each increment is the difference of successive smooth levels. -/
theorem smoothStageIncrement_eq_sub (γ δ : ℝ) (A t : ℕ → ℝ) (i : ℕ) (a : ℝ) :
    smoothStageIncrement A t δ i a =
      smoothLevel γ (δ / 32) A t (i + 1) a - smoothLevel γ (δ / 32) A t i a := by
  rw [smoothLevel_succ, smoothStageIncrement, add_sub_cancel_left]

/-- The activation grows no faster than the positive part. -/
theorem levelActivation_le_max {t x : ℝ} (ht : 0 < t) :
    levelActivation t x ≤ max x 0 := by
  by_cases hx : x ≤ 0
  · rw [levelActivation_eq_zero ht hx, max_eq_right hx]
  · have hanti : Antitone (fun y : ℝ ↦ levelActivation t y - y) := by
      apply antitone_of_deriv_nonpos
      · exact fun y ↦ ((hasDerivAt_levelActivation t y).sub (hasDerivAt_id y)).differentiableAt
      · intro y
        calc
          _ = Real.smoothTransition (y / t) - 1 := by
            simpa only [id_eq] using
              ((hasDerivAt_levelActivation t y).fun_sub (hasDerivAt_id y)).deriv
          _ ≤ 0 := sub_nonpos.mpr (Real.smoothTransition.le_one _)
    have h := hanti (le_of_not_ge hx)
    change levelActivation t x - x ≤ levelActivation t 0 - 0 at h
    rw [levelActivation_eq_zero ht (le_refl 0), sub_zero] at h
    exact (sub_nonpos.mp h).trans (le_max_left _ _)

/-- At nonnegative times the smooth increment lies between zero and the
coefficient times the elapsed time. -/
theorem smoothStageIncrement_nonneg_le {A t : ℕ → ℝ} {δ a : ℝ} {i : ℕ}
    (ht : 0 < t i) (hA : 0 ≤ A i) (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    0 ≤ smoothStageIncrement A t δ i a ∧
      smoothStageIncrement A t δ i a ≤ (δ / 32) * a := by
  have hν : 0 ≤ δ / 32 := div_nonneg hδ (by norm_num)
  exact ⟨mul_nonneg hν (levelActivation_nonneg ht _),
    mul_le_mul_of_nonneg_left ((levelActivation_le_max ht).trans
      (max_le (sub_le_self _ hA) ha)) hν⟩

/-- On nonnegative times the smooth increment is nonnegative and bounded by
both `(δ / 32) * a` and `log (H⁻¹) / 32`. -/
theorem smoothStageIncrement_bounds {A t : ℕ → ℝ} {h δ a : ℝ} {i : ℕ}
    (ht : 0 < t i) (hA : 0 ≤ A i) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    0 ≤ smoothStageIncrement A t δ i a ∧
      smoothStageIncrement A t δ i a ≤ (δ / 32) * a ∧
      smoothStageIncrement A t δ i a ≤ Real.log (sourceScheduleScale h δ a)⁻¹ / 32 := by
  obtain ⟨hnonneg, hinc⟩ := smoothStageIncrement_nonneg_le ht hA hδ ha
  refine ⟨hnonneg, hinc, hinc.trans ?_⟩
  rw [log_inv_sourceScheduleScale hh]
  have hlog := Real.log_nonneg ((one_le_inv₀ hh).mpr hh₁)
  linarith only [hlog]

/-- All active thresholds obey the source schedule bounds with the smooth increments. -/
theorem smooth_schedule_active_bounds {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {K : ℕ → ℝ} {h δ a : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) :
    ∀ i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a,
      0 ≤ smoothStageIncrement A t δ i a ∧
      smoothStageIncrement A t δ i a ≤ δ * a / 32 ∧
      smoothStageIncrement A t δ i a ≤ Real.log (sourceScheduleScale h δ a)⁻¹ / 32 ∧
      K i ≤ Real.log (sourceScheduleScale h δ a)⁻¹ ^ (1 / 16 : ℝ) := by
  intro i hi
  obtain ⟨hnonneg, hinc, hlog⟩ := smoothStageIncrement_bounds (ht i) (hA i) hh hh₁ hδ.le ha
  have hcap := (source_schedule_active_bounds hB hA hh hh₁ hδ ha hdelay i hi).2.2.2
  exact ⟨hnonneg, hinc.trans_eq (div_mul_eq_mul_div δ 32 a), hlog, hcap⟩

/-- The active bounds hold jointly almost everywhere on every late-time product. -/
theorem ae_smooth_schedule_active_bounds {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {K : ℕ → ℝ} {h δ a₀ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha₀ : 0 ≤ a₀)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i))
    (μ : Measure ℝ) (ρ : Measure Space) :
    ∀ᵐ z ∂(μ.restrict (Ioi a₀)).prod ρ,
      ∀ i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB z.1,
        0 ≤ smoothStageIncrement A t δ i z.1 ∧
        smoothStageIncrement A t δ i z.1 ≤ δ * z.1 / 32 ∧
        smoothStageIncrement A t δ i z.1 ≤ Real.log (sourceScheduleScale h δ z.1)⁻¹ / 32 ∧
        K i ≤ Real.log (sourceScheduleScale h δ z.1)⁻¹ ^ (1 / 16 : ℝ) :=
  (ae_time_gt_on_late_product μ ρ a₀).mono fun _ hz ↦
    smooth_schedule_active_bounds ht hA hB hh hh₁ hδ (ha₀.trans hz.le) hdelay

private theorem le_stage_center_of_not_mem {A : ℕ → ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) {a : ℝ} {i : ℕ}
    (hi : i ∉ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a) :
    a ≤ A i :=
  (le_of_not_ge fun h ↦ hi (mem_sourceActiveLevels.mpr h)).trans
    (sub_le_self _ (Real.sqrt_nonneg _))

private theorem smoothStageIncrement_eq_zero_of_not_mem {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (δ a : ℝ) {i : ℕ}
    (hi : i ∉ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a) :
    smoothStageIncrement A t δ i a = 0 := by
  rw [smoothStageIncrement, levelActivation_eq_zero (ht i)
    (sub_nonpos.mpr (le_stage_center_of_not_mem hB hi)), mul_zero]

/-- Each smooth increment extended by zero off the active stages is measurable. -/
theorem measurable_smoothStageIncrement_active {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (δ : ℝ) (i : ℕ) :
    Measurable (fun a ↦ if i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
      then smoothStageIncrement A t δ i a else 0) := by
  have hcont : Continuous (smoothStageIncrement A t δ i) :=
    continuous_const.mul ((contDiff_levelActivation (t i)).continuous.comp
      (continuous_id.sub continuous_const))
  convert hcont.measurable using 1
  funext a
  split_ifs with hi
  · rfl
  · exact (smoothStageIncrement_eq_zero_of_not_mem ht hB δ a hi).symm

/-- At every real time the full source exponent equals the smooth locally finite sum. -/
theorem sourceFullExponent_eq_smoothLevelLimit {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (γ δ : ℝ) (a : ℝ) :
    sourceFullExponent (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB)
      (smoothStageIncrement A t δ) (fun x ↦ γ * x) a =
    smoothLevelLimit γ (δ / 32) A t a := by
  unfold sourceFullExponent smoothLevelLimit smoothStageIncrement
  rw [← Finset.mul_sum, tsum_eq_sum (s := sourceActiveLevels _ hB a)]
  intro i hi
  exact levelActivation_eq_zero (ht i) (sub_nonpos.mpr (le_stage_center_of_not_mem hB hi))

private theorem eq_range_card_of_downward_closed {S : Finset ℕ}
    (hS : ∀ ⦃i j⦄, i ≤ j → j ∈ S → i ∈ S) :
    S = Finset.range S.card := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_range])
  intro j hj
  have hsub : Finset.range (j + 1) ⊆ S := fun i hi ↦
    hS (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj
  exact Finset.mem_range.mpr (Nat.lt_of_succ_le (by
    simpa only [Finset.card_range] using Finset.card_le_card hsub))

/-- The active time stages form a prefix whenever their left endpoints are ordered. -/
theorem sourceActiveLevels_eq_range {B : ℕ → ℝ}
    (hB : Tendsto B atTop atTop) (hmono : Monotone B) (a : ℝ) :
    sourceActiveLevels B hB a = Finset.range (sourceActiveLevels B hB a).card :=
  eq_range_card_of_downward_closed fun _ _ hij hj ↦
    mem_sourceActiveLevels.mpr ((hmono hij).trans (mem_sourceActiveLevels.mp hj))

/-- At each time the smooth limit equals the finite level indexed by the
number of active time stages. -/
theorem smoothLevelLimit_eq_level_of_active_count {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (γ δ a : ℝ) :
    smoothLevelLimit γ (δ / 32) A t a =
      smoothLevel γ (δ / 32) A t
        (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a).card a := by
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
  unfold sourceFullExponent smoothStageIncrement smoothLevel
  rw [← Finset.mul_sum]
  exact congrArg (fun S : Finset ℕ ↦ γ * a +
    (δ / 32) * ∑ i ∈ S, levelActivation (t i) (a - A i))
      (sourceActiveLevels_eq_range hB hmono a)

/-- The ten-unit transition separation orders all left endpoints. -/
theorem monotone_smoothStageStart {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) :
    Monotone (fun i ↦ A i - Real.sqrt (A i)) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := hgap i
  linarith only [h, ht i, Real.sqrt_nonneg (A i)]

/-- The smooth threshold weight is the exponential of the level indexed by the
number of reached thresholds among the active stages. -/
theorem thresholdWeight_smooth_eq_exp_level_of_active_count {A t : ℕ → ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i)))
    {K : ℕ → ℝ} (hK : Monotone K) {s : ℝ} (hs : 0 ≤ s) (γ δ a H freq : ℝ) :
    let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a
    thresholdWeight levels K (fun i ↦ smoothStageIncrement A t δ i a) (γ * a) s H freq =
      Real.exp (smoothLevel γ (δ / 32) A t (thresholdLevels levels K s (H * freq)).card a) := by
  intro levels
  have hprefix : thresholdLevels levels K s (H * freq) =
      Finset.range (thresholdLevels levels K s (H * freq)).card := by
    apply eq_range_card_of_downward_closed
    intro i j hij hj
    obtain ⟨hjA, hjK⟩ := mem_thresholdLevels.mp hj
    exact mem_thresholdLevels.mpr
      ⟨mem_sourceActiveLevels.mpr ((hmono hij).trans (mem_sourceActiveLevels.mp hjA)),
        (mul_le_mul_of_nonneg_left (hK hij) hs).trans hjK⟩
  unfold thresholdWeight smoothStageIncrement smoothLevel
  rw [← Finset.mul_sum]
  exact congrArg (fun S : Finset ℕ ↦ Real.exp (γ * a +
    (δ / 32) * ∑ i ∈ S, levelActivation (t i) (a - A i))) hprefix

/-- `thresholdWeight` gives the paper weight using the count of all reached thresholds. Indices
counted before the start of their stage contribute zero. -/
theorem thresholdWeight_smooth_eq_exp_level_of_count {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {K : ℕ → ℝ} (hK : Monotone K) (hKlim : Tendsto K atTop atTop)
    {s : ℝ} (hs : 0 < s) (γ δ a H freq : ℝ) :
    thresholdWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a) K
      (fun i ↦ smoothStageIncrement A t δ i a) (γ * a) s H freq =
    Real.exp (smoothLevel γ (δ / 32) A t ({i | s * K i ≤ H * freq} : Set ℕ).ncard a) := by
  have hsK : Tendsto (fun i ↦ s * K i) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hKlim.eventually_ge_atTop (b / s)] with i hi
    exact (div_le_iff₀' hs).mp hi
  let reached := sourceActiveLevels (fun i ↦ s * K i) hsK (H * freq)
  have hset : (reached : Set ℕ) = {i | s * K i ≤ H * freq} := by
    ext i
    exact mem_sourceActiveLevels
  have hcount : Finset.range ({i | s * K i ≤ H * freq} : Set ℕ).ncard = reached := by
    rw [← hset, Set.ncard_coe_finset]
    exact (sourceActiveLevels_eq_range hsK (fun _ _ hij ↦
      mul_le_mul_of_nonneg_left (hK hij) hs.le) _).symm
  unfold thresholdWeight smoothLevel
  rw [hcount, Finset.mul_sum]
  apply congrArg (fun x : ℝ ↦ Real.exp (γ * a + x))
  apply Finset.sum_subset
  · exact fun i hi ↦ mem_sourceActiveLevels.mpr (mem_thresholdLevels.mp hi).2
  · intro i hi hnot
    exact smoothStageIncrement_eq_zero_of_not_mem ht hB δ a
      (fun hactive ↦ hnot (mem_thresholdLevels.mpr ⟨hactive, mem_sourceActiveLevels.mp hi⟩))

private theorem measurable_smoothScheduleScale (h δ : ℝ) :
    Measurable (sourceScheduleScale h δ) := by
  apply Continuous.measurable
  unfold sourceScheduleScale
  fun_prop

/-- At any fixed threshold factor the smooth Fourier weight is jointly
measurable and everywhere strictly positive. -/
theorem measurable_pos_smooth_schedule_thresholdWeight {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (K : ℕ → ℝ) (γ h δ s : ℝ) :
    let W := fun z : ℝ × Space ↦
      thresholdWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB z.1) K
        (fun i ↦ smoothStageIncrement A t δ i z.1) (γ * z.1) s
        (sourceScheduleScale h δ z.1) (japaneseBracket z.2)
    Measurable W ∧ ∀ z, 0 < W z := by
  intro W
  refine ⟨?_, fun _ ↦ Real.exp_pos _⟩
  exact measurable_thresholdWeight_of_finite_levels
    (fun z : ℝ × Space ↦ sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB z.1) K s
    (Δ := fun i z ↦ smoothStageIncrement A t δ i z.1)
    (fun i ↦ (measurable_smoothStageIncrement_active ht hB δ i).comp measurable_fst)
    (measurable_const.mul measurable_fst)
    ((measurable_smoothScheduleScale h δ).comp measurable_fst)
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd)

/-- The full exponent costs at most one logarithmic increment per active stage. -/
theorem smoothLevelLimit_sub_le_active_card {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {h δ a : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (γ : ℝ) :
    smoothLevelLimit γ (δ / 32) A t a - γ * a ≤
      ((sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a).card : ℝ) *
        (Real.log (sourceScheduleScale h δ a)⁻¹ / 32) := by
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB, sourceFullExponent, add_sub_cancel_left]
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a)
      (fun i _ ↦ (smoothStageIncrement_bounds (ht i) (hA i) hh hh₁ hδ ha).2.2))

/-- With the paper's frequency spacing the smooth plus/minus ratio is at most the exponential of one
increment bound. -/
theorem smooth_schedule_thresholdWeightPlus_div_minus {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {K : ℕ → ℝ} {C p δ a : ℝ} (hC : 1 ≤ C) (hp : 1 ≤ p) (hK : ∀ i, 0 ≤ K i)
    (hgap : ∀ i, 10 ^ 5 * p * C ^ 4 * K i < K (i + 1))
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (γ H freq : ℝ) :
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let WPlus := thresholdWeightPlus levels K (fun i ↦ smoothStageIncrement A t δ i a)
      (γ * a) C H freq
    let WMinus := thresholdWeightMinus levels K (fun i ↦ smoothStageIncrement A t δ i a)
      (γ * a) C H freq
    1 ≤ WPlus / WMinus ∧ WPlus / WMinus ≤ Real.exp ((δ / 32) * a) := by
  intro levels WPlus WMinus
  exact thresholdWeightPlus_div_minus hC (mul_nonneg (div_nonneg hδ (by norm_num)) ha)
    (fun i _ ↦ hK i) (fun i _ ↦ smoothStageIncrement_nonneg_le (ht i) (hA i) hδ ha)
    (fun _ _ _ _ hij ↦ (threshold_separations_of_succ hC hp hK hgap hij).1)

/-- The fourth-order product-weight estimate applies to the smooth schedule with the paper's
frequency spacing. -/
theorem smooth_schedule_threshold_product_weight {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {K : ℕ → ℝ} {C p δ a H freq freqMax : ℝ} (hC : 1 ≤ C) (hp : 1 ≤ p)
    (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * p * C ^ 4 * K i < K (i + 1))
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hH : 0 ≤ H) (hfreq₀ : 0 ≤ freq)
    (hfreq : freq ≤ (p + 1) * freqMax) (γ : ℝ) :
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun i ↦ smoothStageIncrement A t δ i a
    thresholdWeightPlus levels K Δ (γ * a) C H freq * thresholdD4 H freq ≤
      (p + 1) ^ 4 * Real.exp ((δ / 32) * a) *
        thresholdWeightOut levels K Δ (γ * a) C H freqMax * thresholdD4 H freqMax := by
  intro levels Δ
  exact threshold_product_weight (zero_lt_one.trans_le hC) hH (zero_le_one.trans hp)
    hfreq₀ hfreq (mul_nonneg (div_nonneg hδ (by norm_num)) ha)
    (fun i _ ↦ smoothStageIncrement_nonneg_le (ht i) (hA i) hδ ha)
    (fun _ _ _ _ hij ↦ (threshold_separations_of_succ hC hp hK hgap hij).2)

/-- The fourth-order source profile controls both source terms for the smooth
schedule, with the smooth limit as the high-frequency exponent. -/
theorem sourceX_le_two_of_memLp_d4_smooth_schedule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {K : ℕ → ℝ} {h δ a₀ C : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (ha₀ : 0 ≤ a₀) (hC : 1 ≤ C)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i))
    (μ : Measure ℝ) (ρ : Measure Space) (γ : ℝ) {F : ℝ × Space → E} :
    let μlate := (μ.restrict (Ioi a₀)).prod ρ
    let H := sourceScheduleScale h δ
    let W := sourcePlusWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB)
      K (smoothStageIncrement A t δ) (fun a ↦ γ * a) H C
    let f := smoothLevelLimit γ (δ / 32) A t
    AEStronglyMeasurable F μlate →
    MemLp (sourceD4Profile H W F) 2 μlate →
    MemLp (sourceX0Profile H W F) 2 μlate ∧ MemLp (sourceHighProfile H f F) 2 μlate ∧
      sourceX μlate H f W F ≤ 2 * lpNorm (sourceD4Profile H W F) 2 μlate := by
  intro μlate H W f hF hD
  have hscale : ∀ᵐ z ∂μlate, 0 < H z.1 ∧ H z.1 ≤ 1 := by
    filter_upwards [ae_time_gt_on_late_product μ ρ a₀] with z hz
    have ha : 0 ≤ z.1 := ha₀.trans hz.le
    have he : Real.exp (-δ * z.1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ.le ha))
    exact ⟨mul_pos hh (Real.exp_pos _),
      (mul_le_of_le_one_right hh.le he).trans hh₁⟩
  have hthreshold : ∀ᵐ z ∂μlate,
      ∀ i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB z.1,
        C⁻¹ * K i ≤ (H z.1)⁻¹ := by
    filter_upwards [hscale, ae_smooth_schedule_active_bounds ht hA hB hh hh₁ hδ ha₀ hdelay μ ρ]
      with z hs hbounds
    exact fun i hi ↦ source_threshold_le_inv_of_le_log_rpow hC hs.1 hs.2 (hbounds i hi).2.2.2
  have heq : sourceFullExponent (sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB)
      (smoothStageIncrement A t δ) (fun a ↦ γ * a) = f :=
    funext (sourceFullExponent_eq_smoothLevelLimit ht hB γ δ)
  have hF₀ : Measurable (fun a : ℝ ↦ γ * a) := measurable_const.mul measurable_id
  simpa only [heq] using sourceX_le_two_of_memLp_d4 _ K _ C
    (measurable_smoothScheduleScale h δ) hF₀
    (measurable_smoothStageIncrement_active ht hB δ) hF hscale hthreshold hD

/-- The smooth delay construction retains its curvature, separation and stage
smallness bounds and provides the threshold cap in terms of `H`. -/
theorem exists_smooth_schedule_delays (γ : ℝ) (K threshold b τ : ℕ → ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hK : ∀ i, 0 ≤ K i)
    (hthreshold : ∀ i, 0 < threshold i) (hτ : ∀ i, 0 < τ i) :
    ∃ t A : ℕ → ℝ, (∀ i, 0 < t i) ∧ (∀ i, 0 < A i) ∧ StrictMono A ∧
      Tendsto A atTop atTop ∧ Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      (∀ i, b i ≤ A i - Real.sqrt (A i)) ∧
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
      (∀ i x, (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ i) ∧
      ∀ i a, A i - Real.sqrt (A i) ≤ a →
        K i ≤ Real.log (sourceScheduleScale h δ a)⁻¹ ^ (1 / 16 : ℝ) ∧
        sourceScheduleScale h δ a < threshold i ∧
        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i := by
  obtain ⟨t, A, ht, hA, hmono, hlim, hB, hgap, hb, hcurv, hstage⟩ :=
    exists_smooth_level_delays γ K threshold
      (fun i ↦ max (b i) ((K i ^ 16 - Real.log h⁻¹) / δ)) τ hh hδ hK hthreshold hτ
  refine ⟨t, A, ht, hA, hmono, hlim, hB, hgap,
    (fun i ↦ (le_max_left _ _).trans (hb i)), (fun i ↦ (le_max_right _ _).trans (hb i)),
    hcurv, fun i a ha ↦ ?_⟩
  rw [log_inv_sourceScheduleScale hh, ← one_div h]
  exact hstage i a ha

end NLW
