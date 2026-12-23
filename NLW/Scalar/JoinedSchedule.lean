module

public import NLW.Scalar.JoinSymbol
public import NLW.Scalar.SmoothSchedule
public import NLW.Scalar.TerminalInput

import all NLW.Scalar.BackwardSlope
import NLW.Scalar.JoinedError
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Source weights for the joined inverse

The source coordinates and the four backward wave weights use the same smooth
schedule. The high-frequency multiplier transfers the source norm to the
backward input spaces.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace NLW

variable {A t K : ℕ → ℝ} {h δ γ C : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "f" => smoothLevelLimit γ (δ / 32) A t
local notation "B" => (fun i ↦ A i - Real.sqrt (A i))
local notation "W[" hB "]" =>
  sourcePlusWeight (sourceActiveLevels B hB) K (smoothStageIncrement A t δ) (fun a ↦ γ * a) H C

/-- On the source high-frequency set, the delayed plus thresholds are all
reached and the plus weight equals the exponential of the smooth limit. -/
theorem sourcePlusWeight_smooth_eq_exp_on_highSet
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hC : 1 ≤ C)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B i)
    {z : ℝ × Space} (ha : 0 ≤ z.1) (hH : H z.1 ≤ 1)
    (hz : z ∈ sourceHighSet H) :
    W[hB] z = Real.exp (f z.1) := by
  have hpos : 0 < H z.1 := mul_pos hh (Real.exp_pos _)
  have hfreq : (H z.1)⁻¹ ≤ H z.1 * japaneseBracket z.2 := calc
    _ = H z.1 * (H z.1 ^ 2)⁻¹ := by
      rw [← inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hz hpos.le
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
  exact thresholdWeightPlus_eq_exp_of_all_le fun i hi ↦
    (source_threshold_le_inv_of_le_log_rpow hC hpos hH
      (smooth_schedule_active_bounds ht hA hB hh hh₁ hδ ha hdelay i hi).2.2.2).trans hfreq

/-- The smooth plus weight is bounded above by the full exponential at
every frequency on nonnegative time slices. -/
theorem sourcePlusWeight_smooth_le_exp
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B atTop atTop)
    (hδ : 0 ≤ δ) (z : ℝ × Space) (ha : 0 ≤ z.1) :
    W[hB] z ≤ Real.exp (f z.1) := by
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
  exact sourcePlusWeight_le_exp_sourceFullExponent _ K _ _ H C z
    (fun i _ ↦ (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ ha).1)

/-- The multiplier `1 - p_s` can be nonzero only at or above the
fourth inverse power of the schedule scale. -/
theorem inv_pow_four_le_japaneseBracket_of_joinSymbol_ne_one
    (hh : 0 < h) {z : ℝ × Space} (hH : H z.1 < 1) (hz : joinSymbol h δ z ≠ 1) :
    H z.1 ^ (-4 : ℤ) ≤ japaneseBracket z.2 := by
  have hpos : 0 < H z.1 := mul_pos hh (Real.exp_pos _)
  have hL := Real.log_pos ((one_lt_inv₀ hpos).2 hH)
  simpa only [zpow_neg, zpow_ofNat] using
    (le_of_not_ge fun hfreq ↦ hz (joinSymbol_eq_one hh hL hfreq))

private theorem mem_sourceHighSet_of_inv_pow_four_le
    {z : ℝ × Space} (hpos : 0 < H z.1) (hH : H z.1 ≤ 1)
    (hz : H z.1 ^ (-4 : ℤ) ≤ japaneseBracket z.2) :
    z ∈ sourceHighSet H := by
  change (H z.1 ^ 2)⁻¹ ≤ japaneseBracket z.2
  calc
    _ = (H z.1)⁻¹ ^ (2 : ℕ) := (inv_pow _ _).symm
    _ ≤ (H z.1)⁻¹ ^ (4 : ℕ) :=
      pow_le_pow_right₀ ((one_le_inv₀ hpos).2 hH) (by norm_num)
    _ = H z.1 ^ (-4 : ℤ) := by simp only [zpow_neg, zpow_ofNat, inv_pow]
    _ ≤ _ := hz

/-- When the plus thresholds are saturated on the source high set, its
total weight there is the sum of the two unshifted backward multipliers. -/
theorem sourceTotalWeight_eq_add_backwardWaveWeight_of_high
    {W : ℝ × Space → ℝ} {z : ℝ × Space} (hz : z ∈ sourceHighSet H)
    (hW : W z = Real.exp (f z.1)) :
    sourceTotalWeight H f W z =
      backwardWaveWeight h δ γ A t 0 z.1 * (japaneseBracket z.2)⁻¹ +
      backwardWaveWeight h δ γ A t 20 z.1 * japaneseBracket z.2 ^ (3 : ℕ) := by
  rw [sourceTotalWeight_apply, Set.indicator_of_mem hz, hW]
  simp only [backwardWaveWeight, zpow_ofNat, pow_zero, one_mul, mul_assoc]

private theorem backward_multiplier_shift {z : ℝ × Space} (hpos : 0 < H z.1)
    (j l : ℤ) :
    backwardWaveWeight h δ γ A t (l - 4) z.1 * japaneseBracket z.2 ^ (j - 1 - 1) =
      (H z.1 ^ (-4 : ℤ) / japaneseBracket z.2) *
        (backwardWaveWeight h δ γ A t l z.1 * japaneseBracket z.2 ^ (j - 1)) := by
  rw [backwardWaveWeight, backwardWaveWeight, zpow_sub₀ hpos.ne' l,
    zpow_sub₀ (japaneseBracket_pos z.2).ne' (j - 1), zpow_one, zpow_neg]
  simp only [div_eq_mul_inv]
  ring

/-- Each backward source multiplier is bounded by the total source weight
at frequencies at or above the fourth inverse power of the scale. -/
theorem backward_source_multiplier_le_sourceTotalWeight
    {W : ℝ × Space → ℝ} {z : ℝ × Space} (hpos : 0 < H z.1) (hH : H z.1 < 1)
    (hz : H z.1 ^ (-4 : ℤ) ≤ japaneseBracket z.2) (hW : W z = Real.exp (f z.1))
    {p : ℤ × ℤ} (hp : p ∈ backwardWavePairs) :
    backwardWaveWeight h δ γ A t p.2 z.1 * japaneseBracket z.2 ^ (p.1 - 1) ≤
      sourceTotalWeight H f W z := by
  let weight (j l : ℤ) :=
    backwardWaveWeight h δ γ A t l z.1 * japaneseBracket z.2 ^ (j - 1)
  have ht : 0 ≤ sourceTimeWeight H z.1 :=
    Real.rpow_nonneg (Real.log_pos ((one_lt_inv₀ hpos).2 hH)).le _
  have hnonneg (j l : ℤ) : 0 ≤ weight j l :=
    mul_nonneg (mul_nonneg (mul_nonneg ht (Real.exp_pos _).le) (zpow_pos hpos _).le)
      (zpow_pos (japaneseBracket_pos z.2) _).le
  have htotal : sourceTotalWeight H f W z = weight 0 0 + weight 4 20 := by
    rw [sourceTotalWeight_eq_add_backwardWaveWeight_of_high
      (mem_sourceHighSet_of_inv_pow_four_le hpos hH.le hz) hW]
    norm_num [weight]
  have hshift (j l : ℤ) : weight (j - 1) (l - 4) ≤ weight j l := by
    dsimp only [weight]
    rw [backward_multiplier_shift hpos j l]
    exact mul_le_of_le_one_left (hnonneg j l) ((div_le_one (japaneseBracket_pos z.2)).2 hz)
  rw [htotal]
  have hlow : weight 0 0 ≤ weight 0 0 + weight 4 20 :=
    le_add_of_nonneg_right (hnonneg 4 20)
  have hhigh : weight 4 20 ≤ weight 0 0 + weight 4 20 :=
    le_add_of_nonneg_left (hnonneg 0 0)
  change weight p.1 p.2 ≤ _
  simp only [backwardWavePairs, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hlow
  · exact hhigh
  · exact (hshift 0 0).trans hlow
  · exact (hshift 4 20).trans hhigh

/-- On the support of the high-frequency joining multiplier, each backward
source weight is bounded by the total weight of the same smooth schedule. -/
theorem backward_source_multiplier_le_sourceTotalWeight_on_join_support
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto B atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hC : 1 ≤ C)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B i)
    {z : ℝ × Space} (ha : 0 ≤ z.1) (hH : H z.1 < 1) (hz : joinSymbol h δ z ≠ 1)
    {p : ℤ × ℤ} (hp : p ∈ backwardWavePairs) :
    backwardWaveWeight h δ γ A t p.2 z.1 * japaneseBracket z.2 ^ (p.1 - 1) ≤
      sourceTotalWeight H f W[hB] z := by
  have hpos : 0 < H z.1 := mul_pos hh (Real.exp_pos _)
  have hfreq := inv_pow_four_le_japaneseBracket_of_joinSymbol_ne_one hh hH hz
  have hW := sourcePlusWeight_smooth_eq_exp_on_highSet (γ := γ) ht hA hB hh hh₁ hδ hC hdelay
    ha hH.le (mem_sourceHighSet_of_inv_pow_four_le hpos hH.le hfreq)
  exact backward_source_multiplier_le_sourceTotalWeight hpos hH hfreq hW hp

/-- The untruncated logarithmic joining symbol is jointly measurable. -/
theorem measurable_joinSymbol (h δ : ℝ) : Measurable (joinSymbol h δ) := by
  have hscale : Measurable (sourceScheduleScale h δ) := by
    apply Continuous.measurable
    unfold sourceScheduleScale
    fun_prop
  have hfreq : Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  exact contDiff_joinCutoff.continuous.measurable.comp
    (((Real.measurable_log.comp hfreq).div
      (Real.measurable_log.comp (hscale.comp measurable_fst).inv)).sub measurable_const)

/-- The actual multiplier `1 - p_s` sends a decoded source coordinate into
all four backward input spaces. Each profile has norm at most the source
norm, with the same activation centers and widths in both sets of weights. -/
theorem memLp_terminalInputProfile_one_sub_joinSymbol
    {μ : Measure (ℝ × Space)}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hlim : Tendsto A atTop atTop)
    (hB : Tendsto B atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hC : 1 ≤ C)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B i)
    (ha : ∀ᵐ z ∂μ, 0 < z.1) (u : Lp ℂ 2 μ) :
    let F := sourceDecode H f W[hB] u
    let m := fun z ↦ 1 - joinSymbol h δ z
    ∀ p ∈ backwardWavePairs, MemLp (terminalInputProfile h δ γ A t p m F) 2 μ ∧
      lpNorm (terminalInputProfile h δ γ A t p m F) 2 μ ≤ sourceXNorm μ H f W[hB] u := by
  have hweight : Measurable W[hB] ∧ ∀ z, 0 < W[hB] z :=
    measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ C⁻¹
  have hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W[hB] z := by
    filter_upwards [ha] with z hz
    have he : Real.exp (-δ * z.1) < 1 := by
      rw [Real.exp_lt_one_iff, neg_mul]
      exact neg_neg_of_pos (mul_pos hδ hz)
    exact ⟨mul_pos hh (Real.exp_pos _), (mul_lt_of_lt_one_right hh he).trans_le hh₁,
      hweight.2 z⟩
  refine memLp_terminalInputProfile_and_lpNorm_le_sourceXNorm ht hlim hweight.1 hpos
    (m := fun z ↦ 1 - joinSymbol h δ z)
    (measurable_const.sub (measurable_joinSymbol h δ)) ?_ ?_ ?_ u
  · exact Eventually.of_forall fun z ↦ by
      obtain ⟨h₀, h₁⟩ := joinSymbol_mem_Icc (h := h) (δ := δ) z
      rw [Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
      exact sub_le_self _ h₀
  · filter_upwards [hpos] with z hz hne
    exact inv_pow_four_le_japaneseBracket_of_joinSymbol_ne_one hh hz.2.1
      (fun he ↦ hne (by rw [he, sub_self]))
  · filter_upwards [ha, hpos] with z hz hs hfreq
    exact sourcePlusWeight_smooth_eq_exp_on_highSet ht hA hB hh hh₁ hδ hC hdelay
      hz.le hs.2.1.le (mem_sourceHighSet_of_inv_pow_four_le hs.1 hs.2.1.le hfreq)

end NLW
