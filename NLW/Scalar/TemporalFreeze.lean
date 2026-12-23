module

public import NLW.Scalar.SmoothSchedule
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Freezing the threshold weights on short time intervals

The frozen weight retains its frequency dependence. A comparison between
different frequencies uses slack in the threshold factors.
-/

public section

namespace NLW

open Filter Set
open scoped Topology

/-- The paper weight for the smooth source schedule, with threshold factor `s`. -/
@[expose] noncomputable def smoothScheduleWeight {A : ℕ → ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s a freq : ℝ) : ℝ :=
  thresholdWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a)
    K (fun i ↦ smoothStageIncrement A t δ i a) (γ * a) s (sourceScheduleScale h δ a) freq

/-- Counting every reached threshold gives the paper formula, since the increments outside the
active set vanish. -/
theorem smoothScheduleWeight_eq_exp_level {A t K : ℕ → ℝ} {γ h δ s a freq : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hK : Monotone K) (hKlim : Tendsto K atTop atTop) (hs : 0 < s) :
    smoothScheduleWeight hB t K γ h δ s a freq =
      Real.exp (smoothLevel γ (δ / 32) A t
        ({i | s * K i ≤ sourceScheduleScale h δ a * freq} : Set ℕ).ncard a) :=
  thresholdWeight_smooth_eq_exp_level_of_count ht hB hK hKlim hs γ δ a _ freq

/-- At a fixed nonnegative time the frozen weight is bounded below by one
and above by the full exponential, uniformly over the entire frequency axis. -/
theorem smoothScheduleWeight_mem_Icc {A t K : ℕ → ℝ} {γ h δ s a freq : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    smoothScheduleWeight hB t K γ h δ s a freq ∈
      Icc 1 (Real.exp (smoothLevelLimit γ (δ / 32) A t a)) := by
  let S := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a
  let J := thresholdLevels S K s (sourceScheduleScale h δ a * freq)
  let D := fun i ↦ smoothStageIncrement A t δ i a
  have hD (i : ℕ) : 0 ≤ D i := mul_nonneg (by positivity) (levelActivation_nonneg (ht i) _)
  have hsub : J ⊆ S := fun _ hi ↦ (mem_thresholdLevels.mp hi).1
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
  change Real.exp (γ * a + ∑ i ∈ J, D i) ∈ Icc 1 (Real.exp (γ * a + ∑ i ∈ S, D i))
  exact ⟨Real.one_le_exp_iff.mpr (add_nonneg (mul_nonneg hγ ha) (Finset.sum_nonneg fun i _ ↦ hD i)),
    Real.exp_le_exp.mpr (add_le_add (le_refl _)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hD i))⟩

private theorem stage_increment_time_bounds {A t : ℕ → ℝ} {δ a b : ℝ}
    (hδ : 0 ≤ δ) (hab : a ≤ b) (i : ℕ) :
    0 ≤ smoothStageIncrement A t δ i b - smoothStageIncrement A t δ i a ∧
      smoothStageIncrement A t δ i b - smoothStageIncrement A t δ i a ≤
        (δ / 32) * (b - a) := by
  have hd (x : ℝ) := hasDerivAt_levelActivation (t i) x
  have hm := monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (deriv_levelActivation_mem_Icc (t i) x).1)
  have hupper := image_sub_le_mul_sub_of_deriv_le (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (deriv_levelActivation_mem_Icc (t i) x).2) (sub_le_sub_right hab (A i))
  have hcoef : 0 ≤ δ / 32 := by positivity
  simp only [smoothStageIncrement, ← mul_sub]
  exact ⟨mul_nonneg hcoef (sub_nonneg.mpr (hm (sub_le_sub_right hab _))),
    mul_le_mul_of_nonneg_left (by linarith only [hupper]) hcoef⟩

private theorem weight_on_later_stages {A t K : ℕ → ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) {γ h δ s a b freq : ℝ} (hab : a ≤ b) :
    smoothScheduleWeight hB t K γ h δ s a freq =
      thresholdWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB b)
        K (fun i ↦ smoothStageIncrement A t δ i a) (γ * a) s (sourceScheduleScale h δ a) freq := by
  unfold smoothScheduleWeight thresholdWeight
  congr 2
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨hiA, hiK⟩ := mem_thresholdLevels.mp hi
    exact mem_thresholdLevels.mpr
      ⟨mem_sourceActiveLevels.mpr ((mem_sourceActiveLevels.mp hiA).trans hab), hiK⟩
  · intro i hi hnot
    have ha : a ≤ A i := by
      have hstart : ¬ A i - Real.sqrt (A i) ≤ a := fun ha ↦ hnot
        (mem_thresholdLevels.mpr ⟨mem_sourceActiveLevels.mpr ha, (mem_thresholdLevels.mp hi).2⟩)
      exact (le_of_not_ge hstart).trans (sub_le_self _ (Real.sqrt_nonneg _))
    rw [smoothStageIncrement, levelActivation_eq_zero (ht i) (sub_nonpos.mpr ha), mul_zero]

private theorem weight_on_fixed_stages_time_bounds {A t K : ℕ → ℝ}
    (S : Finset ℕ) {γ δ s H freq a b : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hab : a ≤ b) :
    let U := fun x ↦ thresholdWeight S K (fun i ↦ smoothStageIncrement A t δ i x)
      (γ * x) s H freq
    U a ≤ U b ∧ U b ≤ Real.exp ((γ + (δ / 32) * S.card) * (b - a)) * U a := by
  let T := thresholdLevels S K s (H * freq)
  let D := fun i x ↦ smoothStageIncrement A t δ i x
  change Real.exp (γ * a + ∑ i ∈ T, D i a) ≤ Real.exp (γ * b + ∑ i ∈ T, D i b) ∧
    Real.exp (γ * b + ∑ i ∈ T, D i b) ≤
      Real.exp ((γ + (δ / 32) * S.card) * (b - a)) * Real.exp (γ * a + ∑ i ∈ T, D i a)
  have hT : T ⊆ S := fun _ hi ↦ (mem_thresholdLevels.mp hi).1
  have hcard : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hT
  have hdiff : (∑ i ∈ T, D i b) - (∑ i ∈ T, D i a) ≤
      (S.card : ℝ) * ((δ / 32) * (b - a)) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ ∈ T, (δ / 32) * (b - a) :=
        Finset.sum_le_sum fun i _ ↦ (stage_increment_time_bounds hδ hab i).2
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  constructor
  · apply Real.exp_le_exp.mpr
    exact add_le_add (mul_le_mul_of_nonneg_left hab hγ)
      (Finset.sum_le_sum fun i _ ↦ sub_nonneg.mp (stage_increment_time_bounds hδ hab i).1)
  · rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hdiff]

private theorem thresholdWeight_le_of_scaled_subset {S : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ s s' H H' x y : ℝ} (hΔ : ∀ i ∈ S, 0 ≤ Δ i)
    (hsub : thresholdLevels S K s (H * x) ⊆ thresholdLevels S K s' (H' * y)) :
    thresholdWeight S K Δ F₀ s H x ≤ thresholdWeight S K Δ F₀ s' H' y := by
  have h := thresholdWeight_le_of_subset (F₀ := F₀) (H := 1) (freq := H * x)
    (μ := H' * y) hΔ (by simpa only [one_mul] using hsub)
  simpa only [thresholdWeight, one_mul] using h

private theorem source_scale_pos {h : ℝ} (hh : 0 < h) (δ a : ℝ) :
    0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)

private theorem source_scale_eq_mul_exp (h δ a b : ℝ) :
    sourceScheduleScale h δ b = sourceScheduleScale h δ a * Real.exp (-(δ * (b - a))) := by
  simp only [sourceScheduleScale, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem source_scale_eq_exp_log {h : ℝ} (hh : 0 < h) (δ a : ℝ) :
    sourceScheduleScale h δ a = Real.exp (-(δ * a + Real.log h⁻¹)) := by
  rw [neg_add, Real.exp_add, ← Real.log_inv, inv_inv, Real.exp_log hh,
    sourceScheduleScale, neg_mul, mul_comm]

private theorem cast_succ_le_threshold {K : ℕ → ℝ} (hK₀ : 1 ≤ K 0)
    (hK : ∀ i, 2 * K i ≤ K (i + 1)) (i : ℕ) : (i : ℝ) + 1 ≤ K i := by
  induction i with
  | zero => simpa only [Nat.cast_zero, zero_add] using hK₀
  | succ i hi =>
    rw [Nat.cast_succ]
    have h := hK i
    linarith only [hi, h, Nat.cast_nonneg (α := ℝ) i]

private theorem active_card_le_log_inv_scale {A t K : ℕ → ℝ} {h δ b : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hK₀ : 1 ≤ K 0) (hK : ∀ i, 2 * K i ≤ K (i + 1))
    (hcap : ∀ i, A i - Real.sqrt (A i) ≤ b →
      K i ≤ Real.log (sourceScheduleScale h δ b)⁻¹ ^ (1 / 16 : ℝ))
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ b)⁻¹) :
    ((sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB b).card : ℝ) ≤
      Real.log (sourceScheduleScale h δ b)⁻¹ := by
  let S := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB b
  change (S.card : ℝ) ≤ _
  have hrange : S = Finset.range S.card :=
    sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hgap) b
  rcases hn : S.card with _ | i
  · simpa only [Nat.cast_zero] using zero_le_one.trans hL
  · have hi : i ∈ S := by rw [hrange, hn]; exact Finset.mem_range.mpr (Nat.lt_succ_self i)
    rw [Nat.cast_succ]
    exact (cast_succ_le_threshold hK₀ hK i).trans
      ((hcap i (mem_sourceActiveLevels.mp hi)).trans
        (Real.rpow_le_self_of_one_le hL (by norm_num)))

private theorem exists_temporal_freeze_time {h δ γ ρ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hρ : 1 < ρ) :
    ∃ T : ℝ, ∀ a, T ≤ a →
      1 ≤ δ * a + Real.log h⁻¹ ∧ sourceScheduleScale h δ a ≤ 1 ∧
      Real.exp (2 * δ * sourceScheduleScale h δ a) ≤ ρ ∧
      2 * (γ + (δ / 32) * (δ * a + Real.log h⁻¹ + 2 * δ)) *
        sourceScheduleScale h δ a ≤ Real.log 2 := by
  have hL : Tendsto (fun a : ℝ ↦ δ * a + Real.log h⁻¹) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hδ)
  have hH : Tendsto (sourceScheduleScale h δ) atTop (𝓝 0) := by
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hL).congr
      (fun a ↦ (source_scale_eq_exp_log hh δ a).symm)
  have hdecay : Tendsto
      (fun x : ℝ ↦ 2 * (γ + (δ / 32) * (x + 2 * δ)) * Real.exp (-x)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * (γ + (δ / 32) * (2 * δ)))
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (δ / 16)
    have hs := h1.add h2
    simp only [mul_zero, add_zero, pow_one] at hs
    exact hs.congr (fun x ↦ by ring)
  have hdecay' := hdecay.comp hL
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hsmall := (tendsto_order.1 hH).2 (min 1 (Real.log ρ / (2 * δ))) (by positivity)
  have hlate := (hL.eventually_ge_atTop 1).and (hsmall.and
    ((tendsto_order.1 hdecay').2 _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hlate
  refine ⟨T, fun a ha ↦ ?_⟩
  obtain ⟨hla, hhsmall, hd⟩ := hT a ha
  refine ⟨hla, (hhsmall.trans_le (min_le_left _ _)).le, ?_, ?_⟩
  · rw [← Real.exp_log (zero_lt_one.trans hρ), Real.exp_le_exp]
    have hs := hhsmall.trans_le (min_le_right _ _)
    exact (mul_comm (2 * δ) _ ▸ (lt_div_iff₀ (by positivity : 0 < 2 * δ)).mp hs).le
  · simpa only [Function.comp_def, ← source_scale_eq_exp_log hh] using hd.le

/-- On short forward intervals the inverse temporal multiplier changes by at most
the factor by which the inverse source scale changes. -/
theorem source_schedule_mu_inv_sandwich {h δ a b freq ρ : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hab : a ≤ b) (hfreq : 0 ≤ freq)
    (hρ : Real.exp (δ * (b - a)) ≤ ρ) :
    (freq + (sourceScheduleScale h δ b)⁻¹)⁻¹ ≤ (freq + (sourceScheduleScale h δ a)⁻¹)⁻¹ ∧
      (freq + (sourceScheduleScale h δ a)⁻¹)⁻¹ ≤ ρ * (freq + (sourceScheduleScale h δ b)⁻¹)⁻¹ := by
  let H := sourceScheduleScale h δ
  have ha := source_scale_pos hh δ a
  have hb := source_scale_pos hh δ b
  have hea : 1 ≤ Real.exp (δ * (b - a)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hδ (sub_nonneg.mpr hab))
  have heq : (H b)⁻¹ = Real.exp (δ * (b - a)) * (H a)⁻¹ := by
    have hs : H b = H a * Real.exp (-(δ * (b - a))) := source_scale_eq_mul_exp h δ a b
    rw [hs, mul_inv_rev, Real.exp_neg, inv_inv]
  have hpos : 0 < freq + (H a)⁻¹ := add_pos_of_nonneg_of_pos hfreq (inv_pos.mpr ha)
  have hpos' : 0 < freq + (H b)⁻¹ := add_pos_of_nonneg_of_pos hfreq (inv_pos.mpr hb)
  change (freq + (H b)⁻¹)⁻¹ ≤ (freq + (H a)⁻¹)⁻¹ ∧
    (freq + (H a)⁻¹)⁻¹ ≤ ρ * (freq + (H b)⁻¹)⁻¹
  constructor
  · apply inv_anti₀ hpos
    rw [heq]
    exact add_le_add (le_refl freq) (le_mul_of_one_le_left (inv_nonneg.mpr ha.le) hea)
  · rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos hpos', one_mul, mul_add, heq]
    exact add_le_add (le_mul_of_one_le_left hfreq (hea.trans hρ))
      (mul_le_mul_of_nonneg_right hρ (inv_nonneg.mpr ha.le))

/-- The time comparison of the paper weights. Taking `r = 1` compares the same frequency. Larger `r`
also allows the two frequencies to differ by a factor at most `r`, if the threshold factors have the
stated slack. The starting time can be chosen using only `h, δ, γ, r, s, s₁, s₂`. -/
theorem exists_smoothScheduleWeight_time_sandwich
    {h δ γ r s s₁ s₂ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (hr : 1 ≤ r) (hs₂ : 0 < s₂) (hss₁ : r * s₁ ≤ s) (hs₁s₂ : r * s₂ < s₁) :
    ∃ T : ℝ, ∀ {A t K : ℕ → ℝ}
      (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        K i ≤ Real.log (sourceScheduleScale h δ a)⁻¹ ^ (1 / 16 : ℝ)) →
      ∀ a, T ≤ a → ∀ b ∈ Icc a (a + 2 * sourceScheduleScale h δ a),
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ r * y → y ≤ r * x →
        smoothScheduleWeight hB t K γ h δ s b x ≤
          2 * smoothScheduleWeight hB t K γ h δ s₁ a y ∧
        smoothScheduleWeight hB t K γ h δ s₁ a y ≤
          smoothScheduleWeight hB t K γ h δ s₂ b x ∧
        (x + (sourceScheduleScale h δ b)⁻¹)⁻¹ ≤ (x + (sourceScheduleScale h δ a)⁻¹)⁻¹ ∧
        (x + (sourceScheduleScale h δ a)⁻¹)⁻¹ ≤ 2 * (x + (sourceScheduleScale h δ b)⁻¹)⁻¹ := by
  let ρ := min 2 (s₁ / (r * s₂))
  have hrs : 0 < r * s₂ := mul_pos (zero_lt_one.trans_le hr) hs₂
  have hρ : 1 < ρ := lt_min (by norm_num) ((lt_div_iff₀ hrs).mpr (by simpa using hs₁s₂))
  obtain ⟨T, hT⟩ := exists_temporal_freeze_time (γ := γ) hh hδ hρ
  refine ⟨max 0 T, ?_⟩
  intro A t K hB ht hgap hK₀ hK hcap a ha b hb x y hx _hy hxy hyx
  let H := sourceScheduleScale h δ
  let S := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB b
  obtain ⟨hLa, hHa, he₀, hsmall⟩ := hT a ((le_max_right _ _).trans ha)
  have haH := source_scale_pos hh δ a
  have hdt : 0 ≤ b - a := sub_nonneg.mpr hb.1
  have hdt' : b - a ≤ 2 * H a := by linarith only [hb.2]
  have he : Real.exp (δ * (b - a)) ≤ ρ := by
    apply le_trans (Real.exp_le_exp.mpr _) he₀
    calc
      δ * (b - a) ≤ δ * (2 * H a) := mul_le_mul_of_nonneg_left hdt' hδ.le
      _ = _ := by ring
  have hscale : H b = H a * Real.exp (-(δ * (b - a))) := source_scale_eq_mul_exp h δ a b
  have hscale₁ : H b ≤ H a := by
    rw [hscale]
    exact mul_le_of_le_one_right haH.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ.le hdt)))
  have hscale₂ : H a = Real.exp (δ * (b - a)) * H b := by
    rw [hscale, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hKnonneg (i : ℕ) : 0 ≤ K i :=
    (by positivity : 0 ≤ (i : ℝ) + 1).trans (cast_succ_le_threshold hK₀ hK i)
  have hΔ (c : ℝ) : ∀ i ∈ S, 0 ≤ smoothStageIncrement A t δ i c := fun i _ ↦
    mul_nonneg (by positivity) (levelActivation_nonneg (ht i) _)
  have hLb : 1 ≤ Real.log (H b)⁻¹ := by
    rw [log_inv_sourceScheduleScale hh]
    exact hLa.trans (add_le_add (mul_le_mul_of_nonneg_left hb.1 hδ.le) (le_refl _))
  have hcard := active_card_le_log_inv_scale hB ht hgap hK₀ hK (fun i hi ↦ hcap i b hi) hLb
  have hcard' : (S.card : ℝ) ≤ δ * a + Real.log h⁻¹ + 2 * δ := by
    rw [log_inv_sourceScheduleScale hh] at hcard
    have htime : b - a ≤ 2 := hdt'.trans (by linarith only [hHa])
    have htime' := mul_le_mul_of_nonneg_left htime hδ.le
    exact hcard.trans (by linarith only [htime'])
  have hc : (γ + (δ / 32) * S.card) * (b - a) ≤ Real.log 2 := by
    have hslope : γ + (δ / 32) * S.card ≤
        γ + (δ / 32) * (δ * a + Real.log h⁻¹ + 2 * δ) :=
      add_le_add (le_refl γ) (mul_le_mul_of_nonneg_left hcard' (by positivity))
    calc
      _ ≤ (γ + (δ / 32) * (δ * a + Real.log h⁻¹ + 2 * δ)) * (2 * H a) :=
        mul_le_mul hslope hdt' hdt ((by positivity : 0 ≤ γ + (δ / 32) * S.card).trans hslope)
      _ = 2 * (γ + (δ / 32) * (δ * a + Real.log h⁻¹ + 2 * δ)) * H a := by ring
      _ ≤ Real.log 2 := hsmall
  have hexp : Real.exp ((γ + (δ / 32) * S.card) * (b - a)) ≤ 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    exact hc
  have hleft : thresholdLevels S K s (H b * x) ⊆ thresholdLevels S K s₁ (H a * y) := by
    intro i hi
    obtain ⟨hiS, hiK⟩ := mem_thresholdLevels.mp hi
    refine mem_thresholdLevels.mpr ⟨hiS, ?_⟩
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hr)
    calc
      r * (s₁ * K i) = (r * s₁) * K i := by ring
      _ ≤ s * K i := mul_le_mul_of_nonneg_right hss₁ (hKnonneg i)
      _ ≤ H b * x := hiK
      _ ≤ H a * (r * y) := mul_le_mul hscale₁ hxy hx haH.le
      _ = r * (H a * y) := by ring
  have hright : thresholdLevels S K s₁ (H a * y) ⊆ thresholdLevels S K s₂ (H b * x) := by
    intro i hi
    obtain ⟨hiS, hiK⟩ := mem_thresholdLevels.mp hi
    let q := Real.exp (δ * (b - a))
    have hq : 0 < q := Real.exp_pos _
    have hqr : q * (r * s₂) ≤ s₁ :=
      (le_div_iff₀ hrs).mp (he.trans (min_le_right _ _))
    refine mem_thresholdLevels.mpr ⟨hiS, ?_⟩
    apply le_of_mul_le_mul_left _ (mul_pos hq (zero_lt_one.trans_le hr))
    calc
      (q * r) * (s₂ * K i) = (q * (r * s₂)) * K i := by ring
      _ ≤ s₁ * K i := mul_le_mul_of_nonneg_right hqr (hKnonneg i)
      _ ≤ H a * y := hiK
      _ ≤ H a * (r * x) := mul_le_mul_of_nonneg_left hyx haH.le
      _ = (q * r) * (H b * x) := by rw [hscale₂]; ring
  rw [weight_on_later_stages hB ht hb.1]
  have hμ := source_schedule_mu_inv_sandwich hh hδ.le hb.1 hx (he.trans (min_le_left _ _))
  have htime := weight_on_fixed_stages_time_bounds (A := A) (t := t) (K := K) S
    (s := s₁) (H := H a) (freq := y) hγ hδ.le hb.1
  have hcompL := thresholdWeight_le_of_scaled_subset (F₀ := γ * b) (hΔ b) hleft
  have hcompR := thresholdWeight_le_of_scaled_subset (F₀ := γ * b) (hΔ b) hright
  refine ⟨?_, ?_, hμ.1, hμ.2⟩
  · unfold smoothScheduleWeight
    exact hcompL.trans (htime.2.trans (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le))
  · unfold smoothScheduleWeight
    exact htime.1.trans hcompR

/-- On a dyadic shell, the temporal inverse multiplier is controlled by the
left endpoint of the shell, with loss at most two. -/
theorem source_schedule_mu_inv_dyadic {h δ a freq : ℝ} (hh : 0 < h) (k : ℕ)
    (hf : freq ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :
    (freq + (sourceScheduleScale h δ a)⁻¹)⁻¹ ≤
      ((2 : ℝ) ^ k + (sourceScheduleScale h δ a)⁻¹)⁻¹ ∧
    ((2 : ℝ) ^ k + (sourceScheduleScale h δ a)⁻¹)⁻¹ ≤
      2 * (freq + (sourceScheduleScale h δ a)⁻¹)⁻¹ := by
  let w := (sourceScheduleScale h δ a)⁻¹
  have hw : 0 < w := inv_pos.mpr (source_scale_pos hh δ a)
  have hk : 0 < (2 : ℝ) ^ k := by positivity
  have hM : 0 < (2 : ℝ) ^ k + w := add_pos hk hw
  have hμ : 0 < freq + w := add_pos (hk.trans_le hf.1) hw
  refine ⟨inv_anti₀ hM (add_le_add hf.1 (le_refl w)), ?_⟩
  change ((2 : ℝ) ^ k + w)⁻¹ ≤ 2 * (freq + w)⁻¹
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hM hμ, one_mul]
  have hu := hf.2
  change freq < (2 : ℝ) ^ (k + 1) at hu
  rw [pow_succ] at hu
  linarith only [hu, hw]

/-- Frequencies in the same dyadic shell differ by at most a factor of two.
Thus `r = 2` in the time sandwich allows comparison throughout a shell when
the threshold factors have the corresponding slack. -/
theorem dyadic_freq_le_two_mul {x y : ℝ} {k : ℕ}
    (hx : x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)))
    (hy : y ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :
    x ≤ 2 * y := by
  calc
    x ≤ (2 : ℝ) ^ (k + 1) := hx.2.le
    _ = 2 * (2 : ℝ) ^ k := by rw [pow_succ, mul_comm]
    _ ≤ 2 * y := mul_le_mul_of_nonneg_left hy.1 (by norm_num)

/-- The first threshold has a jump of exactly the exponential of the first
smooth increment once that stage is active. -/
theorem smoothScheduleWeight_first_jump {A t K : ℕ → ℝ} {γ h δ s a x y : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hK : StrictMono K) (hs : 0 < s) (ha : A 0 - Real.sqrt (A 0) ≤ a)
    (hx : sourceScheduleScale h δ a * x < s * K 0)
    (hy : sourceScheduleScale h δ a * y = s * K 0) :
    smoothScheduleWeight hB t K γ h δ s a y =
      Real.exp (smoothStageIncrement A t δ 0 a) * smoothScheduleWeight hB t K γ h δ s a x := by
  let S := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a
  have hlow : thresholdLevels S K s (sourceScheduleScale h δ a * x) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (not_le_of_gt hx)
      ((mul_le_mul_of_nonneg_left (hK.monotone (Nat.zero_le i)) hs.le).trans
        (mem_thresholdLevels.mp hi).2)
  have hhigh : thresholdLevels S K s (sourceScheduleScale h δ a * y) = {0} := by
    ext i
    rw [Finset.mem_singleton, mem_thresholdLevels, hy]
    constructor
    · intro hi
      exact (Nat.eq_zero_or_pos i).resolve_right fun hi₀ ↦
        (not_le_of_gt (mul_lt_mul_of_pos_left (hK hi₀) hs)) hi.2
    · rintro rfl
      exact ⟨mem_sourceActiveLevels.mpr ha, le_rfl⟩
  change thresholdWeight S K _ _ s _ y = _ * thresholdWeight S K _ _ s _ x
  rw [thresholdWeight, thresholdWeight, hlow, hhigh, Finset.sum_empty, Finset.sum_singleton,
    add_zero, ← Real.exp_add, add_comm (γ * a)]

/-- Arbitrarily late dyadic shells contain an arbitrarily large weight ratio
at a single threshold factor. The upper frequency can be taken at the first
jump, strictly inside the shell. -/
theorem exists_dyadic_smoothScheduleWeight_jump {A t K : ℕ → ℝ} {γ h δ s : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hK : StrictMono K) (hK₀ : 0 < K 0) (hwidth : 0 < t 0)
    (hh : 0 < h) (hδ : 0 < δ) (hs : 0 < s) (T B : ℝ) :
    ∃ (a : ℝ) (k : ℕ) (x y : ℝ), T ≤ a ∧
      x ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∧
      y ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ∧
      Real.exp B * smoothScheduleWeight hB t K γ h δ s a x <
        smoothScheduleWeight hB t K γ h δ s a y := by
  let L := max T (A 0 + t 0 + max 0 ((B + 1) / (δ / 32)))
  have hL := source_scale_pos hh δ L
  have hq : 0 < s * K 0 := mul_pos hs hK₀
  have hν : 0 < δ / 32 := by positivity
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k, hk⟩ := (hpow.eventually_ge_atTop ((s * K 0) / sourceScheduleScale h δ L)).exists
  let x := (2 : ℝ) ^ k
  let y := (3 / 2 : ℝ) * x
  have hx : 0 < x := by dsimp [x]; positivity
  have hxy : x < y := by dsimp [y]; linarith only [hx]
  have hy : 0 < y := hx.trans hxy
  have hfreqL : s * K 0 ≤ sourceScheduleScale h δ L * y :=
    ((div_le_iff₀' hL).mp hk).trans (mul_le_mul_of_nonneg_left hxy.le hL.le)
  let a := Real.log (h * y / (s * K 0)) / δ
  have harg : -δ * a = -Real.log (h * y / (s * K 0)) := by
    dsimp only [a]
    field_simp [hδ.ne']
  have hfreqA : sourceScheduleScale h δ a * y = s * K 0 := by
    rw [sourceScheduleScale, harg, Real.exp_neg, Real.exp_log (div_pos (mul_pos hh hy) hq)]
    field_simp [hh.ne', hy.ne', hq.ne']
  have ha : L ≤ a := by
    by_contra! haL
    have hscl : sourceScheduleScale h δ L < sourceScheduleScale h δ a := by
      unfold sourceScheduleScale
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_neg_left haL (neg_lt_zero.mpr hδ))) hh
    exact (not_lt_of_ge hfreqL) ((mul_lt_mul_of_pos_right hscl hy).trans_eq hfreqA)
  have ha₀ : A 0 + t 0 ≤ a :=
    (le_add_of_nonneg_right (le_max_left _ _)).trans ((le_max_right _ _).trans ha)
  have hleft : A 0 - Real.sqrt (A 0) ≤ a := by
    linarith only [ha₀, hwidth, Real.sqrt_nonneg (A 0)]
  have hbelow : sourceScheduleScale h δ a * x < s * K 0 :=
    (mul_lt_mul_of_pos_left hxy (source_scale_pos hh δ a)).trans_eq hfreqA
  have hjump := smoothScheduleWeight_first_jump (t := t) (γ := γ) hB hK hs hleft hbelow hfreqA
  have htlarge : (B + 1) / (δ / 32) ≤ a - A 0 - t 0 := by
    have h₁ : (B + 1) / (δ / 32) ≤ max 0 ((B + 1) / (δ / 32)) := le_max_right _ _
    have h₂ : A 0 + t 0 + max 0 ((B + 1) / (δ / 32)) ≤ a := (le_max_right _ _).trans ha
    linarith only [h₁, h₂]
  have hgrowth : B < smoothStageIncrement A t δ 0 a := by
    rw [smoothStageIncrement, levelActivation_eq_add_sub hwidth (by linarith only [ha₀])]
    have hinc := (div_le_iff₀ hν).mp htlarge
    have hbase := mul_nonneg hν.le (levelActivation_nonneg hwidth (t 0))
    rw [mul_add]
    linarith only [hinc, hbase]
  have hshell : (2 : ℝ) ^ (k + 1) = 2 * x := by rw [pow_succ, mul_comm]
  refine ⟨a, k, x, y, (le_max_left _ _).trans ha, ⟨le_rfl, ?_⟩, ⟨hxy.le, ?_⟩, ?_⟩
  · rw [hshell]
    linarith only [hx]
  · rw [hshell]
    dsimp only [y]
    linarith only [hx]
  · rw [hjump]
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hgrowth) (Real.exp_pos _)

end NLW
