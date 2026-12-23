module

public import NLW.Scalar.TemporalFreeze
public import NLW.Scalar.WeightedProduct
public import NLW.Scalar.WeylTail

import NLW.Scalar.WeylBound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shifted Fourier weights for the temporal estimate -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal

variable {A t K : ℕ → ℝ}
  (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "W" => smoothScheduleWeight hB t K
local notation "H" => sourceScheduleScale
local notation "S" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB

/-- A shift smaller than the gap between the first possible thresholds cannot
increase the output schedule weight. -/
theorem smoothScheduleWeight_shift_le {γ h δ a s s' κ : ℝ}
    (ht : ∀ i, 0 < t i) (hδ : 0 ≤ δ) (hs : s ≤ s')
    (hK : ∀ i, κ ≤ K i) (hh : 0 < h) {x z : Space}
    (hz : ‖z‖ < (s' - s) * κ / H h δ a) :
    W γ h δ s' a (japaneseBracket x) ≤ W γ h δ s a (japaneseBracket (x - z)) := by
  have hH : 0 < H h δ a := mul_pos hh (Real.exp_pos _)
  have hgap := (lt_div_iff₀ hH).mp hz
  have hbr := japaneseBracket_add_le (x - z) z
  rw [sub_add_cancel] at hbr
  apply thresholdWeight_le_of_subset
    (fun i _ ↦ mul_nonneg (by positivity) (levelActivation_nonneg (ht i) _))
  intro i hi
  obtain ⟨hiS, hi⟩ := mem_thresholdLevels.mp hi
  refine mem_thresholdLevels.mpr ⟨hiS, ?_⟩
  have hbr' := mul_le_mul_of_nonneg_left hbr hH.le
  rw [mul_add] at hbr'
  have hκ' := mul_le_mul_of_nonneg_left (hK i) (sub_nonneg.mpr hs)
  linarith only [hi, hbr', hκ', hgap]

/-- For an arbitrary shift the schedule cost is at most one logarithmic
increment per active stage. -/
theorem smoothScheduleWeight_le_stage_loss {γ h δ a s s' x y : ℝ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    W γ h δ s' a x ≤ (H h δ a) ^ (-((S a).card : ℝ) / 32) * W γ h δ s a y := by
  have hH : 0 < H h δ a := mul_pos hh (Real.exp_pos _)
  let D := fun i ↦ smoothStageIncrement A t δ i a
  let T := thresholdLevels (S a) K s' (H h δ a * x)
  let U := thresholdLevels (S a) K s (H h δ a * y)
  have hb (i : ℕ) := smoothStageIncrement_bounds (ht i) (hA i) hh hh₁ hδ ha
  have hsum : ∑ i ∈ T, D i ≤ ∑ i ∈ S a, D i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ (mem_thresholdLevels.mp hi).1)
      (fun i _ _ ↦ (hb i).1)
  have hL := smoothLevelLimit_sub_le_active_card ht hA hB hh hh₁ hδ ha γ
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB, sourceFullExponent, add_sub_cancel_left] at hL
  have hU : 0 ≤ ∑ i ∈ U, D i := Finset.sum_nonneg fun i _ ↦ (hb i).1
  change Real.exp (γ * a + ∑ i ∈ T, D i) ≤ _ * Real.exp (γ * a + ∑ i ∈ U, D i)
  rw [Real.rpow_def_of_pos hH, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_inv] at hL
  linarith only [hsum, hU, hL]

/-- The scale used to measure a spatial symbol in the time estimate. -/
@[expose] noncomputable def temporalMu (H₀ : ℝ) (x : Space) : ℝ :=
  japaneseBracket x + H₀⁻¹

/-- Optional fourth-order factor and common powers of the bracket and the
temporal scale. Taking the fourth-order exponent to be zero removes that factor. -/
@[expose] noncomputable def temporalSpatialFactor (H₀ : ℝ) (k : ℕ) (r q : ℝ)
    (x : Space) : ℝ :=
  thresholdD4 H₀ (japaneseBracket x) ^ k * japaneseBracket x ^ r * temporalMu H₀ x ^ q

private theorem temporalMu_pos {H₀ : ℝ} (hH : 0 < H₀) (x : Space) :
    0 < temporalMu H₀ x :=
  add_pos (japaneseBracket_pos _) (inv_pos.mpr hH)

private theorem temporalSpatialFactor_pos {H₀ : ℝ} (hH : 0 < H₀) (k : ℕ)
    (r q : ℝ) (x : Space) : 0 < temporalSpatialFactor H₀ k r q x :=
  mul_pos (mul_pos (pow_pos (thresholdD4_pos H₀ _) _)
    (Real.rpow_pos_of_pos (japaneseBracket_pos _) _))
    (Real.rpow_pos_of_pos (temporalMu_pos hH _) _)

private theorem measurable_temporalSpatialFactor (H₀ : ℝ) (k : ℕ) (r q : ℝ) :
    Measurable (temporalSpatialFactor H₀ k r q) := by
  have hbr : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  exact (((continuous_thresholdD4 H₀).measurable.comp hbr).pow_const k |>.mul
    (hbr.pow_const r)).mul ((hbr.add_const H₀⁻¹).pow_const q)

private theorem rpow_le_shift_factor {x y b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hb : 0 < b) (hxy : x ≤ b * y) (hyx : y ≤ b * x) (r : ℝ) :
    x ^ r ≤ b ^ |r| * y ^ r := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr, ← Real.mul_rpow hb.le hy.le]
    exact Real.rpow_le_rpow hx.le hxy hr
  · have hr' := le_of_not_ge hr
    rw [abs_of_nonpos hr', Real.rpow_neg_eq_inv_rpow, ← Real.mul_rpow
      (inv_nonneg.mpr hb.le) hy.le, ← div_eq_inv_mul]
    exact Real.rpow_le_rpow_of_nonpos (div_pos hy hb)
      ((div_le_iff₀ hb).mpr (by simpa only [mul_comm] using hyx)) hr'

private theorem spatial_comparisons {H₀ : ℝ} (hH : 0 < H₀) (x z : Space) :
    let b := 2 * japaneseBracket z
    let y := x - z
    japaneseBracket x ≤ b * japaneseBracket y ∧
    japaneseBracket y ≤ b * japaneseBracket x ∧
    temporalMu H₀ x ≤ b * temporalMu H₀ y ∧
    temporalMu H₀ y ≤ b * temporalMu H₀ x := by
  intro b y
  have hb : 1 ≤ b := by
    dsimp [b]
    linarith only [one_le_japaneseBracket z]
  have hxy : japaneseBracket x ≤ b * japaneseBracket y := by
    simpa only [y, b, sub_add_cancel] using japaneseBracket_add_le_mul (x - z) z
  have hyx : japaneseBracket y ≤ b * japaneseBracket x := by
    simpa only [y, b, sub_eq_add_neg, japaneseBracket_neg] using japaneseBracket_add_le_mul x (-z)
  have hInv := le_mul_of_one_le_left (inv_nonneg.mpr hH.le) hb
  refine ⟨hxy, hyx, ?_, ?_⟩
  · simpa only [temporalMu, mul_add] using add_le_add hxy hInv
  · simpa only [temporalMu, mul_add] using add_le_add hyx hInv

/-- The common polynomial factors cost at most eight bracket powers of the shift. -/
theorem temporalSpatialFactor_shift_le {H₀ r q : ℝ} {k : ℕ} (hH : 0 < H₀)
    (hk : k ≤ 1) (hrq : |r| + |q| ≤ 4) (x z : Space) :
    temporalSpatialFactor H₀ k r q x ≤
      (2 * japaneseBracket z) ^ 8 * temporalSpatialFactor H₀ k r q (x - z) := by
  let b := 2 * japaneseBracket z
  let y := x - z
  have hb : 1 ≤ b := by
    dsimp [b]
    linarith only [one_le_japaneseBracket z]
  have hb₀ := zero_lt_one.trans_le hb
  obtain ⟨hbr, hbr', hμ, hμ'⟩ := spatial_comparisons hH x z
  have hbrr := rpow_le_shift_factor (japaneseBracket_pos x) (japaneseBracket_pos y) hb₀ hbr hbr' r
  have hμq := rpow_le_shift_factor (temporalMu_pos hH x) (temporalMu_pos hH y) hb₀ hμ hμ' q
  have hd : thresholdD4 H₀ (japaneseBracket x) ^ k ≤
      b ^ 4 * thresholdD4 H₀ (japaneseBracket y) ^ k := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [pow_zero, pow_zero, mul_one]
      exact one_le_pow₀ hb
    · simp only [pow_one]
      have he : b - 1 + 1 = b := sub_add_cancel b 1
      simpa only [he] using thresholdD4_le_scaled hH.le (sub_nonneg.mpr hb) (japaneseBracket_pos x).le
        (by change japaneseBracket x ≤ (b - 1 + 1) * japaneseBracket y; rw [he]; exact hbr)
  have hdx : 0 ≤ thresholdD4 H₀ (japaneseBracket y) ^ k := pow_nonneg (thresholdD4_pos H₀ _).le _
  have hpx : 0 ≤ japaneseBracket x ^ r := Real.rpow_nonneg (japaneseBracket_pos x).le _
  have hpy : 0 ≤ japaneseBracket y ^ r := Real.rpow_nonneg (japaneseBracket_pos y).le _
  have hqx : 0 ≤ temporalMu H₀ x ^ q := Real.rpow_nonneg (temporalMu_pos hH x).le _
  have he : b ^ |r| * b ^ |q| ≤ b ^ (4 : ℕ) := by
    rw [← Real.rpow_add hb₀, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb hrq
  calc
    _ ≤ ((b ^ 4 * thresholdD4 H₀ (japaneseBracket y) ^ k) *
        (b ^ |r| * japaneseBracket y ^ r)) * (b ^ |q| * temporalMu H₀ y ^ q) := by
      unfold temporalSpatialFactor
      gcongr
    _ = (b ^ |r| * b ^ |q|) * (b ^ 4 * temporalSpatialFactor H₀ k r q y) := by
      unfold temporalSpatialFactor
      ring
    _ ≤ _ := by
      calc
        _ ≤ b ^ 4 * (b ^ 4 * temporalSpatialFactor H₀ k r q y) :=
          mul_le_mul_of_nonneg_right he
            (mul_nonneg (pow_nonneg hb₀.le _) (temporalSpatialFactor_pos hH k r q y).le)
        _ = _ := by rw [← mul_assoc, ← pow_add]

private theorem temporal_order_le {H₀ : ℝ} (hH : 0 < H₀) (m : ℕ) (x z : Space) :
    (temporalMu H₀ x ^ m)⁻¹ * japaneseBracket (x - z) ^ m ≤
      (2 * japaneseBracket z) ^ m := by
  have hbr : japaneseBracket (x - z) ≤ (2 * japaneseBracket z) * temporalMu H₀ x :=
    (spatial_comparisons hH x z).2.1.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (inv_nonneg.mpr hH.le))
      (mul_nonneg (by norm_num) (japaneseBracket_pos _).le))
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (temporalMu_pos hH x) _), ← mul_pow]
  exact pow_le_pow_left₀ (japaneseBracket_pos _).le hbr m


/-- Shifted weighted Young inequality for the Fourier transform of a compact
coefficient remainder. The symbol acts on the input frequency and the inverse
temporal power on the output. The bound holds at every natural order, including
orders zero, one and two. The polynomial scale may be held fixed at a cell
endpoint. -/
theorem smoothScheduleWeight_young {γ h δ a s s' κ H₀ r q M R : ℝ} {k m : ℕ}
    {c p v : Space → ℂ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hs : s ≤ s') (hK : ∀ i, κ ≤ K i)
    (hH₀ : 0 < H₀) (hk : k ≤ 1) (hrq : |r| + |q| ≤ 4)
    (hc : Measurable c) (hp : Measurable p) (hpord : ∀ x, ‖p x‖ ≤ japaneseBracket x ^ m)
    (hmoment : Integrable (fun z ↦ japaneseBracket z ^ (8 + m) * ‖c z‖))
    (hM : (∫ z, japaneseBracket z ^ (8 + m) * ‖c z‖) ≤ M)
    (hR : (H h δ a) ^ (-((S a).card : ℝ) / 32) *
      (∫ z in {z : Space | (s' - s) * κ / H h δ a ≤ ‖z‖},
        japaneseBracket z ^ (8 + m) * ‖c z‖) ≤ R) :
    let U := fun x : Space ↦ W γ h δ s a (japaneseBracket x) * temporalSpatialFactor H₀ k r q x
    let V := fun x : Space ↦ W γ h δ s' a (japaneseBracket x) *
      temporalSpatialFactor H₀ k r q x * (temporalMu H₀ x ^ m)⁻¹
    MemLp (fun x ↦ U x • v x) 2 volume →
      (∀ᵐ x : Space, Integrable (fun z ↦ c z * (p (x - z) * v (x - z)))) ∧
      MemLp (fun x ↦ V x • complexConvolution c (fun y ↦ p y * v y) x) 2 volume ∧
      lpNorm (fun x ↦ V x • complexConvolution c (fun y ↦ p y * v y) x) 2 volume ≤
        (2 : ℝ) ^ (8 + m) * (M + R) * lpNorm (fun x ↦ U x • v x) 2 volume := by
  intro U V hv
  let F := temporalSpatialFactor H₀ k r q
  let Q := fun z : Space ↦ japaneseBracket z ^ (8 + m) * ‖c z‖
  let T := {z : Space | (s' - s) * κ / H h δ a ≤ ‖z‖}
  let C := (H h δ a) ^ (-((S a).card : ℝ) / 32)
  let D := (2 : ℝ) ^ (8 + m)
  let B := fun z ↦ D * (Q z + C * T.indicator Q z)
  let L := fun x z : Space ↦ V x • (c z * (p (x - z) * v (x - z)))
  have hC : 0 < C := Real.rpow_pos_of_pos (mul_pos hh (Real.exp_pos _)) _
  have hD : 0 < D := by dsimp [D]; positivity
  have hT : MeasurableSet T := measurableSet_le measurable_const continuous_norm.measurable
  have hQ (z : Space) : 0 ≤ Q z := mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)
  have hB₀ (z : Space) : 0 ≤ B z :=
    mul_nonneg hD.le (add_nonneg (hQ z) (mul_nonneg hC.le (indicator_nonneg (fun _ _ ↦ hQ _) _)))
  have hBQ : Integrable B :=
    (hmoment.add ((hmoment.indicator hT).const_mul C)).const_mul D
  have hmass : (∫ z, B z) ≤ D * (M + R) := by
    rw [show (fun z ↦ B z) = fun z ↦ D * (Q z + C * T.indicator Q z) from rfl,
      integral_const_mul, integral_add hmoment ((hmoment.indicator hT).const_mul C),
      integral_const_mul, integral_indicator hT]
    exact mul_le_mul_of_nonneg_left (add_le_add hM hR) hD.le
  have hw (s₀ : ℝ) : Measurable (fun x : Space ↦ W γ h δ s₀ a (japaneseBracket x)) :=
    (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s₀).1.comp measurable_prodMk_left
  have hw₀ (s₀ : ℝ) (x : Space) : 0 < W γ h δ s₀ a (japaneseBracket x) := Real.exp_pos _
  have hF := measurable_temporalSpatialFactor H₀ k r q
  have hμ : Measurable (temporalMu H₀) :=
    lipschitzWith_japaneseBracket.continuous.measurable.add_const _
  have hU : Measurable U := (hw s).mul hF
  have hV : Measurable V := ((hw s').mul hF).mul (hμ.pow_const m).inv
  have hU₀ (x : Space) : 0 < U x := mul_pos (hw₀ s x) (temporalSpatialFactor_pos hH₀ k r q x)
  have hV₀ (x : Space) : 0 < V x :=
    mul_pos (mul_pos (hw₀ s' x) (temporalSpatialFactor_pos hH₀ k r q x))
      (inv_pos.mpr (pow_pos (temporalMu_pos hH₀ x) _))
  have hv' : AEStronglyMeasurable v volume := by
    refine (hU.inv.aestronglyMeasurable.smul hv.aestronglyMeasurable).congr (.of_forall fun x ↦ ?_)
    exact inv_smul_smul₀ (hU₀ x).ne' (v x)
  have hsub := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure Space))).comp
    (measurePreserving_sub_prod (volume : Measure Space) (volume : Measure Space)).quasiMeasurePreserving
  have hL : AEStronglyMeasurable (Function.uncurry L)
      ((volume : Measure Space).prod volume) :=
    (hV.comp measurable_fst).aestronglyMeasurable.smul
      ((hc.comp measurable_snd).aestronglyMeasurable.mul
        ((hp.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
          (hv'.comp_quasiMeasurePreserving hsub)))
  have hdom (x z : Space) : ‖L x z‖ ≤ B z * ‖U (x - z) • v (x - z)‖ := by
    let y := x - z
    let b := 2 * japaneseBracket z
    let w := W γ h δ s a (japaneseBracket y)
    let w' := W γ h δ s' a (japaneseBracket x)
    let I := (temporalMu H₀ x ^ m)⁻¹
    let J := 1 + (if z ∈ T then C else 0)
    have hb : 0 ≤ b := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
    have hI : 0 ≤ I := inv_nonneg.mpr (pow_nonneg (temporalMu_pos hH₀ x).le _)
    have hJ : 0 ≤ J := by dsimp [J]; split <;> linarith only [hC]
    have hweight : w' ≤ J * w := by
      by_cases hz : z ∈ T
      · dsimp [J]
        rw [ite_eq_left hz]
        exact (smoothScheduleWeight_le_stage_loss hB ht hA hh hh₁ hδ ha).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hw₀ s y).le)
      · dsimp [J]
        rw [ite_eq_right hz, add_zero, one_mul]
        exact smoothScheduleWeight_shift_le hB ht hδ hs hK hh (lt_of_not_ge hz)
    have horder : I * ‖p y‖ ≤ b ^ m :=
      (mul_le_mul_of_nonneg_left (hpord y) hI).trans (temporal_order_le hH₀ m x z)
    have hBform : B z = b ^ (8 + m) * ‖c z‖ * J := by
      dsimp [B, b, J, D, Q]
      rw [mul_pow, indicator_apply]
      split <;> ring
    simp only [L, norm_smul, norm_mul, Real.norm_of_nonneg (hV₀ x).le,
      Real.norm_of_nonneg (hU₀ (x - z)).le]
    change (w' * F x * I) * (‖c z‖ * (‖p y‖ * ‖v y‖)) ≤ B z * (w * F y * ‖v y‖)
    calc
      _ = w' * F x * (I * ‖p y‖) * (‖c z‖ * ‖v y‖) := by ring
      _ ≤ (J * w) * (b ^ 8 * F y) * b ^ m * (‖c z‖ * ‖v y‖) := by
        have hFy := (temporalSpatialFactor_pos hH₀ k r q y).le
        have hWF := mul_le_mul hweight (temporalSpatialFactor_shift_le hH₀ hk hrq x z)
          (temporalSpatialFactor_pos hH₀ k r q x).le (mul_nonneg hJ (hw₀ s y).le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hWF horder (mul_nonneg hI (norm_nonneg _))
            (mul_nonneg (mul_nonneg hJ (hw₀ s y).le) (mul_nonneg (pow_nonneg hb _) hFy)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by rw [hBform, pow_add]; ring
  obtain ⟨hi, hmem, hn⟩ := memLp_integral_of_norm_le_shift hL hBQ
    (.of_forall hB₀) hv (.of_forall fun x ↦ .of_forall (hdom x))
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi] with x hx
    simpa only [L, inv_smul_smul₀ (hV₀ x).ne'] using hx.fun_smul (V x)⁻¹
  · simpa only [L, integral_smul, complexConvolution] using hmem
  · simpa only [L, integral_smul, complexConvolution] using
      hn.trans (mul_le_mul_of_nonneg_right hmass lpNorm_nonneg)


private theorem memLp_and_lpNorm_le_of_norm_le {f g : Space → ℂ} {C : ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : MemLp g 2 volume) (hC : 0 ≤ C)
    (hle : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C * lpNorm g 2 volume := by
  have hgC := hg.const_smul C
  have hnorm (x : Space) : ‖C • g x‖ = C * ‖g x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hC]
  refine ⟨hgC.of_le hf (.of_forall fun x ↦ (hle x).trans_eq (hnorm x).symm), ?_⟩
  calc
    _ ≤ lpNorm (fun x ↦ ‖C • g x‖) 2 volume :=
      lpNorm_mono_real hgC.norm fun x ↦ (hle x).trans_eq (hnorm x).symm
    _ = _ := by
      change lpNorm (fun x ↦ ‖(C • g) x‖) 2 volume = _
      rw [lpNorm_norm hgC.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC]

/-- The spatially constant part acts diagonally in frequency. Its norm costs
only the absolute value of the constant, with no Fourier moment or tail loss. -/
theorem smoothScheduleWeight_constant_symbol {γ h δ a s s' H₀ r q : ℝ} {k m : ℕ}
    {c₀ : ℂ} {p v : Space → ℂ}
    (ht : ∀ i, 0 < t i) (hδ : 0 ≤ δ) (hs : s ≤ s') (hK : ∀ i, 0 ≤ K i)
    (hH₀ : 0 < H₀) (hp : Measurable p) (hpord : ∀ x, ‖p x‖ ≤ japaneseBracket x ^ m) :
    let U := fun x : Space ↦ W γ h δ s a (japaneseBracket x) * temporalSpatialFactor H₀ k r q x
    let V := fun x : Space ↦ W γ h δ s' a (japaneseBracket x) *
      temporalSpatialFactor H₀ k r q x * (temporalMu H₀ x ^ m)⁻¹
    MemLp (fun x ↦ U x • v x) 2 volume →
      MemLp (fun x ↦ V x • (c₀ * (p x * v x))) 2 volume ∧
      lpNorm (fun x ↦ V x • (c₀ * (p x * v x))) 2 volume ≤
        ‖c₀‖ * lpNorm (fun x ↦ U x • v x) 2 volume := by
  intro U V hv
  have hw (s₀ : ℝ) : Measurable (fun x : Space ↦ W γ h δ s₀ a (japaneseBracket x)) :=
    (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s₀).1.comp measurable_prodMk_left
  have hF := measurable_temporalSpatialFactor H₀ k r q
  have hU : Measurable U := (hw s).mul hF
  have hμ : Measurable (temporalMu H₀) :=
    lipschitzWith_japaneseBracket.continuous.measurable.add_const _
  have hV : Measurable V := ((hw s').mul hF).mul (hμ.pow_const m).inv
  have hU₀ (x : Space) : 0 < U x := mul_pos (Real.exp_pos _) (temporalSpatialFactor_pos hH₀ k r q x)
  have hv' : AEStronglyMeasurable v volume := by
    refine (hU.inv.aestronglyMeasurable.smul hv.aestronglyMeasurable).congr (.of_forall fun x ↦ ?_)
    exact inv_smul_smul₀ (hU₀ x).ne' (v x)
  apply memLp_and_lpNorm_le_of_norm_le
    (hV.aestronglyMeasurable.smul ((hp.aestronglyMeasurable.mul hv').const_mul c₀)) hv
    (norm_nonneg _)
  intro x
  have hwle : W γ h δ s' a (japaneseBracket x) ≤ W γ h δ s a (japaneseBracket x) :=
    thresholdWeight_antitone_scale hs (fun i _ ↦ hK i)
      (fun i _ ↦ mul_nonneg (by positivity) (levelActivation_nonneg (ht i) _))
  have hF₀ := (temporalSpatialFactor_pos hH₀ k r q x).le
  have hi := inv_nonneg.mpr (pow_nonneg (temporalMu_pos hH₀ x).le m)
  have hV₀ : 0 ≤ V x := mul_nonneg (mul_nonneg (Real.exp_pos _).le hF₀) hi
  have hp₁ : ‖p x‖ ≤ temporalMu H₀ x ^ m := (hpord x).trans
    (pow_le_pow_left₀ (japaneseBracket_pos x).le (le_add_of_nonneg_right (inv_nonneg.mpr hH₀.le)) m)
  have hp₂ : (temporalMu H₀ x ^ m)⁻¹ * ‖p x‖ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hp₁ hi).trans_eq ?_
    exact inv_mul_cancel₀ (pow_pos (temporalMu_pos hH₀ x) m).ne'
  change ‖V x • (c₀ * (p x * v x))‖ ≤ ‖c₀‖ * ‖U x • v x‖
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hV₀, Real.norm_of_nonneg (hU₀ x).le,
    norm_mul, norm_mul]
  calc
    _ = ‖c₀‖ * ((W γ h δ s' a (japaneseBracket x) * temporalSpatialFactor H₀ k r q x) *
        ((temporalMu H₀ x ^ m)⁻¹ * ‖p x‖) * ‖v x‖) := by dsimp [V]; ring
    _ ≤ _ := by
      dsimp [U]
      rw [← mul_one (W γ h δ s a (japaneseBracket x) * temporalSpatialFactor H₀ k r q x)]
      gcongr
      exact (hU₀ x).le

/-- The local decay estimate for a coefficient remainder supplies the ordinary
moment and a power gain on its large-shift tail. -/
theorem temporal_coefficient_moment_tail {c : Space → ℂ} {B κ H₀ : ℝ} {m n : ℕ}
    (hc : AEStronglyMeasurable c volume)
    (hdecay : ∀ᵐ z : Space, ‖c z‖ ≤ B * japaneseBracket z ^ (-60 : ℤ))
    (hκ : 0 < κ) (hH₀ : 0 < H₀) (hn : 8 + m + n ≤ 55) :
    Integrable (fun z ↦ japaneseBracket z ^ (8 + m) * ‖c z‖) ∧
      (∫ z, japaneseBracket z ^ (8 + m) * ‖c z‖) ≤ B * weylMomentConstant ∧
      (∫ z in {z : Space | κ / H₀ ≤ ‖z‖}, japaneseBracket z ^ (8 + m) * ‖c z‖) ≤
        (H₀ / κ) ^ n * (B * weylMomentConstant) := by
  exact ⟨(weyl_shift_moment hc hdecay (show 8 + m ≤ 55 by omega)).1,
    (weyl_shift_moment hc hdecay (show 8 + m ≤ 55 by omega)).2,
    weyl_shift_tail hc hdecay hκ hH₀ hn⟩


open FourierTransform

/-- The coefficient-weighted spatial product theorem with the actual smooth
schedule. Its frequency output can serve as the input to the shifted estimate. -/
theorem smoothScheduleWeight_spatial_product_with_coefficient
    {γ h δ a C : ℝ} {p : ℕ} {f : Space → ℂ} {fs : List (Space → ℂ)}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hcard : fs.length + 1 ≤ p + 1) (hp : 1 ≤ p) (hC : 1 ≤ C)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hf : Integrable f)
    (hf₂ : MemLp (fun x ↦ (W γ h δ C⁻¹ a (japaneseBracket x) *
      thresholdD4 (H h δ a) (japaneseBracket x)) • f x) 2 volume)
    (hfs : ∀ g ∈ fs, Integrable g ∧
      MemLp (fun x ↦ meanWeight (S a) K (fun i ↦ smoothStageIncrement A t δ i a)
        (γ * a) C (H h δ a) 1 x • g x) 2 volume) :
    let U := fun x : Space ↦ W γ h δ C⁻¹ a (japaneseBracket x) *
      thresholdD4 (H h δ a) (japaneseBracket x)
    let F := fs.foldl complexConvolution f
    let P := fun x => 𝓕⁻ f x * (fs.map (fun g : Space → ℂ => 𝓕⁻ g x)).prod
    Integrable F ∧
      (∀ x, 𝓕⁻ F x = P x) ∧
      (∃ hP : MemLp P 2 volume,
        ((𝓕 hP.toLp : Lp ℂ 2 (volume : Measure Space)) : Space → ℂ) =ᵐ[volume] F) ∧
      MemLp (fun x ↦ U x • F x) 2 volume ∧
      lpNorm (fun x ↦ U x • F x) 2 volume ≤ ((p : ℝ) + 1) ^ 4 *
        (H h δ a) ^ (-(1 / 32) : ℝ) *
        (lpNorm (fun x ↦ U x • f x) 2 volume *
          (fs.map (fun g ↦ lpNorm g 1 volume)).prod +
        lpNorm f 1 volume * ∑ i : Fin fs.length,
          lpNorm (fun x ↦ meanWeight (S a) K (fun j ↦ smoothStageIncrement A t δ j a)
            (γ * a) C (H h δ a) 1 x • fs[i] x) 2 volume *
            ((fs.eraseIdx i).map (fun g ↦ lpNorm g 1 volume)).prod) := by
  exact threshold_weighted_spatial_product_with_coefficient hcard hp hC hh hh₁ hδ ha hK hgap
    (fun i _ ↦ smoothStageIncrement_nonneg_le (ht i) (hA i) hδ ha) hf hf₂ hfs

private theorem weighted_lpNorm_transfer {u w : Space → ℝ} {g : Space → ℂ} {C : ℝ}
    (hu : Measurable u) (hw : Measurable w) (hu₀ : ∀ x, 0 ≤ u x)
    (hw₀ : ∀ x, 0 < w x) (hC : 0 ≤ C) (hle : ∀ x, u x ≤ C * w x)
    (hg : MemLp (fun x ↦ w x • g x) 2 volume) :
    MemLp (fun x ↦ u x • g x) 2 volume ∧
      lpNorm (fun x ↦ u x • g x) 2 volume ≤ C * lpNorm (fun x ↦ w x • g x) 2 volume := by
  have hg' : AEStronglyMeasurable g volume := by
    refine (hw.inv.aestronglyMeasurable.smul hg.aestronglyMeasurable).congr
      (.of_forall fun x ↦ inv_smul_smul₀ (hw₀ x).ne' (g x))
  apply memLp_and_lpNorm_le_of_norm_le (hu.aestronglyMeasurable.smul hg') hg hC
  intro x
  change ‖u x • g x‖ ≤ C * ‖w x • g x‖
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hu₀ x), Real.norm_of_nonneg (hw₀ x).le,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)

/-- On a late short cell, a stricter threshold allows transport of a weighted
Fourier norm either from the left endpoint to the current time or back. The
profile can already contain the polynomial and inverse temporal multipliers. -/
theorem exists_smoothScheduleWeight_freeze_lpNorm {γ h δ s s' : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hs : 0 < s) (hss' : s < s')
    (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hK₀ : 1 ≤ K 0) (hK : ∀ i, 2 * K i ≤ K (i + 1))
    (hcap : ∀ i a, A i - Real.sqrt (A i) ≤ a →
      K i ≤ Real.log (H h δ a)⁻¹ ^ (1 / 16 : ℝ)) :
    ∃ T : ℝ, ∀ a, T ≤ a → ∀ b ∈ Icc a (a + 2 * H h δ a), ∀ g : Space → ℂ,
      let U := fun σ τ ↦ fun x : Space ↦ W γ h δ σ τ (japaneseBracket x) • g x
      (MemLp (U s a) 2 volume →
        MemLp (U s' b) 2 volume ∧ lpNorm (U s' b) 2 volume ≤ 2 * lpNorm (U s a) 2 volume) ∧
      (MemLp (U s b) 2 volume →
        MemLp (U s' a) 2 volume ∧ lpNorm (U s' a) 2 volume ≤ lpNorm (U s b) 2 volume) := by
  obtain ⟨T₁, h₁⟩ := exists_smoothScheduleWeight_time_sandwich
    (r := 1) (s := s') (s₁ := s) (s₂ := s / 2) hh hδ hγ le_rfl (by positivity)
    (by simpa only [one_mul] using hss'.le) (by rw [one_mul]; linarith only [hs])
  obtain ⟨T₂, h₂⟩ := exists_smoothScheduleWeight_time_sandwich
    (r := 1) (s := s') (s₁ := s') (s₂ := s) hh hδ hγ le_rfl hs
    (by rw [one_mul]) (by simpa only [one_mul] using hss')
  refine ⟨max T₁ T₂, ?_⟩
  intro a ha b hb g U
  have hm (σ τ : ℝ) : Measurable (fun x : Space ↦ W γ h δ σ τ (japaneseBracket x)) :=
    (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ σ).1.comp measurable_prodMk_left
  have hp (σ τ : ℝ) (x : Space) : 0 < W γ h δ σ τ (japaneseBracket x) := Real.exp_pos _
  constructor
  · intro hg
    refine weighted_lpNorm_transfer (hm s' b) (hm s a) (fun x ↦ (hp s' b x).le)
      (hp s a) (by norm_num) (fun x ↦ ?_) hg
    have hx := (japaneseBracket_pos x).le
    have hx' : japaneseBracket x ≤ 1 * japaneseBracket x := by rw [one_mul]
    exact (h₁ hB ht hgap hK₀ hK hcap a ((le_max_left _ _).trans ha)
      b hb _ _ hx hx hx' hx').1
  · intro hg
    have hn := weighted_lpNorm_transfer (hm s' a) (hm s b) (fun x ↦ (hp s' a x).le)
      (hp s b) zero_le_one (fun x ↦ ?_) hg
    · simpa only [one_mul] using hn
    · have hx := (japaneseBracket_pos x).le
      have hx' : japaneseBracket x ≤ 1 * japaneseBracket x := by rw [one_mul]
      simpa only [one_mul] using (h₂ hB ht hgap hK₀ hK hcap a ((le_max_right _ _).trans ha)
        b hb _ _ hx hx hx' hx').2.1


/-- Allow the coefficient and its Fourier tail to be evaluated anywhere in a
short time cell while freezing the schedule and temporal scale at the left
endpoint. The two intermediate threshold factors provide the slack for the
two norm comparisons. -/
theorem exists_smoothScheduleWeight_frozen_young {γ h δ s s₁ s₂ s' κ r q : ℝ}
    {k m : ℕ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (hs : 0 < s) (hs₁ : s < s₁) (hs₂ : s₁ < s₂) (hs' : s₂ < s')
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hK₀ : 1 ≤ K 0) (hK : ∀ i, 2 * K i ≤ K (i + 1)) (hκ : ∀ i, κ ≤ K i)
    (hcap : ∀ i a, A i - Real.sqrt (A i) ≤ a →
      K i ≤ Real.log (H h δ a)⁻¹ ^ (1 / 16 : ℝ))
    (hk : k ≤ 1) (hrq : |r| + |q| ≤ 4) :
    ∃ T : ℝ, ∀ a, T ≤ a → ∀ b ∈ Icc a (a + 2 * H h δ a),
      ∀ {c p v : Space → ℂ} {M R : ℝ},
      Measurable c → Measurable p → (∀ x, ‖p x‖ ≤ japaneseBracket x ^ m) →
      Integrable (fun z ↦ japaneseBracket z ^ (8 + m) * ‖c z‖) →
      (∫ z, japaneseBracket z ^ (8 + m) * ‖c z‖) ≤ M →
      (H h δ b) ^ (-((S b).card : ℝ) / 32) *
        (∫ z in {z : Space | (s₂ - s₁) * κ / H h δ b ≤ ‖z‖},
          japaneseBracket z ^ (8 + m) * ‖c z‖) ≤ R →
      let U := fun x : Space ↦ W γ h δ s a (japaneseBracket x) *
        temporalSpatialFactor (H h δ a) k r q x
      let V := fun x : Space ↦ W γ h δ s' a (japaneseBracket x) *
        temporalSpatialFactor (H h δ a) k r q x * (temporalMu (H h δ a) x ^ m)⁻¹
      MemLp (fun x ↦ U x • v x) 2 volume →
        (∀ᵐ x : Space, Integrable (fun z ↦ c z * (p (x - z) * v (x - z)))) ∧
        MemLp (fun x ↦ V x • complexConvolution c (fun y ↦ p y * v y) x) 2 volume ∧
        lpNorm (fun x ↦ V x • complexConvolution c (fun y ↦ p y * v y) x) 2 volume ≤
          (2 : ℝ) ^ (9 + m) * (M + R) * lpNorm (fun x ↦ U x • v x) 2 volume := by
  obtain ⟨T₁, h₁⟩ := exists_smoothScheduleWeight_freeze_lpNorm hB hh hδ hγ hs hs₁
    ht hgap hK₀ hK hcap
  obtain ⟨T₂, h₂⟩ := exists_smoothScheduleWeight_freeze_lpNorm hB hh hδ hγ
    (hs.trans (hs₁.trans hs₂)) hs' ht hgap hK₀ hK hcap
  refine ⟨max 0 (max T₁ T₂), ?_⟩
  intro a ha b hb c p v M R hc hp hpord hmoment hM hR U V hv
  have ha₁ := ((le_max_left T₁ T₂).trans (le_max_right 0 (max T₁ T₂))).trans ha
  have ha₂ := ((le_max_right T₁ T₂).trans (le_max_right 0 (max T₁ T₂))).trans ha
  have hb₀ := ((le_max_left 0 (max T₁ T₂)).trans ha).trans hb.1
  let F := temporalSpatialFactor (H h δ a) k r q
  let f := fun x ↦ F x • v x
  let g := fun x ↦ (F x * (temporalMu (H h δ a) x ^ m)⁻¹) •
    complexConvolution c (fun y ↦ p y * v y) x
  obtain ⟨hin, hnIn⟩ := (h₁ a ha₁ b hb f).1
    (by simpa only [f, ← mul_smul] using hv)
  obtain ⟨hint, hout, hnOut⟩ := smoothScheduleWeight_young hB ht hA hh hh₁ hδ.le hb₀ hs₂.le hκ
    (show 0 < H h δ a from mul_pos hh (Real.exp_pos _)) hk hrq hc hp hpord hmoment hM hR
    (by simpa only [f, ← mul_smul] using hin)
  obtain ⟨hfin, hnFin⟩ := (h₂ a ha₂ b hb g).2
    (by simpa only [g, ← mul_smul, mul_assoc] using hout)
  refine ⟨hint, by simpa only [g, F, V, ← mul_smul, ← mul_assoc] using hfin, ?_⟩
  have hmoment₀ (z : Space) : 0 ≤ japaneseBracket z ^ (8 + m) * ‖c z‖ :=
    mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)
  have hM₀ := (integral_nonneg hmoment₀).trans hM
  have hR₀ := (mul_nonneg (Real.rpow_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) _)
    (integral_nonneg_of_ae (.of_forall hmoment₀))).trans hR
  have hC : 0 ≤ (2 : ℝ) ^ (8 + m) * (M + R) := by positivity
  calc
    _ ≤ lpNorm (fun x ↦ W γ h δ s₂ b (japaneseBracket x) • g x) 2 volume := by
      simpa only [g, F, V, ← mul_smul, ← mul_assoc] using hnFin
    _ ≤ (2 : ℝ) ^ (8 + m) * (M + R) *
        lpNorm (fun x ↦ W γ h δ s₁ b (japaneseBracket x) • f x) 2 volume := by
      simpa only [g, f, F, ← mul_smul, ← mul_assoc] using hnOut
    _ ≤ (2 : ℝ) ^ (8 + m) * (M + R) *
        (2 * lpNorm (fun x ↦ W γ h δ s a (japaneseBracket x) • f x) 2 volume) :=
      mul_le_mul_of_nonneg_left hnIn hC
    _ = _ := by
      rw [show (9 + m : ℕ) = (8 + m) + 1 by omega, pow_succ]
      simp only [f, F, U, ← mul_smul]
      ring

end NLW
