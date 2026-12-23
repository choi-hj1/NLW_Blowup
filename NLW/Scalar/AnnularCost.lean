module

public import NLW.Angular.ConeCounting
public import NLW.Scalar.SmoothSchedule

import NLW.Scalar.WeightCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The enlarged annular cost

The estimate on the annulus about threshold `K i` uses at most one smooth increment.
Plancherel turns the symbol comparisons into bounds for the three projected slices.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- The enlarged closed annulus in the frequency variable of the paper. -/
@[expose] def enlargedThresholdAnnulus (C H k : ℝ) : Set Space :=
  {ξ | k / (2 * C) ≤ H * japaneseBracket ξ ∧ H * japaneseBracket ξ ≤ 2 * C * k}

private theorem measurable_japaneseBracket_annular :
    Measurable (japaneseBracket : Space → ℝ) :=
  (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable

/-- Both defining endpoints of the enlarged annulus are measurable cuts. -/
theorem measurableSet_enlargedThresholdAnnulus (C H k : ℝ) :
    MeasurableSet (enlargedThresholdAnnulus C H k) := by
  have hm := measurable_const (a := H) |>.mul measurable_japaneseBracket_annular
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- The sharp scalar Fourier projection onto the enlarged annulus. -/
noncomputable def enlargedThresholdProjection (C H k : ℝ) (u : L²) : L² :=
  l2FourierProjection (enlargedThresholdAnnulus C H k)
    (measurableSet_enlargedThresholdAnnulus C H k) u

/-- The enlarged annular projection multiplies the Fourier representative by
the indicator of the closed annulus. -/
theorem fourierTransform_enlargedThresholdProjection_ae (C H k : ℝ) (u : L²) :
    (T (enlargedThresholdProjection C H k u) : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ (((enlargedThresholdAnnulus C H k).indicator (fun _ ↦ 1) ξ : ℝ) : ℂ) • T u ξ :=
  fourierTransform_l2FourierProjection_ae _ _ u

private theorem annular_thresholds {K : ℕ → ℝ} {C p : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1)) :
    (∀ i, 100 * C < K i) ∧ ∀ i j, i < j → 2 * C ^ 2 * K i < K j := by
  have hC₁ : 1 ≤ C := by linarith only [hC]
  have hCpos : 0 < C := by linarith only [hC]
  have hR : 1 ≤ 10 ^ 5 * p * C ^ 4 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hp) (one_le_pow₀ hC₁)
  have hlarge : ∀ i, 100 * C < K i := by
    intro i
    induction i with
    | zero => exact hK₀
    | succ i hi =>
      have hKi : 0 ≤ K i := (mul_nonneg (by norm_num) hCpos.le).trans hi.le
      exact (hi.trans_le (le_mul_of_one_le_left hKi hR)).trans (hgap i)
  refine ⟨hlarge, fun i j hij ↦ ?_⟩
  have hKi := (mul_pos (by norm_num : (0 : ℝ) < 100) hCpos).trans (hlarge i)
  have hfactor : (2 : ℝ) < 4 * (p + 1) := by linarith only [hp]
  have hstrict := mul_lt_mul_of_pos_right hfactor (mul_pos (pow_pos hCpos 2) hKi)
  rw [← mul_assoc, ← mul_assoc] at hstrict
  exact hstrict.trans_le
    (threshold_separations_of_succ hC₁ hp (fun k ↦
      ((mul_pos (by norm_num : (0 : ℝ) < 100) hCpos).trans (hlarge k)).le) hgap hij).2

/-- At an enlarged-annulus frequency the derivative multiplier has saturated
and each threshold weight is bounded by the level just after the increment
with index `i`. The first threshold has index zero. -/
theorem smooth_annular_weight_bounds {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p δ a H freq : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (γ : ℝ) (i : ℕ)
    (hlo : K i / (2 * C) ≤ H * freq) (hhi : H * freq ≤ 2 * C * K i) :
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    min 1 (H * freq) = 1 ∧
      thresholdWeightPlus levels K Δ (γ * a) C H freq ≤
        Real.exp (smoothLevel γ (δ / 32) A t (i + 1) a) ∧
      thresholdWeightMinus levels K Δ (γ * a) C H freq ≤
        Real.exp (smoothLevel γ (δ / 32) A t (i + 1) a) := by
  intro levels Δ
  obtain ⟨hlarge, hsep⟩ := annular_thresholds hC hp hK₀ hgap
  have hCpos : 0 < C := by linarith only [hC]
  have hC₁ : 1 ≤ C := by linarith only [hC]
  have hΔ : ∀ j, 0 ≤ Δ j :=
    fun j ↦ (smoothStageIncrement_nonneg_le (ht j) (hA j) hδ ha).1
  have hone : 1 ≤ K i / (2 * C) :=
    (le_div_iff₀ (mul_pos (by norm_num) hCpos)).2 (by linarith only [hlarge i, hC])
  have hsub : thresholdLevels levels K C⁻¹ (H * freq) ⊆ Finset.range (i + 1) := by
    intro j hj
    have htest := (mem_thresholdLevels.mp hj).2
    apply Finset.mem_range.mpr
    by_contra! hij
    have hstrict := hsep i j hij
    rw [inv_mul_eq_div] at htest
    have hle := (div_le_iff₀ hCpos).mp (show K j / C ≤ 2 * C * K i from htest.trans hhi)
    apply (not_lt_of_ge _ hstrict)
    calc
      K j ≤ (2 * C * K i) * C := hle
      _ = 2 * C ^ 2 * K i := by ring
  have hplus : thresholdWeightPlus levels K Δ (γ * a) C H freq ≤
      Real.exp (smoothLevel γ (δ / 32) A t (i + 1) a) := by
    unfold thresholdWeightPlus thresholdWeight smoothLevel
    rw [Real.exp_le_exp, Finset.mul_sum]
    exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ hΔ j)) _
  have hminus : thresholdWeightMinus levels K Δ (γ * a) C H freq ≤
      thresholdWeightPlus levels K Δ (γ * a) C H freq :=
    thresholdWeight_antitone_scale ((inv_le_one_of_one_le₀ hC₁).trans hC₁)
      (fun j _ ↦ ((mul_pos (by norm_num : (0 : ℝ) < 100) hCpos).trans (hlarge j)).le)
      (fun j _ ↦ hΔ j)
  exact ⟨min_eq_left (hone.trans hlo), hplus, hminus.trans hplus⟩

/-- One smooth increment costs at most `H^(-1/32)` at the scheduled scale. -/
theorem exp_smooth_annular_increment_le {A t : ℕ → ℝ} {h δ a : ℝ} {i : ℕ}
    (ht : 0 < t i) (hA : 0 ≤ A i) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (γ : ℝ) :
    Real.exp (smoothLevel γ (δ / 32) A t (i + 1) a -
      smoothLevel γ (δ / 32) A t i a) ≤
      sourceScheduleScale h δ a ^ (-(1 / 32) : ℝ) := by
  rw [← smoothStageIncrement_eq_sub]
  exact (Real.exp_le_exp.mpr (smoothStageIncrement_nonneg_le ht hA hδ ha).2).trans
    (exp_increment_le_rpow_scale hh hh₁)

private theorem norm_enlargedThresholdProjection_le_weighted {C H k D : ℝ} (u : L²)
    {m : Space → ℝ} (hm : MemLp (fun ξ ↦ m ξ • T u ξ) 2 volume)
    (hD : 0 ≤ D) (hbound : ∀ ξ ∈ enlargedThresholdAnnulus C H k, 1 ≤ D * m ξ) :
    ‖enlargedThresholdProjection C H k u‖ ≤
      D * lpNorm (fun ξ ↦ m ξ • T u ξ) 2 volume := by
  rw [← (Lp.fourierTransformₗᵢ Space ℂ).norm_map (enlargedThresholdProjection C H k u)]
  rw [lpNorm, ← Lp.norm_toLp _ hm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fourierTransform_enlargedThresholdProjection_ae C H k u, MemLp.coeFn_toLp hm]
    with ξ hproj hweighted
  rw [hproj, hweighted]
  by_cases hξ : ξ ∈ enlargedThresholdAnnulus C H k
  · rw [Set.indicator_of_mem hξ, Complex.ofReal_one, one_smul, norm_smul, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) ((hbound ξ hξ).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hD))
  · rw [Set.indicator_of_notMem hξ, Complex.ofReal_zero, zero_smul, norm_zero]
    exact mul_nonneg hD (norm_nonneg _)

private theorem norm_enlargedThresholdProjection_le_thresholdWeight
    {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ s H C k q F : ℝ}
    (hΔ : ∀ j, 0 ≤ Δ j) (hq : 0 < q) {b : Space → ℝ}
    (hb : Measurable b) (hb₀ : ∀ ξ, 0 ≤ b ξ) (hb₁ : ∀ ξ, b ξ ≤ 1)
    (hlocal : ∀ ξ ∈ enlargedThresholdAnnulus C H k,
      b ξ = 1 ∧ thresholdWeight levels K Δ F₀ s H (japaneseBracket ξ) ≤ Real.exp F)
    (u : L²) :
    ‖enlargedThresholdProjection C H k u‖ ≤ q⁻¹ * Real.exp F *
      lpNorm (fun ξ ↦ (q * (thresholdWeight levels K Δ F₀ s H (japaneseBracket ξ))⁻¹ *
        b ξ) • T u ξ) 2 volume := by
  let W (ξ : Space) := thresholdWeight levels K Δ F₀ s H (japaneseBracket ξ)
  let m (ξ : Space) := q * (W ξ)⁻¹ * b ξ
  have hW : Measurable W :=
    measurable_thresholdWeight_of_measurable levels K s
      (fun _ _ ↦ measurable_const) measurable_const measurable_const
      measurable_japaneseBracket_annular
  have hWpos : ∀ ξ, 0 < W ξ := fun _ ↦ Real.exp_pos _
  have hlow : ∀ ξ, Real.exp F₀ ≤ W ξ := by
    intro ξ
    apply Real.exp_le_exp.mpr
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hΔ j)
  have hm : MemLp m ∞ (volume : Measure Space) := by
    refine memLp_top_of_bound ((measurable_const.mul hW.inv).mul hb).aestronglyMeasurable
      (q * (Real.exp F₀)⁻¹) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg hq.le (inv_nonneg.mpr (hWpos ξ).le)) (hb₀ ξ))]
    exact (mul_le_of_le_one_right (mul_nonneg hq.le (inv_nonneg.mpr (hWpos ξ).le))
      (hb₁ ξ)).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) (hlow ξ)) hq.le)
  apply norm_enlargedThresholdProjection_le_weighted u (hm.smul (Lp.memLp (T u)))
    (mul_nonneg (inv_nonneg.mpr hq.le) (Real.exp_pos F).le)
  intro ξ hξ
  obtain ⟨hbξ, hWξ⟩ := hlocal ξ hξ
  change 1 ≤ (q⁻¹ * Real.exp F) * (q * (W ξ)⁻¹ * b ξ)
  rw [hbξ, mul_one, show q⁻¹ * Real.exp F * (q * (W ξ)⁻¹) =
    (q⁻¹ * q) * (Real.exp F * (W ξ)⁻¹) by ring, inv_mul_cancel₀ hq.ne', one_mul,
    ← div_eq_mul_inv, le_div_iff₀ (hWpos ξ), one_mul]
  exact hWξ

/-- The spatial slice estimate of Section 9.2, (9.17). Here `dw` and `U` are the time-derivative and
adjoint-output slices, and `hLambda` puts the test slice in the domain of the Japanese-bracket
multiplier. The norms defining `X` and `Y` use Fourier representatives by Plancherel. At threshold
index `i`, the preceding smooth level is `i` and the new level is `i + 1`.
-/
theorem smooth_annular_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C p h δ a : ℝ} (hC : 10 ≤ C) (hp : 1 ≤ p)
    (hK₀ : 100 * C < K 0) (hgap : ∀ j, 10 ^ 5 * p * C ^ 4 * K j < K (j + 1))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) (w dw U : L²)
    (hLambda : MemLp (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume) :
    let H := sourceScheduleScale h δ a
    let L := Real.log H⁻¹
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let Wplus := fun ξ : Space ↦ thresholdWeightPlus levels K Δ (γ * a) C H (japaneseBracket ξ)
    let Wminus := fun ξ : Space ↦ thresholdWeightMinus levels K Δ (γ * a) C H (japaneseBracket ξ)
    let lambdaW := (Lp.fourierTransformₗᵢ Space ℂ).symm (hLambda.toLp _)
    let X := Real.sqrt
      (lpNorm (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (Wplus ξ)⁻¹) • T lambdaW ξ) 2 volume ^ 2 +
       lpNorm (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (Wplus ξ)⁻¹ *
         min 1 (H * japaneseBracket ξ)) • T dw ξ) 2 volume ^ 2)
    let Y := lpNorm (fun ξ ↦ (Wminus ξ)⁻¹ • T U ξ) 2 volume
    let P := enlargedThresholdProjection C H (K i)
    Real.exp (-smoothLevel γ (δ / 32) A t i a) * (‖P lambdaW‖ + ‖P dw‖ + ‖P U‖) ≤
      2 * (L ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (X + Y) := by
  intro H L levels Δ Wplus Wminus lambdaW X Y P
  let F := smoothLevel γ (δ / 32) A t (i + 1) a
  let q := L ^ (-(1 / 4) : ℝ)
  let r (ξ : Space) := min 1 (H * japaneseBracket ξ)
  let x₁ := lpNorm (fun ξ ↦ (q * (Wplus ξ)⁻¹) • T lambdaW ξ) 2 volume
  let x₂ := lpNorm (fun ξ ↦ (q * (Wplus ξ)⁻¹ * r ξ) • T dw ξ) 2 volume
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 < q := Real.rpow_pos_of_pos hLpos _
  have hqinv : q⁻¹ = L ^ (1 / 4 : ℝ) := by
    dsimp only [q]
    rw [Real.rpow_neg hLpos.le, inv_inv]
  have hLpow : 1 ≤ L ^ (1 / 4 : ℝ) := by
    calc
      1 = (1 : ℝ) ^ (1 / 4 : ℝ) := (Real.one_rpow _).symm
      _ ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow zero_le_one hL (by norm_num)
  have hΔ : ∀ j, 0 ≤ Δ j :=
    fun j ↦ (smoothStageIncrement_nonneg_le (ht j) (hA j) hδ ha).1
  have hlocal : ∀ ξ ∈ enlargedThresholdAnnulus C H (K i),
      r ξ = 1 ∧ Wplus ξ ≤ Real.exp F ∧ Wminus ξ ≤ Real.exp F := by
    intro ξ hξ
    exact smooth_annular_weight_bounds ht hA hB hC hp hK₀ hgap hδ ha γ i hξ.1 hξ.2
  have hLambdaProj : ‖P lambdaW‖ ≤ q⁻¹ * Real.exp F * x₁ := by
    simpa only [P, x₁, Wplus, thresholdWeightPlus, mul_one] using
      norm_enlargedThresholdProjection_le_thresholdWeight
      (s := C⁻¹) (F₀ := γ * a) (q := q) (b := fun _ ↦ 1) hΔ hq measurable_const
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun ξ hξ ↦ ⟨rfl, (hlocal ξ hξ).2.1⟩) lambdaW
  have hdproj : ‖P dw‖ ≤ q⁻¹ * Real.exp F * x₂ := by
    exact norm_enlargedThresholdProjection_le_thresholdWeight
      (s := C⁻¹) (F₀ := γ * a) hΔ hq
      (measurable_const.min (measurable_const.mul measurable_japaneseBracket_annular))
      (fun ξ ↦ le_min zero_le_one (mul_nonneg hH.le (japaneseBracket_pos ξ).le))
      (fun _ ↦ min_le_left _ _) (fun ξ hξ ↦ ⟨(hlocal ξ hξ).1, (hlocal ξ hξ).2.1⟩) dw
  have hUproj : ‖P U‖ ≤ Real.exp F * Y := by
    simpa only [P, Y, Wminus, thresholdWeightMinus, inv_one, one_mul, mul_one] using
      norm_enlargedThresholdProjection_le_thresholdWeight
        (s := C) (F₀ := γ * a) (q := 1) (b := fun _ ↦ 1) hΔ zero_lt_one measurable_const
        (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun ξ hξ ↦ ⟨rfl, (hlocal ξ hξ).2.2⟩) U
  have hX₁ : x₁ ≤ X := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg x₂))
  have hX₂ : x₂ ≤ X := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg x₁))
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := lpNorm_nonneg
  have hsum : ‖P lambdaW‖ + ‖P dw‖ + ‖P U‖ ≤
      (L ^ (1 / 4 : ℝ) * Real.exp F) * (2 * X + Y) := by
    rw [hqinv] at hLambdaProj hdproj
    have hfactor := mul_nonneg (Real.rpow_nonneg hLpos.le (1 / 4 : ℝ)) (Real.exp_pos F).le
    have hsource : Real.exp F * Y ≤ (L ^ (1 / 4 : ℝ) * Real.exp F) * Y :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos F).le hLpow) hY
    calc
      _ ≤ (L ^ (1 / 4 : ℝ) * Real.exp F) * X +
          (L ^ (1 / 4 : ℝ) * Real.exp F) * X + (L ^ (1 / 4 : ℝ) * Real.exp F) * Y :=
        add_le_add (add_le_add (hLambdaProj.trans (mul_le_mul_of_nonneg_left hX₁ hfactor))
          (hdproj.trans (mul_le_mul_of_nonneg_left hX₂ hfactor))) (hUproj.trans hsource)
      _ = _ := by ring
  let Fprev := smoothLevel γ (δ / 32) A t i a
  have hcost : Real.exp (F - Fprev) ≤ H ^ (-(1 / 32) : ℝ) :=
    exp_smooth_annular_increment_le (ht i) (hA i) hh hh₁ hδ ha γ
  calc
    _ ≤ Real.exp (-Fprev) * ((L ^ (1 / 4 : ℝ) * Real.exp F) * (2 * X + Y)) :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = (L ^ (1 / 4 : ℝ) * Real.exp (F - Fprev)) * (2 * X + Y) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ (L ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (2 * X + Y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (Real.rpow_nonneg hLpos.le _))
        (add_nonneg (mul_nonneg (by norm_num) hX) hY)
    _ ≤ (L ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (2 * (X + Y)) :=
      mul_le_mul_of_nonneg_left (show 2 * X + Y ≤ 2 * (X + Y) by linarith only [hY])
        (mul_nonneg (Real.rpow_nonneg hLpos.le _) (Real.rpow_nonneg hH.le _))
    _ = _ := by ring

end NLW
