module

public import NLW.Angular.CompactCommutator
public import NLW.Angular.ShiftCutoffs
public import NLW.Angular.ShiftErrorSum
public import NLW.Angular.ShiftProduct
public import Mathlib.Analysis.Distribution.FourierMultiplier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shifted differential products with a slow amplitude

A second-order Fourier factor may sit before an order-minus-two multiplier.
The negative-order Fourier norm controls this placement even when a wave
and a variable coefficient intervene.
-/

public section

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "𝓕₂" => Lp.fourierTransformₗᵢ Space ℂ
local notation "⟪" x "⟫" => (1 + ‖(x : Space)‖ ^ 2)

private theorem eLpNorm_fourier_two (u : L²) :
    eLpNorm (𝓕₂ u : Space → ℂ) 2 volume = ENNReal.ofReal ‖u‖ := by
  calc
    _ = ‖𝓕₂ u‖ₑ := (Lp.eNorm_def _).symm
    _ = ENNReal.ofReal ‖𝓕₂ u‖ := (ofReal_norm _).symm
    _ = _ := congrArg ENNReal.ofReal ((𝓕₂).norm_map u)

private theorem norm_fourier_apply_le_of_ae {u v : L²} {K : ℝ}
    (h : ∀ᵐ ξ ∂volume, ‖𝓕₂ v ξ‖ ≤ K * ‖𝓕₂ u ξ‖) :
    ‖v‖ ≤ K * ‖u‖ := by
  simpa only [LinearIsometryEquiv.norm_map] using Lp.norm_le_mul_norm_of_ae_le_mul h

private theorem weight_shift_le (ξ w : Space) :
    ⟪ξ - w⟫ ≤ (2 * ⟪w⟫) * ⟪ξ⟫ := by
  have h := norm_sub_le ξ w
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hsq, sq_nonneg (‖ξ‖ - ‖w‖), sq_nonneg ‖ξ‖, sq_nonneg ‖w‖,
    mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖w‖)]

/-- An input of the form `E_w P(D) u`, with an arbitrary Fourier factor
bounded by `K (1 + |ξ|²)`, costs at most a quadratic shift loss in order
minus two. The statement also applies to a differential factor followed
by an order-zero multiplier. -/
theorem eLpNorm_shifted_order_two_fourier_le {P : Space → ℂ} {K : ℝ}
    (hP : ∀ ξ, ‖P ξ‖ ≤ K * ⟪ξ⟫) (w : Space) {u v : L²}
    (hv : ∀ᵐ ξ ∂volume, 𝓕₂ v ξ = P ξ * 𝓕₂ u ξ) :
    eLpNorm (fun ξ : Space ↦ (⟪ξ⟫)⁻¹ • 𝓕₂ (l2Modulation w v) ξ) 2 volume ≤
      ENNReal.ofReal (K * (2 * ⟪w⟫)) * ENNReal.ofReal ‖u‖ := by
  have hm : MeasurePreserving (fun ξ : Space ↦ ξ - w) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure Space) (-w)
  suffices h : ∀ᵐ ξ ∂volume,
      ‖(⟪ξ⟫)⁻¹ • 𝓕₂ (l2Modulation w v) ξ‖ ≤
        (K * (2 * ⟪w⟫)) * ‖𝓕₂ u (ξ - w)‖ by
    have hw : Continuous (fun ξ : Space ↦ (⟪ξ⟫)⁻¹) :=
      (continuous_const.add (continuous_norm.pow 2)).inv₀
        (fun ξ : Space ↦ (lt_add_of_pos_of_le zero_lt_one (sq_nonneg ‖ξ‖)).ne')
    have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hw.measurable.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕₂ (l2Modulation w v)))) h 2
    change _ ≤ _ * eLpNorm ((𝓕₂ u : Space → ℂ) ∘ (fun ξ : Space ↦ ξ - w)) 2 volume at he
    rwa [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (𝓕₂ u)) hm,
      eLpNorm_fourier_two] at he
  have hK : 0 ≤ K := by simpa using (norm_nonneg (P 0)).trans (hP 0)
  filter_upwards [fourierTransform_l2Modulation_ae w v, hm.quasiMeasurePreserving.ae hv] with ξ h₁ h₂
  change 𝓕₂ v (ξ - w) = P (ξ - w) * 𝓕₂ u (ξ - w) at h₂
  rw [h₁, h₂, norm_smul, norm_mul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (⟪ξ⟫)⁻¹ * (K * ⟪ξ - w⟫) := mul_le_mul_of_nonneg_left (hP _) (by positivity)
    _ ≤ (⟪ξ⟫)⁻¹ * (K * ((2 * ⟪w⟫) * ⟪ξ⟫)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weight_shift_le _ _) hK) (by positivity)
    _ = _ := by
      rw [← mul_assoc K, mul_comm _ (⟪ξ⟫), ← mul_assoc,
        inv_mul_cancel₀ (by positivity : ⟪ξ⟫ ≠ 0), one_mul]

private theorem eLpNorm_fourier_le_weighted (s : ℤ) (hs : 0 ≤ s) (v : L²) :
    ENNReal.ofReal ‖v‖ ≤
      eLpNorm (fun ξ : Space ↦ Real.sqrt (⟪ξ⟫ ^ s) • 𝓕₂ v ξ) 2 volume := by
  rw [← eLpNorm_fourier_two]
  apply eLpNorm_mono_ae (Lp.aestronglyMeasurable (𝓕₂ v))
  filter_upwards with ξ
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_sqrt.mpr (one_le_zpow₀ (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) hs))

private theorem sqrt_weight_neg_two (ξ : Space) : Real.sqrt (⟪ξ⟫ ^ (-2 : ℤ)) = (⟪ξ⟫)⁻¹ := by
  rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat, Real.sqrt_inv,
    Real.sqrt_sq (by positivity)]

/-- Commuting an order-minus-two Fourier multiplier with a compact amplitude
after a shifted derivative factor loses at most a quadratic polynomial in
the shift. Only positive derivatives of the amplitude enter the bound. -/
theorem norm_order_neg_two_commutator_shifted_le {A a P : Space → ℂ}
    (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {C D b K : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ ≤ b)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D)
    (hP : ∀ ξ, ‖P ξ‖ ≤ K * ⟪ξ⟫) (w : Space) {u v : L²}
    (hv : ∀ᵐ ξ ∂volume, 𝓕₂ v ξ = P ξ * 𝓕₂ u ξ) :
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hC horder)
    ‖coefficientCommutatorL2 M a ha.continuous.measurable hb (l2Modulation w v)‖ ≤
      (compactCommutatorConstant (-2) (-2) * C * D * (K * (2 * ⟪w⟫))) * ‖u‖ := by
  dsimp only
  have he := weighted_fourier_eLpNorm_compact_coefficientCommutatorL2_le
    (u := -2) (d := -2) (by norm_num) (Or.inl rfl) hA ha hc hb hC
    (by simpa only [Int.cast_neg, Int.cast_ofNat] using horder) hD (l2Modulation w v)
  dsimp only at he
  rw [show (-2 : ℤ) - (-2) + 1 = 1 by decide] at he
  simp only [sqrt_weight_neg_two] at he
  have hshift := eLpNorm_shifted_order_two_fourier_le hP w hv
  have hn := (eLpNorm_fourier_le_weighted 1 (by decide) _).trans (he.trans
    (show _ ≤ ENNReal.ofReal (compactCommutatorConstant (-2) (-2) * C * D) *
      (ENNReal.ofReal (K * (2 * ⟪w⟫)) * ENNReal.ofReal ‖u‖) from by
        gcongr
        exact hshift))
  have hD₀ := (norm_nonneg _).trans (hD 1 le_rfl (by decide) 0)
  have hK : 0 ≤ K := by simpa using (norm_nonneg (P 0)).trans (hP 0)
  have hconst := compactCommutatorConstant_nonneg (-2) (-2)
  have hcost : 0 ≤ K * (2 * ⟪w⟫) := by positivity
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ compactCommutatorConstant (-2) (-2) * C * D),
    ← ENNReal.ofReal_mul (by positivity)] at hn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn

private theorem norm_multiplier_shifted_le {A P : Space → ℂ} {C b K : ℝ}
    (hA : Measurable A) (hb : ∀ ξ, ‖A ξ‖ ≤ b)
    (hC : ∀ ξ, ‖A ξ‖ ≤ C * (⟪ξ⟫)⁻¹)
    (hP : ∀ ξ, ‖P ξ‖ ≤ K * ⟪ξ⟫) (w : Space) {u v : L²}
    (hv : ∀ᵐ ξ ∂volume, 𝓕₂ v ξ = P ξ * 𝓕₂ u ξ) :
    ‖boundedFourierMultiplierL2 A hA hb (l2Modulation w v)‖ ≤
      (C * (K * (2 * ⟪w⟫))) * ‖u‖ := by
  let M := boundedFourierMultiplierL2 A hA hb
  have hK₀ : 0 ≤ K := by simpa using (norm_nonneg (P 0)).trans (hP 0)
  have hC₀ : 0 ≤ C := by simpa using (norm_nonneg (A 0)).trans (hC 0)
  have h :
      ∀ᵐ ξ ∂volume, ‖𝓕₂ (M (l2Modulation w v)) ξ‖ ≤
        C * ‖(⟪ξ⟫)⁻¹ • 𝓕₂ (l2Modulation w v) ξ‖ := by
    filter_upwards [coeFn_fourier_boundedFourierMultiplierL2 A hA hb (l2Modulation w v)]
      with ξ hξ
    change 𝓕₂ (M (l2Modulation w v)) ξ = _ at hξ
    rw [hξ, norm_mul, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)
  have he₁ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) h 2
  have he : eLpNorm (𝓕₂ (M (l2Modulation w v)) : Space → ℂ) 2 volume ≤
      ENNReal.ofReal C * (ENNReal.ofReal (K * (2 * ⟪w⟫)) * ENNReal.ofReal ‖u‖) :=
    he₁.trans (by gcongr; exact eLpNorm_shifted_order_two_fourier_le hP w hv)
  rw [eLpNorm_fourier_two, ← mul_assoc, ← ENNReal.ofReal_mul hC₀,
    ← ENNReal.ofReal_mul (by positivity)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

private theorem order_neg_two_pointwise {A : Space → ℂ} {C : ℝ}
    (h : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ))) (ξ : Space) :
    ‖A ξ‖ ≤ C * (⟪ξ⟫)⁻¹ := by
  have h₀ := h 0 (by decide) ξ
  rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h₀
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat,
    Real.sq_sqrt (by positivity)] at h₀
  exact h₀

/-- The order-minus-two multiplier on the left controls a modulated amplitude
coefficient followed by a second-order input factor. Its derivative contribution
uses positive-order coefficient seminorms, even when all smoothing is on the left. -/
theorem norm_order_neg_two_mul_coefficient_shifted_le {A a P : Space → ℂ}
    (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {C D b K : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ ≤ b)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D)
    (hP : ∀ ξ, ‖P ξ‖ ≤ K * ⟪ξ⟫) (w : Space) {u v : L²}
    (hv : ∀ᵐ ξ ∂volume, 𝓕₂ v ξ = P ξ * 𝓕₂ u ξ) :
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hC horder)
    ‖M (modulatedCoefficientL2 w a ha.continuous.measurable hb v)‖ ≤
      (C * (b + compactCommutatorConstant (-2) (-2) * D) * (K * (2 * ⟪w⟫))) * ‖u‖ := by
  dsimp only
  let M := boundedFourierMultiplierL2 A hA.continuous.measurable
    (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hC horder)
  let Q := mulCoefficientL2CLM a ha.continuous.measurable hb
  let z := l2Modulation w v
  change ‖M (Q z)‖ ≤ _
  have he : M (Q z) =
      coefficientCommutatorL2 M a ha.continuous.measurable hb z + Q (M z) := by
    change M (Q z) = M (Q z) - Q (M z) + Q (M z)
    exact (sub_add_cancel _ _).symm
  have hb₀ := (norm_nonneg _).trans (hb 0)
  rw [he]
  have hQnorm : ‖Q‖ ≤ b := by
    apply ContinuousLinearMap.opNorm_le_bound _ hb₀
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [coeFn_mulCoefficientL2 a ha.continuous.measurable hb f] with x hx
    change ‖mulCoefficientL2 a ha.continuous.measurable hb f x‖ ≤ b * ‖f x‖
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have hQ : ‖Q (M z)‖ ≤ b * ((C * (K * (2 * ⟪w⟫))) * ‖u‖) :=
    (Q.le_opNorm _).trans
      (mul_le_mul hQnorm (norm_multiplier_shifted_le
        hA.continuous.measurable _ (order_neg_two_pointwise horder) hP w hv)
        (norm_nonneg _) hb₀)
  exact (norm_add_le _ _).trans ((add_le_add
    (norm_order_neg_two_commutator_shifted_le hA ha hc hC hb horder hD hP w hv) hQ).trans_eq
      (by ring))

/-- With the smoothing on the right, the amplitude-derivative term uses just
the supremum norm of the coefficient. Here `P` is the product of the
right multiplier with the differentiated input's symbol. -/
theorem norm_multiplier_modulatedCoefficient_of_bounded_input_symbol_le
    (M : Op) {a P : Space → ℂ} (ha : Measurable a) {b K : ℝ}
    (hb : ∀ x, ‖a x‖ ≤ b) (hP : ∀ ξ, ‖P ξ‖ ≤ K) (w : Space) {u v : L²}
    (hv : ∀ᵐ ξ ∂volume, 𝓕₂ v ξ = P ξ * 𝓕₂ u ξ) :
    ‖M (modulatedCoefficientL2 w a ha hb v)‖ ≤ (‖M‖ * b * K) * ‖u‖ := by
  let Q := modulatedCoefficientL2 w a ha hb
  have hvn : ‖v‖ ≤ K * ‖u‖ := by
    apply norm_fourier_apply_le_of_ae
    filter_upwards [hv] with ξ hξ
    rw [hξ, norm_mul]
    exact mul_le_mul_of_nonneg_right (hP ξ) (norm_nonneg _)
  have hb₀ := (norm_nonneg _).trans (hb 0)
  calc
    _ ≤ ‖M‖ * (b * (K * ‖u‖)) :=
      (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((Q.le_opNorm v).trans (mul_le_mul (norm_modulatedCoefficientL2_le _ _ _ _) hvn
          (norm_nonneg _) hb₀)) (norm_nonneg _))
    _ = _ := by ring

/-- A spatial directional derivative of the amplitude satisfies the slow bounds
through one fewer order, with the norm of the direction as its only cost. -/
theorem norm_iteratedFDeriv_shift_direction_le {a : Space → ℂ}
    (ha : ContDiff ℝ ∞ a) (v : Space) (j : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ a y v) x‖ ≤
      ‖iteratedFDeriv ℝ (j + 1) a x‖ * ‖v‖ := by
  have h := (ha.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x)
  calc
    _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ a) x‖ :=
      norm_iteratedFDeriv_clm_apply_const h (by simp)
    _ = _ := by rw [norm_iteratedFDeriv_fderiv, mul_comm]

/-- The dispersion-reduced polynomial before modulation has an order-two
bound given by the norm of the transverse frequency map. -/
theorem norm_wave_shift_dispersive_factor_le (l : ℤ) (s k₁ k₂ : ℝ) (ξ : Space) :
    ‖(waveShiftRadialFactor l s / 4) * (waveShiftDenominator s k₁ k₂ ξ : ℂ)‖ ≤
      (‖waveShiftRadialFactor l s / 4‖ * ‖waveShiftTransverseMap s k₁ k₂‖ ^ 2) * ⟪ξ⟫ := by
  rw [norm_mul, Complex.norm_real, waveShiftDenominator_eq_norm_sq,
    Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    _ ≤ (‖waveShiftTransverseMap s k₁ k₂‖ * ‖ξ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((waveShiftTransverseMap s k₁ k₂).le_opNorm ξ) 2
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

private theorem schwartz_multiplier_fourier_ae {P : Space → ℂ} (hP : P.HasTemperateGrowth)
    (u : 𝓢(Space, ℂ)) :
    ∀ᵐ ξ ∂volume, 𝓕₂ ((SchwartzMap.fourierMultiplierCLM ℂ P u).toLp 2) ξ =
      P ξ * 𝓕₂ (u.toLp 2) ξ := by
  change ∀ᵐ ξ ∂volume, (𝓕 ((SchwartzMap.fourierMultiplierCLM ℂ P u).toLp 2) : L²) ξ =
    P ξ * (𝓕 (u.toLp 2) : L²) ξ
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ P (𝓕 u)).coeFn_toLp
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    (𝓕 u : 𝓢(Space, ℂ)).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume]
    with ξ h₁ h₂
  rw [h₁, h₂, SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul]

/-- Moving the amplitude through the left order-minus-two multiplier in the
dispersion-reduced product is bounded on Schwartz inputs by the positive
amplitude derivatives. The right order-zero symbol may be `1 + J`. -/
theorem norm_dispersive_shift_left_commutator_le (l : ℤ) (s k₁ k₂ : ℝ)
    {A a B : Space → ℂ} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hB : B.HasTemperateGrowth)
    {C D b K : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ ≤ b)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D)
    (hKb : ∀ ξ, ‖B ξ‖ ≤ K) (u : 𝓢(Space, ℂ)) :
    let w := waveShiftFrequency l s k₁ k₂
    let P := fun ξ ↦ ((waveShiftRadialFactor l s / 4) *
      (waveShiftDenominator s k₁ k₂ ξ : ℂ)) * B ξ
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hC horder)
    ‖coefficientCommutatorL2 M a ha.continuous.measurable hb
      (l2Modulation w ((SchwartzMap.fourierMultiplierCLM ℂ P u).toLp 2))‖ ≤
      (compactCommutatorConstant (-2) (-2) * C * D *
        ((‖waveShiftRadialFactor l s / 4‖ * ‖waveShiftTransverseMap s k₁ k₂‖ ^ 2 * K) *
          (2 * ⟪w⟫))) * ‖u.toLp 2‖ := by
  dsimp only
  have hK : 0 ≤ K := (norm_nonneg _).trans (hKb 0)
  apply norm_order_neg_two_commutator_shifted_le hA ha hc hC hb horder hD
  · intro ξ
    rw [norm_mul]
    calc
      _ ≤ ((‖waveShiftRadialFactor l s / 4‖ * ‖waveShiftTransverseMap s k₁ k₂‖ ^ 2) *
          ⟪ξ⟫) * K := mul_le_mul (norm_wave_shift_dispersive_factor_le l s k₁ k₂ ξ)
        (hKb ξ) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · apply schwartz_multiplier_fourier_ae
    have hden : (waveShiftDenominator s k₁ k₂).HasTemperateGrowth := by
      rw [show waveShiftDenominator s k₁ k₂ =
        (fun ξ ↦ ‖waveShiftTransverseMap s k₁ k₂ ξ‖ ^ 2) from
          funext (waveShiftDenominator_eq_norm_sq s k₁ k₂)]
      exact Function.HasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq (H := EuclideanSpace ℝ (Fin 2)))
        (waveShiftTransverseMap s k₁ k₂).hasTemperateGrowth
    have hdenC := Complex.hasTemperateGrowth_ofReal.comp hden
    exact ((Function.HasTemperateGrowth.const (E := Space)
      (waveShiftRadialFactor l s / 4)).mul hdenC).mul hB

/-- The order-zero coefficient commutator is controlled in ordinary `L²`
by the order-zero symbol seminorm and the positive derivatives of the
compact coefficient. -/
theorem norm_order_zero_coefficientCommutator_le {A a : Space → ℂ}
    (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {C D b : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ ≤ b)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-(j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D) :
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order le_rfl hC (by simpa only [zero_sub] using horder))
    ‖coefficientCommutatorL2CLM M a ha.continuous.measurable hb‖ ≤
      compactCommutatorConstant 0 0 * C * D := by
  dsimp only
  have hD₀ := (norm_nonneg _).trans (hD 1 le_rfl (by decide) 0)
  have hconst := compactCommutatorConstant_nonneg 0 0
  have hcost : 0 ≤ compactCommutatorConstant 0 0 * C * D := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hcost
  intro v
  rw [coefficientCommutatorL2CLM_apply]
  have he := weighted_fourier_eLpNorm_compact_coefficientCommutatorL2_le
    (u := 0) (d := 0) (by norm_num) (Or.inr rfl) hA ha hc hb hC
    (by simpa only [Int.cast_zero, zero_sub] using horder) hD v
  dsimp only at he
  rw [show (0 : ℤ) - 0 + 1 = 1 by decide] at he
  simp only [zpow_zero, Real.sqrt_one, one_smul] at he
  have hf : eLpNorm (fun ξ ↦ (𝓕 v : L²) ξ) 2 volume = ENNReal.ofReal ‖v‖ :=
    eLpNorm_fourier_two v
  rw [hf] at he
  have hn := (eLpNorm_fourier_le_weighted 1 (by decide) _).trans he
  rw [← ENNReal.ofReal_mul hcost] at hn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcost (norm_nonneg _))).mp hn

/-- For the real cone cutoff, the final commutator uses exactly the
operator of the summation theorem. A tenth-order positive-derivative
bound suffices. -/
theorem norm_wave_cutoff_commutator_le {J : Space → ℝ} {a : Space → ℂ}
    (hJ : ContDiff ℝ ∞ J) (hJb : ∀ ξ, |J ξ| ≤ 1)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {C D b : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ ≤ b)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space,
      ‖iteratedFDeriv ℝ j (Complex.ofReal ∘ J) ξ‖ ≤ C * Real.sqrt ⟪ξ⟫ ^ (-(j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D) :
    let Q := l2FourierCutoffCLM J hJ.continuous.measurable hJb
    let M := mulCoefficientL2CLM a ha.continuous.measurable hb
    ‖Q * M - M * Q‖ ≤ compactCommutatorConstant 0 0 * C * D := by
  let A : Space → ℂ := Complex.ofReal ∘ J
  have hA : ContDiff ℝ ∞ A := Complex.ofRealCLM.contDiff.comp hJ
  let Q₀ := boundedFourierMultiplierL2 A hA.continuous.measurable
    (norm_symbol_le_of_order le_rfl hC (by simpa only [zero_sub] using horder))
  have he : l2FourierCutoffCLM J hJ.continuous.measurable hJb = Q₀ := by
    ext u : 1
    rw [l2FourierCutoffCLM_apply]
    apply (𝓕₂).injective
    apply Lp.ext
    exact (fourierTransform_l2FourierCutoff_ae J hJ.continuous.measurable hJb u).trans
      (coeFn_fourier_boundedFourierMultiplierL2 A _ _ u).symm
  dsimp only
  rw [he]
  have hcomm : Q₀ * mulCoefficientL2CLM a ha.continuous.measurable hb -
      mulCoefficientL2CLM a ha.continuous.measurable hb * Q₀ =
      coefficientCommutatorL2CLM Q₀ a ha.continuous.measurable hb := by
    ext v : 1
    rw [coefficientCommutatorL2CLM_apply]
    rfl
  rw [hcomm]
  exact norm_order_zero_coefficientCommutator_le hA ha hc hC hb horder hD

/-- Constant spatial directional differentiation preserves smoothness. -/
theorem contDiff_shift_direction {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (v : Space) : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ a x v) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- In either of the first two positive amplitude derivative orders, taking
one constant spatial derivative preserves the slow scale. The same estimate
also gives the higher coefficient seminorms used by the left multiplier. -/
theorem norm_iteratedFDeriv_shift_direction_le_of_slow {a : Space → ℂ}
    (ha : ContDiff ℝ ∞ a) {D : ℝ} {r : ℕ}
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ r + 1 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D)
    (v : Space) {j : ℕ} (hj : j ≤ r) (x : Space) :
    ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ a y v) x‖ ≤ D * ‖v‖ :=
  (norm_iteratedFDeriv_shift_direction_le ha v j x).trans
    (mul_le_mul_of_nonneg_right (hD (j + 1) (by omega) (Nat.add_le_add_right hj 1) x)
      (norm_nonneg _))

/-- Fourier symbol of two chart momenta in constant directions, including
the angular-frequency factors from the Fourier convention. -/
@[expose] noncomputable def waveMomentumPairSymbol (v₁ v₂ : Space) (ξ : Space) : ℂ :=
  (((2 * Real.pi) * inner ℝ ξ v₁) * ((2 * Real.pi) * inner ℝ ξ v₂) : ℝ)

/-- Two chart momenta cost at most order two, with an explicit bound in
terms of the two directions. -/
theorem norm_waveMomentumPairSymbol_le (v₁ v₂ ξ : Space) :
    ‖waveMomentumPairSymbol v₁ v₂ ξ‖ ≤
      ((2 * Real.pi) ^ 2 * ‖v₁‖ * ‖v₂‖) * ⟪ξ⟫ := by
  rw [waveMomentumPairSymbol, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul
    (2 * Real.pi), abs_mul (2 * Real.pi), abs_of_pos Real.two_pi_pos]
  calc
    _ ≤ ((2 * Real.pi) * (‖ξ‖ * ‖v₁‖)) * ((2 * Real.pi) * (‖ξ‖ * ‖v₂‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ v₁) Real.two_pi_pos.le)
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ v₂) Real.two_pi_pos.le)
        (mul_nonneg Real.two_pi_pos.le (abs_nonneg _)) (by positivity)
    _ = ((2 * Real.pi) ^ 2 * ‖v₁‖ * ‖v₂‖) * ‖ξ‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

private theorem waveMomentumPairSymbol_hasTemperateGrowth (v₁ v₂ : Space) :
    (waveMomentumPairSymbol v₁ v₂).HasTemperateGrowth := by
  have hf (v : Space) : (fun ξ : Space ↦ (2 * Real.pi) * inner ℝ ξ v).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (Function.hasTemperateGrowth_inner_left v)
  exact Complex.hasTemperateGrowth_ofReal.comp ((hf v₁).mul (hf v₂))

/-- Two actual input momenta on Schwartz functions have the symbol
`waveMomentumPairSymbol`. In particular this supplies the transverse-square
and mixed spatial-radial terms by taking the coordinate directions. -/
theorem waveMomentumPairSymbol_fourierMultiplier_eq (v₁ v₂ : Space) (u : 𝓢(Space, ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumPairSymbol v₁ v₂) u =
      (-Complex.I : ℂ) • LineDeriv.lineDerivOp v₁
        ((-Complex.I : ℂ) • LineDeriv.lineDerivOp v₂ u) := by
  let P (v : Space) (ξ : Space) : ℂ := ((2 * Real.pi) * inner ℝ ξ v : ℝ)
  have hP (v : Space) : (P v).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (Function.hasTemperateGrowth_inner_left v))
  have hm (v : Space) (f : 𝓢(Space, ℂ)) :
      (-Complex.I : ℂ) • LineDeriv.lineDerivOp v f = SchwartzMap.fourierMultiplierCLM ℂ (P v) f := by
    rw [SchwartzMap.lineDeriv_eq_fourierMultiplierCLM, smul_smul,
      ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (Function.hasTemperateGrowth_inner_left v)]
    change ((-Complex.I * (2 * (Real.pi : ℂ) * Complex.I)) •
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : Space ↦ (inner ℝ ξ v : ℂ))) f = _
    rw [← SchwartzMap.fourierMultiplierCLM_smul
        (show (fun ξ : Space ↦ (inner ℝ ξ v : ℂ)).HasTemperateGrowth from
          Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_inner_left v))]
    congr 2
    funext ξ
    change -Complex.I * (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ ξ v : ℂ) = _
    rw [show -Complex.I * (2 * (Real.pi : ℂ) * Complex.I) =
      -(Complex.I * Complex.I) * (2 * (Real.pi : ℂ)) by ring, Complex.I_mul_I, neg_neg,
      one_mul]
    simp only [P, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hm v₂, hm v₁, SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (hP v₁) (hP v₂)]
  congr 2
  funext ξ
  exact Complex.ofReal_mul _ _

/-- The differentiated-amplitude term with two input momenta, a bounded
right symbol, and the order-minus-two left multiplier. Its bound follows
from the positive derivative estimates of the amplitude through order eleven. -/
theorem norm_shifted_amplitude_derivative_momentum_pair_le
    {A a B : Space → ℂ} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hB : B.HasTemperateGrowth)
    {C D K : ℝ} (hC : 0 ≤ C)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 11 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D)
    (hKb : ∀ ξ, ‖B ξ‖ ≤ K) (w v v₁ v₂ : Space) (u : 𝓢(Space, ℂ)) :
    let c := fun x ↦ fderiv ℝ a x v
    let hc₀ : ∀ x, ‖c x‖ ≤ D * ‖v‖ := fun x ↦ by
      simpa only [norm_iteratedFDeriv_zero] using
        norm_iteratedFDeriv_shift_direction_le_of_slow ha (r := 10) hD v (Nat.zero_le 10) x
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hC horder)
    ‖M (modulatedCoefficientL2 w c (contDiff_shift_direction ha v).continuous.measurable hc₀
      ((SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumPairSymbol v₁ v₂ * B) u).toLp 2))‖ ≤
      (C * (D * ‖v‖ + compactCommutatorConstant (-2) (-2) * (D * ‖v‖)) *
        ((((2 * Real.pi) ^ 2 * ‖v₁‖ * ‖v₂‖) * K) * (2 * ⟪w⟫))) * ‖u.toLp 2‖ := by
  dsimp only
  have hK : 0 ≤ K := (norm_nonneg _).trans (hKb 0)
  apply norm_order_neg_two_mul_coefficient_shifted_le hA (contDiff_shift_direction ha v)
    (hc.fderiv_apply ℝ v) hC _ horder (P := waveMomentumPairSymbol v₁ v₂ * B)
  · intro j _ hj x
    exact norm_iteratedFDeriv_shift_direction_le_of_slow ha hD v hj x
  · intro ξ
    rw [Pi.mul_apply, norm_mul, mul_right_comm _ K]
    exact mul_le_mul (norm_waveMomentumPairSymbol_le v₁ v₂ ξ) (hKb ξ) (norm_nonneg _)
      (by positivity)
  · exact schwartz_multiplier_fourier_ae ((waveMomentumPairSymbol_hasTemperateGrowth v₁ v₂).mul hB) u

/-- At fixed chart direction, the quadratic cost of translating the
negative-order Fourier weight grows at most quadratically in the harmonic. -/
theorem waveShiftFrequency_weight_le (l : ℤ) (s k₁ k₂ : ℝ) :
    2 * ⟪waveShiftFrequency l s k₁ k₂⟫ ≤
      (2 * (1 + ((2 * Real.pi)⁻¹ * ‖waveShiftVector s k₁ k₂‖) ^ 2)) *
        (1 + |(l : ℝ)|) ^ 2 := by
  have hω : 1 ≤ (1 + |(l : ℝ)|) ^ 2 :=
    one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hl : |(l : ℝ)| ^ 2 ≤ (1 + |(l : ℝ)|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) 2
  rw [waveShiftFrequency, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  calc
    _ = 2 * (1 + ((2 * Real.pi)⁻¹ * ‖waveShiftVector s k₁ k₂‖) ^ 2 *
      |(l : ℝ)| ^ 2) := by ring
    _ ≤ 2 * ((1 + |(l : ℝ)|) ^ 2 +
      ((2 * Real.pi)⁻¹ * ‖waveShiftVector s k₁ k₂‖) ^ 2 *
      (1 + |(l : ℝ)|) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hω
        (mul_le_mul_of_nonneg_left hl (sq_nonneg _))) zero_le_two
    _ = _ := by ring

/-- The cubic harmonic cost in the left commutator is paid by fifth-order
amplitude decay. This is the order-minus-two side of the amplitude-movement
bound, before the common scalar in the two multiplier products. -/
theorem norm_dispersive_shift_left_commutator_le_of_rapid (l : ℤ) (s k₁ k₂ : ℝ)
    {A a B : Space → ℂ} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hB : B.HasTemperateGrowth)
    {ε C D b K : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ ≤ b)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space,
      ‖iteratedFDeriv ℝ j a x‖ ≤ (ε ^ (7 / 8 : ℝ) * D) / (1 + |(l : ℝ)|) ^ 5)
    (hKb : ∀ ξ, ‖B ξ‖ ≤ K) (u : 𝓢(Space, ℂ)) :
    let w := waveShiftFrequency l s k₁ k₂
    let P := fun ξ ↦ ((waveShiftRadialFactor l s / 4) *
      (waveShiftDenominator s k₁ k₂ ξ : ℂ)) * B ξ
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hC horder)
    let Cshift := 2 * (1 + ((2 * Real.pi)⁻¹ * ‖waveShiftVector s k₁ k₂‖) ^ 2)
    ‖coefficientCommutatorL2 M a ha.continuous.measurable hb
      (l2Modulation w ((SchwartzMap.fourierMultiplierCLM ℂ P u).toLp 2))‖ ≤
      (ε ^ (7 / 8 : ℝ) *
        (compactCommutatorConstant (-2) (-2) * C * D *
          (|s| / 4 * ‖waveShiftTransverseMap s k₁ k₂‖ ^ 2 * K) * Cshift) /
        (1 + |(l : ℝ)|) ^ 2) * ‖u.toLp 2‖ := by
  dsimp only
  let weight : ℝ := 1 + |(l : ℝ)|
  let c := 2 * (1 + ((2 * Real.pi)⁻¹ * ‖waveShiftVector s k₁ k₂‖) ^ 2)
  have hweight : 0 < weight := lt_add_of_pos_of_le zero_lt_one (abs_nonneg _)
  have hK := (norm_nonneg _).trans (hKb 0)
  have hD₀ := (norm_nonneg _).trans (hD 1 le_rfl (by decide) 0)
  have hconst := compactCommutatorConstant_nonneg (-2) (-2)
  have hβ : ‖waveShiftRadialFactor l s / 4‖ ≤ (|s| / 4) * weight := by
    rw [norm_div, waveShiftRadialFactor, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_ofNat]
    have hl : |(l : ℝ)| ≤ weight := le_add_of_nonneg_left zero_le_one
    calc
      _ = (|s| / 4) * |(l : ℝ)| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  refine (norm_dispersive_shift_left_commutator_le l s k₁ k₂ hA ha hc hB hC hb horder
    hD hKb u).trans ?_
  calc
    _ ≤ (compactCommutatorConstant (-2) (-2) * C * ((ε ^ (7 / 8 : ℝ) * D) / weight ^ 5) *
        (((|s| / 4) * weight * ‖waveShiftTransverseMap s k₁ k₂‖ ^ 2 * K) * (c * weight ^ 2))) *
        ‖u.toLp 2‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hβ (sq_nonneg _)) hK)
            (waveShiftFrequency_weight_le l s k₁ k₂) (by positivity) (by positivity)
    _ = _ := by
      change _ = (ε ^ (7 / 8 : ℝ) * (_ * _ * _ * (_ * _ * _) * c) / weight ^ 2) * _
      field_simp [hweight.ne']

/-- Multiplying the order-minus-two cutoff symbol by the dispersion
denominator recovers the complementary cutoff, including on the axis. -/
theorem waveShiftDenominator_mul_quotient (s k₁ k₂ : ℝ) {J : Space → ℝ}
    (hline : ∀ ξ, waveShiftDenominator s k₁ k₂ ξ = 0 → J ξ = 1) (ξ : Space) :
    waveShiftDenominator s k₁ k₂ ξ * ((1 - J ξ) / waveShiftDenominator s k₁ k₂ ξ) = 1 - J ξ := by
  by_cases h : waveShiftDenominator s k₁ k₂ ξ = 0
  · simp only [h, hline ξ h, sub_self, zero_mul]
  · rw [mul_comm, div_mul_cancel₀ _ h]

/-- The order-zero amplitude commutator after the shift and the reduced
right cutoff product. The right multiplier's symbol is
`(waveShiftRadialFactor l s / 4) * (1 - J)`, by
`waveShiftDenominator_mul_quotient`. -/
theorem norm_dispersive_shift_right_smoothing_commutator_le (l : ℤ) (s k₁ k₂ : ℝ)
    {A a : Space → ℂ} {J : Space → ℝ} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hJ : Measurable J) (hJb : ∀ ξ, J ξ ∈ Set.Icc (0 : ℝ) 1)
    {C D b : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ ≤ b)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-(j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D) :
    let w := waveShiftFrequency l s k₁ k₂
    let Q := l2FourierCutoffCLM (fun ξ ↦ 1 - J ξ) (measurable_const.sub hJ)
      (fun ξ ↦ (abs_of_nonneg (sub_nonneg.mpr (hJb ξ).2)).trans_le (sub_le_self _ (hJb ξ).1))
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order le_rfl hC (by simpa only [zero_sub] using horder))
    ‖(waveShiftRadialFactor l s / 4) •
      (coefficientCommutatorL2CLM M a ha.continuous.measurable hb * l2Modulation w * Q)‖ ≤
      compactCommutatorConstant 0 0 * C * D * ‖waveShiftRadialFactor l s / 4‖ := by
  dsimp only
  let w := waveShiftFrequency l s k₁ k₂
  let Q : Op := l2FourierCutoffCLM (fun ξ ↦ 1 - J ξ) (measurable_const.sub hJ)
    (fun ξ ↦ (abs_of_nonneg (sub_nonneg.mpr (hJb ξ).2)).trans_le (sub_le_self _ (hJb ξ).1))
  let M := boundedFourierMultiplierL2 A hA.continuous.measurable
    (norm_symbol_le_of_order le_rfl hC (by simpa only [zero_sub] using horder))
  let R := coefficientCommutatorL2CLM M a ha.continuous.measurable hb
  have hQ : ‖Q‖ ≤ 1 := norm_l2FourierCutoffCLM_le _ _ _
  have hE : ‖(l2Modulation w : Op)‖ ≤ 1 := norm_l2Modulation_le w
  change ‖(waveShiftRadialFactor l s / 4) • (R * l2Modulation w * Q)‖ ≤ _
  have hnorm : ‖R * l2Modulation w * Q‖ ≤ ‖R‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hQ).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hE)))
  rw [norm_smul, mul_comm (compactCommutatorConstant 0 0 * C * D)]
  exact mul_le_mul_of_nonneg_left
    (hnorm.trans (norm_order_zero_coefficientCommutator_le hA ha hc hC hb horder hD))
    (norm_nonneg _)

/-- Viewing a Schwartz field as a smooth field, the Fourier multiplier for
two spatial momenta agrees with the derivatives used by `shiftDifferential`. -/
theorem waveMomentumPairSymbol_apply_eq_shiftMomentumDerivation
    (v₁ v₂ : Space) (u : 𝓢(Space, ℂ)) (x : Space) :
    (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumPairSymbol v₁ v₂) u) x =
      (shiftMomentumDerivation v₁
        (shiftMomentumDerivation v₂ ⟨u, u.smooth ⊤⟩)).val x := by
  have he : ((-Complex.I : ℂ) • LineDeriv.lineDerivOp v₂ u : 𝓢(Space, ℂ)).toFun =
      (shiftMomentumDerivation v₂ ⟨u, u.smooth ⊤⟩).val := by
    funext y
    change ((-Complex.I : ℂ) • LineDeriv.lineDerivOp v₂ u) y = _
    rw [smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, shift_momentum_derivation_apply]
    rfl
  rw [waveMomentumPairSymbol_fourierMultiplier_eq, smul_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, shift_momentum_derivation_apply]
  change -Complex.I * fderiv ℝ _ x v₁ = _
  exact congrArg (fun f : Space → ℂ ↦ -Complex.I * fderiv ℝ f x v₁) he

/-- A real cutoff symbol with the bounds of Lemma B.2 in powers of `1 + |ξ|` has a complex symbol
bound in the Fourier Sobolev weight. The constant covers exactly the first four seminorms. -/
theorem exists_complex_symbol_bound_of_real {J : Space → ℝ} (hJ : ContDiff ℝ ∞ J)
    {d : ℝ} (hd : d ≤ 0) (h : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ξ,
      ‖iteratedFDeriv ℝ j J ξ‖ ≤ C * (1 + ‖ξ‖) ^ (d - (j : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, j ≤ 3 → ∀ ξ,
      ‖iteratedFDeriv ℝ j (Complex.ofReal ∘ J) ξ‖ ≤ C * Real.sqrt ⟪ξ⟫ ^ (d - (j : ℝ)) := by
  choose c hc hξ using h
  let C := ∑ j ∈ Finset.range 4, c j
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ (hc j).le
  refine ⟨C, hC, fun j hj ξ ↦ ?_⟩
  have hle : c j ≤ C := Finset.single_le_sum (fun k _ ↦ (hc k).le)
    (Finset.mem_range.mpr (by omega : j < 4))
  have hsqrt : Real.sqrt ⟪ξ⟫ ≤ 1 + ‖ξ‖ := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [norm_nonneg ξ]
  have hsqrt₀ : 0 < Real.sqrt ⟪ξ⟫ := Real.sqrt_pos.mpr (by positivity)
  calc
    _ = ‖iteratedFDeriv ℝ j J ξ‖ :=
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hJ.contDiffAt (by simp)
    _ ≤ c j * (1 + ‖ξ‖) ^ (d - (j : ℝ)) := hξ j ξ
    _ ≤ _ := mul_le_mul hle
      (Real.rpow_le_rpow_of_nonpos hsqrt₀ hsqrt (sub_nonpos.mpr (hd.trans (Nat.cast_nonneg j))))
      (Real.rpow_nonneg (by positivity) _) hC

/-- In the two-momentum amplitude-derivative term, smoothing on the right
cancels the order-two growth of the input symbol. This orientation only
requires a first derivative bound on the amplitude. -/
theorem norm_shifted_amplitude_derivative_momentum_pair_right_le
    {a B : Space → ℂ} (ha : ContDiff ℝ ∞ a) (hB : B.HasTemperateGrowth)
    {D K : ℝ} (hD : ∀ x, ‖iteratedFDeriv ℝ 1 a x‖ ≤ D)
    (hKb : ∀ ξ, ‖B ξ‖ ≤ K * (⟪ξ⟫)⁻¹)
    (M : Op) (w v v₁ v₂ : Space) (u : 𝓢(Space, ℂ)) :
    let c := fun x ↦ fderiv ℝ a x v
    let hc₀ : ∀ x, ‖c x‖ ≤ D * ‖v‖ := fun x ↦ by
      have hn := (norm_iteratedFDeriv_shift_direction_le ha v 0 x).trans
        (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))
      simpa only [norm_iteratedFDeriv_zero] using hn
    ‖M (modulatedCoefficientL2 w c (contDiff_shift_direction ha v).continuous.measurable hc₀
      ((SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumPairSymbol v₁ v₂ * B) u).toLp 2))‖ ≤
      (‖M‖ * (D * ‖v‖) * (((2 * Real.pi) ^ 2 * ‖v₁‖ * ‖v₂‖) * K)) * ‖u.toLp 2‖ := by
  dsimp only
  apply norm_multiplier_modulatedCoefficient_of_bounded_input_symbol_le M _ _
    (P := waveMomentumPairSymbol v₁ v₂ * B)
  · intro ξ
    rw [Pi.mul_apply, norm_mul]
    calc
      _ ≤ (((2 * Real.pi) ^ 2 * ‖v₁‖ * ‖v₂‖) * ⟪ξ⟫) * (K * (⟪ξ⟫)⁻¹) :=
        mul_le_mul (norm_waveMomentumPairSymbol_le v₁ v₂ ξ) (hKb ξ) (norm_nonneg _) (by positivity)
      _ = _ := by
        have hξ : ⟪ξ⟫ ≠ 0 := by positivity
        field_simp
  · exact schwartz_multiplier_fourier_ae ((waveMomentumPairSymbol_hasTemperateGrowth v₁ v₂).mul hB) u

/-- The mixed spatial derivatives of the slow amplitude inherit its
positive-order seminorms through two fewer derivatives. This covers the
coefficient of the single-momentum term involving the transverse square of
the amplitude. -/
theorem norm_iteratedFDeriv_shift_direction_twice_le {a : Space → ℂ}
    (ha : ContDiff ℝ ∞ a) (v₁ v₂ : Space) (j : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ a z v₂) y v₁) x‖ ≤
      ‖iteratedFDeriv ℝ (j + 2) a x‖ * (‖v₂‖ * ‖v₁‖) := by
  calc
    _ ≤ ‖iteratedFDeriv ℝ (j + 1) (fun z ↦ fderiv ℝ a z v₂) x‖ * ‖v₁‖ :=
      norm_iteratedFDeriv_shift_direction_le (contDiff_shift_direction ha v₂) v₁ j x
    _ ≤ (‖iteratedFDeriv ℝ (j + 2) a x‖ * ‖v₂‖) * ‖v₁‖ :=
      mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_shift_direction_le ha v₂ (j + 1) x)
        (norm_nonneg _)
    _ = _ := by rw [mul_assoc]

/-- The order-minus-two amplitude-movement error extends to a bounded
operator on chart `L²`, with a summable harmonic bound. Its action on
Schwartz fields is the actual differentiated multiplier product. -/
theorem exists_dispersive_shift_left_commutatorL2_le_of_rapid (l : ℤ) (s k₁ k₂ : ℝ)
    {A a B : Space → ℂ} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hB : B.HasTemperateGrowth)
    {ε C D b K : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hD₀ : 0 ≤ D) (hb : ∀ x, ‖a x‖ ≤ b)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space,
      ‖iteratedFDeriv ℝ j a x‖ ≤ (ε ^ (7 / 8 : ℝ) * D) / (1 + |(l : ℝ)|) ^ 5)
    (hKb : ∀ ξ, ‖B ξ‖ ≤ K) :
    let w := waveShiftFrequency l s k₁ k₂
    let P := fun ξ ↦ ((waveShiftRadialFactor l s / 4) *
      (waveShiftDenominator s k₁ k₂ ξ : ℂ)) * B ξ
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hC horder)
    let Cshift := 2 * (1 + ((2 * Real.pi)⁻¹ * ‖waveShiftVector s k₁ k₂‖) ^ 2)
    ∃ R : Op, ‖R‖ ≤ (ε ^ (7 / 8 : ℝ) *
        (compactCommutatorConstant (-2) (-2) * C * D *
          (|s| / 4 * ‖waveShiftTransverseMap s k₁ k₂‖ ^ 2 * K) * Cshift) /
        (1 + |(l : ℝ)|) ^ 2) ∧
      ∀ u : 𝓢(Space, ℂ), R (u.toLp 2) = coefficientCommutatorL2 M a
        ha.continuous.measurable hb (l2Modulation w ((SchwartzMap.fourierMultiplierCLM ℂ P u).toLp 2)) := by
  dsimp only
  let P := fun ξ ↦ ((waveShiftRadialFactor l s / 4) *
    (waveShiftDenominator s k₁ k₂ ξ : ℂ)) * B ξ
  let M := boundedFourierMultiplierL2 A hA.continuous.measurable
    (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hC horder)
  let w := waveShiftFrequency l s k₁ k₂
  let e := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)).toLinearMap
  let G := (coefficientCommutatorL2CLM M a ha.continuous.measurable hb).toLinearMap.comp
    ((l2Modulation w).toLinearMap.comp
      (e.comp (SchwartzMap.fourierMultiplierCLM ℂ P).toLinearMap))
  have he : DenseRange e :=
    SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have hbound (u : 𝓢(Space, ℂ)) := norm_dispersive_shift_left_commutator_le_of_rapid
    l s k₁ k₂ hA ha hc hB hC hb horder hD hKb u
  have hG (u : 𝓢(Space, ℂ)) : G u =
      coefficientCommutatorL2 M a ha.continuous.measurable hb
        (l2Modulation w ((SchwartzMap.fourierMultiplierCLM ℂ P u).toLp 2)) :=
    coefficientCommutatorL2CLM_apply _ _ _ _ _
  have hK := (norm_nonneg _).trans (hKb 0)
  have hconst := compactCommutatorConstant_nonneg (-2) (-2)
  let cost := (ε ^ (7 / 8 : ℝ) *
      (compactCommutatorConstant (-2) (-2) * C * D *
        (|s| / 4 * ‖waveShiftTransverseMap s k₁ k₂‖ ^ 2 * K) *
        (2 * (1 + ((2 * Real.pi)⁻¹ * ‖waveShiftVector s k₁ k₂‖) ^ 2)))) /
      (1 + |(l : ℝ)|) ^ 2
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hnorm (u : 𝓢(Space, ℂ)) : ‖G u‖ ≤ cost * ‖e u‖ := by
    rw [hG u]
    exact hbound u
  refine ⟨G.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le he hcost hnorm, ?_⟩
  intro u
  exact (LinearMap.extendOfNorm_eq he ⟨cost, hnorm⟩ u).trans (hG u)

/-- The real cutoff from the cone construction gives the inverse-cube
amplitude-movement bound needed before multiplication by the radial harmonic
factor. Its constant depends only on the cutoff symbol. -/
theorem exists_wave_cutoff_commutator_le_of_rapid {J : Space → ℝ}
    (hJ : ContDiff ℝ ∞ J) (hJb : ∀ ξ, |J ξ| ≤ 1)
    (h : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ξ,
      ‖iteratedFDeriv ℝ j J ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(j : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Space → ℂ} (ha : ContDiff ℝ ∞ a) (_hc : HasCompactSupport a)
      (l : ℤ) {ε D b : ℝ} (hb : ∀ x, ‖a x‖ ≤ b)
      (_hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space,
        ‖iteratedFDeriv ℝ j a x‖ ≤ (ε ^ (7 / 8 : ℝ) * D) / (1 + |(l : ℝ)|) ^ 3),
      let Q := l2FourierCutoffCLM J hJ.continuous.measurable hJb
      let M := mulCoefficientL2CLM a ha.continuous.measurable hb
      ‖Q * M - M * Q‖ ≤ (ε ^ (7 / 8 : ℝ) * (C * D)) / (1 + |(l : ℝ)|) ^ 3 := by
  obtain ⟨C, hC, horder⟩ := exists_complex_symbol_bound_of_real hJ (d := 0) le_rfl
    (by simpa only [zero_sub] using h)
  simp only [zero_sub] at horder
  refine ⟨compactCommutatorConstant 0 0 * C,
    mul_nonneg (compactCommutatorConstant_nonneg 0 0) hC, ?_⟩
  intro a ha hc l ε D b hb hD
  exact (norm_wave_cutoff_commutator_le hJ hJb ha hc hC hb horder hD).trans_eq (by
    simp only [div_eq_mul_inv]
    ring)

/-- For a fixed cone cutoff and transverse direction, the two amplitude
movement terms have a combined, summable operator bound. The right smoothing
term uses the complementary cutoff, and the left smoothing term retains the
order-two dispersion factor before the shift. The symbol hypotheses are
the order bounds for the cutoff and its quotient. -/
theorem exists_wave_shift_amplitude_movement_le (s k₁ k₂ σ : ℝ)
    {J : Space → ℝ} (hJ : ContDiff ℝ ∞ J)
    (hJb : ∀ ξ, J ξ ∈ Set.Icc (0 : ℝ) 1) (hJt : (Complex.ofReal ∘ J).HasTemperateGrowth)
    (hL : ContDiff ℝ ∞ (fun ξ ↦ (((1 - J ξ) / waveShiftDenominator s k₁ k₂ ξ : ℝ) : ℂ)))
    {Cj Cl : ℝ} (hCj : 0 ≤ Cj) (hCl : 0 ≤ Cl)
    (hJorder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space,
      ‖iteratedFDeriv ℝ j (Complex.ofReal ∘ J) ξ‖ ≤ Cj * Real.sqrt ⟪ξ⟫ ^ (-(j : ℝ)))
    (hLorder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space,
      ‖iteratedFDeriv ℝ j (fun x ↦ (((1 - J x) / waveShiftDenominator s k₁ k₂ x : ℝ) : ℂ)) ξ‖ ≤
        Cl * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℤ) {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
      (_hc : HasCompactSupport a) {ε D b : ℝ} (_hε : 0 ≤ ε) (_hD₀ : 0 ≤ D)
      (hb : ∀ x, ‖a x‖ ≤ b)
      (_hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space,
        ‖iteratedFDeriv ℝ j a x‖ ≤ (ε ^ (7 / 8 : ℝ) * D) / (1 + |(l : ℝ)|) ^ 5),
      let w := waveShiftFrequency l s k₁ k₂
      let P := fun ξ ↦ ((waveShiftRadialFactor l s / 4) *
        (waveShiftDenominator s k₁ k₂ ξ : ℂ)) * (1 + (J ξ : ℂ))
      let L := boundedFourierMultiplierL2 _ hL.continuous.measurable
        (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCl hLorder)
      let J₀ := boundedFourierMultiplierL2 (Complex.ofReal ∘ J)
        (show ContDiff ℝ ∞ (Complex.ofReal ∘ J) from Complex.ofRealCLM.contDiff.comp hJ).continuous.measurable
        (norm_symbol_le_of_order le_rfl hCj (by simpa only [zero_sub] using hJorder))
      let Q : Op := l2FourierCutoffCLM (fun ξ ↦ 1 - J ξ) (measurable_const.sub hJ.continuous.measurable)
        (fun ξ ↦ (abs_of_nonneg (sub_nonneg.mpr (hJb ξ).2)).trans_le (sub_le_self _ (hJb ξ).1))
      let R := (waveShiftRadialFactor l s / 4) •
        (coefficientCommutatorL2CLM J₀ a ha.continuous.measurable hb * l2Modulation w * Q)
      ∃ E : Op,
        ‖E‖ ≤ ε ^ (7 / 8 : ℝ) * (K * D) / (1 + |(l : ℝ)|) ^ 2 ∧
        ∀ u : 𝓢(Space, ℂ), E (u.toLp 2) = ((-4 * σ : ℝ) : ℂ) •
          (R (u.toLp 2) + coefficientCommutatorL2 L a ha.continuous.measurable hb
            (l2Modulation w ((SchwartzMap.fourierMultiplierCLM ℂ P u).toLp 2))) := by
  let c := 2 * (1 + ((2 * Real.pi)⁻¹ * ‖waveShiftVector s k₁ k₂‖) ^ 2)
  let kL := compactCommutatorConstant (-2) (-2) * Cl *
    (|s| / 4 * ‖waveShiftTransverseMap s k₁ k₂‖ ^ 2 * 2) * c
  let kJ := compactCommutatorConstant 0 0 * Cj * (|s| / 4)
  let scale : ℂ := ((-4 * σ : ℝ) : ℂ)
  have hconstL := compactCommutatorConstant_nonneg (-2) (-2)
  have hconstJ := compactCommutatorConstant_nonneg 0 0
  have hkL : 0 ≤ kL := by dsimp only [kL, c]; positivity
  have hkJ : 0 ≤ kJ := by dsimp only [kJ]; positivity
  refine ⟨‖scale‖ * (kJ + kL), by positivity, ?_⟩
  intro l a ha hc ε D b hε hD₀ hb hD
  dsimp only
  let J₀ := boundedFourierMultiplierL2 (Complex.ofReal ∘ J)
        (show ContDiff ℝ ∞ (Complex.ofReal ∘ J) from Complex.ofRealCLM.contDiff.comp hJ).continuous.measurable
    (norm_symbol_le_of_order le_rfl hCj (by simpa only [zero_sub] using hJorder))
  let Q : Op := l2FourierCutoffCLM (fun ξ ↦ 1 - J ξ) (measurable_const.sub hJ.continuous.measurable)
    (fun ξ ↦ (abs_of_nonneg (sub_nonneg.mpr (hJb ξ).2)).trans_le (sub_le_self _ (hJb ξ).1))
  let R := (waveShiftRadialFactor l s / 4) •
    (coefficientCommutatorL2CLM J₀ a ha.continuous.measurable hb *
      l2Modulation (waveShiftFrequency l s k₁ k₂) * Q)
  let weight := 1 + |(l : ℝ)|
  have hweight : 1 ≤ weight := le_add_of_nonneg_right (abs_nonneg _)
  have hwp : 0 < weight := zero_lt_one.trans_le hweight
  have hB : (fun ξ : Space ↦ 1 + (J ξ : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).add hJt
  have hBb (ξ : Space) : ‖(1 + (J ξ : ℂ))‖ ≤ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith only [(hJb ξ).1])]
    linarith only [(hJb ξ).2]
  obtain ⟨El, hEl, hElu⟩ := exists_dispersive_shift_left_commutatorL2_le_of_rapid
    l s k₁ k₂ hL ha hc hB hε hCl hD₀ hb hLorder hD hBb
  have hEl' : ‖El‖ ≤ ε ^ (7 / 8 : ℝ) * (kL * D) / weight ^ 2 := by
    refine hEl.trans_eq ?_
    dsimp only [c, kL, weight]
    ring
  have hR := norm_dispersive_shift_right_smoothing_commutator_le
    l s k₁ k₂ (A := Complex.ofReal ∘ J) (Complex.ofRealCLM.contDiff.comp hJ) ha hc hJ.continuous.measurable hJb hCj
    hb hJorder hD
  have hβ : ‖waveShiftRadialFactor l s / 4‖ ≤ (|s| / 4) * weight := by
    rw [norm_div, waveShiftRadialFactor, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_ofNat]
    calc
      _ = (|s| / 4) * |(l : ℝ)| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hR' : ‖R‖ ≤ ε ^ (7 / 8 : ℝ) * (kJ * D) / weight ^ 2 := by
    refine hR.trans ((mul_le_mul_of_nonneg_left hβ (by positivity)).trans ?_)
    have hh : weight ^ 2 ≤ weight ^ 4 :=
      pow_le_pow_right₀ hweight (by decide)
    calc
      _ = (ε ^ (7 / 8 : ℝ) * (kJ * D)) / weight ^ 4 := by
        dsimp only [kJ]
        field_simp [hwp.ne']
        dsimp only [weight]
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hh
  refine ⟨scale • (R + El), ?_, ?_⟩
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hR' hEl'))
      (norm_nonneg _)).trans_eq (by ring)
  · intro u
    change scale • (R (u.toLp 2) + El (u.toLp 2)) = _
    rw [hElu u]

end NLW
