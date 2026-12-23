module

public import NLW.Angular.SlowAmplitudeWaveTest

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Slow amplitude errors in the planar shift cancellation -/

public section

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "𝓕₂" => Lp.fourierTransformₗᵢ Space ℂ
local notation "⟪" x "⟫" => (1 + ‖(x : Space)‖ ^ 2)
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ

/-- The angular-frequency symbol of one chart momentum. -/
@[expose] noncomputable def waveMomentumSymbol (v ξ : Space) : ℂ :=
  ((2 * Real.pi) * inner ℝ ξ v : ℝ)

/-- A single chart momentum has temperate symbol. -/
theorem waveMomentumSymbol_hasTemperateGrowth (v : Space) :
    (waveMomentumSymbol v).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
    (Function.hasTemperateGrowth_inner_left v))

/-- A single momentum fits in the same order-two weight as a momentum pair. -/
theorem norm_waveMomentumSymbol_le (v ξ : Space) :
    ‖waveMomentumSymbol v ξ‖ ≤ (2 * Real.pi * ‖v‖) * ⟪ξ⟫ := by
  rw [waveMomentumSymbol, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.two_pi_pos]
  calc
    _ ≤ (2 * Real.pi) * (‖ξ‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ v) Real.two_pi_pos.le
    _ = (2 * Real.pi * ‖v‖) * ‖ξ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (‖ξ‖ - 1)]) (by positivity)

/-- The single-momentum symbol acts by the actual momentum on Schwartz functions. -/
theorem waveMomentumSymbol_apply_eq_shiftMomentumDerivation
    (v : Space) (u : 𝓢(Space, ℂ)) (x : Space) :
    (FM (waveMomentumSymbol v) u) x = (shiftMomentumDerivation v ⟨u, u.smooth ⊤⟩).val x := by
  have hinner : (fun ξ : Space ↦ (inner ℝ ξ v : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_inner_left v)
  have hm : (-Complex.I : ℂ) • LineDeriv.lineDerivOp v u = FM (waveMomentumSymbol v) u := by
    rw [SchwartzMap.lineDeriv_eq_fourierMultiplierCLM, smul_smul,
      ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ (Function.hasTemperateGrowth_inner_left v)]
    change ((-Complex.I * (2 * (Real.pi : ℂ) * Complex.I)) •
      FM (fun ξ : Space ↦ (inner ℝ ξ v : ℂ))) u = _
    rw [← SchwartzMap.fourierMultiplierCLM_smul hinner]
    congr 2
    funext ξ
    change -Complex.I * (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ ξ v : ℂ) = _
    rw [show -Complex.I * (2 * (Real.pi : ℂ) * Complex.I) =
      -(Complex.I * Complex.I) * (2 * (Real.pi : ℂ)) by ring, Complex.I_mul_I, neg_neg,
      one_mul]
    simp only [waveMomentumSymbol, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← hm, smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, shift_momentum_derivation_apply]
  rfl

private theorem multiplier_fourier_ae {P : Space → ℂ} (hP : P.HasTemperateGrowth)
    (u : 𝓢(Space, ℂ)) :
    ∀ᵐ ξ ∂volume, 𝓕₂ ((FM P u).toLp 2) ξ = P ξ * 𝓕₂ (u.toLp 2) ξ := by
  change ∀ᵐ ξ ∂volume, (𝓕 ((FM P u).toLp 2) : L²) ξ = P ξ * (𝓕 (u.toLp 2) : L²) ξ
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ P (𝓕 u)).coeFn_toLp two_ne_zero volume,
    (𝓕 u : 𝓢(Space, ℂ)).coeFn_toLp two_ne_zero volume] with ξ h₁ h₂
  rw [h₁, h₂, SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul]

private theorem order_two_product_bound {P B : Space → ℂ} {K b : ℝ}
    (hP : ∀ ξ, ‖P ξ‖ ≤ K * ⟪ξ⟫) (hB : ∀ ξ, ‖B ξ‖ ≤ b) (ξ : Space) :
    ‖(P * B) ξ‖ ≤ (K * b) * ⟪ξ⟫ := by
  rw [Pi.mul_apply, norm_mul, mul_right_comm K b]
  exact mul_le_mul (hP ξ) (hB ξ) (norm_nonneg _) ((norm_nonneg _).trans (hP ξ))

private theorem order_two_smoothing_product_bound {P B : Space → ℂ} {K b : ℝ}
    (hP : ∀ ξ, ‖P ξ‖ ≤ K * ⟪ξ⟫) (hB : ∀ ξ, ‖B ξ‖ ≤ b * (⟪ξ⟫)⁻¹) (ξ : Space) :
    ‖(P * B) ξ‖ ≤ K * b := by
  rw [Pi.mul_apply, norm_mul]
  calc
    _ ≤ (K * ⟪ξ⟫) * (b * (⟪ξ⟫)⁻¹) :=
      mul_le_mul (hP ξ) (hB ξ) (norm_nonneg _) ((norm_nonneg _).trans (hP ξ))
    _ = _ := by field_simp

/-- A temperate symbol is measurable. -/
theorem measurable_of_temperate_symbol {B : Space → ℂ} (hB : B.HasTemperateGrowth) :
    Measurable B :=
  (show ContDiff ℝ ∞ B from hB.1).continuous.measurable

/-- A shifted differential term of order at most two extends to chart L²
in both multiplier orders. The coefficient seminorm includes order zero,
so this applies to first and second derivatives of a slow amplitude. -/
theorem exists_shifted_differential_term_le
    {A B c P : Space → ℂ} (hA : ContDiff ℝ ∞ A) (hAt : A.HasTemperateGrowth)
    (hBt : B.HasTemperateGrowth) (hc : ContDiff ℝ ∞ c) (hcc : HasCompactSupport c)
    (hPt : P.HasTemperateGrowth) {CA CB G K : ℝ} (hCA : 0 ≤ CA)
    (hAo : ∀ j : ℕ, j ≤ 3 → ∀ ξ, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      CA * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hAi : ∀ ξ, ‖A ξ‖ ≤ CA * (⟪ξ⟫)⁻¹) (hBb : ∀ ξ, ‖B ξ‖ ≤ CB)
    (hG : ∀ j : ℕ, j ≤ 10 → ∀ x, ‖iteratedFDeriv ℝ j c x‖ ≤ G)
    (hP : ∀ ξ, ‖P ξ‖ ≤ K * ⟪ξ⟫) (w : Space) :
    let hb : ∀ x, ‖c x‖ ≤ G := by simpa only [norm_iteratedFDeriv_zero] using hG 0 (by decide)
    let L := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCA hAo)
    let M := boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt) hBb
    let Q := modulatedCoefficientL2 w c hc.continuous.measurable hb
    ∃ R : Op, ‖R‖ ≤ (CA * (G + compactCommutatorConstant (-2) (-2) * G) * ((K * CB) * (2 * ⟪w⟫)) + ‖M‖ * G * (K * CA)) ∧
      ∀ u : 𝓢(Space, ℂ), R (u.toLp 2) =
        L (Q ((FM (P * B) u).toLp 2)) + M (Q ((FM (P * A) u).toLp 2)) := by
  dsimp only
  let hb : ∀ x, ‖c x‖ ≤ G := by simpa only [norm_iteratedFDeriv_zero] using hG 0 (by decide)
  let L := boundedFourierMultiplierL2 A hA.continuous.measurable
    (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCA hAo)
  let M := boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt) hBb
  let Q := modulatedCoefficientL2 w c hc.continuous.measurable hb
  let e := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)).toLinearMap
  let F := L.toLinearMap.comp (Q.toLinearMap.comp (e.comp (FM (P * B)).toLinearMap)) +
    M.toLinearMap.comp (Q.toLinearMap.comp (e.comp (FM (P * A)).toLinearMap))
  let C := CA * (G + compactCommutatorConstant (-2) (-2) * G) * ((K * CB) * (2 * ⟪w⟫)) + ‖M‖ * G * (K * CA)
  have h₁ : 0 ≤ CB := (norm_nonneg _).trans (hBb 0)
  have h₂ : 0 ≤ G := (norm_nonneg _).trans (hb 0)
  have h₃ : 0 ≤ K := by simpa using (norm_nonneg _).trans (hP 0)
  have h₄ := compactCommutatorConstant_nonneg (-2) (-2)
  have he : DenseRange e :=
    SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have hbound (u : 𝓢(Space, ℂ)) : ‖F u‖ ≤ C * ‖e u‖ := by
    have hl := norm_order_neg_two_mul_coefficient_shifted_le hA hc hcc hCA hb hAo
      (fun j _ hj ↦ hG j hj) (order_two_product_bound hP hBb) w
      (u := u.toLp 2) (v := (FM (P * B) u).toLp 2)
      (multiplier_fourier_ae (hPt.mul hBt) u)
    have hr := norm_multiplier_modulatedCoefficient_of_bounded_input_symbol_le M
      hc.continuous.measurable hb (order_two_smoothing_product_bound hP hAi) w
      (u := u.toLp 2) (v := (FM (P * A) u).toLp 2)
      (multiplier_fourier_ae (hPt.mul hAt) u)
    simp only [F, LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      e, SchwartzMap.toLpCLM_apply]
    exact ((norm_add_le _ _).trans (add_le_add hl hr)).trans_eq (add_mul _ _ _).symm
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨F.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le he hC hbound, ?_⟩
  intro u
  exact LinearMap.extendOfNorm_eq he ⟨C, hbound⟩ u

/-- Ordinary directional differentiation of a spatial amplitude. -/
@[expose] noncomputable def waveAmplitudeDirection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : X → ℂ) (v : X) : X → ℂ :=
  fun x ↦ fderiv ℝ a x v

private theorem direction_bound {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    {G : ℝ} (h : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ G)
    (v : Space) {j : ℕ} (hj : j ≤ 10) (x : Space) :
    ‖iteratedFDeriv ℝ j (waveAmplitudeDirection a v) x‖ ≤ G * ‖v‖ :=
  (norm_iteratedFDeriv_shift_direction_le ha v j x).trans
    (mul_le_mul_of_nonneg_right (h (j + 1) (by omega) (by omega) x) (norm_nonneg _))

private theorem direction_twice_bound {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    {G : ℝ} (h : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ G)
    (v : Space) {j : ℕ} (hj : j ≤ 10) (x : Space) :
    ‖iteratedFDeriv ℝ j (waveAmplitudeDirection (waveAmplitudeDirection a v) v) x‖ ≤ G * (‖v‖ * ‖v‖) :=
  (norm_iteratedFDeriv_shift_direction_twice_le ha v v j x).trans
    (mul_le_mul_of_nonneg_right (h (j + 2) (by omega) (by omega) x) (by positivity))

private theorem seminorm_add_bound {f g : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖ := by
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
    (hg.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt]
  exact norm_add_le _ _

private theorem seminorm_smul_bound {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (c : ℂ) (j : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ j (fun y ↦ c • f y) x‖ = ‖c‖ * ‖iteratedFDeriv ℝ j f x‖ := by
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt,
    norm_smul]

/-- The coefficient of the single input radial momentum in the stationary
amplitude error, after factoring out the wave. The temporal phase frequency is
τ, and κ₁ and κ₂ are the transverse phase frequencies. -/
@[expose] noncomputable def waveSingleMomentumCoefficient {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : X → ℂ) (x z₁ z₂ : X) (τ κ₁ κ₂ : ℝ) : X → ℂ :=
  (Complex.I / 4 : ℂ) • (waveAmplitudeDirection (waveAmplitudeDirection a z₁) z₁ + waveAmplitudeDirection (waveAmplitudeDirection a z₂) z₂) +
    (-(τ : ℂ)) • waveAmplitudeDirection a x +
    (-(κ₁ : ℂ) / 2) • waveAmplitudeDirection a z₁ +
    (-(κ₂ : ℂ) / 2) • waveAmplitudeDirection a z₂

/-- The single-momentum coefficient is smooth for a smooth amplitude. -/
theorem contDiff_waveSingleMomentumCoefficient {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) :
    ContDiff ℝ ∞ (waveSingleMomentumCoefficient a x z₁ z₂ τ κ₁ κ₂) := by
  unfold waveSingleMomentumCoefficient
  exact (((((contDiff_shift_direction (contDiff_shift_direction ha z₁) z₁).add
    (contDiff_shift_direction (contDiff_shift_direction ha z₂) z₂)).const_smul
      (Complex.I / 4 : ℂ)).add ((contDiff_shift_direction ha x).const_smul (-(τ : ℂ)))).add
    ((contDiff_shift_direction ha z₁).const_smul (-(κ₁ : ℂ) / 2))).add
    ((contDiff_shift_direction ha z₂).const_smul (-(κ₂ : ℂ) / 2))

/-- The single-momentum coefficient is supported in the compact amplitude support. -/
theorem hasCompactSupport_waveSingleMomentumCoefficient {a : Space → ℂ} (ha : HasCompactSupport a)
    (x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) :
    HasCompactSupport (waveSingleMomentumCoefficient a x z₁ z₂ τ κ₁ κ₂) := by
  unfold waveSingleMomentumCoefficient
  have h (v : Space) : HasCompactSupport (waveAmplitudeDirection a v) := ha.fderiv_apply ℝ v
  have hh (v : Space) : HasCompactSupport (waveAmplitudeDirection (waveAmplitudeDirection a v) v) :=
    (h v).fderiv_apply ℝ v
  exact (((((hh z₁).add (hh z₂)).smul_left (f := fun _ ↦ (Complex.I / 4 : ℂ))).add
    ((h x).smul_left (f := fun _ ↦ -(τ : ℂ)))).add
    ((h z₁).smul_left (f := fun _ ↦ -(κ₁ : ℂ) / 2))).add
    ((h z₂).smul_left (f := fun _ ↦ -(κ₂ : ℂ) / 2))

/-- Twelve spatial amplitude derivatives control the ten coefficient derivatives
used by the order-minus-two multiplier. The phase-frequency cost is linear. -/
theorem norm_iteratedFDeriv_waveSingleMomentumCoefficient_le {a : Space → ℂ}
    (ha : ContDiff ℝ ∞ a) {G : ℝ}
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ G)
    (x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) {j : ℕ} (hj : j ≤ 10) (y : Space) :
    ‖iteratedFDeriv ℝ j (waveSingleMomentumCoefficient a x z₁ z₂ τ κ₁ κ₂) y‖ ≤
      G * ((‖z₁‖ * ‖z₁‖ + ‖z₂‖ * ‖z₂‖) / 4 +
        |τ| * ‖x‖ + |κ₁| / 2 * ‖z₁‖ + |κ₂| / 2 * ‖z₂‖) := by
  let f₁ := waveAmplitudeDirection (waveAmplitudeDirection a z₁) z₁
  let f₂ := waveAmplitudeDirection (waveAmplitudeDirection a z₂) z₂
  let d₀ := waveAmplitudeDirection a x
  let d₁ := waveAmplitudeDirection a z₁
  let d₂ := waveAmplitudeDirection a z₂
  have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_shift_direction (contDiff_shift_direction ha z₁) z₁
  have hf₂ : ContDiff ℝ ∞ f₂ := contDiff_shift_direction (contDiff_shift_direction ha z₂) z₂
  have hd₀ : ContDiff ℝ ∞ d₀ := contDiff_shift_direction ha x
  have hd₁ : ContDiff ℝ ∞ d₁ := contDiff_shift_direction ha z₁
  have hd₂ : ContDiff ℝ ∞ d₂ := contDiff_shift_direction ha z₂
  let c₀ : ℂ := Complex.I / 4
  let c₁ : ℂ := -(τ : ℂ)
  let c₂ : ℂ := -(κ₁ : ℂ) / 2
  let c₃ : ℂ := -(κ₂ : ℂ) / 2
  have h₁ := seminorm_add_bound hf₁ hf₂ j y
  have h₂ := seminorm_add_bound ((hf₁.add hf₂).const_smul c₀) (hd₀.const_smul c₁) j y
  have h₃ := seminorm_add_bound (((hf₁.add hf₂).const_smul c₀).add (hd₀.const_smul c₁))
    (hd₁.const_smul c₂) j y
  have h₄ := seminorm_add_bound
    ((((hf₁.add hf₂).const_smul c₀).add (hd₀.const_smul c₁)).add (hd₁.const_smul c₂))
    (hd₂.const_smul c₃) j y
  change _ ≤ ‖iteratedFDeriv ℝ j (fun q ↦ c₀ • (f₁ + f₂) q) y‖ +
    ‖iteratedFDeriv ℝ j (fun q ↦ c₁ • d₀ q) y‖ at h₂
  rw [seminorm_smul_bound (f := f₁ + f₂) (hf₁.add hf₂) c₀ j y,
    seminorm_smul_bound hd₀ c₁ j y] at h₂
  rw [seminorm_smul_bound hd₁ c₂ j y] at h₃
  rw [seminorm_smul_bound hd₂ c₃ j y] at h₄
  change ‖iteratedFDeriv ℝ j (c₀ • (f₁ + f₂) + c₁ • d₀ + c₂ • d₁ + c₃ • d₂) y‖ ≤ _
  calc
    _ ≤ ‖c₀‖ * (G * (‖z₁‖ * ‖z₁‖) + G * (‖z₂‖ * ‖z₂‖)) +
        ‖c₁‖ * (G * ‖x‖) + ‖c₂‖ * (G * ‖z₁‖) + ‖c₃‖ * (G * ‖z₂‖) :=
      h₄.trans (add_le_add (h₃.trans (add_le_add (h₂.trans (add_le_add
        (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add
          (direction_twice_bound ha h z₁ hj y) (direction_twice_bound ha h z₂ hj y))) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (direction_bound ha h x hj y) (norm_nonneg _))))
        (mul_le_mul_of_nonneg_left (direction_bound ha h z₁ hj y) (norm_nonneg _))))
        (mul_le_mul_of_nonneg_left (direction_bound ha h z₂ hj y) (norm_nonneg _)))
    _ = _ := by
      simp only [c₀, c₁, c₂, c₃, norm_div, norm_neg, Complex.norm_I,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      ring

local notation "D₀" => shiftDirectionalDerivation
local notation "D" => shiftMomentumDerivation
local notation "K₂" => shiftTransverseLaplacian
local notation "T" => shiftDifferential

/-- In the actual stationary amplitude error, the single-input-momentum
terms combine into the coefficient of the radial momentum. The formula holds
on the lifted space, with time and the three spatial directions independent. -/
theorem shift_differential_stationary_single_momentum
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X →L[ℝ] ℝ) (t x z₁ z₂ : X) (a u : shiftSmoothFunctions X)
    (ha : D₀ t a = 0) (y : X) :
    (T (D₀ t) (D x) (D z₁) (D z₂) (a * shiftPlaneWave φ) u -
        a * T (D₀ t) (D x) (D z₁) (D z₂) (shiftPlaneWave φ) u).val y =
      (shiftPlaneWave φ).val y *
        ((Complex.I / 4) *
          ((D x a).val y * (K₂ (D z₁) (D z₂) u).val y -
            2 * ((D z₁ a).val y * (D z₁ (D x u)).val y +
                 (D z₂ a).val y * (D z₂ (D x u)).val y)) +
          waveSingleMomentumCoefficient a.val x z₁ z₂ (φ t) (φ z₁) (φ z₂) y * (D x u).val y) := by
  rw [shift_differential_plane_wave_mul_sub_of_stationary _ _ _ _ _ _ _ ha]
  let ev : shiftSmoothFunctions X →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ (fun _ : X ↦ ℂ) y).comp (shiftSmoothFunctions X).val
  simp only [← show ∀ f : shiftSmoothFunctions X, ev f = f.val y from fun _ ↦ rfl]
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, map_smul, smul_eq_mul]
  simp only [show ∀ f : shiftSmoothFunctions X, ev f = f.val y from fun _ ↦ rfl]
  simp only [shift_transverse_laplacian_apply]
  rw [shift_momentum_derivation_apply x a y,
    shift_momentum_derivation_apply z₁ a y, shift_momentum_derivation_apply z₂ a y]
  simp only [waveSingleMomentumCoefficient, waveAmplitudeDirection, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hd : DifferentiableAt ℝ (fderiv ℝ a.val) y :=
    ((shift_smooth_functions_contDiff a).fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have he (v : X) : fderiv ℝ (waveAmplitudeDirection a.val v) y v =
      fderiv ℝ (fderiv ℝ a.val) y v v := by
    change fderiv ℝ (fun q ↦ fderiv ℝ a.val q v) y v = _
    rw [fderiv_clm_apply hd (differentiableAt_const v), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  rw [he z₁, he z₂]
  ring_nf
  simp only [show Complex.I ^ 2 = -1 by rw [pow_two, Complex.I_mul_I]]
  ring

/-- Both multiplier orders of the single-momentum contribution extend to
bounded operators on the chart. The coefficient seminorm is derived from
the positive spatial derivatives of the amplitude. -/
theorem exists_wave_single_momentum_error_le
    {A B a : Space → ℂ} (hA : ContDiff ℝ ∞ A) (hAt : A.HasTemperateGrowth)
    (hBt : B.HasTemperateGrowth) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {CA CB G : ℝ} (hCA : 0 ≤ CA)
    (hAo : ∀ j : ℕ, j ≤ 3 → ∀ ξ, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      CA * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hAi : ∀ ξ, ‖A ξ‖ ≤ CA * (⟪ξ⟫)⁻¹) (hBb : ∀ ξ, ‖B ξ‖ ≤ CB)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ G)
    (w x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) :
    let c := waveSingleMomentumCoefficient a x z₁ z₂ τ κ₁ κ₂
    let H := G * ((‖z₁‖ * ‖z₁‖ + ‖z₂‖ * ‖z₂‖) / 4 +
        |τ| * ‖x‖ + |κ₁| / 2 * ‖z₁‖ + |κ₂| / 2 * ‖z₂‖)
    let hg : ∀ y, ‖c y‖ ≤ H := fun y ↦ by
      simpa only [norm_iteratedFDeriv_zero] using
        norm_iteratedFDeriv_waveSingleMomentumCoefficient_le ha h x z₁ z₂ τ κ₁ κ₂
          (Nat.zero_le 10) y
    let L := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCA hAo)
    let M := boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt) hBb
    let Q := modulatedCoefficientL2 w c
      (contDiff_waveSingleMomentumCoefficient ha x z₁ z₂ τ κ₁ κ₂).continuous.measurable hg
    let K := 2 * Real.pi * ‖x‖
    ∃ R : Op, ‖R‖ ≤ CA * (H + compactCommutatorConstant (-2) (-2) * H) *
        ((K * CB) * (2 * ⟪w⟫)) + ‖M‖ * H * (K * CA) ∧
      ∀ u : 𝓢(Space, ℂ), R (u.toLp 2) =
        L (Q ((FM (waveMomentumSymbol x * B) u).toLp 2)) +
        M (Q ((FM (waveMomentumSymbol x * A) u).toLp 2)) :=
  exists_shifted_differential_term_le hA hAt hBt
    (contDiff_waveSingleMomentumCoefficient ha x z₁ z₂ τ κ₁ κ₂)
    (hasCompactSupport_waveSingleMomentumCoefficient hc x z₁ z₂ τ κ₁ κ₂)
    (waveMomentumSymbol_hasTemperateGrowth x) hCA hAo hAi hBb
    (fun _ hj ↦ norm_iteratedFDeriv_waveSingleMomentumCoefficient_le ha h x z₁ z₂ τ κ₁ κ₂ hj)
    (norm_waveMomentumSymbol_le x) w

local notation "ω[" l "]" => (1 + |((l : ℤ) : ℝ)|)
local notation "Harmonic" => {l : ℤ // l ≠ 0}

/-- The harmonic bound for a shifted differential monomial. A coefficient with
four powers of decay pays the quadratic weight cost in the left multiplier
order. This also applies to coefficients that have already absorbed a phase
frequency. -/
theorem exists_shifted_differential_term_of_rapid
    (s k₁ k₂ : ℝ) {A B P : Space → ℂ} (hA : ContDiff ℝ ∞ A)
    (hAt : A.HasTemperateGrowth) (hBt : B.HasTemperateGrowth) (hPt : P.HasTemperateGrowth)
    {CA CB KP : ℝ} (hCA : 0 ≤ CA)
    (hAo : ∀ j : ℕ, j ≤ 3 → ∀ ξ, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      CA * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hAi : ∀ ξ, ‖A ξ‖ ≤ CA * (⟪ξ⟫)⁻¹)
    (hBb : ∀ ξ, ‖B ξ‖ ≤ CB) (hP : ∀ ξ, ‖P ξ‖ ≤ KP * ⟪ξ⟫) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℤ) {c : Space → ℂ} (hc : ContDiff ℝ ∞ c)
      (hcc : HasCompactSupport c) {G : ℝ} (hG₀ : 0 ≤ G)
      (hG : ∀ j : ℕ, j ≤ 10 → ∀ x, ‖iteratedFDeriv ℝ j c x‖ ≤ G / ω[l] ^ 4),
      let hb : ∀ x, ‖c x‖ ≤ G / ω[l] ^ 4 := by
        simpa only [norm_iteratedFDeriv_zero] using hG 0 (by decide)
      let L := boundedFourierMultiplierL2 A hA.continuous.measurable
        (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCA hAo)
      let M := boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt) hBb
      let Q := modulatedCoefficientL2 (waveShiftFrequency l s k₁ k₂) c hc.continuous.measurable hb
      ∃ R : Op, ‖R‖ ≤ K * G / ω[l] ^ 2 ∧
        ∀ u : 𝓢(Space, ℂ), R (u.toLp 2) =
          L (Q ((FM (P * B) u).toLp 2)) + M (Q ((FM (P * A) u).toLp 2)) := by
  let M := boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt) hBb
  let C := 2 * (1 + ((2 * Real.pi)⁻¹ * ‖waveShiftVector s k₁ k₂‖) ^ 2)
  let V := CA * (1 + compactCommutatorConstant (-2) (-2)) * (KP * CB)
  let U := ‖M‖ * (KP * CA)
  have hCB : 0 ≤ CB := (norm_nonneg _).trans (hBb 0)
  have hKP : 0 ≤ KP := by simpa using (norm_nonneg _).trans (hP 0)
  have hk := compactCommutatorConstant_nonneg (-2) (-2)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  refine ⟨V * C + U, by dsimp only [C]; positivity, ?_⟩
  intro l c hc hcc G hG₀ hG
  obtain ⟨R, hR, hRu⟩ := exists_shifted_differential_term_le hA hAt hBt hc hcc hPt
    hCA hAo hAi hBb hG hP (waveShiftFrequency l s k₁ k₂)
  refine ⟨R, hR.trans ?_, hRu⟩
  let w := waveShiftFrequency l s k₁ k₂
  have hw : 0 < ω[l] := by positivity
  have hweight : 1 ≤ ω[l] ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  calc
    _ = (V * (2 * ⟪w⟫) + U) * (G / ω[l] ^ 4) := by
      dsimp only [V, U, w]
      ring
    _ ≤ (V * (C * ω[l] ^ 2) + U * ω[l] ^ 2) * (G / ω[l] ^ 4) :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (waveShiftFrequency_weight_le l s k₁ k₂) hV)
          (le_mul_of_one_le_right hU hweight)) (by positivity)
    _ = _ := by
      rw [← mul_assoc V C, ← add_mul]
      field_simp

private theorem order_neg_two_bound {A : Space → ℂ} {C : ℝ}
    (h : ∀ j : ℕ, j ≤ 3 → ∀ ξ, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ))) (ξ : Space) :
    ‖A ξ‖ ≤ C * (⟪ξ⟫)⁻¹ := by
  have h₀ := h 0 (by decide) ξ
  rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
    show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat,
    Real.sq_sqrt (by positivity)] at h₀
  exact h₀

/-- A fifth inverse power of the harmonic in the positive amplitude seminorms
supplies the fourth inverse power for the single-momentum coefficient. -/
theorem norm_iteratedFDeriv_waveSingleMomentumCoefficient_harmonic_le
    {a : Space → ℂ} (ha : ContDiff ℝ ∞ a) (l : ℤ) {G : ℝ} (hG : 0 ≤ G)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ G / ω[l] ^ 5)
    (x z₁ z₂ : Space) (n k₁ k₂ : ℝ) {j : ℕ} (hj : j ≤ 10) (y : Space) :
    ‖iteratedFDeriv ℝ j
      (waveSingleMomentumCoefficient a x z₁ z₂ (l * n) (l * k₁) (l * k₂)) y‖ ≤
      (G * ((‖z₁‖ * ‖z₁‖ + ‖z₂‖ * ‖z₂‖) / 4 +
        |n| * ‖x‖ + |k₁| / 2 * ‖z₁‖ + |k₂| / 2 * ‖z₂‖)) / ω[l] ^ 4 := by
  refine (norm_iteratedFDeriv_waveSingleMomentumCoefficient_le ha h x z₁ z₂
    (l * n) (l * k₁) (l * k₂) hj y).trans ?_
  have hw : 0 < ω[l] := by positivity
  have hw₁ : 1 ≤ ω[l] := le_add_of_nonneg_right (abs_nonneg _)
  have hwl : |(l : ℝ)| ≤ ω[l] := le_add_of_nonneg_left zero_le_one
  rw [abs_mul, abs_mul, abs_mul]
  let c₀ := (‖z₁‖ * ‖z₁‖ + ‖z₂‖ * ‖z₂‖) / 4
  let c₁ := |n| * ‖x‖
  let c₂ := |k₁| / 2 * ‖z₁‖
  let c₃ := |k₂| / 2 * ‖z₂‖
  calc
    _ = (G / ω[l] ^ 5) * (c₀ + |(l : ℝ)| * c₁ + |(l : ℝ)| * c₂ + |(l : ℝ)| * c₃) := by
      dsimp only [c₀, c₁, c₂, c₃]
      ring
    _ ≤ (G / ω[l] ^ 5) * (ω[l] * (c₀ + c₁ + c₂ + c₃)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_add, mul_add, mul_add]
      exact add_le_add (add_le_add (add_le_add
        (le_mul_of_one_le_left (by dsimp only [c₀]; positivity) hw₁)
        (mul_le_mul_of_nonneg_right hwl (by dsimp only [c₁]; positivity)))
        (mul_le_mul_of_nonneg_right hwl (by dsimp only [c₂]; positivity)))
        (mul_le_mul_of_nonneg_right hwl (by dsimp only [c₃]; positivity))
    _ = _ := by
      field_simp
      ring

/-- The four coefficients of the two-momentum terms, followed by the
coefficient of the single radial momentum, in the stationary amplitude error. -/
@[expose] noncomputable def waveAmplitudeErrorCoefficient (a : Space → ℂ)
    (x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) : Fin 5 → Space → ℂ :=
  ![(1 / 4 : ℂ) • waveAmplitudeDirection a x, (1 / 4 : ℂ) • waveAmplitudeDirection a x,
    (-1 / 2 : ℂ) • waveAmplitudeDirection a z₁, (-1 / 2 : ℂ) • waveAmplitudeDirection a z₂,
    waveSingleMomentumCoefficient a x z₁ z₂ τ κ₁ κ₂]

/-- The input symbols paired with the stationary amplitude error coefficients. -/
@[expose] noncomputable def waveAmplitudeErrorSymbol (x z₁ z₂ : Space) : Fin 5 → Space → ℂ :=
  ![waveMomentumPairSymbol z₁ z₁, waveMomentumPairSymbol z₂ z₂,
    waveMomentumPairSymbol z₁ x, waveMomentumPairSymbol z₂ x, waveMomentumSymbol x]

private theorem pair_temperate (u v : Space) : (waveMomentumPairSymbol u v).HasTemperateGrowth := by
  have he : waveMomentumPairSymbol u v = waveMomentumSymbol u * waveMomentumSymbol v := by
    funext ξ
    exact Complex.ofReal_mul _ _
  rw [he]
  exact (waveMomentumSymbol_hasTemperateGrowth u).mul (waveMomentumSymbol_hasTemperateGrowth v)

private theorem momentum_error_symbol_temperate (x z₁ z₂ : Space) (r : Fin 5) :
    (waveAmplitudeErrorSymbol x z₁ z₂ r).HasTemperateGrowth := by
  fin_cases r <;> simp only [waveAmplitudeErrorSymbol]
    <;> first | exact pair_temperate _ _ | exact waveMomentumSymbol_hasTemperateGrowth _

/-- The Fourier monomials give the differential amplitude error on a chart
slice. The two transverse-square terms and two mixed terms appear with the
same coefficients as in the lifted differential formula. -/
theorem sum_waveAmplitudeErrorSymbol_apply (a : Space → ℂ) (x z₁ z₂ : Space)
    (τ κ₁ κ₂ : ℝ) (u : 𝓢(Space, ℂ)) (y : Space) :
    ∑ r : Fin 5, waveAmplitudeErrorCoefficient a x z₁ z₂ τ κ₁ κ₂ r y *
        (FM (waveAmplitudeErrorSymbol x z₁ z₂ r) u) y =
      (Complex.I / 4) *
        ((-Complex.I * waveAmplitudeDirection a x y) *
            (K₂ (D z₁) (D z₂) ⟨u, u.smooth ⊤⟩).val y -
          2 * ((-Complex.I * waveAmplitudeDirection a z₁ y) *
              (D z₁ (D x ⟨u, u.smooth ⊤⟩)).val y +
            (-Complex.I * waveAmplitudeDirection a z₂ y) *
              (D z₂ (D x ⟨u, u.smooth ⊤⟩)).val y)) +
        waveSingleMomentumCoefficient a x z₁ z₂ τ κ₁ κ₂ y * (D x ⟨u, u.smooth ⊤⟩).val y := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, waveAmplitudeErrorCoefficient,
    waveAmplitudeErrorSymbol, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.smul_apply,
    smul_eq_mul, waveMomentumSymbol_apply_eq_shiftMomentumDerivation,
    waveMomentumPairSymbol_apply_eq_shiftMomentumDerivation]
  change _ = (Complex.I / 4) * ((-Complex.I * waveAmplitudeDirection a x y) *
    ((D z₁ (D z₁ ⟨u, u.smooth ⊤⟩)).val y + (D z₂ (D z₂ ⟨u, u.smooth ⊤⟩)).val y) - _) + _
  ring_nf
  simp only [show Complex.I ^ 2 = -1 by rw [pow_two, Complex.I_mul_I]]
  ring

private theorem waveAmplitudeErrorCoefficient_smooth {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) (r : Fin 5) :
    ContDiff ℝ ∞ (waveAmplitudeErrorCoefficient a x z₁ z₂ τ κ₁ κ₂ r) := by
  fin_cases r <;> simp only [waveAmplitudeErrorCoefficient]
  · exact (contDiff_shift_direction ha x).const_smul (1 / 4 : ℂ)
  · exact (contDiff_shift_direction ha x).const_smul (1 / 4 : ℂ)
  · exact (contDiff_shift_direction ha z₁).const_smul (-1 / 2 : ℂ)
  · exact (contDiff_shift_direction ha z₂).const_smul (-1 / 2 : ℂ)
  · exact contDiff_waveSingleMomentumCoefficient ha x z₁ z₂ τ κ₁ κ₂

private theorem waveAmplitudeErrorCoefficient_compact {a : Space → ℂ} (ha : HasCompactSupport a)
    (x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) (r : Fin 5) :
    HasCompactSupport (waveAmplitudeErrorCoefficient a x z₁ z₂ τ κ₁ κ₂ r) := by
  fin_cases r <;> simp only [waveAmplitudeErrorCoefficient]
  · exact (ha.fderiv_apply ℝ x).smul_left (f := fun _ ↦ (1 / 4 : ℂ))
  · exact (ha.fderiv_apply ℝ x).smul_left (f := fun _ ↦ (1 / 4 : ℂ))
  · exact (ha.fderiv_apply ℝ z₁).smul_left (f := fun _ ↦ (-1 / 2 : ℂ))
  · exact (ha.fderiv_apply ℝ z₂).smul_left (f := fun _ ↦ (-1 / 2 : ℂ))
  · exact hasCompactSupport_waveSingleMomentumCoefficient ha x z₁ z₂ τ κ₁ κ₂

private theorem exists_amplitude_error_coefficient_cost (x z₁ z₂ : Space) (n k₁ k₂ : ℝ) :
    ∃ C : Fin 5 → ℝ, (∀ r, 0 ≤ C r) ∧
      ∀ (l : ℤ) {a : Space → ℂ} (_ha : ContDiff ℝ ∞ a) {G : ℝ} (_hG : 0 ≤ G)
        (_h : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ G / ω[l] ^ 5)
        (r : Fin 5) (j : ℕ), j ≤ 10 → ∀ y,
        ‖iteratedFDeriv ℝ j
          (waveAmplitudeErrorCoefficient a x z₁ z₂ (l * n) (l * k₁) (l * k₂) r) y‖ ≤
          (C r * G) / ω[l] ^ 4 := by
  let c := (‖z₁‖ * ‖z₁‖ + ‖z₂‖ * ‖z₂‖) / 4 +
    |n| * ‖x‖ + |k₁| / 2 * ‖z₁‖ + |k₂| / 2 * ‖z₂‖
  refine ⟨![‖(1 / 4 : ℂ)‖ * ‖x‖, ‖(1 / 4 : ℂ)‖ * ‖x‖,
    ‖(-1 / 2 : ℂ)‖ * ‖z₁‖, ‖(-1 / 2 : ℂ)‖ * ‖z₂‖, c], ?_, ?_⟩
  · intro r
    fin_cases r
    · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · change 0 ≤ c
      dsimp only [c]
      positivity
  · intro l a ha G hG h r j hj y
    have hf (v : Space) (d : ℂ) :
        ‖iteratedFDeriv ℝ j (fun q ↦ d • waveAmplitudeDirection a v q) y‖ ≤
          (‖d‖ * ‖v‖ * G) / ω[l] ^ 4 := by
      rw [seminorm_smul_bound (f := waveAmplitudeDirection a v) (contDiff_shift_direction ha v) d j y]
      have hw : 1 ≤ ω[l] := le_add_of_nonneg_right (abs_nonneg _)
      calc
        _ ≤ ‖d‖ * ((G / ω[l] ^ 5) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (direction_bound ha h v hj y) (norm_nonneg _)
        _ = (‖d‖ * ‖v‖ * G) / ω[l] ^ 5 := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hw (by decide))
    fin_cases r <;> simp only [waveAmplitudeErrorCoefficient]
    · exact hf x _
    · exact hf x _
    · exact hf z₁ _
    · exact hf z₂ _
    · change _ ≤ c * G / ω[l] ^ 4
      rw [mul_comm c]
      exact norm_iteratedFDeriv_waveSingleMomentumCoefficient_harmonic_le ha l hG h
        x z₁ z₂ n k₁ k₂ hj y

private theorem exists_amplitude_error_symbol_cost (x z₁ z₂ : Space) :
    ∃ C : Fin 5 → ℝ, ∀ r ξ, ‖waveAmplitudeErrorSymbol x z₁ z₂ r ξ‖ ≤ C r * ⟪ξ⟫ := by
  let c (v u : Space) := (2 * Real.pi) ^ 2 * ‖v‖ * ‖u‖
  refine ⟨![c z₁ z₁, c z₂ z₂, c z₁ x, c z₂ x, 2 * Real.pi * ‖x‖], ?_⟩
  intro r ξ
  fin_cases r <;> simp only [waveAmplitudeErrorSymbol]
    <;> first | exact norm_waveMomentumPairSymbol_le _ _ _ | exact norm_waveMomentumSymbol_le _ _

private theorem phase_temperate (w : Space) : (l2ModulationPhase w).HasTemperateGrowth := by
  change ((fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ∘
    ((2 * Real.pi) • innerSL ℝ w)).HasTemperateGrowth
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((2 * Real.pi) • innerSL ℝ w).hasTemperateGrowth

private theorem toLp_wave_product (w : Space) {c : Space → ℂ} (hc : c.HasTemperateGrowth)
    {G : ℝ} (hb : ∀ x, ‖c x‖ ≤ G) (u : 𝓢(Space, ℂ)) :
    (SchwartzMap.smulLeftCLM ℂ (c * l2ModulationPhase w) u).toLp 2 =
      modulatedCoefficientL2 w c (measurable_of_temperate_symbol hc) hb (u.toLp 2) := by
  apply Lp.ext
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ (c * l2ModulationPhase w) u).coeFn_toLp
      (p := 2) two_ne_zero volume,
    coe_modulatedCoefficientL2_ae w c (measurable_of_temperate_symbol hc) hb (u.toLp 2),
    u.coeFn_toLp (p := 2) two_ne_zero volume] with y hf hg hu
  rw [hf, hg, hu, SchwartzMap.smulLeftCLM_apply_apply (hc.mul (phase_temperate w))]
  rfl

/-- The stationary amplitude error on a Schwartz slice before applying
either exterior multiplier. -/
@[expose] noncomputable def waveAmplitudeErrorSchwartz
    (a : Space → ℂ) (w x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) (u : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  ∑ r : Fin 5, SchwartzMap.smulLeftCLM ℂ
    (waveAmplitudeErrorCoefficient a x z₁ z₂ τ κ₁ κ₂ r * l2ModulationPhase w)
    (FM (waveAmplitudeErrorSymbol x z₁ z₂ r) u)

/-- The Schwartz realization evaluates to the wave times the four two-momentum
terms and the single radial momentum term. -/
theorem waveAmplitudeErrorSchwartz_apply {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (w x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) (u : 𝓢(Space, ℂ)) (y : Space) :
    waveAmplitudeErrorSchwartz a w x z₁ z₂ τ κ₁ κ₂ u y =
      l2ModulationPhase w y * ∑ r : Fin 5, waveAmplitudeErrorCoefficient a x z₁ z₂ τ κ₁ κ₂ r y *
        (FM (waveAmplitudeErrorSymbol x z₁ z₂ r) u) y := by
  rw [Finset.mul_sum]
  rw [waveAmplitudeErrorSchwartz, sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  have ht := (waveAmplitudeErrorCoefficient_compact hc x z₁ z₂ τ κ₁ κ₂ r).hasTemperateGrowth
    (waveAmplitudeErrorCoefficient_smooth ha x z₁ z₂ τ κ₁ κ₂ r)
  change (SchwartzMap.smulLeftCLM ℂ _ _) y = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (ht.mul (phase_temperate w))]
  simp only [Pi.mul_apply, smul_eq_mul]
  ring

/-- The lift of a spatial field that is stationary along the time coordinate. -/
@[expose] def waveStationaryLift (f : shiftSmoothFunctions Space) :
    shiftSmoothFunctions (ℝ × Space) :=
  ⟨f.val ∘ Prod.snd, (shift_smooth_functions_contDiff f).comp contDiff_snd⟩

private theorem waveStationaryLift_time (f : shiftSmoothFunctions Space) :
    D₀ ((1, 0) : ℝ × Space) (waveStationaryLift f) = 0 := by
  apply Subtype.ext
  funext y
  rw [shift_directional_derivation_apply]
  change fderiv ℝ (f.val ∘ Prod.snd) y (1, 0) = 0
  rw [fderiv_comp y ((shift_smooth_functions_contDiff f).differentiable (by simp) y.2)
    differentiableAt_snd, ContinuousLinearMap.comp_apply, fderiv_snd]
  change fderiv ℝ f.val y.2 0 = 0
  exact map_zero _

private theorem waveStationaryLift_momentum (f : shiftSmoothFunctions Space) (v : Space) :
    D ((0, v) : ℝ × Space) (waveStationaryLift f) = waveStationaryLift (D v f) := by
  apply Subtype.ext
  funext y
  rw [shift_momentum_derivation_apply]
  change -Complex.I * fderiv ℝ (f.val ∘ Prod.snd) y (0, v) = (D v f).val y.2
  rw [fderiv_comp y ((shift_smooth_functions_contDiff f).differentiable (by simp) y.2)
    differentiableAt_snd, ContinuousLinearMap.comp_apply, fderiv_snd,
    shift_momentum_derivation_apply]
  rfl

private theorem waveStationaryLift_direction (f : Space → ℂ) (hf : ContDiff ℝ ∞ f)
    (v : Space) :
    waveAmplitudeDirection (f ∘ (Prod.snd : ℝ × Space → Space)) (0, v) =
      waveAmplitudeDirection f v ∘ Prod.snd := by
  funext y
  unfold waveAmplitudeDirection
  rw [fderiv_comp y (hf.differentiable (by simp) y.2) differentiableAt_snd,
    ContinuousLinearMap.comp_apply, fderiv_snd]
  rfl

private theorem waveStationaryLift_transverse (f : shiftSmoothFunctions Space) (v₁ v₂ : Space) :
    K₂ (D ((0, v₁) : ℝ × Space)) (D (0, v₂)) (waveStationaryLift f) =
      waveStationaryLift (K₂ (D v₁) (D v₂) f) := by
  unfold shiftTransverseLaplacian
  simp only [waveStationaryLift_momentum]
  rfl

private theorem waveStationaryLift_apply (f : shiftSmoothFunctions Space) (y : ℝ × Space) :
    (waveStationaryLift f).val y = f.val y.2 := rfl

private theorem waveStationaryLift_single_coefficient {a : Space → ℂ}
    (ha : ContDiff ℝ ∞ a) (x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) (y : Space) :
    waveSingleMomentumCoefficient (a ∘ (Prod.snd : ℝ × Space → Space))
      (0, x) (0, z₁) (0, z₂) τ κ₁ κ₂ (0, y) =
      waveSingleMomentumCoefficient a x z₁ z₂ τ κ₁ κ₂ y := by
  unfold waveSingleMomentumCoefficient
  have hz (z : Space) := waveStationaryLift_direction (waveAmplitudeDirection a z)
    (contDiff_shift_direction ha z) z
  simp only [waveStationaryLift_direction _ ha, hz z₁, hz z₂,
    Pi.add_apply, Pi.smul_apply, Function.comp_apply]

/-- The Schwartz amplitude error is exactly the time-zero restriction of
the lifted expression (T(aE) - aT(E)). The hypotheses identify the temporal
and transverse frequencies of the linear phase and its spatial modulation. -/
theorem waveAmplitudeErrorSchwartz_eq_lifted_differential
    {a : Space → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (w x z₁ z₂ : Space) (τ κ₁ κ₂ : ℝ) (φ : (ℝ × Space) →L[ℝ] ℝ)
    (hτ : φ (1, 0) = τ) (h₁ : φ (0, z₁) = κ₁) (h₂ : φ (0, z₂) = κ₂)
    (hφ : ∀ y, φ (0, y) = 2 * Real.pi * inner ℝ w y)
    (u : 𝓢(Space, ℂ)) (y : Space) :
    let a₀ := waveStationaryLift ⟨a, ha⟩
    let u₀ := waveStationaryLift ⟨u, u.smooth ⊤⟩
    let T₀ := T (D₀ (1, 0)) (D (0, x)) (D (0, z₁)) (D (0, z₂))
    waveAmplitudeErrorSchwartz a w x z₁ z₂ τ κ₁ κ₂ u y =
      (T₀ (a₀ * shiftPlaneWave φ) u₀ - a₀ * T₀ (shiftPlaneWave φ) u₀).val (0, y) := by
  dsimp only
  rw [shift_differential_stationary_single_momentum _ _ _ _ _ _ _
    (waveStationaryLift_time ⟨a, ha⟩)]
  rw [waveAmplitudeErrorSchwartz_apply ha hc, sum_waveAmplitudeErrorSymbol_apply,
    shift_plane_wave_apply, hφ, ← l2ModulationPhase, hτ, h₁, h₂]
  simp only [waveStationaryLift_transverse, waveStationaryLift_momentum, waveStationaryLift_apply]
  have hv : (waveStationaryLift (⟨a, ha⟩ : shiftSmoothFunctions Space)).val =
      a ∘ (Prod.snd : ℝ × Space → Space) := rfl
  rw [hv, waveStationaryLift_single_coefficient ha,
    shift_momentum_derivation_apply x ⟨a, ha⟩ y,
    shift_momentum_derivation_apply z₁ ⟨a, ha⟩ y, shift_momentum_derivation_apply z₂ ⟨a, ha⟩ y]
  rfl

/-- The complete stationary amplitude error extends after summing both
multiplier orders. Its harmonic majorant comes from the slow spatial
amplitude seminorms alone. -/
theorem exists_wave_amplitude_error_le (n s k₁ k₂ : ℝ) (x z₁ z₂ : Space)
    {A B : Space → ℂ} (hA : ContDiff ℝ ∞ A)
    (hAt : A.HasTemperateGrowth) (hBt : B.HasTemperateGrowth)
    {CA CB : ℝ} (hCA : 0 ≤ CA)
    (hAo : ∀ j : ℕ, j ≤ 3 → ∀ ξ, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      CA * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hBb : ∀ ξ, ‖B ξ‖ ≤ CB) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℤ) {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
      (hc : HasCompactSupport a) {G : ℝ} (hG : 0 ≤ G)
      (h : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ G / ω[l] ^ 5),
      let L := boundedFourierMultiplierL2 A hA.continuous.measurable
        (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCA hAo)
      let M := boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt) hBb
      let F := waveAmplitudeErrorSchwartz a (waveShiftFrequency l s k₁ k₂) x z₁ z₂
        (l * n) (l * k₁) (l * k₂)
      ∃ R : Op, ‖R‖ ≤ K * G / ω[l] ^ 2 ∧
        ∀ u : 𝓢(Space, ℂ), R (u.toLp 2) = L ((F (FM B u)).toLp 2) + M ((F (FM A u)).toLp 2) := by
  obtain ⟨C, hC, hCh⟩ := exists_amplitude_error_coefficient_cost x z₁ z₂ n k₁ k₂
  obtain ⟨V, hV⟩ := exists_amplitude_error_symbol_cost x z₁ z₂
  choose K hK hterm using fun r ↦ exists_shifted_differential_term_of_rapid s k₁ k₂ hA hAt hBt
    (momentum_error_symbol_temperate x z₁ z₂ r) hCA hAo (order_neg_two_bound hAo) hBb (hV r)
  refine ⟨∑ r : Fin 5, K r * C r, Finset.sum_nonneg (fun r _ ↦ mul_nonneg (hK r) (hC r)), ?_⟩
  intro l a ha hc G hG h
  dsimp only
  let c := waveAmplitudeErrorCoefficient a x z₁ z₂ (l * n) (l * k₁) (l * k₂)
  let P := waveAmplitudeErrorSymbol x z₁ z₂
  have hcs (r : Fin 5) : ContDiff ℝ ∞ (c r) :=
    waveAmplitudeErrorCoefficient_smooth ha x z₁ z₂ _ _ _ r
  have hcc (r : Fin 5) : HasCompactSupport (c r) :=
    waveAmplitudeErrorCoefficient_compact hc x z₁ z₂ _ _ _ r
  have hce (r : Fin 5) := hCh l ha hG h r
  choose R hR hRu using fun r ↦ hterm r l (hcs r) (hcc r) (mul_nonneg (hC r) hG) (hce r)
  refine ⟨∑ r : Fin 5, R r, ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ hR r).trans_eq ?_)
    simp only [Finset.sum_div, Finset.sum_mul, mul_assoc]
  · intro u
    let w := waveShiftFrequency l s k₁ k₂
    let L := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCA hAo)
    let M := boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt) hBb
    let e := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)
    change (∑ r : Fin 5, R r) (e u) =
      L (e (∑ r : Fin 5, SchwartzMap.smulLeftCLM ℂ (c r * l2ModulationPhase w) (FM (P r) (FM B u)))) +
        M (e (∑ r : Fin 5, SchwartzMap.smulLeftCLM ℂ (c r * l2ModulationPhase w) (FM (P r) (FM A u))))
    simp only [sum_apply, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (momentum_error_symbol_temperate x z₁ z₂ r) hAt,
      SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (momentum_error_symbol_temperate x z₁ z₂ r) hBt]
    have ht : (c r).HasTemperateGrowth := (hcc r).hasTemperateGrowth (hcs r)
    have hb : ∀ y, ‖c r y‖ ≤ C r * G / ω[l] ^ 4 := by
      simpa only [norm_iteratedFDeriv_zero] using hce r 0 (by decide)
    simp only [e, SchwartzMap.toLpCLM_apply, toLp_wave_product w ht hb]
    exact hRu r u

/-- The order-minus-two symbol in the two multiplier orders of Section 5.3. -/
@[expose] noncomputable def waveCancellationQuotient (s k₁ k₂ : ℝ) (J : Space → ℝ)
    (ξ : Space) : ℂ :=
  (((1 - J ξ) / waveShiftDenominator s k₁ k₂ ξ : ℝ) : ℂ)

/-- The dispersive symbol of the pure shift after using (4ns=|k|^2). -/
@[expose] noncomputable def waveCancellationDispersion (l : ℤ) (s k₁ k₂ : ℝ)
    (ξ : Space) : ℂ :=
  (waveShiftRadialFactor l s / 4) * (waveShiftDenominator s k₁ k₂ ξ : ℂ)

/-- The pure differential shift symbol in chart Fourier coordinates,
with the input and output angular frequencies displayed explicitly. -/
@[expose] noncomputable def waveCancellationPureSymbol (l : ℤ) (n s k₁ k₂ : ℝ)
    (η : Space) : ℂ :=
  let ξ := (2 * Real.pi) * η 0
  let q₁ := (2 * Real.pi) * η 1
  let q₂ := (2 * Real.pi) * η 2
  (-Complex.I : ℂ) * (waveShiftSymbol (l : ℝ) n ξ (ξ - l * s) q₁ q₂
    (q₁ + l * k₁) (q₂ + l * k₂) : ℂ)

/-- The dispersion relation reduces the pure differential symbol to the
radial harmonic factor times the transverse square. -/
theorem waveCancellationPureSymbol_eq_dispersion (l : ℤ) {n s k₁ k₂ : ℝ}
    (hs : s ≠ 0) (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2) :
    waveCancellationPureSymbol l n s k₁ k₂ = waveCancellationDispersion l s k₁ k₂ := by
  funext η
  unfold waveCancellationPureSymbol
  dsimp only
  rw [wave_shift_symbol_eq hs rfl rfl rfl hdisp]
  simp only [waveCancellationDispersion, waveShiftRadialFactor, waveShiftDenominator,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- The symbol of the additive cone cutoff is bounded by two. -/
theorem norm_wave_add_cutoff_le {J : Space → ℝ} (hJb : ∀ ξ, J ξ ∈ Set.Icc (0 : ℝ) 1) (ξ : Space) :
    ‖(1 + (J ξ : ℂ))‖ ≤ 2 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith only [(hJb ξ).1])]
  linarith only [(hJb ξ).2]

/-- The complementary cone cutoff has absolute value at most one. -/
theorem abs_wave_complement_cutoff_le {J : Space → ℝ} (hJb : ∀ ξ, J ξ ∈ Set.Icc (0 : ℝ) 1) (ξ : Space) :
    |1 - J ξ| ≤ 1 :=
  (abs_of_nonneg (sub_nonneg.mpr (hJb ξ).2)).trans_le (sub_le_self _ (hJb ξ).1)

/-- A cone cutoff taking values in the unit interval has absolute value at most one. -/
theorem abs_wave_cutoff_le {J : Space → ℝ} (hJb : ∀ ξ, J ξ ∈ Set.Icc (0 : ℝ) 1) (ξ : Space) :
    |J ξ| ≤ 1 :=
  (abs_of_nonneg (hJb ξ).1).trans_le (hJb ξ).2

/-- The actual two amplitude errors in a single harmonic, with their
Schwartz-data actions and with inverse-square norm bounds derived from
the slow-amplitude seminorms. -/
theorem exists_wave_cancellation_errors (n s k₁ k₂ σ : ℝ) (x z₁ z₂ : Space)
    {J : Space → ℝ} (hJ : ContDiff ℝ ∞ J)
    (hJb : ∀ ξ, J ξ ∈ Set.Icc (0 : ℝ) 1) (hJt : (Complex.ofReal ∘ J).HasTemperateGrowth)
    (hL : ContDiff ℝ ∞ (waveCancellationQuotient s k₁ k₂ J))
    (hLt : (waveCancellationQuotient s k₁ k₂ J).HasTemperateGrowth)
    {CJ CL : ℝ} (hCJ : 0 ≤ CJ) (hCL : 0 ≤ CL)
    (hJo : ∀ j : ℕ, j ≤ 3 → ∀ ξ,
      ‖iteratedFDeriv ℝ j (Complex.ofReal ∘ J) ξ‖ ≤ CJ * Real.sqrt ⟪ξ⟫ ^ (-(j : ℝ)))
    (hLo : ∀ j : ℕ, j ≤ 3 → ∀ ξ,
      ‖iteratedFDeriv ℝ j (waveCancellationQuotient s k₁ k₂ J) ξ‖ ≤
        CL * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ))) :
    ∃ KD KB : ℝ, 0 ≤ KD ∧ 0 ≤ KB ∧
      ∀ (l : ℤ) {a : Space → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
        {ε Damp b : ℝ} (hε : 0 ≤ ε) (hD : 0 ≤ Damp) (hb : ∀ y, ‖a y‖ ≤ b)
        (h : ∀ j : ℕ, 1 ≤ j → j ≤ 12 → ∀ y,
          ‖iteratedFDeriv ℝ j a y‖ ≤ (ε ^ (7 / 8 : ℝ) * Damp) / ω[l] ^ 5),
        let w := waveShiftFrequency l s k₁ k₂
        let A := waveCancellationQuotient s k₁ k₂ J
        let B : Space → ℂ := fun ξ ↦ 1 + (J ξ : ℂ)
        let L := boundedFourierMultiplierL2 A hL.continuous.measurable
          (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCL hLo)
        let M := boundedFourierMultiplierL2 B
          (measurable_of_temperate_symbol ((Function.HasTemperateGrowth.const (1 : ℂ)).add hJt))
          (norm_wave_add_cutoff_le hJb)
        let J₀ := boundedFourierMultiplierL2 (Complex.ofReal ∘ J)
          (Complex.ofRealCLM.contDiff.comp hJ).continuous.measurable
          (norm_symbol_le_of_order le_rfl hCJ (by simpa only [zero_sub] using hJo))
        let Q : Op := l2FourierCutoffCLM (fun ξ ↦ 1 - J ξ)
          (measurable_const.sub hJ.continuous.measurable) (abs_wave_complement_cutoff_le hJb)
        let F := waveAmplitudeErrorSchwartz a w x z₁ z₂ (l * n) (l * k₁) (l * k₂)
        let scale : ℂ := ((-4 * σ : ℝ) : ℂ)
        let R : Op := (waveShiftRadialFactor l s / 4) •
          (coefficientCommutatorL2CLM J₀ a ha.continuous.measurable hb * l2Modulation w * Q)
        ∃ RD RB : Op,
          ‖RD‖ ≤ ε ^ (7 / 8 : ℝ) * (KD * Damp) / ω[l] ^ 2 ∧
          ‖RB‖ ≤ ε ^ (7 / 8 : ℝ) * (KB * Damp) / ω[l] ^ 2 ∧
          (∀ u : 𝓢(Space, ℂ), RD (u.toLp 2) =
            scale • (L ((F (FM B u)).toLp 2) + M ((F (FM A u)).toLp 2))) ∧
          (∀ u : 𝓢(Space, ℂ), RB (u.toLp 2) =
            scale • (R (u.toLp 2) +
              coefficientCommutatorL2 L a ha.continuous.measurable hb
                (l2Modulation w ((FM (waveCancellationDispersion l s k₁ k₂ * B) u).toLp 2)))) := by
  have hBt : (fun ξ : Space ↦ 1 + (J ξ : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℂ)).add hJt
  obtain ⟨KD, hKD, hd⟩ := exists_wave_amplitude_error_le n s k₁ k₂ x z₁ z₂
    hL hLt hBt hCL hLo (norm_wave_add_cutoff_le hJb)
  obtain ⟨KB, hKB, hm⟩ := exists_wave_shift_amplitude_movement_le s k₁ k₂ σ
    hJ hJb hJt hL hCJ hCL hJo hLo
  let scale : ℂ := ((-4 * σ : ℝ) : ℂ)
  refine ⟨‖scale‖ * KD, KB, by positivity, hKB, ?_⟩
  intro l a ha hc ε Damp b hε hD hb h
  obtain ⟨RD, hRD, hRDu⟩ := hd l ha hc (G := ε ^ (7 / 8 : ℝ) * Damp) (by positivity) h
  obtain ⟨RB, hRB, hRBu⟩ := hm l ha hc hε hD hb (fun j hj hj' ↦ h j hj (by omega))
  refine ⟨scale • RD, RB, ?_, hRB, ?_, ?_⟩
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hRD (norm_nonneg scale)).trans_eq (by ring)
  · intro u
    exact congrArg (scale • ·) (hRDu u)
  · intro u
    exact hRBu u

private theorem fourier_cutoff_clm_ae (J : Space → ℝ) (hJ : Measurable J)
    (hJb : ∀ ξ, |J ξ| ≤ 1) (v : L²) :
    (𝓕₂ (l2FourierCutoffCLM J hJ hJb v) : Space → ℂ) =ᵐ[volume]
      fun η ↦ (J η : ℂ) • 𝓕₂ v η := by
  rw [l2FourierCutoffCLM_apply]
  exact fourierTransform_l2FourierCutoff_ae J hJ hJb v

private theorem pure_wave_split (l : ℤ) {s k₁ k₂ : ℝ} (σ : ℝ)
    {J : Space → ℝ} (hJ : ContDiff ℝ ∞ J) (hJb : ∀ ξ, J ξ ∈ Set.Icc (0 : ℝ) 1)
    (hL : ContDiff ℝ ∞ (waveCancellationQuotient s k₁ k₂ J))
    {CL : ℝ} (hCL : 0 ≤ CL)
    (hLo : ∀ j : ℕ, j ≤ 3 → ∀ ξ,
      ‖iteratedFDeriv ℝ j (waveCancellationQuotient s k₁ k₂ J) ξ‖ ≤
        CL * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ)))
    (hBt : (fun ξ : Space ↦ 1 + (J ξ : ℂ)).HasTemperateGrowth)
    (hline : ∀ ξ, waveShiftDenominator s k₁ k₂ ξ = 0 → J ξ = 1) (hs : s ≠ 0)
    (u : 𝓢(Space, ℂ)) :
    let B : Space → ℂ := fun ξ ↦ 1 + (J ξ : ℂ)
    let L := boundedFourierMultiplierL2 (waveCancellationQuotient s k₁ k₂ J) hL.continuous.measurable
      (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCL hLo)
    let M := boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt) (norm_wave_add_cutoff_le hJb)
    let Q : Op := l2FourierCutoffCLM (fun ξ ↦ 1 - J ξ)
      (measurable_const.sub hJ.continuous.measurable) (abs_wave_complement_cutoff_le hJb)
    let E : Op := l2Modulation (waveShiftFrequency l s k₁ k₂)
    let S := (FM (waveCancellationDispersion l s k₁ k₂ * B) u).toLp 2
    waveShiftPureOperator l s k₁ k₂ σ J hJ.continuous.measurable (abs_wave_cutoff_le hJb) (u.toLp 2) =
      ((-4 * σ : ℝ) : ℂ) • ((waveShiftRadialFactor l s / 4) • M (E (Q (u.toLp 2))) + L (E S)) := by
  dsimp only
  let A := waveCancellationQuotient s k₁ k₂ J
  let B : Space → ℂ := fun ξ ↦ 1 + (J ξ : ℂ)
  let L := boundedFourierMultiplierL2 A hL.continuous.measurable
    (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) hCL hLo)
  let M := boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt) (norm_wave_add_cutoff_le hJb)
  let Q : Op := l2FourierCutoffCLM (fun ξ ↦ 1 - J ξ)
    (measurable_const.sub hJ.continuous.measurable) (abs_wave_complement_cutoff_le hJb)
  let W : Op := l2FourierCutoffCLM J hJ.continuous.measurable (abs_wave_cutoff_le hJb)
  let w := waveShiftFrequency l s k₁ k₂
  let E : Op := l2Modulation w
  let P := waveCancellationDispersion l s k₁ k₂ * B
  let v := u.toLp 2
  let f := (FM P u).toLp 2
  let b := waveShiftRadialFactor l s
  let c : ℂ := ((-2 * σ : ℝ) : ℂ)
  let d : ℂ := ((-4 * σ : ℝ) : ℂ)
  change c • (b • (E v - W (E (W v)))) = d • ((b / 4) • M (E (Q v)) + L (E f))
  have ht : MeasurePreserving (fun η : Space ↦ η - w) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure Space) (-w)
  have hden : (fun ξ ↦ waveShiftDenominator s k₁ k₂ ξ).HasTemperateGrowth := by
    simp only [waveShiftDenominator_eq_norm_sq]
    exact Function.HasTemperateGrowth.comp
      (Function.hasTemperateGrowth_norm_sq (H := EuclideanSpace ℝ (Fin 2)))
      (waveShiftTransverseMap s k₁ k₂).hasTemperateGrowth
  have hP : P.HasTemperateGrowth :=
    ((Function.HasTemperateGrowth.const (b / 4)).mul
      (Complex.hasTemperateGrowth_ofReal.comp hden)).mul hBt
  apply (𝓕₂).injective
  simp only [map_smul, map_sub, map_add, smul_smul]
  apply Lp.ext
  have hW (g : L²) : (𝓕₂ (W g) : Space → ℂ) =ᵐ[volume]
      fun η ↦ (J η : ℂ) • 𝓕₂ g η :=
    fourier_cutoff_clm_ae J hJ.continuous.measurable (abs_wave_cutoff_le hJb) g
  have hQ : (𝓕₂ (Q v) : Space → ℂ) =ᵐ[volume]
      fun η ↦ ((1 - J η : ℝ) : ℂ) • 𝓕₂ v η :=
    fourier_cutoff_clm_ae (fun ξ ↦ 1 - J ξ) (measurable_const.sub hJ.continuous.measurable)
      (abs_wave_complement_cutoff_le hJb) v
  have hLf : ∀ᵐ η ∂volume, 𝓕₂ (L (E f)) η = A η * 𝓕₂ (E f) η :=
    coeFn_fourier_boundedFourierMultiplierL2 A hL.continuous.measurable _ (E f)
  have hMv : ∀ᵐ η ∂volume, 𝓕₂ (M (E (Q v))) η = B η * 𝓕₂ (E (Q v)) η :=
    coeFn_fourier_boundedFourierMultiplierL2 B (measurable_of_temperate_symbol hBt)
      (norm_wave_add_cutoff_le hJb) (E (Q v))
  filter_upwards
    [Lp.coeFn_smul (c * b) (𝓕₂ (E v) - 𝓕₂ (W (E (W v)))),
     Lp.coeFn_sub (𝓕₂ (E v)) (𝓕₂ (W (E (W v)))),
     Lp.coeFn_smul d ((b / 4) • 𝓕₂ (M (E (Q v))) + 𝓕₂ (L (E f))),
     Lp.coeFn_add ((b / 4) • 𝓕₂ (M (E (Q v)))) (𝓕₂ (L (E f))),
     Lp.coeFn_smul (b / 4) (𝓕₂ (M (E (Q v)))),
     fourierTransform_l2Modulation_ae w v,
     fourierTransform_l2Modulation_ae w (W v),
     fourierTransform_l2Modulation_ae w (Q v),
     fourierTransform_l2Modulation_ae w f,
     hW (E (W v)), ht.quasiMeasurePreserving.ae_eq_comp (hW v),
     ht.quasiMeasurePreserving.ae_eq_comp hQ,
     ht.quasiMeasurePreserving.ae_eq_comp (multiplier_fourier_ae hP u), hLf, hMv] with η h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅
  change 𝓕₂ (E v) η = 𝓕₂ v (η - w) at h₆
  change 𝓕₂ (E (W v)) η = 𝓕₂ (W v) (η - w) at h₇
  change 𝓕₂ (E (Q v)) η = 𝓕₂ (Q v) (η - w) at h₈
  change 𝓕₂ (E f) η = 𝓕₂ f (η - w) at h₉
  change 𝓕₂ (W v) (η - w) = (J (η - w) : ℂ) • 𝓕₂ v (η - w) at h₁₁
  change 𝓕₂ (Q v) (η - w) = ((1 - J (η - w) : ℝ) : ℂ) • 𝓕₂ v (η - w) at h₁₂
  change 𝓕₂ f (η - w) = P (η - w) * 𝓕₂ v (η - w) at h₁₃
  change 𝓕₂ (L (E f)) η = A η * 𝓕₂ (E f) η at h₁₄
  change 𝓕₂ (M (E (Q v))) η = B η * 𝓕₂ (E (Q v)) η at h₁₅
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅,
    Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  have hcancel : A η * (waveShiftDenominator s k₁ k₂ (η - w) : ℂ) = 1 - (J η : ℂ) := by
    have hd : waveShiftDenominator s k₁ k₂ (η - w) = waveShiftDenominator s k₁ k₂ η :=
      (wave_shift_denominator_sub l (k₁ := k₁) (k₂ := k₂) hs η).symm
    rw [hd]
    change (((1 - J η) / waveShiftDenominator s k₁ k₂ η : ℝ) : ℂ) * _ = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, mul_comm,
      waveShiftDenominator_mul_quotient s k₁ k₂ hline]
  change _ = d * (b / 4 * _ + A η * ((b / 4 *
    (waveShiftDenominator s k₁ k₂ (η - w) : ℂ) * B (η - w)) * 𝓕₂ v (η - w)))
  rw [show A η * ((b / 4 * (waveShiftDenominator s k₁ k₂ (η - w) : ℂ) * B (η - w)) *
      𝓕₂ v (η - w)) = b / 4 * (A η * (waveShiftDenominator s k₁ k₂ (η - w) : ℂ)) *
      B (η - w) * 𝓕₂ v (η - w) by ring, hcancel]
  simp only [B, c, d, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

/-- Each original harmonic acts by the two orders of the cutoff multipliers
on the sum of the differential amplitude error and the amplitude times the
pure dispersive shift. -/
@[expose] noncomputable def waveCancellationHarmonicSchwartz (l : ℤ) (n s k₁ k₂ σ : ℝ)
    (x z₁ z₂ : Space) (J : Space → ℝ) (a : Space → ℂ) (ha : Measurable a)
    {b : ℝ} (hb : ∀ y, ‖a y‖ ≤ b) (L M : Op) (u : 𝓢(Space, ℂ)) : L² :=
  let w := waveShiftFrequency l s k₁ k₂
  let A := waveCancellationQuotient s k₁ k₂ J
  let B : Space → ℂ := fun ξ ↦ 1 + (J ξ : ℂ)
  let F := waveAmplitudeErrorSchwartz a w x z₁ z₂ (l * n) (l * k₁) (l * k₂)
  let H := waveCancellationPureSymbol l n s k₁ k₂
  let Q := modulatedCoefficientL2 w a ha hb
  ((-4 * σ : ℝ) : ℂ) •
    (L ((F (FM B u)).toLp 2 volume + Q ((FM (H * B) u).toLp 2)) +
      M ((F (FM A u)).toLp 2 volume + Q ((FM (H * A) u).toLp 2)))

private theorem cutoff_product_reduced (l : ℤ) (s k₁ k₂ : ℝ)
    {J : Space → ℝ} (hJ : ContDiff ℝ ∞ J) (hJb : ∀ ξ, J ξ ∈ Set.Icc (0 : ℝ) 1)
    (hAt : (waveCancellationQuotient s k₁ k₂ J).HasTemperateGrowth)
    (hline : ∀ ξ, waveShiftDenominator s k₁ k₂ ξ = 0 → J ξ = 1)
    (u : 𝓢(Space, ℂ)) :
    let Q : Op := l2FourierCutoffCLM (fun ξ ↦ 1 - J ξ)
      (measurable_const.sub hJ.continuous.measurable) (abs_wave_complement_cutoff_le hJb)
    (FM (waveCancellationDispersion l s k₁ k₂ * waveCancellationQuotient s k₁ k₂ J) u).toLp 2 =
      (waveShiftRadialFactor l s / 4) • Q (u.toLp 2) := by
  let A := waveCancellationQuotient s k₁ k₂ J
  let P := waveCancellationDispersion l s k₁ k₂ * A
  let β := waveShiftRadialFactor l s / 4
  let Q : Op := l2FourierCutoffCLM (fun ξ ↦ 1 - J ξ)
    (measurable_const.sub hJ.continuous.measurable) (abs_wave_complement_cutoff_le hJb)
  have hden : (waveShiftDenominator s k₁ k₂).HasTemperateGrowth := by
    simp only [show waveShiftDenominator s k₁ k₂ =
      fun ξ ↦ ‖waveShiftTransverseMap s k₁ k₂ ξ‖ ^ 2 from
        funext (waveShiftDenominator_eq_norm_sq s k₁ k₂)]
    exact Function.HasTemperateGrowth.comp
      (Function.hasTemperateGrowth_norm_sq (H := EuclideanSpace ℝ (Fin 2)))
      (waveShiftTransverseMap s k₁ k₂).hasTemperateGrowth
  have hP : P.HasTemperateGrowth := ((Function.HasTemperateGrowth.const β).mul
    (Complex.hasTemperateGrowth_ofReal.comp hden)).mul hAt
  change (FM P u).toLp 2 = β • Q (u.toLp 2)
  apply (𝓕₂).injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [multiplier_fourier_ae hP u, Lp.coeFn_smul β (𝓕₂ (Q (u.toLp 2))),
    fourier_cutoff_clm_ae (fun ξ ↦ 1 - J ξ)
      (measurable_const.sub hJ.continuous.measurable) (abs_wave_complement_cutoff_le hJb)
      (u.toLp 2)] with ξ h₁ h₂ h₃
  change 𝓕₂ (Q (u.toLp 2)) ξ = ((1 - J ξ : ℝ) : ℂ) • 𝓕₂ (u.toLp 2) ξ at h₃
  rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, smul_eq_mul]
  simp only [P, Pi.mul_apply, A, waveCancellationQuotient, waveCancellationDispersion, ← mul_assoc]
  rw [mul_assoc β, ← Complex.ofReal_mul, waveShiftDenominator_mul_quotient s k₁ k₂ hline,
    mul_assoc]

private theorem add_cutoff_multiplier_apply {J : Space → ℝ}
    (hJ : ContDiff ℝ ∞ J) (hJb : ∀ ξ, J ξ ∈ Set.Icc (0 : ℝ) 1)
    (hJt : (Complex.ofReal ∘ J).HasTemperateGrowth) {CJ : ℝ}
    (hJb' : ∀ ξ, ‖(J ξ : ℂ)‖ ≤ CJ) (v : L²) :
    let B : Space → ℂ := fun ξ ↦ 1 + (J ξ : ℂ)
    let M := boundedFourierMultiplierL2 B
      (measurable_of_temperate_symbol ((Function.HasTemperateGrowth.const (1 : ℂ)).add hJt))
      (norm_wave_add_cutoff_le hJb)
    let J₀ := boundedFourierMultiplierL2 (Complex.ofReal ∘ J)
      (Complex.ofRealCLM.contDiff.comp hJ).continuous.measurable hJb'
    M v = v + J₀ v := by
  dsimp only
  let B : Space → ℂ := fun ξ ↦ 1 + (J ξ : ℂ)
  let M := boundedFourierMultiplierL2 B
    (measurable_of_temperate_symbol ((Function.HasTemperateGrowth.const (1 : ℂ)).add hJt))
    (norm_wave_add_cutoff_le hJb)
  let J₀ := boundedFourierMultiplierL2 (Complex.ofReal ∘ J)
    (Complex.ofRealCLM.contDiff.comp hJ).continuous.measurable hJb'
  change M v = v + J₀ v
  apply (𝓕₂).injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [coeFn_fourier_boundedFourierMultiplierL2 B _ (norm_wave_add_cutoff_le hJb) v,
    coeFn_fourier_boundedFourierMultiplierL2 (Complex.ofReal ∘ J) _ hJb' v,
    Lp.coeFn_add (𝓕₂ v) (𝓕₂ (J₀ v))] with ξ h₁ h₂ h₃
  change 𝓕₂ (M v) ξ = B ξ * 𝓕₂ v ξ at h₁
  change 𝓕₂ (J₀ v) ξ = (J ξ : ℂ) * 𝓕₂ v ξ at h₂
  rw [h₁, h₃, Pi.add_apply, h₂]
  simp only [B, add_mul, one_mul]

private theorem combine_amplitude_and_pure_errors (L M J P : Op) (c β : ℂ)
    (f g U Z : L²) (hM : ∀ v, M v = v + J v) :
    c • (L f + M g) + c • (β • (J (P U) - P (J U)) + (L (P Z) - P (L Z))) +
      P (c • (β • M U + L Z)) =
      c • (L (f + P Z) + M (g + β • P U)) := by
  simp only [map_add, map_smul, hM, smul_add, smul_sub]
  abel

private theorem harmonic_schwartz_action (l : ℤ) (n s k₁ k₂ σ : ℝ) (x z₁ z₂ : Space)
    (J : Space → ℝ) {a : Space → ℂ} (ha : Measurable a) {b : ℝ} (hb : ∀ y, ‖a y‖ ≤ b)
    (u : 𝓢(Space, ℂ)) (L M J₀ Q : Op) (hM : ∀ v, M v = v + J₀ v)
    (hs : s ≠ 0) (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2) (V : L²) :
    let w := waveShiftFrequency l s k₁ k₂
    let A := waveCancellationQuotient s k₁ k₂ J
    let B : Space → ℂ := fun ξ ↦ 1 + (J ξ : ℂ)
    let H := waveCancellationDispersion l s k₁ k₂
    let E : Op := l2Modulation w
    let R : Op := (waveShiftRadialFactor l s / 4) • (coefficientCommutatorL2CLM J₀ a ha hb * E * Q)
    let F := waveAmplitudeErrorSchwartz a w x z₁ z₂ (l * n) (l * k₁) (l * k₂)
    let v := u.toLp 2
    let c : ℂ := ((-4 * σ : ℝ) : ℂ)
    let β := waveShiftRadialFactor l s / 4
    let Z := E ((FM (H * B) u).toLp 2)
    (FM (H * A) u).toLp 2 = β • Q v →
    V = c • (β • M (E (Q v)) + L Z) →
    c • (L ((F (FM B u)).toLp 2) + M ((F (FM A u)).toLp 2)) +
      c • (R v + coefficientCommutatorL2 L a ha hb Z) + mulCoefficientL2CLM a ha hb V =
      waveCancellationHarmonicSchwartz l n s k₁ k₂ σ x z₁ z₂ J a ha hb L M u := by
  intro w A B H E R F v c β Z hr hp
  let U := E (Q v)
  let P := mulCoefficientL2CLM a ha hb
  have hR : R v = β • (J₀ (P U) - P (J₀ U)) := by
    change β • coefficientCommutatorL2CLM J₀ a ha hb U = _
    rw [coefficientCommutatorL2CLM_apply]
    rfl
  have he : coefficientCommutatorL2 L a ha hb Z = L (P Z) - P (L Z) := rfl
  have hout : waveCancellationHarmonicSchwartz l n s k₁ k₂ σ x z₁ z₂ J a ha hb L M u =
      c • (L ((F (FM B u)).toLp 2 volume + P Z) + M ((F (FM A u)).toLp 2 volume + β • P U)) := by
    unfold waveCancellationHarmonicSchwartz
    dsimp only
    rw [waveCancellationPureSymbol_eq_dispersion l hs hdisp, hr]
    change c • (L ((F (FM B u)).toLp 2 volume + P Z) +
      M ((F (FM A u)).toLp 2 volume + P (E (β • Q v)))) = _
    rw [map_smul E, map_smul P]
  rw [hout, hp, hR, he]
  exact combine_amplitude_and_pure_errors L M J₀ P c β _ _ U Z hM

open scoped NNReal

/-- Planar operator-norm cancellation after summing the nonzero harmonics.
The supplied wave amplitudes have the bounds of the slow-wave hypothesis.
The operators extending the differential and amplitude-movement terms have
their specified actions on Schwartz data and are bounded by the preceding
single-harmonic theorem. -/
theorem exists_norm_sum_wave_cancellation_le {ι : Type*} (S : Finset ι)
    (n s k₁ k₂ : ι → ℝ) (σ : ℝ)
    (J : ι → Space → ℝ) (hJ : ∀ i, ContDiff ℝ ∞ (J i))
    (hJb : ∀ i ξ, J i ξ ∈ Set.Icc (0 : ℝ) 1)
    (hJt : ∀ i, (Complex.ofReal ∘ J i).HasTemperateGrowth)
    (hJs : ∀ i (j : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ ξ,
      ‖iteratedFDeriv ℝ j (J i) ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(j : ℝ)))
    (hL : ∀ i, ContDiff ℝ ∞ (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)))
    (hLt : ∀ i, (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)).HasTemperateGrowth)
    (hs : ∀ i, s i ≠ 0) (hdisp : ∀ i, 4 * n i * s i = (k₁ i) ^ 2 + (k₂ i) ^ 2)
    (hline : ∀ i ξ, waveShiftDenominator (s i) (k₁ i) (k₂ i) ξ = 0 → J i ξ = 1)
    (CL : ι → ℝ) (hCL : ∀ i, 0 ≤ CL i)
    (hLo : ∀ i (j : ℕ), j ≤ 3 → ∀ ξ,
      ‖iteratedFDeriv ℝ j (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)) ξ‖ ≤
        CL i * Real.sqrt ⟪ξ⟫ ^ (-2 - (j : ℝ))) :
    ∃ K : ι → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ {ε : ℝ} (hε : 0 ≤ ε)
        (a : ι → Harmonic → Space → ℂ)
        (ha : ∀ i l, ContDiff ℝ ∞ (a i l)) (hc : ∀ i l, HasCompactSupport (a i l))
        (Damp : ι → ℝ) (hD : ∀ i, 0 ≤ Damp i)
        (hd : ∀ i (l : Harmonic) (j : ℕ), 1 ≤ j → j ≤ 12 → ∀ y,
          ‖iteratedFDeriv ℝ j (a i l) y‖ ≤ (ε ^ (7 / 8 : ℝ) * Damp i) / ω[l.1] ^ 5)
        (b : ι → Harmonic → ℝ) (hb : ∀ i l y, ‖a i l y‖ ≤ b i l)
        (b' : ι → Harmonic → ℝ≥0)
        (hb' : ∀ i (l : Harmonic) y, ‖waveShiftRadialFactor l.1 (s i) * a i l y‖ ≤ b' i l)
        (hsb' : ∀ i ∈ S, Summable fun l ↦ (b' i l : ℝ)),
        let Q (i : ι) : Op := l2FourierCutoffCLM (J i) (hJ i).continuous.measurable (abs_wave_cutoff_le (hJb i))
        let W (i : ι) := ∑' l : Harmonic,
          modulatedCoefficientL2 (waveShiftFrequency l.1 (s i) (k₁ i) (k₂ i))
            (fun y ↦ waveShiftRadialFactor l.1 (s i) * a i l y)
            (measurable_const.mul (ha i l).continuous.measurable) (hb' i l)
        let L (i : ι) := boundedFourierMultiplierL2 (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i))
          (hL i).continuous.measurable
          (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) (hCL i) (hLo i))
        let M (i : ι) := boundedFourierMultiplierL2 (fun ξ ↦ 1 + (J i ξ : ℂ))
          (measurable_of_temperate_symbol ((Function.HasTemperateGrowth.const (1 : ℂ)).add (hJt i)))
          (norm_wave_add_cutoff_le (hJb i))
        ∃ C : ι → Harmonic → Op,
          (∀ i ∈ S, Summable (C i)) ∧
          (∀ i (l : Harmonic) (u : 𝓢(Space, ℂ)), C i l (u.toLp 2) =
            waveCancellationHarmonicSchwartz l.1 (n i) (s i) (k₁ i) (k₂ i) σ
              (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)
              (EuclideanSpace.basisFun (Fin 3) ℝ 2) (J i) (a i l) (ha i l).continuous.measurable (hb i l) (L i) (M i) u) ∧
          ‖(∑ i ∈ S, ∑' l, C i l) - ((-2 * σ : ℝ) : ℂ) •
            (∑ i ∈ S, (W i - Q i * W i * Q i))‖ ≤
            ε ^ (7 / 8 : ℝ) * (∑ i ∈ S, K i * Damp i) *
              ∑' l : Harmonic, 1 / ω[l.1] ^ 2 := by
  have hj (i : ι) := (hJ i).continuous.measurable
  have hjb (i : ι) := abs_wave_cutoff_le (hJb i)
  have hsymbol (i : ι) := exists_complex_symbol_bound_of_real (hJ i) (d := 0) le_rfl
    (by simpa only [zero_sub] using hJs i)
  choose CJ hCJ hJo using hsymbol
  simp only [zero_sub] at hJo
  let x := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let z₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let z₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  choose KD KB hKD hKB herr using fun i ↦ exists_wave_cancellation_errors
    (n i) (s i) (k₁ i) (k₂ i) σ x z₁ z₂ (hJ i) (hJb i) (hJt i)
    (hL i) (hLt i) (hCJ i) (hCL i) (hJo i) (hLo i)
  choose KJ hKJ hcomm using fun i ↦ exists_wave_cutoff_commutator_le_of_rapid
    (hJ i) (hjb i) (hJs i)
  let c : ℂ := ((-2 * σ : ℝ) : ℂ)
  let K (i : ι) := KD i + KB i + ‖c‖ * |s i| * KJ i
  refine ⟨K, fun i ↦ add_nonneg (add_nonneg (hKD i) (hKB i))
    (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (hKJ i)), ?_⟩
  intro ε hε a ha hc Damp hD hd b hb b' hb' hsb'
  let G := ε ^ (7 / 8 : ℝ)
  have hdata (i : ι) (l : Harmonic) := herr i l.1 (ha i l) (hc i l) hε (hD i) (hb i l) (hd i l)
  choose RD RB hRD hRB hRDu hRBu using hdata
  let C (i : ι) (l : Harmonic) := RD i l + RB i l +
    mulCoefficientL2CLM (a i l) (ha i l).continuous.measurable (hb i l) *
      waveShiftPureOperator l.1 (s i) (k₁ i) (k₂ i) σ (J i) (hj i) (hjb i)
  have hJbound (i : ι) (l : Harmonic) :
      let Q := l2FourierCutoffCLM (J i) (hj i) (hjb i)
      let A := mulCoefficientL2CLM (a i l) (ha i l).continuous.measurable (hb i l)
      ‖Q * A - A * Q‖ ≤ G * (KJ i * Damp i) / ω[l.1] ^ 3 := by
    apply hcomm i (ha i l) (hc i l) l.1 (ε := ε) («D» := Damp i) (hb i l)
    intro j hj₁ hj₂ y
    exact (hd i l j hj₁ (by omega) y).trans
      (div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hε _) (hD i)) (by positivity)
        (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by decide)))
  have hsum := norm_sum_tsum_wave_shift_error_le S (ε := ε) σ s k₁ k₂ J hj hjb a
    (fun i l ↦ (ha i l).continuous.measurable) b hb b' hb' hsb'
    C RD RB (fun i ↦ KD i * Damp i) (fun i ↦ KB i * Damp i) (fun i ↦ KJ i * Damp i) 0 0 0
    (fun _ _ _ ↦ rfl)
    (fun i _ l ↦ (hRD i l).trans_eq (by simp only [pow_zero, zero_add, div_eq_mul_inv, one_mul]))
    (fun i _ l ↦ (hRB i l).trans_eq (by simp only [pow_zero, zero_add, div_eq_mul_inv, one_mul]))
    (fun i _ l ↦ (hJbound i l).trans_eq (by simp only [G, pow_zero, zero_add, div_eq_mul_inv, one_mul]))
  refine ⟨C, hsum.1, ?_, hsum.2.trans_eq ?_⟩
  · intro i l u
    simp only [C, add_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hRDu, hRBu]
    let hBt : (fun ξ : Space ↦ 1 + (J i ξ : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const (1 : ℂ)).add (hJt i)
    have hJb' : ∀ ξ, ‖(J i ξ : ℂ)‖ ≤ CJ i :=
      norm_symbol_le_of_order (A := Complex.ofReal ∘ J i) (d := 0) le_rfl (hCJ i)
        (by simpa only [zero_sub] using hJo i)
    exact harmonic_schwartz_action l.1 (n i) (s i) (k₁ i) (k₂ i) σ x z₁ z₂
      (J i) (ha i l).continuous.measurable (hb i l) u _ _ _ _
      (add_cutoff_multiplier_apply (hJ i) (hJb i) (hJt i) hJb') (hs i) (hdisp i) _
      (cutoff_product_reduced l.1 (s i) (k₁ i) (k₂ i) (hJ i) (hJb i) (hLt i) (hline i) u)
      (pure_wave_split l.1 σ (hJ i) (hJb i) (hL i) (hCL i) (hLo i) hBt (hline i) (hs i) u)
  · congr 2
    apply Finset.sum_congr rfl
    intro i _
    change KD i * Damp i + KB i * Damp i + ‖c‖ * |s i| * (KJ i * Damp i) = K i * Damp i
    dsimp only [K]
    ring

end NLW
