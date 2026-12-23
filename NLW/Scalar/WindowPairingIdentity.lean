module

public import NLW.Scalar.WindowForms
public import NLW.Scalar.WindowMultiplier
public import NLW.Scalar.WindowWeylNorm

import all NLW.Scalar.WindowForms
import NLW.Scalar.WindowPairingSwap
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Physical and Fourier pairings for the scalar window compression

Plancherel and absolute product integrability identify the average of the
localized spatial multiplication pairings with the normalized Fourier compression.
-/

public section

noncomputable section

namespace NLW

open MeasureTheory FourierTransform Filter
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

local notation "V" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 V

/-- Joint measurability and an integrable shift envelope give an integrable
amplitude for each frozen spatial multiplier. -/
theorem integrable_windowMultiplier_slice {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hA : Integrable A)
    (hbound : ∀ᵐ l ∂V, ∀ z, ‖q l z‖ ≤ A l) (z : Space) :
    Integrable (fun l ↦ q l z) := by
  refine hA.mono' (hq.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  exact hbound.mono fun l hl ↦ hl z

/-- The fixed-center multiplier pairing is the spatial integral of the inverse
Fourier amplitude times the input and the conjugated test. -/
theorem inner_windowMultiplier_eq_integral_physical
    (q : Space → ℂ) (hq : Integrable q) (u v : L²) :
    Integrable (fun x ↦ conj (v x) * (𝓕⁻ q x * u x)) ∧
      ⟪v, windowMultiplier q hq u⟫_ℂ = ∫ x, conj (v x) * (𝓕⁻ q x * u x) := by
  have heq : (fun x ↦ ⟪v x, windowMultiplier q hq u x⟫_ℂ) =ᵐ[V]
      (fun x ↦ conj (v x) * (𝓕⁻ q x * u x)) := by
    filter_upwards [coeFn_windowMultiplier q hq u] with x hx
    rw [RCLike.inner_apply', hx]
  rw [L2.inner_def]
  exact ⟨(L2.integrable_inner v (windowMultiplier q hq u)).congr heq, integral_congr_ae heq⟩

private theorem inner_fourierWindow_windowMultiplier_eq_integral
    (q : Space → Space → ℂ) (H : ℝ) (z : Space) (hqz : Integrable (fun l ↦ q l z))
    (u v : L²) :
    ⟪fourierWindow H (Real.sqrt H) z v,
      windowMultiplier (fun l ↦ q l z) hqz (fourierWindow H (Real.sqrt H) z u)⟫_ℂ =
      ∫ ξ, ∫ l, windowPairingIntegrand q H (𝓕 u : L²) (𝓕 v : L²) l ξ z := by
  let U := fourierWindow H (Real.sqrt H) z u
  let W := fourierWindow H (Real.sqrt H) z v
  let g : L² := 𝓕 U
  let k : L² := 𝓕 W
  change ⟪W, windowMultiplier (fun l ↦ q l z) hqz U⟫_ℂ = _
  have hp := congrArg (starRingEnd ℂ) (inner_windowMultiplier (fun l ↦ q l z) hqz U W)
  simp only [inner_conj_symm, ← integral_conj] at hp
  rw [hp]
  apply integral_congr_ae
  filter_upwards [coeFn_fourier_fourierWindow H (Real.sqrt H) z v] with ξ hξ
  change ⟪k ξ, complexConvolution (fun l ↦ q l z) g ξ⟫_ℂ = _
  rw [RCLike.inner_apply', complexConvolution, ← integral_const_mul]
  apply integral_congr_ae
  have hs := ((volume : Measure Space).measurePreserving_sub_left ξ).quasiMeasurePreserving.ae_eq_comp
    (coeFn_fourier_fourierWindow H (Real.sqrt H) z u)
  filter_upwards [hs] with l hl
  change g (ξ - l) = fourierWindowSymbol H (Real.sqrt H) z (ξ - l) * (𝓕 u : L²) (ξ - l) at hl
  change k ξ = fourierWindowSymbol H (Real.sqrt H) z ξ * (𝓕 v : L²) ξ at hξ
  rw [hl, hξ]
  simp only [map_mul, windowPairingIntegrand]
  have hreal : conj (fourierWindowSymbol H (Real.sqrt H) z ξ) =
      fourierWindowSymbol H (Real.sqrt H) z ξ := by
    unfold fourierWindowSymbol
    exact Complex.conj_ofReal _
  rw [hreal]
  ring

/-- The center average of the physical multiplication pairing equals the
Fourier compression paired with the Fourier transform of the test. Both
pairing densities are integrable. The test is in the conjugate-linear slot. -/
theorem integral_inner_fourierWindow_windowMultiplier_eq_compression
    {q : Space → Space → ℂ} {A : Space → ℝ} {H : ℝ}
    (hH : 0 < H) (hq : Measurable (Function.uncurry q)) (hA : Integrable A)
    (hbound : ∀ᵐ l ∂V, ∀ z, ‖q l z‖ ≤ A l) (u v : L²) :
    let ν := windowCenterMeasure (Real.sqrt H)
    let W (z : Space) := windowMultiplier (fun l ↦ q l z)
      (integrable_windowMultiplier_slice hq hA hbound z)
    let P (z : Space) := ⟪fourierWindow H (Real.sqrt H) z v,
      W z (fourierWindow H (Real.sqrt H) z u)⟫_ℂ
    let K (ξ : Space) := ⟪(𝓕 v : L²) ξ, windowCompressionFourierOp V q H (𝓕 u : L²) ξ⟫_ℂ
    Integrable P ν ∧ Integrable K V ∧ (∫ z, P z ∂ν) = ∫ ξ, K ξ := by
  dsimp only
  let ν := windowCenterMeasure (Real.sqrt H)
  let F (l ξ z : Space) := windowPairingIntegrand q H (𝓕 u : L²) (𝓕 v : L²) l ξ z
  let : SigmaFinite ν := by
    change SigmaFinite ((((Real.sqrt H) ^ (3 : ℕ))⁻¹).toNNReal • V)
    infer_instance
  have hi := integrable_windowPairingIntegrand hH hq hA hbound (Lp.memLp (𝓕 u : L²))
    (Lp.memLp (𝓕 v : L²))
  have hP (z : Space) :
      ⟪fourierWindow H (Real.sqrt H) z v,
        windowMultiplier (fun l ↦ q l z) (integrable_windowMultiplier_slice hq hA hbound z)
          (fourierWindow H (Real.sqrt H) z u)⟫_ℂ = ∫ ξ, ∫ l, F l ξ z :=
    inner_fourierWindow_windowMultiplier_eq_integral q H z _ u v
  have hK (ξ : Space) :
      (∫ l, ∫ z, F l ξ z ∂ν) =
        ⟪(𝓕 v : L²) ξ, windowCompressionFourierOp V q H (𝓕 u : L²) ξ⟫_ℂ := by
    simp_rw [F, ν, integral_center_windowPairingIntegrand, RCLike.inner_apply',
      windowCompressionFourierOp, mul_assoc, integral_const_mul]
  have hF : Integrable (fun p : (Space × Space) × Space ↦ F p.1.1 p.1.2 p.2)
      (((volume : Measure Space).prod V).prod ν) :=
    (measurePreserving_prodAssoc V V ν).integrable_comp_of_integrable hi
  refine ⟨?_, ?_, ?_⟩
  · apply hF.integral_prod_right.congr
    filter_upwards [hF.prod_left_ae] with z hz
    exact (integral_prod_symm _ hz).trans (hP z).symm
  · exact hF.integral_prod_left.integral_prod_right.congr (Eventually.of_forall hK)
  · simp_rw [hP, ← hK]
    simpa only [F, ν, integral_center_windowPairingIntegrand] using
      integral_windowPairing_eq_compressionKernel hH hq hA hbound
        (Lp.memLp (𝓕 u : L²)) (Lp.memLp (𝓕 v : L²))

end NLW
