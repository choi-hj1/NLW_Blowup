module

public import NLW.Scalar.WindowForms
public import NLW.Scalar.WindowWeylNorm

import all NLW.Scalar.WindowForms
import NLW.Scalar.WindowPairingSwap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # The scalar spatially constant window pairing

The zero shift atom represents a symbol that depends only on physical frequency.
Plancherel and absolute product integrability identify the center average with a
single Fourier pairing.
-/

public section

namespace NLW

open MeasureTheory Filter
open scoped ComplexConjugate FourierTransform InnerProductSpace

local notation "V" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 V

private instance (δ : ℝ) : SigmaFinite (windowCenterMeasure δ) := by
  change SigmaFinite (((δ ^ (3 : ℕ))⁻¹).toNNReal • V)
  infer_instance

private theorem integrable_windowPairingIntegrand_dirac_zero
    {p : Space → ℂ} {M H : ℝ} (hH : 0 < H) (hp : Continuous p)
    (hbound : ∀ z, ‖p z‖ ≤ M) (u v : L²) :
    Integrable (fun x : Space × Space ↦
      windowPairingIntegrand (fun _ ↦ p) H (𝓕 v : L²) (𝓕 u : L²) 0 x.1 x.2)
      (Measure.prod V (windowCenterMeasure (Real.sqrt H))) := by
  have h := integrable_windowPairingIntegrand (μ := Measure.dirac (0 : Space))
    (q := fun _ ↦ p) (A := fun _ ↦ M) hH
    (hp.measurable.comp measurable_snd) (integrable_dirac (by simp))
    (Eventually.of_forall fun _ ↦ hbound) (Lp.memLp (𝓕 v : L²)) (Lp.memLp (𝓕 u : L²))
  simpa only [ae_dirac_eq, eventually_pure] using h.prod_right_ae

private theorem mul_inner_fourierWindow_eq_integral (p : Space → ℂ) (H : ℝ) (u v : L²)
    (z : Space) :
    p z * ⟪fourierWindow H (Real.sqrt H) z u, fourierWindow H (Real.sqrt H) z v⟫_ℂ =
      ∫ ξ, windowPairingIntegrand (fun _ ↦ p) H (𝓕 v : L²) (𝓕 u : L²) 0 ξ z := by
  rw [← Lp.inner_fourier_eq, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [coeFn_fourier_fourierWindow H (Real.sqrt H) z u,
    coeFn_fourier_fourierWindow H (Real.sqrt H) z v] with ξ hu hv
  rw [RCLike.inner_apply', hu, hv]
  simp only [windowPairingIntegrand, sub_zero, map_mul, fourierWindowSymbol, Complex.conj_ofReal]
  ring

private theorem integral_center_windowPairingIntegrand_dirac_zero
    (p : Space → ℂ) (H : ℝ) (u v : L²) (ξ : Space) :
    (∫ z, windowPairingIntegrand (fun _ ↦ p) H (𝓕 v : L²) (𝓕 u : L²) 0 ξ z
      ∂windowCenterMeasure (Real.sqrt H)) =
      conj ((𝓕 u : L²) ξ) *
        windowCompressionFourierOp (Measure.dirac 0) (fun _ ↦ p) H (𝓕 v : L²) ξ := by
  rw [integral_center_windowPairingIntegrand, windowCompressionFourierOp, integral_dirac, mul_assoc]

/-- Both the center pairing and its single-frequency expression are absolutely integrable
for a bounded continuous symbol depending only on physical frequency. The Fourier
profile of the first slot is conjugated. -/
theorem integrable_window_constant_pairings {p : Space → ℂ} {M H : ℝ}
    (hH : 0 < H) (hp : Continuous p) (hbound : ∀ z, ‖p z‖ ≤ M) (u v : L²) :
    Integrable (fun z ↦ p z *
      ⟪fourierWindow H (Real.sqrt H) z u, fourierWindow H (Real.sqrt H) z v⟫_ℂ)
      (windowCenterMeasure (Real.sqrt H)) ∧
    Integrable (fun ξ ↦ conj ((𝓕 u : L²) ξ) *
      windowCompressionFourierOp (Measure.dirac 0) (fun _ ↦ p) H (𝓕 v : L²) ξ) V := by
  have hi := integrable_windowPairingIntegrand_dirac_zero hH hp hbound u v
  exact ⟨hi.integral_prod_right.congr
      (Eventually.of_forall fun z ↦ (mul_inner_fourierWindow_eq_integral p H u v z).symm),
    hi.integral_prod_left.congr
      (Eventually.of_forall (integral_center_windowPairingIntegrand_dirac_zero p H u v))⟩

/-- The spatially constant part of a symbol, in the lower bound of Lemma B.8(i), contributes exactly
the Fourier pairing with the compression at the unit atom at zero shift. Mathlib's inner product is
linear in its second slot, so the symbol acts on the second profile and the first profile is
conjugated. -/
theorem integral_window_constant_pairing_eq_compression {p : Space → ℂ} {M H : ℝ}
    (hH : 0 < H) (hp : Continuous p) (hbound : ∀ z, ‖p z‖ ≤ M) (u v : L²) :
    (∫ z, p z * ⟪fourierWindow H (Real.sqrt H) z u, fourierWindow H (Real.sqrt H) z v⟫_ℂ
      ∂windowCenterMeasure (Real.sqrt H)) =
      ∫ ξ, conj ((𝓕 u : L²) ξ) *
        windowCompressionFourierOp (Measure.dirac 0) (fun _ ↦ p) H (𝓕 v : L²) ξ := by
  simp_rw [mul_inner_fourierWindow_eq_integral p H u v]
  rw [← integral_integral_swap (integrable_windowPairingIntegrand_dirac_zero hH hp hbound u v)]
  exact integral_congr_ae
    (Eventually.of_forall (integral_center_windowPairingIntegrand_dirac_zero p H u v))

end NLW
