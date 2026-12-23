module

public import NLW.Angular.CommutatorLimit
public import NLW.Angular.DyadicFarBlock
public import NLW.Angular.DyadicProjection

import all NLW.Angular.DyadicFarBlock

/-! # Bounded multiplier commutators on sharp Fourier bands -/

public section

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "P[" k "]" =>
  Submodule.starProjection
    (l2FourierBand (F := ℂ) (dyadicShell k) (measurableSet_dyadicShell k))
local notation "Q[" k "]" => l2FourierProjection (dyadicShell k) (measurableSet_dyadicShell k)

/-- The two realizations of bounded coefficient multiplication agree on every input. -/
theorem l2MulBy_eq_mulCoefficientL2 (a : Space → ℂ) (ha : MemLp a ∞)
    (hma : Measurable a) {K : ℝ} (hK : ∀ x, ‖a x‖ ≤ K) (u : L²) :
    l2MulBy a ha u = mulCoefficientL2 a hma hK u := by
  apply Lp.ext
  exact (coe_l2MulBy_ae a ha u).trans (coeFn_mulCoefficientL2 a hma hK u).symm

/-- The essentially bounded Fourier multiplier agrees with the continuous linear map
for the same bounded measurable symbol. -/
theorem l2FourierMultiplier_eq_boundedFourierMultiplierL2 (A : Space → ℂ) (hA : MemLp A ∞)
    (hmA : Measurable A) {K : ℝ} (hK : ∀ x, ‖A x‖ ≤ K) (u : L²) :
    l2FourierMultiplier A hA u = boundedFourierMultiplierL2 A hmA hK u := by
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  change (𝓕 (l2FourierMultiplier A hA u) : L²) =ᵐ[volume]
    (𝓕 (boundedFourierMultiplierL2 A hmA hK u) : L²)
  rw [l2FourierMultiplier, fourier_fourierInv_eq]
  exact (coe_l2MulBy_ae A hA (𝓕 u)).trans
    (coeFn_fourier_boundedFourierMultiplierL2 A hmA hK u).symm

/-- A complex indicator symbol takes values of norm at most one. -/
theorem norm_complex_indicator_one_le (B : Set Space) (x : Space) :
    ‖B.indicator (fun _ ↦ (1 : ℂ)) x‖ ≤ 1 := by
  simpa only [norm_one] using
    (norm_indicator_le_norm_self (s := B) (f := fun _ ↦ (1 : ℂ)) (a := x))

/-- The multiplier with the complex indicator symbol of a measurable band is the orthogonal
Fourier projection onto that band. In particular this applies to every dyadic shell. -/
theorem boundedFourierMultiplierL2_indicator_eq_starProjection {B : Set Space}
    (hB : MeasurableSet B) :
    boundedFourierMultiplierL2 (B.indicator (fun _ ↦ (1 : ℂ)))
      (measurable_const.indicator hB) (norm_complex_indicator_one_le B) =
        (l2FourierBand (F := ℂ) B hB).starProjection := by
  apply ContinuousLinearMap.ext
  intro u
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  filter_upwards [coeFn_fourier_boundedFourierMultiplierL2 _
    (measurable_const.indicator hB) (norm_complex_indicator_one_le B) u,
    fourierTransform_starProjection_l2FourierBand_ae hB u] with x hmul hproj
  change (𝓕 (boundedFourierMultiplierL2 _ _ _ u) : L²) x =
    (𝓕 ((l2FourierBand (F := ℂ) B hB).starProjection u) : L²) x
  change (𝓕 ((l2FourierBand (F := ℂ) B hB).starProjection u) : L²) x =
    B.indicator (𝓕 u : L²) x at hproj
  rw [hmul, hproj]
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx, one_mul]
  · simp only [Set.indicator_of_notMem hx, zero_mul]

/-- The commutator of a bounded operator with bounded coefficient multiplication,
as a continuous complex linear map on L². -/
noncomputable def coefficientCommutatorL2CLM (A : Op) (a : Space → ℂ) {K : ℝ}
    (ha : Measurable a) (hK : ∀ x, ‖a x‖ ≤ K) : Op :=
  A.comp (mulCoefficientL2CLM a ha hK) - (mulCoefficientL2CLM a ha hK).comp A

/-- The continuous linear commutator evaluates to the spatial-cutoff limit API's commutator. -/
theorem coefficientCommutatorL2CLM_apply (A : Op) (a : Space → ℂ) {K : ℝ}
    (ha : Measurable a) (hK : ∀ x, ‖a x‖ ≤ K) (u : L²) :
    coefficientCommutatorL2CLM A a ha hK u = coefficientCommutatorL2 A a ha hK u := by
  rw [coefficientCommutatorL2CLM, coefficientCommutatorL2]
  rfl

/-- The coefficient commutator is continuous in its L² input. -/
theorem continuous_coefficientCommutatorL2 (A : Op) (a : Space → ℂ) {K : ℝ}
    (ha : Measurable a) (hK : ∀ x, ‖a x‖ ≤ K) :
    Continuous (coefficientCommutatorL2 A a ha hK) := by
  have h : ⇑(coefficientCommutatorL2CLM A a ha hK) = coefficientCommutatorL2 A a ha hK :=
    funext (coefficientCommutatorL2CLM_apply A a ha hK)
  rw [← h]
  exact (coefficientCommutatorL2CLM A a ha hK).continuous

/-- The output shell of the bounded Fourier multiplier commutator on an input shell is
exactly the difference appearing in the far-shell estimate. -/
theorem starProjection_boundedFourierMultiplier_commutator_apply
    (m l : ℕ) (A a : Space → ℂ) (hA : MemLp A ∞) (ha : MemLp a ∞)
    (hmA : Measurable A) (hma : Measurable a) {KA Ka : ℝ}
    (hKA : ∀ x, ‖A x‖ ≤ KA) (hKa : ∀ x, ‖a x‖ ≤ Ka) (u : L²) :
    P[m] (coefficientCommutatorL2CLM (boundedFourierMultiplierL2 A hmA hKA)
      a hma hKa (P[l] u)) =
      Q[m] (l2FourierMultiplier A hA (l2MulBy a ha (Q[l] u))) -
        Q[m] (l2MulBy a ha (l2FourierMultiplier A hA (Q[l] u))) := by
  rw [coefficientCommutatorL2CLM_apply, coefficientCommutatorL2, map_sub]
  simp only [starProjection_l2FourierBand_apply,
    l2FourierMultiplier_eq_boundedFourierMultiplierL2 A hA hmA hKA,
    l2MulBy_eq_mulCoefficientL2 a ha hma hKa]

end NLW
