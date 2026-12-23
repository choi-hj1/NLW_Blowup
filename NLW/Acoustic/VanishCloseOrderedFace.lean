module

public import NLW.Acoustic.VanishCloseOrderedLow
public import NLW.Acoustic.VanishCloseReadoutWindow
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Magnitude cutoffs of weak laws on rays

Section 8.7. Auxiliary lemmas for the windows of the magnitude slot. They are private and are used
through `import all`.

* `signedLaw_restrict`: a signed weak law, assumed for smooth tests with bounded magnitude,
  restricts to a measurable set `E` if a smooth cutoff in the magnitude slot, with values in
  `[0, 1]` and zero for large magnitudes, equals one on `E` and vanishes off `E`, almost everywhere
  for the three measures.
* `rescaled_one`, `rescaled_one_apply`, `rescaled_one_real`: the rescaled measure of weight one is
  the image of the restricted measure.
* `measurable_coordinates`, `ae_magnitude_nonneg`: the ray coordinates are measurable, and the
  magnitude slot is nonnegative almost everywhere for the measure on the finite face.

No face data, no path geometry and no vanishing of measures occur in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal ENNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Cut

variable {A : Ray → ℝ →ᵃ[ℝ] (Ray × ℝ)} {χ : ℝ → ℝ} {E : Set Ray}

/-- A function with values in `[0, 1]` has zero derivative where it takes the value one or zero. -/
private theorem deriv_eq_zero_of_extreme (h₀ : ∀ t, 0 ≤ χ t) (h₁ : ∀ t, χ t ≤ 1) {t : ℝ}
    (ht : χ t = 1 ∨ χ t = 0) : deriv χ t = 0 := by
  rcases ht with ht | ht
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s ↦ (h₁ s).trans ht.ge)
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s ↦ ht.le.trans (h₀ s))

/-- The transport of a test times a smooth magnitude cutoff is almost everywhere the transport of
the test on `E` and zero off `E`, if the cutoff equals one on `E` and vanishes off `E` there. -/
private theorem ae_transport_cut (hχ : ContDiff ℝ ∞ χ) (h₀ : ∀ t, 0 ≤ χ t) (h₁ : ∀ t, χ t ≤ 1)
    {μ : Measure Ray} (h : ∀ᵐ x ∂μ, (x ∈ E → χ (x 10) = 1) ∧ (x ∉ E → χ (x 10) = 0))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ x ∂μ, ∀ w, vanishCloseTransport A (fun y ↦ χ (y 10) * f y) x w =
      E.indicator (fun y ↦ vanishCloseTransport A f y w) x := by
  filter_upwards [h] with x hx w
  by_cases hxE : x ∈ E
  · rw [vanishCloseTransport_mul_cutoff A hf hχ
      (deriv_eq_zero_of_extreme h₀ h₁ (Or.inl (hx.1 hxE))), hx.1 hxE, one_mul,
      indicator_of_mem hxE]
  · rw [vanishCloseTransport_mul_cutoff A hf hχ
      (deriv_eq_zero_of_extreme h₀ h₁ (Or.inr (hx.2 hxE))), hx.2 hxE, zero_mul,
      indicator_of_notMem hxE]

/-- A weak law for tests with bounded magnitude restricts to a set on which a smooth magnitude
cutoff equals one and off which it vanishes, almost everywhere. -/
private theorem signedLaw_restrict {ν νP νM : Measure Ray}
    (hlaw : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∃ d, ∀ x, d < x 10 → f x = 0) →
      (∫ x, vanishCloseTransport A f x 0 ∂ν) +
        ((∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νP) -
          (∫ x, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂νM)) = 0)
    (hE : MeasurableSet E) (hχ : ContDiff ℝ ∞ χ) (h₀ : ∀ t, 0 ≤ χ t) (h₁ : ∀ t, χ t ≤ 1)
    {d : ℝ} (hd : ∀ t, d < t → χ t = 0)
    (hν : ∀ᵐ x ∂ν, (x ∈ E → χ (x 10) = 1) ∧ (x ∉ E → χ (x 10) = 0))
    (hP : ∀ᵐ x ∂νP, (x ∈ E → χ (x 10) = 1) ∧ (x ∉ E → χ (x 10) = 0))
    (hM : ∀ᵐ x ∂νM, (x ∈ E → χ (x 10) = 1) ∧ (x ∉ E → χ (x 10) = 0)) :
    vanishCloseSignedLaw A (ν.restrict E) (νP.restrict E) (νM.restrict E) := by
  intro f hf
  have h := hlaw (fun y ↦ χ (y 10) * f y)
    ((hχ.comp (contDiff_apply ℝ (fun _ : Fin 11 ↦ ℝ) 10)).mul hf)
    ⟨d, fun x hx ↦ by rw [hd _ hx, zero_mul]⟩
  have hinc {μ : Measure Ray}
      (hμ : ∀ᵐ x ∂μ, (x ∈ E → χ (x 10) = 1) ∧ (x ∉ E → χ (x 10) = 0)) :
      ∫ x, (vanishCloseTransport A (fun y ↦ χ (y 10) * f y) x 1 -
        vanishCloseTransport A (fun y ↦ χ (y 10) * f y) x 0) ∂μ =
      ∫ x in E, (vanishCloseTransport A f x 1 - vanishCloseTransport A f x 0) ∂μ := by
    rw [← integral_indicator hE]
    refine integral_congr_ae ((ae_transport_cut (A := A) hχ h₀ h₁ hμ hf).mono fun x hx ↦ ?_)
    simp only [hx]
    by_cases hxE : x ∈ E
    · simp only [indicator_of_mem hxE]
    · simp only [indicator_of_notMem hxE, sub_zero]
  have hzero : ∫ x, vanishCloseTransport A (fun y ↦ χ (y 10) * f y) x 0 ∂ν =
      ∫ x in E, vanishCloseTransport A f x 0 ∂ν := by
    rw [← integral_indicator hE]
    exact integral_congr_ae ((ae_transport_cut hχ h₀ h₁ hν hf).mono fun x hx ↦ hx 0)
  rwa [hzero, hinc hP, hinc hM] at h

end Cut

section Rescaled

variable {X : Type*} [MeasurableSpace X] {s : Set X} {g : X → Ray}

/-- The rescaled measure of weight one is the image of the restricted measure. -/
private theorem rescaled_one (μ : Measure X) :
    logFaceRescaledMeasure μ s g (fun _ ↦ 1) = (μ.restrict s).map g := by
  change Measure.map _ ((μ.restrict _).withDensity fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = _
  rw [ENNReal.coe_one, withDensity_const, one_smul]

private theorem rescaled_one_apply (μ : Measure X) (hg : Measurable g) {B : Set Ray}
    (hB : MeasurableSet B) :
    logFaceRescaledMeasure μ s g (fun _ ↦ 1) B = μ (g ⁻¹' B ∩ s) := by
  rw [rescaled_one, Measure.map_apply hg hB, Measure.restrict_apply (hg hB)]

private theorem rescaled_one_real (μ : Measure X) (hg : Measurable g) {B : Set Ray}
    (hB : MeasurableSet B) :
    (logFaceRescaledMeasure μ s g (fun _ ↦ 1)).real B = μ.real (g ⁻¹' B ∩ s) := by
  rw [measureReal_def, measureReal_def, rescaled_one_apply μ hg hB]

end Rescaled

section Coordinates

namespace GraphJoinPlateauOrderedFaceData

variable {outer : ℝ}

/-- The ray coordinates with a measurable magnitude are measurable on the carrier. -/
private theorem measurable_coordinates {κ : WeylTestAmbient → ℝ} (hκ : Measurable κ) :
    Measurable fun x : Carrier outer ↦ graphJoinRayCoordinates κ x.val :=
  (measurable_graphJoinRayCoordinates hκ).comp measurable_subtypeVal

/-- The magnitude slot is nonnegative almost everywhere for the measure on the finite face. -/
private theorem ae_magnitude_nonneg (μ : Measure (Carrier outer)) :
    ∀ᵐ y ∂vanishCloseFiniteMeasure outer μ (fun _ ↦ 1), 0 ≤ y 10 :=
  vanishClose_ae_mem_rescaled (K := {y : Ray | 0 ≤ y 10}) measurableSet_graphJoinFiniteLogFace
    (measurable_coordinates measurable_graphJoinCompactMagnitude) measurable_const
    (isClosed_le continuous_const (continuous_apply 10))
    (.of_forall fun x hx _ ↦ by
      have h : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
        (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
      exact div_nonneg h.2.2.2.1.1 (sub_nonneg.mpr hx.2.le))

end GraphJoinPlateauOrderedFaceData

end Coordinates

end NLW
