module

public import NLW.Acoustic.VanishCloseLowPreSymbol
public import NLW.Acoustic.VanishCloseUniformFaces

import NLW.Acoustic.LogFaceMeasureIdentification
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests of the low window on the finite face

(8.8). The integral of a test of the low window against the finite part of a measure on the faces is
the integral of the smooth test of the carrier.

* `integral_vanishCloseFiniteMeasure_test`: the statement.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- For a measure which is carried by unit directions and by the two faces, the tests of the low
window see only the finite face, and there they agree with the smooth tests of the carrier. -/
theorem integral_vanishCloseFiniteMeasure_test {outer : ℝ} {μ : Measure (Carrier outer)}
    (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
    (hface : ∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) {f : Ray → ℝ} (hf : Continuous f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    ∫ x, f x ∂vanishCloseFiniteMeasure outer μ (fun _ ↦ 1) =
      ∫ x : Carrier outer, vanishCloseLowTest f x ∂μ := by
  let e (x : Carrier outer) : Ray := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
  have he : Measurable e :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal
  let T : Set (Carrier outer) := graphJoinFiniteLogFace outer
  have hT : MeasurableSet T := measurableSet_graphJoinFiniteLogFace
  have hone : vanishCloseFiniteMeasure outer μ (fun _ ↦ 1) = (μ.restrict T).map e := by
    change Measure.map _ ((μ.restrict _).withDensity fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = _
    rw [ENNReal.coe_one, withDensity_const, one_smul]
  rw [hone, integral_map he.aemeasurable hf.aestronglyMeasurable, ← integral_indicator hT]
  refine integral_congr_ae ?_
  filter_upwards [hdir, hface] with x hx hx'
  have hbox : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
    (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
  by_cases hxT : x ∈ T
  · rw [indicator_of_mem hxT, vanishCloseLowTest_eq hfs hx hxT.2]
  · have h₁ : x.val.2.2.2.1 = 1 := hx'.elim
      (fun h ↦ le_antisymm hbox.2.2.2.1.2 (le_of_not_gt fun h' ↦ hxT ⟨h, h'⟩)) id
    rw [indicator_of_notMem hxT, vanishCloseLowTest_eq_zero f (by rw [h₁]; norm_num)]

end NLW
