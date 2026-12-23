module

public import NLW.Cauchy.Sphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The mass of a cap in the chord metric on the unit sphere depends only on its radius. -/

public section

namespace NLW

open MeasureTheory Submodule

private theorem exists_measurePreserving_isometry_sphereMap (x y : UnitSphere) :
    ∃ f : UnitSphere → UnitSphere, Isometry f ∧ MeasurePreserving f sphereProb sphereProb ∧
      f x = y := by
  let e : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ ((x : Space) - (y : Space)))ᗮ.reflection
  refine ⟨sphereMap e, ?_, measurePreserving_sphereMap e, ?_⟩
  · refine Isometry.of_dist_eq fun a b ↦ ?_
    exact e.isometry.dist_eq (a : Space) (b : Space)
  · have hnorm : ‖(x : Space)‖ = ‖(y : Space)‖ :=
      (mem_sphere_zero_iff_norm.mp x.property).trans
        (mem_sphere_zero_iff_norm.mp y.property).symm
    exact Subtype.ext (Submodule.reflection_sub hnorm)

/-- Open chord-metric caps with the same radius have the same spherical probability. -/
theorem sphereProb_ball_eq (x y : UnitSphere) (r : ℝ) :
    sphereProb (Metric.ball x r) = sphereProb (Metric.ball y r) := by
  obtain ⟨f, hf, hmeasure, hxy⟩ := exists_measurePreserving_isometry_sphereMap x y
  rw [← hf.preimage_ball x r, hxy]
  exact hmeasure.measure_preimage measurableSet_ball.nullMeasurableSet

/-- Closed chord-metric caps with the same radius have the same spherical probability. -/
theorem sphereProb_closedBall_eq (x y : UnitSphere) (r : ℝ) :
    sphereProb (Metric.closedBall x r) = sphereProb (Metric.closedBall y r) := by
  obtain ⟨f, hf, hmeasure, hxy⟩ := exists_measurePreserving_isometry_sphereMap x y
  rw [← hf.preimage_closedBall x r, hxy]
  exact hmeasure.measure_preimage measurableSet_closedBall.nullMeasurableSet

end NLW
