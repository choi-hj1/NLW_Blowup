module

public import NLW.Cauchy.Sphere
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-! # Lipschitz bounds for ambient data restricted to the sphere -/

public section

open scoped ContDiff NNReal

namespace NLW

/-- A uniform bound on the gradient gives the same Lipschitz bound on a closed ball. -/
theorem lipschitzOnWith_closedBall_of_gradient_le {f : Space → ℝ} {c : Space} {r : ℝ}
    {K : ℝ≥0} (hf : ∀ x ∈ Metric.closedBall c r, DifferentiableAt ℝ f x)
    (hgrad : ∀ x ∈ Metric.closedBall c r, ‖gradient f x‖ ≤ (K : ℝ)) :
    LipschitzOnWith K f (Metric.closedBall c r) := by
  refine (convex_closedBall c r).lipschitzOnWith_of_nnNorm_fderiv_le hf ?_
  intro x hx
  change ‖fderiv ℝ f x‖ ≤ (K : ℝ)
  simpa only [gradient, LinearIsometryEquiv.norm_map] using hgrad x hx

/-- A continuously differentiable function is Lipschitz on every closed ball, since the
derivative norm is bounded on the compact ball. -/
theorem exists_lipschitzOnWith_closedBall {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (c : Space) (r : ℝ) : ∃ K : ℝ≥0, LipschitzOnWith K f (Metric.closedBall c r) := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall c r).bddAbove_image
    ((hf.continuous_fderiv one_ne_zero).nnNorm.continuousOn)
  refine ⟨K, (convex_closedBall c r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ => hf.differentiable_one x) ?_⟩
  intro x hx
  exact hK (Set.mem_image_of_mem _ hx)

/-- An upper bound for the ambient gradient norm on the unit ball is a Lipschitz constant
for the restriction to the unit sphere with its induced Euclidean metric. -/
theorem lipschitzWith_unitSphere_of_gradient_le {f : Space → ℝ} {K : ℝ≥0}
    (hf : ∀ x ∈ Metric.closedBall (0 : Space) 1, DifferentiableAt ℝ f x)
    (hgrad : ∀ x ∈ Metric.closedBall (0 : Space) 1, ‖gradient f x‖ ≤ (K : ℝ)) :
    LipschitzWith K (fun x : UnitSphere => f (x : Space)) :=
  ((lipschitzOnWith_closedBall_of_gradient_le hf hgrad).mono
    Metric.sphere_subset_closedBall).to_restrict

/-- The restriction of a continuously differentiable ambient function to the unit sphere
is Lipschitz for the induced Euclidean metric. -/
theorem exists_lipschitzWith_unitSphere {f : Space → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x : UnitSphere => f (x : Space)) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall hf 0 1
  exact ⟨K, (hK.mono Metric.sphere_subset_closedBall).to_restrict⟩

end NLW
