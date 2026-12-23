module

public import NLW.Scalar.CompleteFlow
public import NLW.Scalar.FlowAction
import NLW.Scalar.JointSmoothFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-! # Regularity of the complete flow and its action

The flow and action depend smoothly on time and the starting point for smooth data.
A common bound on the velocity and rate gives the same time Lipschitz constant
for their paired trajectory in the product norm.
-/

public section

open scoped ContDiff NNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Z : E → E} {q : E → ℝ}
    (hZ : ContDiff ℝ 1 Z) (hcompact : HasCompactSupport Z)

/-- The complete flow and its integrated rate are jointly smooth for smooth data. -/
theorem contDiff_completeFlow_flowAction (hZsmooth : ContDiff ℝ ∞ Z)
    (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun p : ℝ × E ↦
      (completeFlow hZ hcompact p.1 p.2, flowAction (completeFlow hZ hcompact) q p.1 p.2)) :=
  (contDiff_completeFlow hZ hcompact hZsmooth).prodMk
    (contDiff_flowAction (contDiff_completeFlow hZ hcompact hZsmooth) hq)

/-- The paired time derivative is the velocity and rate evaluated at the current state. -/
theorem hasDerivAt_completeFlow_flowAction (hq : Continuous q) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ (completeFlow hZ hcompact s x, flowAction (completeFlow hZ hcompact) q s x))
      (Z (completeFlow hZ hcompact t x), q (completeFlow hZ hcompact t x)) t :=
  (hasDerivAt_completeFlow hZ hcompact t x).prodMk
    (hasDerivAt_flowAction (continuous_completeFlow hZ hcompact) hq t x)

/-- A common bound on velocity and rate gives an all-time Lipschitz bound independent
of the starting point. -/
theorem lipschitzWith_completeFlow_flowAction (hq : Continuous q) {L : ℝ≥0}
    (hZbound : ∀ x, ‖Z x‖ ≤ (L : ℝ)) (hqbound : ∀ x, |q x| ≤ (L : ℝ)) (x : E) :
    LipschitzWith L (fun t ↦ (completeFlow hZ hcompact t x,
      flowAction (completeFlow hZ hcompact) q t x)) := by
  have hderiv (t : ℝ) := hasDerivAt_completeFlow_flowAction hZ hcompact hq t x
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ ?_)
  rw [(hderiv t).deriv]
  change ‖(Z (completeFlow hZ hcompact t x), q (completeFlow hZ hcompact t x))‖ ≤ (L : ℝ)
  rw [Prod.norm_mk, Real.norm_eq_abs]
  exact max_le (hZbound _) (hqbound _)

end NLW
