module

public import NLW.Radial.BallEllipticCovariance

import all NLW.Radial.HyperbolicBallCover
import all NLW.Radial.ComplexRegularMode
import all NLW.Radial.HyperbolicBallOperatorPullback
import NLW.Radial.EvenAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spatial part of the operator on the ball in every boosted chart

Section 5.1, (5.1). With the velocity field `V = v ∂_ξ` and `q = 2 α / (1 - v²)` the spatial part of
the operator `L_b`, `∂_ξ (A_b f_ξ) + 2 coth ξ f_ξ + Δ_0 f / sinh² ξ`, is `Δ f - q V (V f) - (q v)' V
f` with the hyperbolic Laplacian `Δ`. The field `V` is smooth at the center, and this formula is the
same in every chart recentered by a boost.
-/

public section

open Filter Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

/-- The factor `q = 2 α / (1 - v²)`, so that `A_b = 1 - q v²`. -/
@[expose] noncomputable def ballRatio (α : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ := 2 * α / (1 - v r ^ 2)

/-- The derivative of `q v`. -/
@[expose] noncomputable def ballRatioSlope (α : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (fun s => ballRatio α v s * v s) r

/-- The derivative along the velocity field in the chart with center `y`. -/
@[expose] noncomputable def ballVelocityDerivative (v : ℝ → ℝ) (y : Space) (g : Space → ℝ)
    (x : Space) : ℝ :=
  fderiv ℝ g x (acousticChartVelocity v y x)

/-- The spatial part of the operator `L_b` in the chart with center `y`. -/
@[expose] noncomputable def ballSpatialOperator (α : ℝ) (v : ℝ → ℝ) (y : Space) (g : Space → ℝ)
    (x : Space) : ℝ :=
  ballLaplacian g x -
    ballRatio α v (acousticChartRadius y x) *
      ballVelocityDerivative v y (ballVelocityDerivative v y g) x -
    ballRatioSlope α v (acousticChartRadius y x) * ballVelocityDerivative v y g x

theorem joinedHyperboloidBoost_zero (x : Space) : joinedHyperboloidBoost x 0 = x := by
  simp [joinedHyperboloidBoost]

theorem acousticChartRadius_boost (y x : Space) :
    acousticChartRadius 0 (joinedHyperboloidBoost x y) = acousticChartRadius y x := by
  simp only [acousticChartRadius, joinedHyperboloidBoost_zero]

/-- The boost carries the velocity field of its chart to the original one. -/
theorem fderiv_boost_acousticChartVelocity (v : ℝ → ℝ) (y x : Space) :
    fderiv ℝ (fun z => joinedHyperboloidBoost z y) x (acousticChartVelocity v y x) =
      acousticChartVelocity v 0 (joinedHyperboloidBoost x y) := by
  have hc : Real.cosh (acousticChartRadius y x) =
      joinedHyperboloidTime x * joinedHyperboloidTime y - ⟪x, y⟫ :=
    cosh_arsinh_norm_joinedHyperboloidBoost x y
  unfold acousticChartVelocity
  dsimp only
  rw [acousticChartRadius_boost, map_smul, sub_zero]
  congr 1
  set k := Real.cosh (acousticChartRadius y x)
  have hx : 0 < joinedHyperboloidTime x := coverTime_pos x
  have hy : 0 < joinedHyperboloidTime y := coverTime_pos y
  have hx₂ : ‖x‖ ^ 2 = joinedHyperboloidTime x ^ 2 - 1 := by linarith only [coverTime_sq x]
  have hy₂ : ‖y‖ ^ 2 = joinedHyperboloidTime y ^ 2 - 1 := by linarith only [coverTime_sq y]
  have hy₁ : 1 + joinedHyperboloidTime y ≠ 0 := by linarith only [hy]
  rw [fderiv_joinedHyperboloidBoost_apply, joinedHyperboloidBoost, smul_add, smul_smul,
    sub_eq_add_neg (k • x) y, add_assoc]
  congr 1
  rw [← neg_one_smul ℝ y, ← add_smul]
  congr 1
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hx₂, hy₂,
    real_inner_comm x y]
  field_simp
  rw [hc]
  ring

/-- The velocity derivative in a boosted chart. -/
theorem ballVelocityDerivative_comp_boost (v : ℝ → ℝ) {g : Space → ℝ} (hg : Differentiable ℝ g)
    (y : Space) :
    ballVelocityDerivative v y (fun z => g (joinedHyperboloidBoost z y)) =
      fun z => ballVelocityDerivative v 0 g (joinedHyperboloidBoost z y) := by
  funext x
  have hB := contDiff_joinedHyperboloidBoost_fixed y
  have h := fderiv_comp x (hg (joinedHyperboloidBoost x y)) (hB.differentiable (by simp) x)
  refine (congrArg (fun L : Space →L[ℝ] ℝ => L (acousticChartVelocity v y x)) h).trans ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_boost_acousticChartVelocity]
  rfl

theorem contDiff_ballVelocityDerivative {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (y : Space) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (ballVelocityDerivative v y g) :=
  (hg.fderiv_right (by simp)).clm_apply (contDiff_acousticChartVelocity hv ho y)

/-- The spatial part of `L_b` is the same expression in every boosted chart. -/
theorem ballSpatialOperator_comp_boost (α : ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (ho : Function.Odd v) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (y x : Space) :
    ballSpatialOperator α v y (fun z => g (joinedHyperboloidBoost z y)) x =
      ballSpatialOperator α v 0 g (joinedHyperboloidBoost x y) := by
  have h := contDiff_ballVelocityDerivative hv ho 0 hg
  simp only [ballSpatialOperator, ballLaplacian_comp_boost hg, acousticChartRadius_boost,
    ballVelocityDerivative_comp_boost v (hg.differentiable (by simp)),
    ballVelocityDerivative_comp_boost v (h.differentiable (by simp))]

end NLW
