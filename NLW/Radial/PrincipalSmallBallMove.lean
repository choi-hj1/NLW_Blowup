module

public import NLW.Radial.PrincipalSmallBallCell
public import NLW.Radial.SmallProductBallFrame

import NLW.Radial.SmallProductBallBoost
import NLW.Radial.SmallProductBallWeight
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Torus averages and torus derivatives in the pairing on the ball

Lemma B.1(iv) (the averages on the ball). In the integral over a period cell of the torus and the
hyperbolic space, with a weight which does not depend on the angles, the average in both angles is
symmetric and the derivative along a fixed direction of the torus is antisymmetric. One function is
periodic and supported in a hyperbolic ball, the other one is periodic. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- A function on the ball which vanishes at hyperbolic distance larger than `R` from the origin. -/
@[expose] def SmallBallSupport (R : ℝ) (φ : Cell → ℝ) : Prop :=
  ∀ z : Cell, R < hyperbolicChartDist z.2 0 → φ z = 0

section Support

variable {R : ℝ}

theorem SmallBallSupport.mono {R' : ℝ} (hR : R ≤ R') {φ : Cell → ℝ} (h : SmallBallSupport R φ) :
    SmallBallSupport R' φ := fun z hz => h z (hR.trans_lt hz)

theorem SmallBallSupport.boost (τ : ℝ) {g : Ball} (h : SmallBallSupport R (g : Cell → ℝ)) :
    SmallBallSupport (R + |τ|) (joinedLinearBoostAverage τ g : Cell → ℝ) := fun z hz =>
  kernelAverage_eq_zero (smallBallKernel_boost τ) (smallKernelAverage_boost τ) h z hz

theorem SmallBallSupport.angle (i : Fin 2) (τ : ℝ) {g : Ball}
    (h : SmallBallSupport R (g : Cell → ℝ)) :
    SmallBallSupport R (smallAngleAverage i τ g : Cell → ℝ) := fun z hz =>
  kernelAverage_eq_zero (smallBallKernel_torus (if i = 0 then (1, 0) else (0, 1)) τ)
    (smallKernelAverage_torus (if i = 0 then (1, 0) else (0, 1)) τ) h z (by rwa [add_zero])

theorem SmallBallSupport.torus (τ : ℝ) {g : Ball} (h : SmallBallSupport R (g : Cell → ℝ)) :
    SmallBallSupport R (smallTorusAverage τ g : Cell → ℝ) := (h.angle 1 τ).angle 0 τ

theorem SmallBallSupport.mul_left {φ ψ : Cell → ℝ} (h : SmallBallSupport R ψ) :
    SmallBallSupport R fun z => φ z * ψ z := fun z hz => by
  dsimp only
  rw [h z hz, mul_zero]

end Support

section Fields

theorem ballAngles_torusField (t : ℝ × ℝ) (g : Ball) (x : Space) (θ : ℝ × ℝ) :
    ballAngles (smallTorusField t g) x θ = fderiv ℝ (ballAngles g x) θ t := by
  have h₁ := ((joinedSmoothAlgebra_contDiff g).differentiable (by simp) (θ, x)).hasFDerivAt
  have h₂ : HasFDerivAt (fun θ : ℝ × ℝ => ((θ, x) : Cell)) (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Space) θ :=
    hasFDerivAt_prodMk_left θ x
  have h₃ : fderiv ℝ (ballAngles g x) θ =
      (fderiv ℝ (g : Cell → ℝ) (θ, x)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Space) :=
    (h₁.comp θ h₂).fderiv
  rw [h₃]
  exact smallTorusField_apply t g (θ, x)

theorem smallTorusField_angleAverage (t : ℝ × ℝ) (i : Fin 2) (τ : ℝ) (g : Ball) :
    smallTorusField t (smallAngleAverage i τ g) = smallAngleAverage i τ (smallTorusField t g) :=
  kernelAverage_torus (smallBallKernel_torus (if i = 0 then (1, 0) else (0, 1)) τ)
    (smallKernelAverage_torus (if i = 0 then (1, 0) else (0, 1)) τ) t g

theorem smallTorusField_ballAverage (t : ℝ × ℝ) (τ : ℝ) (g : Ball) :
    smallTorusField t (joinedLinearBallAverage τ g) =
      joinedLinearBallAverage τ (smallTorusField t g) := by
  change smallTorusField t (smallAngleAverage 0 τ (smallAngleAverage 1 τ
    (joinedLinearBoostAverage τ g))) = _
  rw [smallTorusField_angleAverage, smallTorusField_angleAverage,
    kernelAverage_torus (smallBallKernel_boost τ) (smallKernelAverage_boost τ)]
  rfl

/-- The derivatives along the torus preserve the periodicity. -/
theorem smallTorusField_mem_periodic (t : ℝ × ℝ) {g : Ball} (hg : g ∈ smallBallPeriodic) :
    smallTorusField t g ∈ smallBallPeriodic := constant_mem_smallBallPeriodic hg _

end Fields

section Integrals

variable {W : Space → ℝ} (hW : Continuous W) {R : ℝ}

include hW

/-- The product of a continuous weight, a smooth function and a smooth function supported in a ball
is integrable. -/
theorem integrable_smallBall_mul (g : Ball) {h : Ball} (hs : SmallBallSupport R (h : Cell → ℝ)) :
    Integrable (fun z : Cell => W z.2 * (g : Cell → ℝ) z * (h : Cell → ℝ) z) smallBallCell := by
  refine integrable_smallBallCell (R := R) ?_ fun z hz => ?_
  · exact ((hW.comp continuous_snd).mul (joinedSmoothAlgebra_contDiff g).continuous).mul
      (joinedSmoothAlgebra_contDiff h).continuous
  · rw [hs z hz, mul_zero]

/-- The integral over the ball, first in the angles. -/
theorem integral_smallBall_angles (g : Ball) {h : Ball} (hs : SmallBallSupport R (h : Cell → ℝ)) :
    ∫ z, W z.2 * (g : Cell → ℝ) z * (h : Cell → ℝ) z ∂smallBallCell =
      ∫ x, W x * ∫ θ, ballAngles g x θ * ballAngles h x θ ∂smallTorusMeasure
        ∂hyperbolicChartVolume := by
  refine (integral_prod_symm _ (integrable_smallBall_mul hW g hs)).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ => mul_assoc _ _ _)

/-- The average in both angles is symmetric in the weighted integral over the ball, for periodic
functions, one of them supported in a ball. The weight is continuous and does not depend on the
angles. -/
theorem integral_smallBall_torusAverage (τ : ℝ) {g h : Ball} (hg : g ∈ smallBallPeriodic)
    (hh : h ∈ smallBallPeriodic) (hs : SmallBallSupport R (h : Cell → ℝ)) :
    ∫ z, W z.2 * (g : Cell → ℝ) z * (smallTorusAverage τ h : Cell → ℝ) z ∂smallBallCell =
      ∫ z, W z.2 * (smallTorusAverage τ g : Cell → ℝ) z * (h : Cell → ℝ) z ∂smallBallCell := by
  rw [integral_smallBall_angles hW g (hs.torus τ), integral_smallBall_angles hW _ hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg (W x * ·) ?_)
  exact integral_smallTorusAverage_mul τ hg hh x

/-- The derivative along a fixed direction of the torus is antisymmetric in the weighted integral
over the ball, for periodic functions, one of them supported with its derivative in a ball. The
weight is continuous and does not depend on the angles. -/
theorem integral_smallBall_torusField (t : ℝ × ℝ) {g h : Ball} (hg : g ∈ smallBallPeriodic)
    (hh : h ∈ smallBallPeriodic) (hs : SmallBallSupport R (h : Cell → ℝ))
    (hs' : SmallBallSupport R (smallTorusField t h : Cell → ℝ)) :
    ∫ z, W z.2 * (g : Cell → ℝ) z * (smallTorusField t h : Cell → ℝ) z ∂smallBallCell =
      -∫ z, W z.2 * (smallTorusField t g : Cell → ℝ) z * (h : Cell → ℝ) z ∂smallBallCell := by
  rw [integral_smallBall_angles hW g hs', integral_smallBall_angles hW _ hs, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_neg]
  refine congrArg (W x * ·) ?_
  have h₁ := integral_smallTorus_skew (contDiff_ballAngles g x) (contDiff_ballAngles h x)
    (smallAnglePeriodic_ballAngles hg x) (smallAnglePeriodic_ballAngles hh x) t
  simp only [ballAngles_torusField]
  exact h₁

end Integrals

/-- The derivatives along the torus preserve the support. -/
theorem SmallBallSupport.torusField (t : ℝ × ℝ) {R : ℝ} {g : Ball}
    (h : SmallBallSupport R (g : Cell → ℝ)) :
    SmallBallSupport R (smallTorusField t g : Cell → ℝ) := fun z hz => by
  have h₁ : ballAngles g z.2 = fun _ => 0 := funext fun θ => h (θ, z.2) hz
  have h₂ := ballAngles_torusField t g z.2 z.1
  rw [h₁, fderiv_const_apply] at h₂
  exact h₂

/-- The frame derivatives preserve the support. -/
theorem SmallBallSupport.frame (i : Fin 3) {R : ℝ} {g : Ball}
    (h : SmallBallSupport R (g : Cell → ℝ)) :
    SmallBallSupport R (joinedLinearFrame i g : Cell → ℝ) := fun z hz => by
  have ho : IsOpen {x : Space | R < hyperbolicChartDist x 0} := by
    have hc : Continuous fun x : Space => hyperbolicChartDist x 0 := by
      simp only [hyperbolicChartDist_zero]
      exact Real.continuous_arsinh.comp continuous_norm
    exact isOpen_lt continuous_const hc
  have h₁ : ballSlice g z.1 =ᶠ[nhds z.2] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hz] with x hx
    exact h (z.1, x) hx
  have h₂ := congrFun (ballSlice_frame i g z.1) z.2
  refine h₂.trans ?_
  rw [ballFrameDerivative, h₁.fderiv_eq, fderiv_const_apply]
  simp

end NLW
