module

public import NLW.Radial.DirectionalLinearBallNorm
public import NLW.Radial.DirectionalLinearCore
public import NLW.Radial.DirectionalLinearProblem
public import NLW.Radial.SmallProductBallActual

import NLW.Radial.JoinedLinearDefsPeriodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The averaged perturbation on the ball at fixed parameters

Section 5.6. On the ball the averaged perturbation is `Π_τ V Π_τ`, where `V` is the small operator
with the cutoff, of second order in `D_a` (the derivative in the slow time) and the frame. The
function `V f` vanishes outside the hyperbolic ball of radius `r₁ = ξ` at `κ = 1.1 K`
(`smallBallCut_support`). At fixed parameters, for periodic coefficients and functions, for a fixed
width `0 < τ ≤ s₀` all directional derivatives of `Π_τ V Π_τ f` are bounded in `L²` by `f` over the
ball of radius `r₁ + 2 s₀`. The difference `Π_τ V Π_τ f - V f` is `O(τ)` with a loss of three
directional derivatives.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The norm over any ball of a function which vanishes outside the ball of radius `r` is at most the
norm over the ball of radius `r`. -/
theorem lineBallRadiusNorm_le_of_support {r r' : ℝ} {f : Ball}
    (hf : ∀ z : Cell, r < hyperbolicChartDist z.2 0 → (f : Cell → ℝ) z = 0) :
    lineBallRadiusNorm r' f ≤ lineBallRadiusNorm r f := by
  refine lineKernel_le_of_sq (lineBallMeasure_memLp r') (apply_nonneg _ _) ?_
  refine le_trans ?_ (lineKernel_ofReal_sq (lineBallMeasure_memLp r) f).ge
  have hm : Measurable fun z : Cell => ‖(f : Cell → ℝ) z‖ₑ ^ (2 : ℝ) :=
    (joinedSmoothAlgebra_contDiff f).continuous.measurable.eNorm.pow_const _
  have hG : Measurable fun x : Space => ∫⁻ θ, ‖(f : Cell → ℝ) (θ, x)‖ₑ ^ (2 : ℝ) ∂smallTorusMeasure :=
    hm.lintegral_prod_left'
  rw [lineBallMeasure, lineBallMeasure, lintegral_prod_symm _ hm.aemeasurable,
    lintegral_prod_symm _ hm.aemeasurable]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [← lintegral_indicator (measurableSet_hyperbolicChartClosedBall 0 r)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ hyperbolicChartClosedBall 0 r
  · rw [Set.indicator_of_mem hx]
  · have h : r < hyperbolicChartDist x 0 := lt_of_not_ge hx
    rw [Set.indicator_of_notMem hx]
    refine (lintegral_congr fun θ => ?_).trans lintegral_zero
    rw [hf (θ, x) h, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]

namespace JoinedParams

variable (q : JoinedParams)

/-- The fields on the ball do not enlarge the hyperbolic ball outside which a function vanishes. -/
theorem lineBallField_support {r : ℝ} {f : Ball}
    (hf : ∀ z : Cell, r < hyperbolicChartDist z.2 0 → (f : Cell → ℝ) z = 0) (j : Option (Fin 3)) :
    ∀ z : Cell, r < hyperbolicChartDist z.2 0 → (q.ballField j f : Cell → ℝ) z = 0 := by
  intro z hz
  obtain ⟨R, -, hR⟩ := q.lineBallFamily_field j
  have hc : Continuous fun z : Cell => hyperbolicChartDist z.2 0 := by
    simp only [hyperbolicChartDist_zero]
    exact Real.continuous_arsinh.comp continuous_snd.norm
  have h₁ : (f : Cell → ℝ) =ᶠ[𝓝 z] fun _ => 0 :=
    (hc.continuousAt.eventually (lt_mem_nhds hz)).mono fun w hw => hf w hw
  rw [hR, h₁.fderiv_eq, fderiv_fun_const]
  rfl

theorem lineBallJet_le_of_support {r r' : ℝ} (k : ℕ) {f : Ball}
    (hf : ∀ z : Cell, r < hyperbolicChartDist z.2 0 → (f : Cell → ℝ) z = 0) :
    smallJet (lineBallRadiusNorm r') q.ballField k f ≤
      smallJet (lineBallRadiusNorm r) q.ballField k f := by
  induction k generalizing f with
  | zero => exact lineBallRadiusNorm_le_of_support hf
  | succ k ih =>
    exact add_le_add (lineBallRadiusNorm_le_of_support hf)
      (sum_le_sum fun j _ => ih (q.lineBallField_support hf j))

/-- The hyperbolic radius at `κ = 1.1 K`, outside of which the perturbation on the ball vanishes. -/
@[expose] noncomputable def lineBallRadius : ℝ := radialXi q.α q.L (11 / 10 * q.K)

theorem lineBall_multiplier (r : ℝ) : LineMultiplier (lineBallRadiusNorm r) :=
  lineMultiplier_weighted (lineBallMeasure_memLp r) (lineBallMeasure_isCompact r)
    (lineBallMeasure_ae_mem r)

/-- The small operator with the cutoff on the ball is of order two in `D_a` and the frame. -/
theorem lineOrder_smallBallCut (E : JoinedSmallOperator) (r : ℝ) :
    LineOrder (lineBallRadiusNorm r) q.ballField 2 (q.smallBallCut E) := by
  have h := ((lineBall_multiplier r).order (D := q.ballField) q.ballOuterCutoff).comp
    ((lineBall_multiplier r).second_order (D := q.ballField) E.ball₂ E.ball₁ E.ball₀)
  exact h.mono (by norm_num)

theorem smallBallCut_periodic {E : JoinedSmallOperator} (hE : E.BallForall (· ∈ joinedLinearBallPeriodic))
    {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) : q.smallBallCut E f ∈ joinedLinearBallPeriodic :=
  mul_mem (q.ballCutoff_periodic _ _) (q.smallBall_periodic hE hf)

variable {E : JoinedSmallOperator} (hE : E.BallForall (· ∈ joinedLinearBallPeriodic)) {s₀ : ℝ}

include hE

/-- Section 5.6, step 2 of the proof of Proposition 5.3: for a fixed width `0 < τ ≤ s₀` the averaged
small operator on the ball is bounded with all directional derivatives, over any ball, by the
function over the ball of radius `r₁ + 2 s₀`. The function and the coefficients on the ball are
periodic. -/
theorem exists_directionalBallPart_smooth_le {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 s₀) (r : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ joinedLinearBallPeriodic,
      smallJet (lineBallRadiusNorm r) q.ballField k (q.directionalBallPart E τ f) ≤
        C * lineBallRadiusNorm (q.lineBallRadius + 2 * s₀) f :=
  lineSandwich_smooth (per := (· ∈ joinedLinearBallPeriodic))
    (av := fun τ => directionalBallAverage q.Ω τ) (V := q.smallBallCut E)
    (fun _ hu => directionalBallAverage_periodic q.Ω τ hu) (fun _ hu => q.smallBallCut_periodic hE hu)
    (fun k => q.exists_lineBall_smooth_le r k hτ)
    (fun k => q.exists_lineBall_smooth_le q.lineBallRadius k hτ)
    (q.lineOrder_smallBallCut E _)
    (fun u => lineBallRadiusNorm_le_of_support (q.smallBallCut_support E u)) k

/-- Section 5.6, `τ → 0`: for the widths `0 ≤ τ ≤ s₀` the averaged small operator on the ball
differs from the one of width zero by `O(τ)` in `L²` over any ball, with a loss of three directional
derivatives over the ball of radius `r₁ + 2 s₀`. The function and the coefficients on the ball are
periodic. -/
theorem exists_directionalBallPart_sub_le (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀,
    ∀ f ∈ joinedLinearBallPeriodic,
      lineBallRadiusNorm r (q.directionalBallPart E τ f - q.directionalBallPart E 0 f) ≤
        C * τ * smallJet (lineBallRadiusNorm (q.lineBallRadius + 2 * s₀)) q.ballField 3 f := by
  obtain ⟨C, hC, h⟩ := lineSandwich_sub (per := (· ∈ joinedLinearBallPeriodic))
    (av := fun τ => directionalBallAverage q.Ω τ) (V := q.smallBallCut E)
    (fun τ _ _ hu => directionalBallAverage_periodic q.Ω τ hu)
    (fun _ hu => q.smallBallCut_periodic hE hu)
    (q.exists_lineBall_sub_jet_le r s₀ 0)
    (q.exists_lineBall_jet_le q.lineBallRadius s₀ 3)
    (q.exists_lineBall_sub_jet_le q.lineBallRadius s₀ 2)
    (q.lineOrder_smallBallCut E _)
    (fun u => lineBallRadiusNorm_le_of_support (q.smallBallCut_support E u))
    fun u => q.lineBallJet_le_of_support 1 (q.smallBallCut_support E u)
  refine ⟨C, hC, fun τ hτ f hf => ?_⟩
  have h₀ : q.directionalBallPart E 0 f = q.smallBallCut E f := by
    rw [directionalBallPart, directionalBallAverage_zero]
    rfl
  rw [h₀]
  exact h τ hτ f hf

end JoinedParams

end NLW
