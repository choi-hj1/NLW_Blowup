module

public import NLW.Radial.PrincipalSmallBallAngle
public import NLW.Radial.PrincipalSmallBallSym
public import NLW.Radial.JoinedLinearDefsAverage

import NLW.Radial.SmallProductBallBoost
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The average on the ball as a product of commuting averages

Lemma B.1(iv) (the averages on the ball). The average on the ball is the product of the averages in
the two angles and of the average over small hyperbolic balls. The three factors commute. The
averages in the angles are symmetric for the integral over a period cell of periodic functions, and
the derivative along a fixed direction of the torus is antisymmetric. -/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The average in the angle `i` of a smooth function on the ball. -/
@[expose] noncomputable def smallAngleAverage (i : Fin 2) (τ : ℝ) : Ball →ₗ[ℝ] Ball :=
  joinedSmoothAverage (joinedLinearTorusUnit i) τ

/-- A smooth function on the ball at a fixed point of the hyperboloid. -/
@[expose] noncomputable def ballAngles (g : Ball) (x : Space) (θ : ℝ × ℝ) : ℝ := (g : Cell → ℝ) (θ, x)

theorem contDiff_ballAngles (g : Ball) (x : Space) : ContDiff ℝ ∞ (ballAngles g x) :=
  (joinedSmoothAlgebra_contDiff g).comp (contDiff_id.prodMk contDiff_const)

theorem smallAnglePeriodic_ballAngles {g : Ball} (hg : g ∈ smallBallPeriodic) (x : Space) :
    SmallAnglePeriodic (ballAngles g x) := fun i θ => by
  have h := hg i (θ, x)
  rwa [Prod.mk_add_mk, add_zero] at h

theorem ballAngles_smallAngleAverage (i : Fin 2) (τ : ℝ) (g : Ball) (x : Space) :
    ballAngles (smallAngleAverage i τ g) x = smallAngleMean i τ (ballAngles g x) := by
  funext θ
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  refine congrArg (g : Cell → ℝ) (Prod.ext rfl ?_)
  change x + (τ * (k : ℝ)) • (0 : Space) = x
  rw [smul_zero, add_zero]

theorem ballSlice_boostAverage (τ : ℝ) (g : Ball) (θ : ℝ × ℝ) :
    ballSlice (joinedLinearBoostAverage τ g) θ = smallBoostMean τ (ballSlice g θ) := rfl

section Commute

variable {K K' : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [TopologicalSpace K'] [CompactSpace K'] [MeasurableSpace K']
  [BorelSpace K'] [SecondCountableTopology K'] {κ : Measure K} [IsProbabilityMeasure κ]
  {κ' : Measure K'} [IsProbabilityMeasure κ']

private theorem swap_compact {F : K → K' → ℝ} (hF : Continuous fun p : K × K' => F p.1 p.2) :
    ∫ k, ∫ k', F k k' ∂κ' ∂κ = ∫ k', ∫ k, F k k' ∂κ ∂κ' :=
  integral_integral_swap (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The averages in the two angles commute. -/
theorem smallAngleAverage_comm (i j : Fin 2) (τ σ : ℝ) (g : Ball) :
    smallAngleAverage i τ (smallAngleAverage j σ g) =
      smallAngleAverage j σ (smallAngleAverage i τ g) := by
  refine Subtype.ext <| funext fun z => ?_
  have hc : Continuous fun p : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 =>
      (g : Cell → ℝ) (z + (τ * (p.1 : ℝ)) • joinedLinearTorusUnit i +
        (σ * (p.2 : ℝ)) • joinedLinearTorusUnit j) := by
    refine (joinedSmoothAlgebra_contDiff g).continuous.comp ?_
    exact (continuous_const.add ((continuous_const.mul (continuous_subtypeVal.comp
      continuous_fst)).smul continuous_const)).add ((continuous_const.mul
        (continuous_subtypeVal.comp continuous_snd)).smul continuous_const)
  refine (swap_compact (κ := joinedKernelMeasure) (κ' := joinedKernelMeasure) hc).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun k' => ?_)
  exact congrArg (g : Cell → ℝ) (add_right_comm _ _ _)

/-- The averages in the angles commute with the average over small hyperbolic balls. -/
theorem smallAngleAverage_boost (i : Fin 2) (τ σ : ℝ) (g : Ball) :
    smallAngleAverage i τ (joinedLinearBoostAverage σ g) =
      joinedLinearBoostAverage σ (smallAngleAverage i τ g) := by
  refine Subtype.ext <| funext fun z => ?_
  have hc : Continuous fun p : Icc (-1 : ℝ) 1 × closedBall (0 : Space) 1 =>
      (g : Cell → ℝ) ((z + (τ * (p.1 : ℝ)) • joinedLinearTorusUnit i).1,
        joinedHyperboloidBoost (σ • (p.2 : Space))
          (-(z + (τ * (p.1 : ℝ)) • joinedLinearTorusUnit i).2)) := by
    have h₁ : Continuous fun p : Icc (-1 : ℝ) 1 × closedBall (0 : Space) 1 =>
        z + (τ * (p.1 : ℝ)) • joinedLinearTorusUnit i :=
      continuous_const.add ((continuous_const.mul (continuous_subtypeVal.comp
        continuous_fst)).smul continuous_const)
    have h₂ : Continuous fun p : Icc (-1 : ℝ) 1 × closedBall (0 : Space) 1 => σ • (p.2 : Space) :=
      (continuous_subtypeVal.comp continuous_snd).const_smul σ
    have h₃ : Continuous fun p : Icc (-1 : ℝ) 1 × closedBall (0 : Space) 1 =>
        joinedHyperboloidBoost (σ • (p.2 : Space))
          (-(z + (τ * (p.1 : ℝ)) • joinedLinearTorusUnit i).2) :=
      contDiff_joinedHyperboloidBoost_pair.continuous.comp (h₂.prodMk h₁.snd.neg)
    exact (joinedSmoothAlgebra_contDiff g).continuous.comp (h₁.fst.prodMk h₃)
  refine (swap_compact (κ := joinedKernelMeasure) (κ' := joinedLinearKernel) hc).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  refine congrArg (g : Cell → ℝ) (Prod.ext rfl ?_)
  change joinedHyperboloidBoost (σ • (w : Space)) (-(z.2 + (τ * (k : ℝ)) • (0 : Space))) =
    joinedHyperboloidBoost (σ • (w : Space)) (-z.2) + (τ * (k : ℝ)) • (0 : Space)
  rw [smul_zero, add_zero, add_zero]

/-- The average in both angles. -/
@[expose] noncomputable def smallTorusAverage (τ : ℝ) : Ball →ₗ[ℝ] Ball :=
  smallAngleAverage 0 τ ∘ₗ smallAngleAverage 1 τ

theorem ballAverage_eq (τ : ℝ) (g : Ball) : joinedLinearBallAverage τ g =
    smallTorusAverage τ (joinedLinearBoostAverage τ g) := rfl

theorem ballAverage_eq_boost (τ : ℝ) (g : Ball) : joinedLinearBallAverage τ g =
    joinedLinearBoostAverage τ (smallTorusAverage τ g) := by
  change smallAngleAverage 0 τ (smallAngleAverage 1 τ (joinedLinearBoostAverage τ g)) = _
  rw [smallAngleAverage_boost, smallAngleAverage_boost]
  rfl

theorem smallTorusAverage_eq_swap (τ : ℝ) (g : Ball) :
    smallTorusAverage τ g = smallAngleAverage 1 τ (smallAngleAverage 0 τ g) :=
  smallAngleAverage_comm 0 1 τ τ g

end Commute

section Periodic

theorem smallAngleAverage_periodic (i : Fin 2) (τ : ℝ) {g : Ball} (hg : g ∈ smallBallPeriodic) :
    smallAngleAverage i τ g ∈ smallBallPeriodic := fun j z => by
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  rw [add_right_comm]
  exact hg j _

theorem smallTorusAverage_periodic (τ : ℝ) {g : Ball} (hg : g ∈ smallBallPeriodic) :
    smallTorusAverage τ g ∈ smallBallPeriodic :=
  smallAngleAverage_periodic 0 τ (smallAngleAverage_periodic 1 τ hg)

theorem boostAverage_periodic (τ : ℝ) {g : Ball} (hg : g ∈ smallBallPeriodic) :
    joinedLinearBoostAverage τ g ∈ smallBallPeriodic := fun j z => by
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have h := hg j (z.1, joinedHyperboloidBoost (τ • (w : Space)) (-z.2))
  have h₁ : ((z + (smallCoordinates j, 0)).1, joinedHyperboloidBoost (τ • (w : Space))
      (-(z + (smallCoordinates j, 0)).2)) =
        (z.1, joinedHyperboloidBoost (τ • (w : Space)) (-z.2)) + (smallCoordinates j, (0 : Space)) := by
    refine Prod.ext rfl ?_
    change joinedHyperboloidBoost (τ • (w : Space)) (-(z.2 + 0)) =
      joinedHyperboloidBoost (τ • (w : Space)) (-z.2) + 0
    rw [add_zero, add_zero]
  exact (congrArg (g : Cell → ℝ) h₁).trans h

/-- The average in both angles is symmetric for the integral over a period cell. -/
theorem integral_smallTorusAverage_mul (τ : ℝ) {g h : Ball} (hg : g ∈ smallBallPeriodic)
    (hh : h ∈ smallBallPeriodic) (x : Space) :
    ∫ θ, (g : Cell → ℝ) (θ, x) * (smallTorusAverage τ h : Cell → ℝ) (θ, x) ∂smallTorusMeasure =
      ∫ θ, (smallTorusAverage τ g : Cell → ℝ) (θ, x) * (h : Cell → ℝ) (θ, x) ∂smallTorusMeasure := by
  have hs (i : Fin 2) {g h : Ball} (hg : g ∈ smallBallPeriodic) (hh : h ∈ smallBallPeriodic) :
      ∫ θ, ballAngles g x θ * ballAngles (smallAngleAverage i τ h) x θ ∂smallTorusMeasure =
        ∫ θ, ballAngles (smallAngleAverage i τ g) x θ * ballAngles h x θ ∂smallTorusMeasure := by
    rw [ballAngles_smallAngleAverage, ballAngles_smallAngleAverage]
    exact (integral_smallAngleMean_mul (contDiff_ballAngles g x).continuous
      (contDiff_ballAngles h x).continuous (smallAnglePeriodic_ballAngles hg x)
        (smallAnglePeriodic_ballAngles hh x)).symm
  rw [smallTorusAverage_eq_swap τ g]
  exact (hs 0 hg (smallAngleAverage_periodic 1 τ hh)).trans
    (hs 1 (smallAngleAverage_periodic 0 τ hg) hh)

end Periodic

end NLW
