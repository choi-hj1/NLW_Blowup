module

public import NLW.Acoustic.BaseFamilySeedEstSource
public import NLW.Acoustic.SeedTrialOpBallPart
import NLW.Acoustic.SeedTrialOpBallSmooth
import NLW.Acoustic.SeedTrialOpBallZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The damping source of the seed on the ball

Proposition 6.1, the part of the source with the damping. The base graph is the radial background,
whose time derivative is zero. So the part of the physical source proportional to the damping, `-k
W_b / w_b` with `k = 1 + 2 α` divided by the normalization `α ε / 2` of the source, is `-(2 k / (α
ε)) (1 - v ^ 2)` at the hyperbolic radius `ξ`, where `v` is the radial slope. It is a smooth
function on the ball which does not depend on the angles.

At the axis its value is `-(2 k / (α ε))`. Hence it is not bounded by a power of `1 / ε`, since `α`
is exponentially small: the bound of the damping source is one at fixed parameters, as in the paper.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

section Value

variable {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (α ε : ℝ)
  (b : OrthonormalBasis (Fin 3) ℝ Space)

include hg hge

/-- The radial background does not depend on the time. -/
private theorem seedSlope_base (z : Slow) : seedSlope (seedTrialOpBallBase g b z) = 1 := by
  have hu : ContDiff ℝ ∞ fun z : Slow => hyperboloidReferenceHeight g z.2 :=
    (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd
  have h := seedTrialOpBallFirst_eq 0 0 b (hu.of_le (by simp)) z
  have h₁ : seedTrialOpDeriv 0 0 b none (fun z : Slow => hyperboloidReferenceHeight g z.2) z = 0 := by
    change fderiv ℝ _ z ((0 : ℝ)⁻¹ • (0 : Angles), (0 : Space)) = 0
    rw [smul_zero, Prod.mk_zero_zero, map_zero]
  have h₂ : seedTrialOpBallBase g b z = (0, fun i => seedTrialOpDeriv 0 0 b (some i)
      (fun z : Slow => hyperboloidReferenceHeight g z.2) z) := by
    rw [← h₁]
    exact h
  rw [h₂, seedSlope, add_zero]

/-- The damping source on the ball through the spacelike factor of the background. -/
private theorem chirp_eq_spacelike (z : Slow) : seedEstBallChirp α ε g b z =
    -(1 / (α * ε / 2)) * ((1 + 2 * α) * seedSpacelike (seedTrialOpBallBase g b z)) := by
  have h : seedEstBallChirp α ε g b z = (1 : ℝ) • (-(1 / (α * ε / 2)) * ((1 + 2 * α) *
      (seedSpacelike (seedTrialOpBallBase g b z) / seedSlope (seedTrialOpBallBase g b z)))) := rfl
  rw [h, seedSlope_base hg hge, div_one, one_smul]

/-- Proposition 6.1: the damping source on the ball is a function of the hyperbolic radius. -/
theorem seedEstBallChirp_eq (z : Slow) : seedEstBallChirp α ε g b z =
    -(1 / (α * ε / 2)) * ((1 + 2 * α) * (1 - deriv g (Real.arsinh ‖z.2‖) ^ 2)) := by
  rw [chirp_eq_spacelike hg hge, seedSpacelike_seedTrialOpBallBase hg hge]

/-- The value at the axis. It is larger than every power of `1 / ε` if `α` is exponentially small. -/
theorem seedEstBallChirp_axis (θ : Angles) :
    seedEstBallChirp α ε g b (θ, 0) = -(1 / (α * ε / 2)) * (1 + 2 * α) := by
  have h₁ := deriv_comp_neg g 0
  rw [show (fun x => g (-x)) = g from funext hge, neg_zero] at h₁
  have h₀ : deriv g 0 = 0 := by linarith only [h₁]
  rw [seedEstBallChirp_eq hg hge, norm_zero, Real.arsinh_zero, h₀]
  ring

theorem contDiff_seedEstBallChirp : ContDiff ℝ ∞ (seedEstBallChirp α ε g b) := by
  have hb : ContDiff ℝ ∞ (seedTrialOpBallBase g b) := contDiff_seedTrialOpBallBase hg hge
  have hs : ContDiff ℝ ∞ fun z => seedSpacelike (seedTrialOpBallBase g b z) :=
    contDiff_const.sub (ContDiff.sum fun i _ => (contDiff_pi.1 (contDiff_snd.comp hb) i).pow 2)
  rw [funext (chirp_eq_spacelike hg hge α ε b)]
  exact contDiff_const.mul (contDiff_const.mul hs)

end Value

/-- The damping source on the ball as a smooth function, without the factor `δ`. -/
@[expose] noncomputable def seedChirpSourceBall (q : JoinedParams) (g : ℝ → ℝ) : Ball :=
  seedTrialOpSmooth (seedEstBallChirp q.α q.ε g stdBasis)

variable {q : JoinedParams} {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g)

include hg

theorem coe_seedChirpSourceBall :
    (seedChirpSourceBall q g : Slow → ℝ) = seedEstBallChirp q.α q.ε g stdBasis :=
  coe_seedTrialOpSmooth (contDiff_seedEstBallChirp hg.smooth hg.even q.α q.ε stdBasis)

theorem seedChirpSourceBall_mem : seedChirpSourceBall q g ∈ joinedLinearBallPeriodic := by
  refine mem_joinedLinearBallPeriodic.2 fun i y => ?_
  have h : (y + joinedLinearTorusUnit i).2 = y.2 := add_zero y.2
  rw [coe_seedChirpSourceBall hg, seedEstBallChirp_eq hg.smooth hg.even, seedEstBallChirp_eq hg.smooth hg.even, h]

end NLW
