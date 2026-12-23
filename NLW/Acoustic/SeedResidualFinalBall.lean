module

public import NLW.Acoustic.SeedTrialOpBallOperator
public import NLW.Acoustic.BaseFamilySeedEstSource
import NLW.Acoustic.SeedTrialOpBallZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The ball part of the seed operator for `κ > 0.9 K`

Section 6.1, with the damping `δ`. The operators `seedTrialOpBallPart` and `seedTrialOpDampingPart`
of a trial field `v` carry the partition function `seedTrialOpBlend`, which is zero for `κ ≤ 0.91 K`
and one for `κ ≥ 0.94 K`. For `κ > 0.9 K` their parts on the ball are this function times the
physical prescription of `v`, which is the operator (6.1) in the variables of the ball, minus `L_b`,
respectively times its damping term. The trial field is assumed to have nondegenerate denominators
for `κ > 0.9 K`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

section Split

variable {α ε δ : ℝ} {Ω : Angles} {g : ℝ → ℝ} {b : OrthonormalBasis (Fin 3) ℝ Space}

/-- The physical prescription is the one without damping plus `δ` times the damping term. -/
theorem seedResidual_ballTrial_split (f h : Slow → ℝ) (z : Slow) :
    seedInputsBallTrial α ε δ Ω g b f h z =
      seedInputsBallTrial α ε 0 Ω g b f h z + δ * seedEstBallDamping α ε Ω g b f h z := by
  simp only [seedInputsBallTrial, seedEstBallDamping, zero_mul, add_zero]

/-- Functions which agree near a point have orbits which agree near it. -/
theorem seedResidual_orbit_congr {f f' : Slow → ℝ} {z : Slow} (h : f =ᶠ[𝓝 z] f') :
    seedInputsOrbit ε Ω f z.1 =ᶠ[𝓝 ((0, z.2) : ST)] seedInputsOrbit ε Ω f' z.1 := by
  have hc : Continuous fun q : ST => ((q.1 • (ε⁻¹ • Ω) + z.1, q.2) : Slow) := by fun_prop
  have h₀ : ((((0, z.2) : ST).1 • (ε⁻¹ • Ω) + z.1, ((0, z.2) : ST).2) : Slow) = z :=
    Prod.ext (by rw [zero_smul, zero_add]) rfl
  have h₁ := hc.continuousAt (x := ((0, z.2) : ST))
  rw [ContinuousAt, h₀] at h₁
  exact h₁.eventually h

/-- The physical prescription at a point depends only on the two fields near the point. -/
theorem seedResidual_ballTrial_congr {f f' h h' : Slow → ℝ} {z : Slow} (hf : f =ᶠ[𝓝 z] f')
    (hh : h =ᶠ[𝓝 z] h') :
    seedInputsBallTrial α ε δ Ω g b f h z = seedInputsBallTrial α ε δ Ω g b f' h' z := by
  have o₁ := seedResidual_orbit_congr (ε := ε) (Ω := Ω) hf
  have o₂ := seedResidual_orbit_congr (ε := ε) (Ω := Ω) hh
  simp only [seedInputsBallTrial, acousticInteriorCartesianFirst, acousticInteriorCartesianSecond,
    o₁.fderiv_eq, o₂.fderiv_eq, o₂.fderiv.fderiv_eq]

end Split

section Parts

variable {q : JoinedParams} {g : ℝ → ℝ} {v : Slow → ℝ} (hg : SeedTrialOpProfile q g)
  (hv : ContDiff ℝ ∞ v) (ha : SeedTrialOpBallAdmissible q g v)

include hg hv ha

/-- Section 6.1: for `κ > 0.9 K` the part on the ball of the operator of `v` is the partition
function times the physical prescription of `v` without damping, minus `L_b`. -/
theorem smallBall_seedTrialOpBallPart (u : Ball) {z : Slow} (hz : 9 / 10 * q.K < q.ballKappa z.2) :
    (q.smallBall (seedTrialOpBallPart q g v) u : Slow → ℝ) z =
        seedTrialOpBlend q.K (q.ballKappa z.2) *
      (seedInputsBallTrial q.α q.ε 0 q.Ω g stdBasis v (u : Slow → ℝ) z -
        (q.ballOperator u : Slow → ℝ) z) := by
  have hu : ContDiff ℝ 2 (u : Slow → ℝ) := (joinedSmoothAlgebra_contDiff u).of_le (by simp)
  have h₀ := seedInputsBallTrial_zero_eq_ballActualOperator hg.isBallProfile hg.smooth hg.even
    q.α q.ε q.Ω u z
  have hL : (q.ballOperator u : Slow → ℝ) z =
      (ballActualOperator hg.isBallProfile q.α q.ε q.Ω u : Slow → ℝ) z := by
    simp only [JoinedParams.ballOperator, hg.slope]
  let ev : Ball →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Slow => ℝ) z).comp (joinedSmoothAlgebra Slow).val
  have hsum : (q.smallBall (seedTrialOpBallPart q g v) u : Slow → ℝ) z =
      ∑ k, ∑ l, (seedTrialOpBallE₂ q g v k l : Slow → ℝ) z *
          (q.ballField k (q.ballField l u) : Slow → ℝ) z +
        ∑ k, (seedTrialOpBallE₁ q g v k : Slow → ℝ) z * (q.ballField k u : Slow → ℝ) z := by
    rw [smallBall_eq_seedTrialOpApply]
    change ev (∑ k, ∑ l, seedTrialOpBallE₂ q g v k l * q.ballField k (q.ballField l u) +
      ∑ k, seedTrialOpBallE₁ q g v k * q.ballField k u + 0 * u) = _
    simp only [map_add, map_sum, map_mul, zero_mul, add_zero]
    rfl
  rw [hsum, hL, ← h₀, seedInputsBallTrial_eq_sum (ha z hz) hu,
    seedInputsBallTrial_eq_sum (hg.admissible_zero z hz) hu]
  simp only [coe_seedTrialOpBallE₂ hg hv ha, coe_seedTrialOpBallE₁ hg hv ha, coe_ballField,
      mul_assoc,
    ← mul_sum, sub_mul, sum_sub_distrib]
  ring

/-- Section 6.1, with the damping `δ`: the part on the ball of the damping operator of `v` is the
partition function times the damping term of the physical prescription. -/
theorem smallBall_seedTrialOpDampingPart (u : Ball) (z : Slow) :
    (q.smallBall (seedTrialOpDampingPart q g v) u : Slow → ℝ) z =
      seedTrialOpBlend q.K (q.ballKappa z.2) *
        seedEstBallDamping q.α q.ε q.Ω g stdBasis v (u : Slow → ℝ) z := by
  have hu : ContDiff ℝ 2 (u : Slow → ℝ) := (joinedSmoothAlgebra_contDiff u).of_le (by simp)
  let ev : Ball →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Slow => ℝ) z).comp (joinedSmoothAlgebra Slow).val
  have hsum : (q.smallBall (seedTrialOpDampingPart q g v) u : Slow → ℝ) z =
      ∑ k, (seedTrialOpBallD₁ q g v k : Slow → ℝ) z * (q.ballField k u : Slow → ℝ) z := by
    rw [smallBall_eq_seedTrialOpApply]
    change ev (∑ k, ∑ l, 0 * q.ballField k (q.ballField l u) +
      ∑ k, seedTrialOpBallD₁ q g v k * q.ballField k u + 0 * u) = _
    simp only [map_sum, map_mul, zero_mul, sum_const_zero, add_zero, zero_add]
    rfl
  rw [hsum, seedEstBallDamping_eq_sum q.α q.ε q.Ω g stdBasis v (hu.of_le one_le_two)]
  simp only [coe_seedTrialOpBallD₁ hg hv ha, coe_ballField, mul_assoc, ← mul_sum]

end Parts

end NLW
