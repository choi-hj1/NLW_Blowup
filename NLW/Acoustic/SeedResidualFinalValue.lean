module

public import NLW.Acoustic.SeedResidualFinalSlots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The joined operator of a trial field read on the ball

Section 6.1, with the damping `δ`. Read in the variables of the ball by `readSource`, the joined
operator of a smooth trial field is, at every point with `κ > low`, the sum of the two prescriptions
with the weights `θ` and `(1 - θ) 4 κ / ε`. Here `θ = seedTrialOpBlend` is zero for `κ ≤ 0.91 K` and
one for `κ ≥ 0.94 K`. The hypotheses are those of `SeedResidualFinalData`, and the nondegeneracy of
the segment of the trial field if `κ < K`.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Section 6.1, with the damping `δ`: the joined operator of the trial field `v`, applied to `u`
and read in the variables of the ball, at a point with `κ > low`. -/
theorem SeedResidualFinalData.readSource_eq {m a M : ℕ} {q : JoinedParams}
    {g : ℝ → ℝ} {P : Cover → ℝ}
    {A P₁ : Smooth} {low : ℝ} {v : q.fieldSpace} (H : SeedResidualFinalData m a M q g P A P₁ low v)
    (δ : ℝ) (u : q.fieldSpace) {y : Slow} (h₁ : low < q.ballKappa y.2)
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (sphereNormalize y.2 : Space))
    (hseg : q.ballKappa y.2 < q.K → let κ := seedInputsHeight q.α q.L y.2
      let jet := fun G : Chart → ℝ =>
        scaledAcousticGraphJet (nullSphereRadius (q.α * q.L)) G 0 κ (sphereNormalize y.2) e
      ((κ, acousticOuterFirst
          (jet (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P y.1))),
        ((0 : ℝ), acousticOuterFirst (jet (seedInputsNullField q.α q.L q.ε q.Ω
          (q.readBall (v : Ball × Smooth) : Slow → ℝ) y.1)))) ∈
            seedChirpSegmentDomain (outerSeedChirpDomain q.α q.L) (q.ε / 2)) :
    q.readSource (q.smoothOperator P₁
        (seedTrialOpTotal q g A P₁ v + δ • seedTrialOpTotalDamping q g A v) 0 0 u) y =
      seedTrialOpBlend q.K (q.ballKappa y.2) *
          seedInputsBallTrial q.α q.ε δ q.Ω g stdBasis (q.readBall (v : Ball × Smooth) : Slow → ℝ)
            (q.readBall (u : Ball × Smooth) : Slow → ℝ) y +
        (1 - seedTrialOpBlend q.K (q.ballKappa y.2)) * (4 * q.ballKappa y.2 / q.ε) *
          seedInputsOuterTrial q.α q.L q.K q.ε δ q.Ω (seedRadialPotential q.α q.L g) P e
            (q.readBall (v : Ball × Smooth) : Slow → ℝ) (q.readBall (u : Ball × Smooth) : Slow →
                ℝ) y := by
  have hK := q.K_pos
  rcases le_or_gt q.K (q.ballKappa y.2) with h | h
  · rw [JoinedParams.readSource, ite_eq_left h, H.smoothOperator_ball δ u h,
      seedTrialOpBlend_eq_one hK (by linarith only [h, hK]), one_mul, sub_self, zero_mul, zero_mul,
          add_zero]
  · rw [JoinedParams.readSource, ite_eq_right (not_le.2 h),
      H.smoothOperator_outer h₁ h δ u he (hseg h)]
    have hsf := (q.sourceFactorAt_pos y.2).ne'
    have hκ := (q.ballKappa_pos y.2).ne'
    have hA := (q.amplitudeAt_pos (hyperbolicRadius y.2)).ne'
    have hε := q.eps_pos.ne'
    have hfac : (q.sourceFactorAt y.2)⁻¹ * (q.amplitudeAt (hyperbolicRadius y.2) * q.ε) =
        4 * q.ballKappa y.2 / q.ε := by
      rw [JoinedParams.sourceFactorAt]
      field_simp
    rw [← hfac]
    field_simp

end NLW
