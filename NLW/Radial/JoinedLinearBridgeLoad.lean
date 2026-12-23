module

public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.JoinedLinearBallEnergy
public import NLW.Radial.JoinedLinearBridgeConjugation
import NLW.Radial.BasicBCloseConnectBase
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The energy inequality of Proposition 5.4 in the order of Proposition 5.3

Proposition 5.4. By (5.14) the ball pairing of the conjugated field is the pairing of the ball
multiplier with `d_b A_b L_b f` at the translated point. Together with the existence of the clock
and the positivity of the ball bulk the inequality for the smooth joined fields gives the first part
of Proposition 5.4 for every `z = (f, F)` in `q.fieldSpace`, with the parameters in the order of
Proposition 5.3.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Z" => OuterTorus × UnitSphere

namespace JoinedParams

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- Section 5.2, (5.14), (5.17): the ball pairing of the conjugated field of `f` is the integral
along the clock of the ball multiplier times `d_b A_b L_b f`, read at the point `(Θ - Ω H_b(r) / ε,
sinh ξ(r) y)`. -/
theorem ballPairing_eq_integral (i : Option UnitSphere) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) :
    ballPairing H i f = ∫ r in 0..rc, ∫ z : Z,
      ballMultiplier (ballFields H f z) (ballMultipliers H i z.2) r 0 *
        (joinedRegularAmplitude rc ξ ϱ r * radialA q.α (q.v (ξ r)) *
          (q.ballOperator f : Cell → ℝ) (q.clockPoint rc ξ r (joinedLinearTorusRep z.1, z.2)))
            ∂(joinedAngularArea q.S • outerTransverseMeasure) := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
  rw [uIoc_of_le H.time_pos.le] at hr
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact congrArg (ballMultiplier (ballFields H f z) (ballMultipliers H i z.2) r 0 * ·)
    (operator_ballFields H hf hr.1 z)

/-- Proposition 5.4, in the order of the parameters of Proposition 5.3. There is a numerical
constant `Cρ` such that for every localization exponent `N₀ ≥ 5`, every `ℓ > 0`, all small `ε`,
every odd `p` within one of the exponent parameter and all parameters `q` with these data, the clock
of the ball exists and for every weight, the weight one included, and every smooth joined field `z =
(f, F)`

`⟨M F, L_x F⟩ - ⟨M_b f, L_b f⟩ ≤ -ℐ_b - ε ∫ ((7/30) F_x² + (λ/(5K)) (∂_Ω F)² + (λ/8) |∇_* F|²)`

with `ℐ_b ≥ 0`. The first pairing and the last integral are taken in the measure of the outer
slots of the joined norms. The second pairing is `ballPairing`, which contains `L_b f` by
`ballPairing_eq_integral`. -/
theorem exists_eventually_joinedLinear_green :
    ∃ Cρ : ℝ, 0 < Cρ ∧ ∀ N₀ : ℕ, 5 ≤ N₀ → ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
      ∃ (rc : ℝ) (ξ ϱ : ℝ → ℝ)
        (H : IsActualRadialClock q.ε q.ℓ q.α (Real.exp (-2) * q.ℓ) Cρ q.v ξ ϱ rc),
        ∀ (i : Option UnitSphere) (P₁ : Smooth) (τ : ℝ), ∀ z ∈ q.fieldSpace,
          0 ≤ ballBulk H i z.1 ∧
          (∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * ((q.calculus P₁ τ).L z.2 : Outer → ℝ) w
              ∂q.outerMeasure i) - ballPairing H i z.1 ≤
            -ballBulk H i z.1 -
              q.ε * ∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i := by
  obtain ⟨Cρ, hCρ, hclock⟩ := exists_eventually_isActualRadialClock
  obtain ⟨L, hψ⟩ := isControlledBallCutoff_joinedBallCutoff
  refine ⟨Cρ, hCρ, fun N₀ hN₀ ℓ hℓ => ?_⟩
  have ha₀ : 0 < Real.exp (-2) * ℓ := mul_pos (Real.exp_pos _) hℓ
  filter_upwards [eventually_roundedOddExponent_le_pow_div_hundred hℓ 5, hclock hℓ,
    eventually_joinedLinear_pairing_le hℓ, eventually_joinedLinearBall_energy_le hℓ ha₀ hCρ hψ]
    with ε hsmall hclock hpair henergy
  intro p hp hpε q hqε hqℓ hqα hqN
  have hα : q.α ≤ q.ε ^ 5 / 100 := by
    rw [hqα, hqε]
    exact hsmall p hp hpε
  have hround : |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 := by
    rw [hqα, hqε, hqℓ]
    exact abs_one_div_sub_scale_le_half hpε
  subst hqε hqℓ
  obtain ⟨ξ, ϱ, rc, H⟩ := hclock q.α q.alpha_pos hα hround q.v q.slope
  exact ⟨rc, ξ, ϱ, H, fun i P₁ τ z hz =>
    ⟨(henergy q.α q.alpha_pos hα hround q.v q.slope H q.N₀ (by omega) i _
      (isSmoothBallField H hz.1)).1, hpair q rfl rfl hα hround (by omega) ha₀ H i P₁ τ z hz⟩⟩

end JoinedParams

end NLW
