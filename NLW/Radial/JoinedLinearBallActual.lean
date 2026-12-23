module

public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.JoinedLinearBallFrame
public import NLW.Radial.JoinedLinearBallLoad
public import NLW.Radial.JoinedLinearBridgePairing

import all NLW.Radial.BasicBCloseConnectBall
import NLW.Radial.BasicBCloseConnectBase
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted ball terms in the norms of the joined problem

Section 5.2, (5.20), (5.17) and Section 5.4, (5.40), Proposition 5.3. For a smooth function `f` on
the ball of period one in both angles the file states the two bounds of the ball terms in the
measure `q.ballMeasure i` of the joined norms: the weighted square integrals of `f`, `∂_τ f` and the
frame derivatives `E_i f` are bounded by the ball bulk `q.ballBulk` of the conjugated field, and the
pairing of the ball multiplier with a source on the ball, measurable, of period one in both angles
and of finite weighted `L²` norm, is bounded by the weighted norm of the source and the ball bulk.
The clock is an assumption of both statements. The center `none` is the weight one. The threshold
for `ε` is uniform in the exponent `N₀ ≥ 5` and in the center.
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

section Periodic

/-- A periodic function on the ball takes equal values at angles with the same point of the
torus. -/
theorem joinedLinearBallPeriodic_eq_of_mk_eq {u : Ball} (hu : u ∈ joinedLinearBallPeriodic)
    (Θ Θ' : ℝ × ℝ) (Y : Space) (h : joinedLinearTorusMk Θ = joinedLinearTorusMk Θ') :
    (u : Cell → ℝ) (Θ, Y) = (u : Cell → ℝ) (Θ', Y) := by
  have h₁ (s : ℝ) : Function.Periodic (fun r => (u : Cell → ℝ) ((r, s), Y)) 1 := fun r => by
    have h := hu 0 ((r, s), Y)
    simpa [joinedLinearTorusUnit] using h
  have h₂ (r : ℝ) : Function.Periodic (fun s => (u : Cell → ℝ) ((r, s), Y)) 1 := fun s => by
    have h := hu 1 ((r, s), Y)
    simpa [joinedLinearTorusUnit] using h
  have e₁ : (Θ.1 : UnitAddCircle) = Θ'.1 := congrArg Prod.fst h
  have e₂ : (Θ.2 : UnitAddCircle) = Θ'.2 := congrArg Prod.snd h
  calc
    (u : Cell → ℝ) ((Θ.1, Θ.2), Y) = (h₁ Θ.2).lift (Θ.1 : UnitAddCircle) := rfl
    _ = (u : Cell → ℝ) ((Θ'.1, Θ.2), Y) := by rw [e₁]; rfl
    _ = (h₂ Θ'.1).lift (Θ.2 : UnitAddCircle) := rfl
    _ = (u : Cell → ℝ) ((Θ'.1, Θ'.2), Y) := by rw [e₂]; rfl

private theorem affine_mem_ballPeriodic {u : Ball} (hu : u ∈ joinedLinearBallPeriodic) (v : Cell)
    {L : Cell →L[ℝ] Cell} (hL : ∀ i, L (joinedLinearTorusUnit i) = 0) :
    joinedAffineDerivation v L u ∈ joinedLinearBallPeriodic := fun i y => by
  have h : (fun y => (u : Cell → ℝ) (y + joinedLinearTorusUnit i)) = (u : Cell → ℝ) := funext (hu i)
  have h₁ : fderiv ℝ (u : Cell → ℝ) (y + joinedLinearTorusUnit i) = fderiv ℝ (u : Cell → ℝ) y := by
    rw [← fderiv_comp_add_right, h]
  change fderiv ℝ (u : Cell → ℝ) (y + joinedLinearTorusUnit i)
    (v + L (y + joinedLinearTorusUnit i)) = _
  rw [h₁, map_add L, hL, add_zero]
  rfl

/-- The components `f, ∂_τ f, E_i f` of a periodic function on the ball are periodic. -/
theorem JoinedParams.ballComponent_mem_periodic (q : JoinedParams) (a : Option (Option (Fin 3)))
    {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) :
    q.ballComponent a f ∈ joinedLinearBallPeriodic := by
  rcases a with - | - | i
  · exact hf
  · exact affine_mem_ballPeriodic hf _ fun _ => rfl
  · refine add_mem (affine_mem_ballPeriodic hf _ fun _ => rfl)
      (mul_mem (fun j y => ?_) (affine_mem_ballPeriodic hf _ fun _ => rfl))
    change (y.2 + 0) i / (1 + joinedHyperboloidTime (y.2 + 0)) = _
    rw [add_zero]
    rfl

end Periodic

namespace JoinedParams

/-- The sum of the squares of the components `f, ∂_τ f, E_i f` of a field on the ball. -/
@[expose] noncomputable def ballEnergyDensity (q : JoinedParams) (f : Ball) (y : Cell) : ℝ :=
  ∑ a, (q.ballComponent a f : Cell → ℝ) y ^ 2

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- Section 5.2, (5.17): the density of the pairing of the ball multiplier `a₁ F_r + t (∂_τ F - F)`
with a physical source `h` on the ball. The source is multiplied by `d_b A_b` and read at the
translated point. -/
@[expose] noncomputable def ballLoadDensity (i : Option UnitSphere) (f : Ball) (h : Cell → ℝ)
    (z : ℝ × Z) : ℝ :=
  joinedRegularAmplitude rc ξ ϱ z.1 * radialA q.α (q.v (ξ z.1)) *
    ballMultiplier (ballFields H f z.2) (ballMultipliers H i z.2.2) z.1 0 *
      h (q.ballClockPoint rc ξ z)

/-- Section 5.2, (5.17): the pairing of the ball multiplier with a physical source on the ball. -/
@[expose] noncomputable def ballLoad (i : Option UnitSphere) (f : Ball) (h : Cell → ℝ) : ℝ :=
  ∫ z, ballLoadDensity H i f h z ∂q.ballClockMeasure rc

/-- Section 5.2, (5.20): for an actual radial clock and a smooth `f` of period one in both angles,
the weighted square integral of the components of the joined norms is the weighted physical energy
along the clock. -/
theorem integral_ballEnergyDensity (i : Option UnitSphere) {f : Ball}
    (hf : f ∈ joinedLinearBallPeriodic) :
    ∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i =
      ∫ z, joinedLinearBallRho q.ε q.N₀ joinedBallCutoff ξ i z.1 z.2.2 *
        actualBallEnergyDensity q.ε q.ℓ q.α q.v ξ ϱ rc (ballFields H f) z
          ∂q.ballClockMeasure rc := by
  have hc : Continuous (q.ballEnergyDensity f) := continuous_finsetSum _ fun a _ =>
    (joinedSmoothAlgebra_contDiff (q.ballComponent a f)).continuous.pow 2
  refine (integral_ballMeasure (f := q.ballEnergyDensity f) H i
    (fun y => Finset.sum_nonneg fun a _ => sq_nonneg _) hc.measurable
    fun Θ Θ' Y h => Finset.sum_congr rfl fun a _ => congrArg (· ^ 2)
      (joinedLinearBallPeriodic_eq_of_mk_eq (q.ballComponent_mem_periodic a hf) Θ Θ' Y h)).trans ?_
  refine integral_congr_ae ((joined_ae_radius _).mono fun z hz => ?_)
  change _ = _ * actualBallEnergyDensity q.ε q.ℓ q.α q.v ξ ϱ rc _ z
  rw [actualBallEnergyDensity_clockField H f z hz, ← mul_assoc]
  refine congrArg (· * _) ?_
  dsimp only [ballClockDensity, ballPhysicalDensity]
  ring

/-- Section 5.2, (5.20), (5.17) and Section 5.4, (5.40), the ball terms. For all small `ε`, all
parameters with the scale `ℓ` and the rounded exponent, every localization exponent `N₀ ≥ 5`, every
actual radial clock, every weight (the localized ones with an arbitrary center and the weight one)
and every smooth `f` on the ball of period one in both angles. The scale and exponent assumptions on
the parameters `q` are `q.ε = ε`, `q.ℓ = ℓ`, `q.α ≤ ε ^ 5 / 100` and `|1 / q.α - ε² ℓ e^{1/ε}| ≤
1/2`. Then:

* the integral of `f² + (∂_τ f)² + Σ (E_i f)²` for the weighted volume of the ball is at most `ε ^
  (-49)` times the ball bulk;
* the pairing of the ball multiplier with a periodic measurable source `h`, square integrable
  for the weighted volume, is at most `ε ^ (-28)` times the norm of `h` times the square root of
  `ε⁻¹` times the ball bulk.

The threshold for `ε` depends on `ℓ` and on the constants `a₀, Cρ` of the clock only. The clock
exists with `a₀ = e⁻² ℓ` and a numerical `Cρ` by `exists_eventually_isActualRadialClock`. -/
theorem eventually_joinedLinear_ball_terms {ℓ a₀ Cρ : ℝ} (hℓ : 0 < ℓ) (ha₀ : 0 < a₀)
    (hCρ : 0 < Cρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α ≤ q.ε ^ 5 / 100 →
      |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 → 5 ≤ q.N₀ →
      ∀ {rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
        (i : Option UnitSphere), ∀ f ∈ joinedLinearBallPeriodic,
        0 ≤ ballBulk H i f ∧
        q.ε ^ 49 * (∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i) ≤ ballBulk H i f ∧
        ∀ {h : Cell → ℝ}, Measurable h →
          (∀ Θ Θ' Y, joinedLinearTorusMk Θ = joinedLinearTorusMk Θ' → h (Θ, Y) = h (Θ', Y)) →
          Integrable (fun y => h y ^ 2) (q.ballMeasure i) →
          Integrable (ballLoadDensity H i f h) (q.ballClockMeasure rc) ∧
          |ballLoad H i f h| ≤ q.ε⁻¹ ^ 28 * √(∫ y, h y ^ 2 ∂q.ballMeasure i) *
            √(q.ε⁻¹ * ballBulk H i f) := by
  obtain ⟨L, hψ⟩ := isControlledBallCutoff_joinedBallCutoff
  filter_upwards [eventually_joinedLinearBall_energy_le hℓ ha₀ hCρ hψ,
    eventually_joinedLinearBall_load_le hℓ ha₀ hCρ hψ] with ε henergy hload
  intro q hqε hqℓ hα hround hN rc ξ ϱ H i f hf
  subst hqε hqℓ
  have hball := isSmoothBallField H hf
  obtain ⟨hIb, hE⟩ := henergy q.α q.alpha_pos hα hround q.v q.slope H q.N₀ hN i _ hball
  refine ⟨hIb, ?_, fun {h} hm hper hi => ?_⟩
  · rw [integral_ballEnergyDensity H i hf]
    exact hE
  · have hper₂ (Θ Θ' : ℝ × ℝ) (Y : Space) (hΘ : joinedLinearTorusMk Θ = joinedLinearTorusMk Θ') :
        h (Θ, Y) ^ 2 = h (Θ', Y) ^ 2 := congrArg (· ^ 2) (hper Θ Θ' Y hΘ)
    have h₁ := integrable_ballClock H i (f := fun y => h y ^ 2) (fun y => sq_nonneg _)
      (hm.pow_const 2) hper₂ hi
    have h₂ := integral_ballMeasure H i (f := fun y => h y ^ 2) (fun y => sq_nonneg _)
      (hm.pow_const 2) hper₂
    rw [h₂]
    exact hload q.α q.alpha_pos hα hround q.v q.slope H q.N₀ hN i _ hball
      (source := fun z => h (q.ballClockPoint rc ξ z))
      (hm.comp (measurable_ballClockPoint H)).aemeasurable h₁

/-- Section 5.4, (5.40), the ball terms, with the order of the parameters of Proposition 5.3. There
are numerical exponents `c₁` and `N₀min` such that for every localization exponent `N₀ ≥ N₀min`,
every `ℓ > 0`, all small `ε`, every odd `p` within one of the exponent parameter, every weight,
every smooth `f` on the ball of period one in both angles and every actual radial clock with
constants `a₀, Cρ > 0`, the ball bulk `I_b` is nonnegative, the weighted physical energy of `f` is
at most `ε⁻¹ ^ c₁` times it, and the pairing of the ball multiplier with a source `h` which is
measurable, of period one in both angles and has `∫ h²` finite for the weighted volume is integrable
and at most `ε⁻¹ ^ c₁ ‖h‖_{L²(ρ)} (ε⁻¹ I_b)^{1/2}`. The exponent `c₁` does not depend on `N₀`. -/
theorem exists_eventually_joinedLinear_ball_terms :
    ∃ c₁ N₀min : ℕ, ∀ N₀ : ℕ, N₀min ≤ N₀ → ∀ ℓ : ℝ, 0 < ℓ → ∀ a₀ Cρ : ℝ, 0 < a₀ → 0 < Cρ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
      ∀ {rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
        (i : Option UnitSphere), ∀ f ∈ joinedLinearBallPeriodic,
        0 ≤ ballBulk H i f ∧
        q.ε ^ c₁ * (∫ y, q.ballEnergyDensity f y ∂q.ballMeasure i) ≤ ballBulk H i f ∧
        ∀ {h : Cell → ℝ}, Measurable h →
          (∀ Θ Θ' Y, joinedLinearTorusMk Θ = joinedLinearTorusMk Θ' → h (Θ, Y) = h (Θ', Y)) →
          Integrable (fun y => h y ^ 2) (q.ballMeasure i) →
          Integrable (ballLoadDensity H i f h) (q.ballClockMeasure rc) ∧
          |ballLoad H i f h| ≤ q.ε⁻¹ ^ c₁ * √(∫ y, h y ^ 2 ∂q.ballMeasure i) *
            √(q.ε⁻¹ * ballBulk H i f) := by
  refine ⟨49, 5, fun N₀ hN₀ ℓ hℓ a₀ Cρ ha₀ hCρ => ?_⟩
  filter_upwards [eventually_roundedOddExponent_le_pow_div_hundred hℓ 5,
    eventually_joinedLinear_ball_terms hℓ ha₀ hCρ] with ε hsmall hterms
  intro p hp hpε q hqε hqℓ hqα hqN rc ξ ϱ H i f hf
  obtain ⟨hIb, hE, hL⟩ := hterms q hqε hqℓ (by rw [hqα, hqε]; exact hsmall p hp hpε)
    (by rw [hqα, hqε, hqℓ]; exact abs_one_div_sub_scale_le_half hpε) (hqN ▸ hN₀) H i f hf
  refine ⟨hIb, hE, fun hm hper hi => ⟨(hL hm hper hi).1, (hL hm hper hi).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    ((one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le) (by norm_num)) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)

end JoinedParams

end NLW
