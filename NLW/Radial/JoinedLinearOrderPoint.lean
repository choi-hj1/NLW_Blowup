module

public import NLW.Radial.JoinedLinearOrderRates
public import NLW.Radial.JoinedLinearOrderTangent
public import NLW.Radial.JoinedLinearDefsTransition
public import NLW.Radial.JoinedLinearDefsCompare
public import NLW.Radial.BallEllipticJets

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frame derivatives on the ball in the outer representation

Proposition 5.8, step 2 of the proof (the two representations on the overlap). The outer
representations of `∂_τ f`, of `Y · ∂_Y f` (for `0.8 K < κ < 1.7 K`) and of the frame derivatives
`E_i f` (for `|y| = 1`) are expressed by `∂_x`, the torus derivatives and the scaled rotations of
the outer representation of `f`. The coefficients are `coth ξ`, `J / (ε sinh ξ)`, the coordinates
`y_i`, the logarithmic derivative of the amplitude, `ε` times the derivative of the phase and the
inverse of the logarithmic derivative of the radius. The amplitude is at least one for `ξ ≥ ξ(x_c)`.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The derivatives of order at most `n` at `z` along `∂_x`, the torus derivatives and the
scaled rotations. -/
noncomputable abbrev JoinedParams.orderJet (q : JoinedParams) (z : Outer) (n : ℕ) (u : Smooth) : ℝ :=
  smallJet (joinedLinearPoint z) (joinedLinearOrderLetter q.S) n u

namespace JoinedParams

variable (q : JoinedParams)

/-- `coth ξ` as a function of the outer variables. -/
@[expose] noncomputable def orderCoth : Smooth :=
  joinedSmoothRadialFunction (fun x => Real.cosh (q.xi x) / Real.sinh (q.xi x))
    ((Real.contDiff_cosh.comp q.contDiff_xi).div (Real.contDiff_sinh.comp q.contDiff_xi)
      fun x => (Real.sinh_pos_iff.2 (q.xi_pos x)).ne')

/-- `J / (ε sinh ξ)` as a function of the outer variables. -/
@[expose] noncomputable def orderRatio : Smooth :=
  joinedSmoothRadialFunction (fun x => q.S / q.radius x)
    (contDiff_const.div q.contDiff_radius fun x => (q.radius_pos x).ne')

/-- The factor `4 κ / ε²` between the representations of fields and of sources. -/
@[expose] noncomputable def orderSource : Smooth :=
  joinedSmoothRadialFunction (fun x => 4 * q.kappa x / q.ε ^ 2)
    ((contDiff_const.mul q.contDiff_kappa).div_const _)

theorem transition_time (f : Ball) : q.transition (ballTimeField q.ε q.Ω f) =
    (q.ε⁻¹ * q.Ω.1) • joinedSmoothLetter q.S (Sum.inl 0) (q.transition f) +
      (q.ε⁻¹ * q.Ω.2) • joinedSmoothLetter q.S (Sum.inl 1) (q.transition f) := by
  rw [ballTimeField_eq_letters, map_add, map_smul, map_smul, q.letter_transition, q.letter_transition]
  rfl

/-- The outer representation of `Y · ∂_Y f`. -/
theorem transition_euler_apply (f : Ball) {z : Outer} (hz : z.1 ∈ q.clampInterval) :
    (q.transition (ballEulerField f) : Outer → ℝ) z =
      ((q.radiusRateInv * (joinedSmoothRadial (q.transition f) - q.amplitudeRate * q.transition f -
        q.phaseRate * q.transition (ballTimeField q.ε q.Ω f)) : Smooth) : Outer → ℝ) z := by
  have h₁ := q.radial_transition_apply f hz
  have h₂ := congrFun (congrArg (Subtype.val : Smooth → Outer → ℝ)
    (q.radiusRateInv_mul (q.transition (ballEulerField f)))) z
  change (q.radiusRateInv : Outer → ℝ) z * ((q.radiusRate : Outer → ℝ) z *
    (q.transition (ballEulerField f) : Outer → ℝ) z) = _ at h₂
  rw [← h₂]
  change (joinedSmoothRadial (q.transition f) : Outer → ℝ) z = (q.amplitudeRate : Outer → ℝ) z *
    (q.transition f : Outer → ℝ) z + (q.phaseRate : Outer → ℝ) z *
      (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) z + (q.radiusRate : Outer → ℝ) z *
        (q.transition (ballEulerField f) : Outer → ℝ) z at h₁
  change _ = (q.radiusRateInv : Outer → ℝ) z * ((joinedSmoothRadial (q.transition f) : Outer → ℝ) z -
    (q.amplitudeRate : Outer → ℝ) z * (q.transition f : Outer → ℝ) z -
      (q.phaseRate : Outer → ℝ) z * (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) z)
  rw [h₁]
  ring

/-- The outer representation of the frame derivatives on the unit sphere. -/
theorem transition_frame_apply (f : Ball) (i : Fin 3) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    (q.transition (joinedLinearFrame i f) : Outer → ℝ) z =
      ((joinedLinearOrderCoordinate i * (q.orderCoth * q.transition (ballEulerField f)) +
        (joinedLinearOrderCoordinate (i + 2) * (q.orderRatio *
            joinedSmoothLetter q.S (Sum.inr (i + 2)) (q.transition f)) -
          joinedLinearOrderCoordinate (i + 1) * (q.orderRatio *
            joinedSmoothLetter q.S (Sum.inr i) (q.transition f))) : Smooth) : Outer → ℝ) z := by
  have hr := q.radius_pos z.1
  have hn : ‖(q.outerPoint z).2‖ = q.radius z.1 := by
    change ‖q.radius z.1 • z.2.2‖ = _
    rw [norm_smul, hz, mul_one, Real.norm_of_nonneg hr.le]
  have ha : 0 < q.radius z.1 ^ 2 / 4 := by positivity
  have hfr := (joinedLinearFrame_eventuallyEq q.S_pos.ne' ha i f (y := q.outerPoint z) (by
    rw [hn]
    linarith only [pow_pos hr 2])).self_of_nhds
  have hinv := joinedLinearInverseSquare_apply ha (y := q.outerPoint z) (by
    rw [hn]
    linarith only [pow_pos hr 2])
  rw [hn] at hinv
  have hT : joinedHyperboloidTime (q.outerPoint z).2 = Real.cosh (q.xi z.1) := by
    rw [joinedHyperboloidTime, hn]
    change √(1 + Real.sinh (q.xi z.1) ^ 2) = _
    rw [← Real.cosh_sq', Real.sqrt_sq (Real.cosh_pos _).le]
  rw [q.letter_transition, q.letter_transition]
  set E := (ballEulerField f : Cell → ℝ) (q.outerPoint z)
  set X₁ := (joinedBallLetter q.S (Sum.inr (i + 2)) f : Cell → ℝ) (q.outerPoint z)
  set X₂ := (joinedBallLetter q.S (Sum.inr i) f : Cell → ℝ) (q.outerPoint z)
  have hfr' : (joinedLinearFrame i f : Cell → ℝ) (q.outerPoint z) =
      (q.radius z.1 ^ 2)⁻¹ * (q.radius z.1 * z.2.2 i * E + q.S * (q.radius z.1 * z.2.2 (i + 2) * X₁ -
        q.radius z.1 * z.2.2 (i + 1) * X₂)) +
          q.radius z.1 * z.2.2 i / (1 + Real.cosh (q.xi z.1)) * E := by
    refine hfr.trans ?_
    rw [← hinv, ← hT]
    rfl
  change q.amplitude z.1 * (joinedLinearFrame i f : Cell → ℝ) (q.outerPoint z) =
    z.2.2 i * (Real.cosh (q.xi z.1) / Real.sinh (q.xi z.1) * (q.amplitude z.1 * E)) +
      (z.2.2 (i + 2) * (q.S / q.radius z.1 * (q.amplitude z.1 * X₁)) -
        z.2.2 (i + 1) * (q.S / q.radius z.1 * (q.amplitude z.1 * X₂)))
  rw [hfr']
  have hc := Real.cosh_pos (q.xi z.1)
  have hs : q.radius z.1 = Real.sinh (q.xi z.1) := rfl
  have hsc := Real.cosh_sq (q.xi z.1)
  rw [hs] at hr ⊢
  have h₁ : 1 + Real.cosh (q.xi z.1) ≠ 0 := by positivity
  field_simp
  linear_combination (-(q.amplitude z.1 * z.2.2 i * E)) * hsc

/-- The amplitude is at least one for `κ ≤ K`, that is for `ξ ≥ ξ(x_c)`. -/
theorem one_le_amplitude {x : ℝ} (hx : q.xiCut ≤ q.xi x) : 1 ≤ q.amplitude x := by
  refine Real.one_le_exp (intervalIntegral.integral_nonneg hx fun u hu => ?_)
  have hu₀ : 0 < u := q.xiCut_pos.trans_le hu.1
  have hs := Real.sinh_pos_iff.2 hu₀
  have h₁ : 1 ≤ Real.cosh u / Real.sinh u := by
    rw [one_le_div hs]
    exact (Real.sinh_lt_cosh u).le
  have h₂ : radialConjugationB q.α ≤ 1 := by
    have hα := q.alpha_pos
    have hα₁ := q.alpha_lt
    have h₃ : 0 ≤ 1 - q.α := by linarith only [hα₁]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [radialConjugationB, mul_pow, Real.sq_sqrt (by linarith only [hα])]
    nlinarith only [mul_pos hα hα, mul_nonneg (mul_pos hα hα).le h₃, hα₁]
  exact div_nonneg (by linarith only [h₁, h₂]) (q.coefficient_bounds u).2.1.le

end JoinedParams

end NLW
