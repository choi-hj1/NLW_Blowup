module

public import NLW.Radial.JoinedLinearBridgeClock
import all NLW.Radial.JoinedHighOrderActualFields
import all NLW.Radial.JoinedHighOrderCloseModel
import NLW.Radial.JoinedPhysicalInverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The derivatives of the conjugated field in the clock of the ball

Section 5.2. With `h = k v - √k` (where `k = 1 + 2 α` is the `ℓ` of the paper) and `ξ_r = A_b`, a
function `g` on the ball read along the clock at the point `(Θ - Ω H_b / ε, sinh ξ(r) y)` has the
radial derivative `-h ∂_τ g + coth ξ A_b (Y · ∂_Y) g`. The file proves this formula and derives the
first and second radial derivatives of the conjugated field `d_b f`. The clock is a hypothesis
(`IsActualRadialClock`), and the derivative formulas are for `r > 0`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

/-- The point of the ball at the clock time `r`, the angles `Θ` and the direction `y`. -/
@[expose] noncomputable def clockPoint (q : JoinedParams) (rc : ℝ) (ξ : ℝ → ℝ) (r : ℝ) (y : Cell) :
    Cell := (y.1 + q.clockPhase rc ξ r • q.Ω, Real.sinh (ξ r) • y.2)

/-- The coefficient `coth ξ A_b` of the field `Y · ∂_Y` in the radial derivative. -/
@[expose] noncomputable def clockRadial (q : JoinedParams) (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.coth (ξ r) * radialA q.α (q.v (ξ r))

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

theorem clockField_eq (f : Ball) (r : ℝ) (y : Cell) : (clockField H f : Outer → ℝ) (r, y) =
    joinedRegularAmplitude rc ξ ϱ r * (f : Cell → ℝ) (q.clockPoint rc ξ r y) := rfl

/-- The fields `∂_τ` and `Y · ∂_Y` commute. -/
theorem ballEuler_time (f : Ball) : ballEulerField (ballTimeField q.ε q.Ω f) =
    ballTimeField q.ε q.Ω (ballEulerField f) := by
  rw [← sub_eq_zero]
  refine (joinedAffineDerivation_comm _ _ _ _ f).trans (joinedAffineDerivation_eq_zero ?_ (by simp) f)
  simp

include H

theorem hasDerivAt_clockPhase (r : ℝ) : HasDerivAt (q.clockPhase rc ξ)
    (-(1 / q.ε) * radialConjugationShiftRate q.α (q.v (ξ r))) r := by
  have hc : Continuous fun s => radialConjugationShiftRate q.α ((q.v ∘ ξ) s) :=
    (continuous_const.mul (q.slope.smooth.comp H.smooth).continuous).sub continuous_const
  exact ((hc.integral_hasStrictDerivAt rc r).hasDerivAt).const_mul _

/-- Section 5.2: the radial derivative along the clock of a function on the ball. -/
theorem hasDerivAt_clockPoint (g : Ball) {r : ℝ} (hr : 0 < r) (y : Cell) :
    HasDerivAt (fun s => (g : Cell → ℝ) (q.clockPoint rc ξ s y))
      (-radialConjugationShiftRate q.α (q.v (ξ r)) *
          (ballTimeField q.ε q.Ω g : Cell → ℝ) (q.clockPoint rc ξ r y) +
        q.clockRadial ξ r * (ballEulerField g : Cell → ℝ) (q.clockPoint rc ξ r y)) r := by
  have hS : Real.sinh (ξ r) ≠ 0 := (Real.sinh_pos_iff.2 (clock_pos H hr)).ne'
  have h₁ : HasDerivAt (fun s => q.clockPoint rc ξ s y)
      ((-(1 / q.ε) * radialConjugationShiftRate q.α (q.v (ξ r))) • q.Ω,
        (Real.cosh (ξ r) * radialA q.α (q.v (ξ r))) • y.2) r :=
    (((hasDerivAt_clockPhase H r).smul_const q.Ω).const_add y.1).prodMk
      (((Real.hasDerivAt_sinh (ξ r)).comp r (H.hasDerivAt r)).smul_const y.2)
  have h₂ := ((joinedSmoothAlgebra_contDiff g).differentiable (by simp)
    (q.clockPoint rc ξ r y)).hasFDerivAt.comp_hasDerivAt r h₁
  refine h₂.congr_deriv ?_
  change _ = _ * fderiv ℝ (g : Cell → ℝ) (q.clockPoint rc ξ r y) ((q.ε⁻¹ • q.Ω, 0) + 0) +
    _ * fderiv ℝ (g : Cell → ℝ) (q.clockPoint rc ξ r y) (0 + (0, Real.sinh (ξ r) • y.2))
  have hsmul (L : Cell →L[ℝ] ℝ) (c : ℝ) (w : Cell) : c * L w = L (c • w) := by
    rw [map_smul, smul_eq_mul]
  rw [hsmul, hsmul, ← map_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · change _ = -radialConjugationShiftRate q.α (q.v (ξ r)) • (q.ε⁻¹ • q.Ω + 0) +
      q.clockRadial ξ r • ((0 : ℝ × ℝ) + 0)
    rw [add_zero, add_zero, smul_zero, add_zero, smul_smul]
    exact congrArg (· • q.Ω) (by rw [one_div]; ring)
  · change _ = -radialConjugationShiftRate q.α (q.v (ξ r)) • ((0 : Space) + 0) +
      q.clockRadial ξ r • (0 + Real.sinh (ξ r) • y.2)
    rw [add_zero, smul_zero, zero_add, zero_add, smul_smul]
    refine congrArg (· • y.2) ?_
    rw [clockRadial, Real.coth_eq_cosh_div_sinh]
    field_simp

/-- Section 5.2: the first radial derivative of the conjugated field. -/
theorem radial_clockField (f : Ball) {r : ℝ} (hr : 0 < r) (y : Cell) :
    (joinedSmoothRadial (clockField H f) : Outer → ℝ) (r, y) =
      joinedRegularAmplitude rc ξ ϱ r *
        (radialConjugationLogRate q.α (ξ r) * (f : Cell → ℝ) (q.clockPoint rc ξ r y) -
          radialConjugationShiftRate q.α (q.v (ξ r)) *
            (ballTimeField q.ε q.Ω f : Cell → ℝ) (q.clockPoint rc ξ r y) +
          q.clockRadial ξ r * (ballEulerField f : Cell → ℝ) (q.clockPoint rc ξ r y)) := by
  have hd := hasDerivAt_joinedRegularAmplitude (α := q.α) (rc := rc) H.remainder_smooth.continuous
    (clock_pos H hr).ne' (H.hasDerivAt r) (H.remainder_eq r hr)
  refine ((hasDerivAt_joinedLinearRadial (clockField H f) r y).unique
    (hd.mul (hasDerivAt_clockPoint H f hr y))).trans ?_
  change joinedRegularAmplitude rc ξ ϱ r * _ * (f : Cell → ℝ) (q.clockPoint rc ξ r y) + _ = _
  ring

/-- Section 5.2: the second radial derivative of the conjugated field, in terms of the derivatives
`h'` and `κ'` of the coefficients `h = k v - √k` and `κ = coth ξ A_b`. -/
theorem radial_radial_clockField (f : Ball) {r h' κ' : ℝ} (hr : 0 < r) (y : Cell)
    (hh : HasDerivAt (fun s => radialConjugationShiftRate q.α (q.v (ξ s))) h' r)
    (hκ : HasDerivAt (q.clockRadial ξ) κ' r) :
    let P := q.clockPoint rc ξ r y
    let l := radialConjugationLogRate q.α (ξ r)
    let h := radialConjugationShiftRate q.α (q.v (ξ r))
    let κ := q.clockRadial ξ r
    let D := ballTimeField q.ε q.Ω
    let E := ballEulerField
    (joinedSmoothRadial (joinedSmoothRadial (clockField H f)) : Outer → ℝ) (r, y) =
      joinedRegularAmplitude rc ξ ϱ r *
        ((l ^ 2 - radialA q.α (q.v (ξ r)) / Real.sinh (ξ r) ^ 2) * (f : Cell → ℝ) P +
          (2 * l * κ + κ') * (E f : Cell → ℝ) P - (2 * l * h + h') * (D f : Cell → ℝ) P +
            κ ^ 2 * (E (E f) : Cell → ℝ) P - 2 * κ * h * (E (D f) : Cell → ℝ) P +
              h ^ 2 * (D (D f) : Cell → ℝ) P) := by
  intro P l h κ D E
  have hd := hasDerivAt_joinedRegularAmplitude (α := q.α) (rc := rc) H.remainder_smooth.continuous
    (clock_pos H hr).ne' (H.hasDerivAt r) (H.remainder_eq r hr)
  have hl := hasDerivAt_radialConjugationLogRate (α := q.α) (H.hasDerivAt r) (clock_pos H hr)
  have h₁ := hd.mul (((hl.mul (hasDerivAt_clockPoint H f hr y)).sub
    (hh.mul (hasDerivAt_clockPoint H (D f) hr y))).add (hκ.mul (hasDerivAt_clockPoint H (E f) hr y)))
  have hnear : (fun s => (joinedSmoothRadial (clockField H f) : Outer → ℝ) (s, y)) =ᶠ[𝓝 r] fun s =>
      joinedRegularAmplitude rc ξ ϱ s *
        (radialConjugationLogRate q.α (ξ s) * (f : Cell → ℝ) (q.clockPoint rc ξ s y) -
          radialConjugationShiftRate q.α (q.v (ξ s)) * (D f : Cell → ℝ) (q.clockPoint rc ξ s y) +
          q.clockRadial ξ s * (E f : Cell → ℝ) (q.clockPoint rc ξ s y)) :=
    (lt_mem_nhds hr).mono fun s hs => radial_clockField H f hs y
  have hcomm : (D (E f) : Cell → ℝ) P = (E (D f) : Cell → ℝ) P :=
    congrArg (fun u : Ball => (u : Cell → ℝ) P) (ballEuler_time f).symm
  have h₂ := (hasDerivAt_joinedLinearRadial (joinedSmoothRadial (clockField H f)) r y).unique
    (h₁.congr_of_eventuallyEq hnear)
  rw [h₂]
  change joinedRegularAmplitude rc ξ ϱ r * l * (l * (f : Cell → ℝ) P - h * (D f : Cell → ℝ) P +
      κ * (E f : Cell → ℝ) P) + joinedRegularAmplitude rc ξ ϱ r *
    (-(radialA q.α (q.v (ξ r)) / Real.sinh (ξ r) ^ 2) * (f : Cell → ℝ) P +
      l * (-h * (D f : Cell → ℝ) P + κ * (E f : Cell → ℝ) P) -
      (h' * (D f : Cell → ℝ) P + h * (-h * (D (D f) : Cell → ℝ) P + κ * (E (D f) : Cell → ℝ) P)) +
      (κ' * (E f : Cell → ℝ) P + κ * (-h * (D (E f) : Cell → ℝ) P + κ * (E (E f) : Cell → ℝ) P))) = _
  rw [hcomm]
  ring

end JoinedParams

end NLW
