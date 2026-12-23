module

public import NLW.Acoustic.SeedTrialOpTransferTame
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Derivatives of a function on the ball in the outer variables

Section 5.1. A function on the ball is read at the point which corresponds to a point of the outer
interval. On the unit sphere its derivatives along `∂_x`, the torus and the scaled rotations are
combinations of its derivatives along the torus and the frame of the ball. The polynomial bounds of
the coefficients are in `seedTrialOpTame_pullMatrix` (`SeedTrialOpPullTame`).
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

variable (q : JoinedParams)

/-- The factor `ε / (2 κ)`. -/
@[expose] noncomputable def seedTrialOpStep : Smooth :=
  joinedSmoothRadialFunction (fun x => q.ε / (2 * q.kappa x))
    (contDiff_const.div (contDiff_const.mul q.contDiff_kappa) fun x =>
      (mul_pos two_pos (q.kappa_pos x)).ne')

/-- The ratio of the radius of the ball coordinates and `J / ε`. -/
@[expose] noncomputable def seedTrialOpUnspin : Smooth :=
  joinedSmoothRadialFunction (fun x => q.radius x / q.S) (q.contDiff_radius.div_const _)

/-- A component of the velocity of the torus. -/
@[expose] noncomputable def seedTrialOpVelocity (i : Fin 2) : ℝ := if i = 0 then q.Ω.1 else q.Ω.2

/-- The coefficients of the derivatives in the outer variables. -/
@[expose] noncomputable def seedTrialOpPullMatrix : Option Letters → Letters → Smooth
  | none, Sum.inl i => (q.ε⁻¹ * seedTrialOpVelocity q i) • q.phaseRate
  | none, Sum.inr i => -(seedTrialOpStep q * seedTrialOpCoord i)
  | some (Sum.inl i), l => if l = Sum.inl i then 1 else 0
  | some (Sum.inr _), Sum.inl _ => 0
  | some (Sum.inr i), Sum.inr l => seedTrialOpUnspin q *
      (if l = i + 1 then seedTrialOpCoord i else if l = i then -seedTrialOpCoord (i + 1) else 0)

private theorem transition_eq_mul (f : Ball) : q.transition f =
    joinedSmoothRadialFunction q.amplitude q.contDiff_amplitude * seedTrialOpPull q f := rfl

/-- The tangential letters commute with the change of variables. -/
private theorem letter_pull (j : Letters) (f : Ball) :
    joinedSmoothLetter q.S j (seedTrialOpPull q f) = seedTrialOpPull q (joinedBallLetter q.S j f) := by
  have h := q.letter_transition j f
  rw [transition_eq_mul, transition_eq_mul, Derivation.leibniz, joinedSmoothLetter_radialFunction,
    smul_zero, add_zero, smul_eq_mul] at h
  refine Subtype.ext <| funext fun z => ?_
  have h₁ := congrArg (fun u : Smooth => (u : Outer → ℝ) z) h
  exact mul_left_cancel₀ (q.amplitude_pos z.1).ne' h₁

/-- The derivative in `x` through the Euler field. -/
private theorem radial_pull (f : Ball) {z : Outer} (hz : z.1 ∈ q.clampInterval) :
    (joinedSmoothRadial (seedTrialOpPull q f) : Outer → ℝ) z =
      (q.phaseRate : Outer → ℝ) z * (ballTimeField q.ε q.Ω f : Cell → ℝ) (q.outerPoint z) +
        -(q.ε / (2 * q.kappa z.1)) * (Real.cosh (q.xi z.1) / Real.sinh (q.xi z.1)) *
          (ballEulerField f : Cell → ℝ) (q.outerPoint z) := by
  have h := q.radial_transition_apply f hz
  rw [transition_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    joinedSmoothRadial_radialFunction] at h
  have ha := (q.hasDerivAt_amplitude hz).deriv
  change q.amplitude z.1 * (joinedSmoothRadial (seedTrialOpPull q f) : Outer → ℝ) z +
      (f : Cell → ℝ) (q.outerPoint z) * deriv q.amplitude z.1 =
    -(q.ε / (2 * q.kappa z.1)) * ((Real.cosh (q.xi z.1) / Real.sinh (q.xi z.1) -
        radialConjugationB q.α) / radialA q.α (q.v (q.xi z.1))) *
          (q.amplitude z.1 * (f : Cell → ℝ) (q.outerPoint z)) +
      (q.phaseRate : Outer → ℝ) z * (q.amplitude z.1 *
        (ballTimeField q.ε q.Ω f : Cell → ℝ) (q.outerPoint z)) +
      -(q.ε / (2 * q.kappa z.1)) * (Real.cosh (q.xi z.1) / Real.sinh (q.xi z.1)) *
        (q.amplitude z.1 * (ballEulerField f : Cell → ℝ) (q.outerPoint z)) at h
  rw [ha] at h
  refine mul_left_cancel₀ (q.amplitude_pos z.1).ne' ?_
  linear_combination h

private theorem sum_two (a b : ℝ) (i : Fin 3) (g : Fin 3 → ℝ) :
    ∑ l, (if l = i + 1 then a else if l = i then -b else 0) * g l = a * g (i + 1) - b * g i := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

private theorem coe_sum {ι : Type*} (s : Finset ι) (u : ι → Smooth) (z : Outer) :
    ((∑ i ∈ s, u i : Smooth) : Outer → ℝ) z = ∑ i ∈ s, (u i : Outer → ℝ) z := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]

/-- Section 5.1: on the unit sphere the derivatives in the outer variables are combinations of the
derivatives along the torus and the frame of the ball. -/
theorem seedTrialOp_letter_pull (j : Option Letters) (f : Ball) {z : Outer}
    (hz : z.1 ∈ q.clampInterval) (hy : ‖z.2.2‖ = 1) :
    (joinedLinearOrderLetter q.S j (seedTrialOpPull q f) : Outer → ℝ) z =
      ((∑ l, seedTrialOpPullMatrix q j l * seedTrialOpPull q (joinedLinearBallLetter l f) : Smooth) :
        Outer → ℝ) z := by
  rw [coe_sum, Fintype.sum_sum_type]
  have hE : (ballEulerField f : Cell → ℝ) (q.outerPoint z) = ∑ i, q.radius z.1 * z.2.2 i /
      Real.cosh (q.xi z.1) * (joinedLinearFrame i f : Cell → ℝ) (q.outerPoint z) := by
    have h := congrArg (fun u : Ball => (u : Cell → ℝ) (q.outerPoint z)) (ballEulerField_eq_frame f)
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at h
    refine h.trans (sum_congr rfl fun i _ => ?_)
    have hT : joinedHyperboloidTime (q.outerPoint z).2 = Real.cosh (q.xi z.1) := by
      have h₁ : (q.outerPoint z).2 = q.radius z.1 • z.2.2 := rfl
      have h₂ : 1 + q.radius z.1 ^ 2 = Real.cosh (q.xi z.1) ^ 2 := by
        rw [JoinedParams.radius, Real.cosh_sq]
        ring
      rw [joinedHyperboloidTime, h₁, norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs, h₂]
      exact Real.sqrt_sq (Real.cosh_pos _).le
    change q.radius z.1 * z.2.2 i / joinedHyperboloidTime (q.outerPoint z).2 *
      (joinedLinearFrame i f : Cell → ℝ) (q.outerPoint z) = _
    rw [hT]
  match j with
  | none =>
    refine (radial_pull q f hz).trans ?_
    have hD := congrArg (fun u : Ball => (u : Cell → ℝ) (q.outerPoint z))
      (ballTimeField_eq_letters q.ε q.Ω f)
    change (ballTimeField q.ε q.Ω f : Cell → ℝ) (q.outerPoint z) =
      q.ε⁻¹ * q.Ω.1 * (joinedLinearBallLetter (Sum.inl 0) f : Cell → ℝ) (q.outerPoint z) +
        q.ε⁻¹ * q.Ω.2 * (joinedLinearBallLetter (Sum.inl 1) f : Cell → ℝ) (q.outerPoint z) at hD
    rw [hD, hE, Fin.sum_univ_two, mul_sum]
    refine congrArg₂ _ ?_ (sum_congr rfl fun i _ => ?_)
    · change _ = q.ε⁻¹ * q.Ω.1 * (q.phaseRate : Outer → ℝ) z *
          (joinedLinearBallLetter (Sum.inl 0) f : Cell → ℝ) (q.outerPoint z) +
        q.ε⁻¹ * q.Ω.2 * (q.phaseRate : Outer → ℝ) z *
          (joinedLinearBallLetter (Sum.inl 1) f : Cell → ℝ) (q.outerPoint z)
      ring
    · change _ = -(q.ε / (2 * q.kappa z.1) * z.2.2 i) *
        (joinedLinearFrame i f : Cell → ℝ) (q.outerPoint z)
      have h₁ := (q.radius_pos z.1).ne'
      have h₂ := (Real.cosh_pos (q.xi z.1)).ne'
      have h₃ := (q.kappa_pos z.1).ne'
      have h₄ : Real.sinh (q.xi z.1) = q.radius z.1 := rfl
      rw [h₄]
      field_simp
  | some (Sum.inl i) =>
    refine (congrArg (fun u : Smooth => (u : Outer → ℝ) z) (letter_pull q (Sum.inl i) f)).trans ?_
    have h₀ (l : Fin 3) : (seedTrialOpPullMatrix q (some (Sum.inl i)) (Sum.inr l) *
        seedTrialOpPull q (joinedLinearBallLetter (Sum.inr l) f) : Smooth) = 0 := by
      rw [seedTrialOpPullMatrix, ite_eq_right (by simp), zero_mul]
    have h₁ : ∑ l, ((seedTrialOpPullMatrix q (some (Sum.inl i)) (Sum.inr l) *
        seedTrialOpPull q (joinedLinearBallLetter (Sum.inr l) f) : Smooth) : Outer → ℝ) z = 0 :=
      sum_eq_zero fun l _ => by
        rw [h₀]
        rfl
    rw [h₁, add_zero, sum_eq_single i]
    · rw [seedTrialOpPullMatrix, ite_eq_left rfl, one_mul]
      rfl
    · intro l _ hl
      rw [seedTrialOpPullMatrix, ite_eq_right (by simpa using hl), zero_mul]
      rfl
    · exact fun h => (h (Finset.mem_univ i)).elim
  | some (Sum.inr i) =>
    refine (congrArg (fun u : Smooth => (u : Outer → ℝ) z) (letter_pull q (Sum.inr i) f)).trans ?_
    have h₁ : ∑ l, ((seedTrialOpPullMatrix q (some (Sum.inr i)) (Sum.inl l) *
        seedTrialOpPull q (joinedLinearBallLetter (Sum.inl l) f) : Smooth) : Outer → ℝ) z = 0 :=
      sum_eq_zero fun l _ => by
        rw [seedTrialOpPullMatrix, zero_mul]
        rfl
    have h₂ (l : Fin 3) : (seedTrialOpPullMatrix q (some (Sum.inr i)) (Sum.inr l) : Outer → ℝ) z =
        q.radius z.1 / q.S *
          (if l = i + 1 then z.2.2 i else if l = i then -z.2.2 (i + 1) else 0) := by
      rw [seedTrialOpPullMatrix]
      split_ifs <;> rfl
    have h₃ : ∑ l, ((seedTrialOpPullMatrix q (some (Sum.inr i)) (Sum.inr l) *
        seedTrialOpPull q (joinedLinearBallLetter (Sum.inr l) f) : Smooth) : Outer → ℝ) z =
        q.radius z.1 / q.S * (z.2.2 i * (joinedLinearFrame (i + 1) f : Cell → ℝ) (q.outerPoint z) -
          z.2.2 (i + 1) * (joinedLinearFrame i f : Cell → ℝ) (q.outerPoint z)) := by
      rw [← sum_two _ _ i fun l => (joinedLinearFrame l f : Cell → ℝ) (q.outerPoint z), mul_sum]
      refine sum_congr rfl fun l _ => ?_
      change (seedTrialOpPullMatrix q (some (Sum.inr i)) (Sum.inr l) : Outer → ℝ) z *
        (joinedLinearFrame l f : Cell → ℝ) (q.outerPoint z) = _
      rw [h₂, mul_assoc]
    rw [h₁, zero_add, h₃]
    have h₄ := congrArg (fun u : Ball => (u : Cell → ℝ) (q.outerPoint z))
      (joinedBallLetter_rotation_eq q.S i f)
    rw [ballConstantField_eq_frame, ballConstantField_eq_frame] at h₄
    refine h₄.trans ?_
    change q.S⁻¹ * (q.radius z.1 * z.2.2 i * ((joinedLinearFrame (i + 1) f : Cell → ℝ) _ -
        q.radius z.1 * z.2.2 (i + 1) / (1 + joinedHyperboloidTime (q.outerPoint z).2) *
          (ballEulerField f : Cell → ℝ) (q.outerPoint z)) -
      q.radius z.1 * z.2.2 (i + 1) * ((joinedLinearFrame i f : Cell → ℝ) _ -
        q.radius z.1 * z.2.2 i / (1 + joinedHyperboloidTime (q.outerPoint z).2) *
          (ballEulerField f : Cell → ℝ) (q.outerPoint z))) = _
    ring

end NLW
