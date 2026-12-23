module

public import NLW.Acoustic.SeedTrialOpSphere
public import NLW.Radial.JoinedLinearDefsTransition
import all NLW.Radial.JoinedRegularizationCompact
import all NLW.Radial.BallEllipticFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The fields of the ball in the outer representation

Section 5.1, (5.2), and Section 5.2, (5.14). Near the interface a field `f` on the ball has the
outer representation `F = d_b f`, read at the shifted torus variable. On the unit sphere the
representation of a derivative of `f` along the frame of the ball is an operator of order one in
`∂_x`, `∂_Ω` and the scaled rotations applied to `F`. This module gives its coefficients. Two such
operators are composed in `seedTrialOpTransferField_comp` (`SeedTrialOpTransferOperator`).
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

/-- A coordinate of the sphere variable. -/
@[expose] noncomputable def seedTrialOpCoord (i : Fin 3) : Smooth :=
  ⟨fun z => z.2.2 i, mem_joinedSmoothAlgebra
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd.comp contDiff_snd))⟩

variable (q : JoinedParams)

theorem contDiff_seedTrialOpHeight : ContDiff ℝ ∞ fun x => -(2 * q.kappa x / q.ε) :=
  ((contDiff_const.mul q.contDiff_kappa).div_const _).neg

theorem contDiff_seedTrialOpSpin : ContDiff ℝ ∞ fun x => q.S / q.radius x :=
  contDiff_const.div q.contDiff_radius fun x => (q.radius_pos x).ne'

/-- The factor `-2 κ / ε`, the derivative of `x` in the hyperbolic radius. -/
@[expose] noncomputable def seedTrialOpHeight : Smooth :=
  joinedSmoothRadialFunction _ (contDiff_seedTrialOpHeight q)

/-- The ratio of the radius `J / ε` and the radius of the ball coordinates. -/
@[expose] noncomputable def seedTrialOpSpin : Smooth :=
  joinedSmoothRadialFunction _ (contDiff_seedTrialOpSpin q)

/-- The coefficients of first order of a field of the ball in the outer representation. -/
@[expose] noncomputable def seedTrialOpTransfer₁ : Option (Fin 3) → Frame → Smooth
  | none, none => 0
  | none, some none => q.ε⁻¹ • 1
  | none, some (some _) => 0
  | some j, none => seedTrialOpCoord j * seedTrialOpHeight q
  | some j, some none => -(q.ε⁻¹ • (seedTrialOpCoord j * (seedTrialOpHeight q * q.phaseRate)))
  | some j, some (some i) => seedTrialOpSpin q *
      (if i = j + 2 then seedTrialOpCoord (j + 2) else if i = j then -seedTrialOpCoord (j + 1) else 0)

/-- The coefficients of order zero of a field of the ball in the outer representation. -/
@[expose] noncomputable def seedTrialOpTransfer₀ : Option (Fin 3) → Smooth
  | none => 0
  | some j => -(seedTrialOpCoord j * (seedTrialOpHeight q * q.amplitudeRate))

/-- A field of the ball in the outer representation. -/
@[expose] noncomputable def seedTrialOpTransferField (k : Option (Fin 3)) (F : Smooth) : Smooth :=
  ∑ n, seedTrialOpTransfer₁ q k n * q.outerField n F + seedTrialOpTransfer₀ q k * F

section First

private theorem add_two_add_one (j : Fin 3) : j + 2 + 1 = j := by fin_cases j <;> rfl

private theorem add_two_ne (j : Fin 3) : j ≠ j + 2 := by fin_cases j <;> decide

private theorem sum_three (j : Fin 3) (f : Fin 3 → ℝ) : ∑ i, f i = f j + f (j + 1) + f (j + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    ring
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    ring

/-- The time derivative of the ball is `ε⁻¹ ∂_Ω`. -/
theorem transition_ballTimeField (f : Ball) :
    q.transition (ballTimeField q.ε q.Ω f) = q.ε⁻¹ • q.outerField (some none) (q.transition f) := by
  have h (i : Fin 2) : joinedSmoothLetter q.S (Sum.inl i) (q.transition f) =
      q.transition (joinedLinearBallLetter (Sum.inl i) f) := q.letter_transition (Sum.inl i) f
  change _ = q.ε⁻¹ • (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) (q.transition f) +
    q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) (q.transition f))
  rw [ballTimeField_eq_letters, map_add, map_smul, map_smul, h, h, smul_add, smul_smul, smul_smul]

/-- The algebra of the frame at a point of the unit sphere. -/
private theorem frame_identity {r T a b c u v w : ℝ} (hr : r ≠ 0) (hT : 1 + T ≠ 0)
    (hrT : T ^ 2 = 1 + r ^ 2) (hy : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    u + r * a / (1 + T) * (r * a * u + r * b * v + r * c * w) =
      a * (T / r * (r * a * u + r * b * v + r * c * w)) +
        1 / r * (c * (r * c * u - r * a * w) - b * (r * a * v - r * b * u)) := by
  have h₁ : r * a / (1 + T) * r = a * (T - 1) := by
    rw [div_mul_eq_mul_div, div_eq_iff hT]
    linear_combination (-a) * hrT
  have h₂ : u + r * a / (1 + T) * (r * a * u + r * b * v + r * c * w) =
      u + r * a / (1 + T) * r * (a * u + b * v + c * w) := by ring
  rw [h₂, h₁]
  field_simp
  linear_combination (-u) * hy

/-- The value of a field of the ball in the outer representation. -/
theorem seedTrialOpTransferField_apply (k : Option (Fin 3)) (F : Smooth) (z : Outer) :
    (seedTrialOpTransferField q k F : Outer → ℝ) z =
      ∑ n, (seedTrialOpTransfer₁ q k n : Outer → ℝ) z * (q.outerField n F : Outer → ℝ) z +
        (seedTrialOpTransfer₀ q k : Outer → ℝ) z * (F : Outer → ℝ) z := by
  change ((∑ n, seedTrialOpTransfer₁ q k n * q.outerField n F : Smooth) : Outer → ℝ) z + _ = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

private theorem spin_apply (i j : Fin 3) (z : Outer) :
    (seedTrialOpTransfer₁ q (some j) (some (some i)) : Outer → ℝ) z =
      q.S / q.radius z.1 * (if i = j + 2 then z.2.2 (j + 2) else if i = j then -z.2.2 (j + 1) else 0) := by
  rw [seedTrialOpTransfer₁]
  split_ifs <;> rfl

private theorem sum_spin (j : Fin 3) (a b : ℝ) (g : Fin 3 → ℝ) :
    ∑ i, (if i = j + 2 then a else if i = j then -b else 0) * g i = a * g (j + 2) - b * g j := by
  rw [sum_three j]
  have h₁ : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  have h₂ : j + 1 ≠ j := by fin_cases j <;> decide
  rw [ite_eq_right (add_two_ne j), ite_eq_left rfl, ite_eq_right h₁, ite_eq_right h₂,
    ite_eq_left rfl]
  ring

/-- Section 5.1, (5.2), and Section 5.2, (5.14): on the unit sphere a derivative along the frame of
the ball is an operator of order one in the outer representation. -/
theorem transition_ballField (k : Option (Fin 3)) (f : Ball) {z : Outer}
    (hz : z.1 ∈ q.clampInterval) (hy : ‖z.2.2‖ = 1) :
    (q.transition (q.ballField k f) : Outer → ℝ) z =
      (seedTrialOpTransferField q k (q.transition f) : Outer → ℝ) z := by
  have ht := congrArg (fun u : Smooth => (u : Outer → ℝ) z) (transition_ballTimeField q f)
  change (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) z =
    q.ε⁻¹ * (q.outerField (some none) (q.transition f) : Outer → ℝ) z at ht
  rw [seedTrialOpTransferField_apply]
  match k with
  | none =>
    refine ht.trans ?_
    rw [Fintype.sum_option, Fintype.sum_option]
    change _ = 0 * _ + (q.ε⁻¹ * 1 * _ + ∑ i, 0 * _) + 0 * _
    simp only [zero_mul, sum_const_zero, add_zero, zero_add, mul_one]
  | some j =>
    have h₁ := q.radial_transition_apply f hz
    change (joinedSmoothRadial (q.transition f) : Outer → ℝ) z =
      (q.amplitudeRate : Outer → ℝ) z * (q.transition f : Outer → ℝ) z +
        (q.phaseRate : Outer → ℝ) z * (q.transition (ballTimeField q.ε q.Ω f) : Outer → ℝ) z +
          -(q.ε / (2 * q.kappa z.1)) * (Real.cosh (q.xi z.1) / Real.sinh (q.xi z.1)) *
            (q.amplitude z.1 * (ballEulerField f : Cell → ℝ) (q.outerPoint z)) at h₁
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [spin_apply, mul_assoc]
    rw [← mul_sum, sum_spin]
    change _ = z.2.2 j * -(2 * q.kappa z.1 / q.ε) *
        (joinedSmoothRadial (q.transition f) : Outer → ℝ) z +
      (-(q.ε⁻¹ * (z.2.2 j * (-(2 * q.kappa z.1 / q.ε) * (q.phaseRate : Outer → ℝ) z))) *
          (q.outerField (some none) (q.transition f) : Outer → ℝ) z +
        q.S / q.radius z.1 *
          (z.2.2 (j + 2) * (joinedSmoothLetter q.S (Sum.inr (j + 2)) (q.transition f) : Outer → ℝ) z -
            z.2.2 (j + 1) * (joinedSmoothLetter q.S (Sum.inr j) (q.transition f) : Outer → ℝ) z)) +
      -(z.2.2 j * (-(2 * q.kappa z.1 / q.ε) * (q.amplitudeRate : Outer → ℝ) z)) *
        (q.transition f : Outer → ℝ) z
    set r := q.radius z.1 with hr
    set T := Real.cosh (q.xi z.1) with hT
    have hr₀ : r ≠ 0 := (q.radius_pos z.1).ne'
    have hrT : T ^ 2 = 1 + r ^ 2 := by
      rw [hT, hr, JoinedParams.radius, Real.cosh_sq]
      ring
    have hT₁ : 1 ≤ T := Real.one_le_cosh _
    have hyy : z.2.2 j ^ 2 + z.2.2 (j + 1) ^ 2 + z.2.2 (j + 2) ^ 2 = 1 := by
      rw [← sum_three j fun i => z.2.2 i ^ 2, ← EuclideanSpace.real_norm_sq_eq, hy, one_pow]
    set Y := q.outerPoint z with hY
    have hYr : Y.2 = r • z.2.2 := rfl
    have hYT : joinedHyperboloidTime Y.2 = T := by
      rw [joinedHyperboloidTime, hYr, norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs, ← hrT]
      exact Real.sqrt_sq (by linarith)
    let c : Fin 3 → ℝ := fun i => (ballConstantField (ballFrame i) f : Cell → ℝ) Y
    have hE : (ballEulerField f : Cell → ℝ) Y = r * z.2.2 j * c j + r * z.2.2 (j + 1) * c (j + 1) +
        r * z.2.2 (j + 2) * c (j + 2) := by
      have h := congrArg (fun u : Ball => (u : Cell → ℝ) Y) (ballEulerField_eq_constant f)
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at h
      exact h.trans (sum_three j fun i => Y.2 i * c i)
    have hX (i : Fin 3) : (joinedSmoothLetter q.S (Sum.inr i) (q.transition f) : Outer → ℝ) z =
        q.amplitude z.1 * (q.S⁻¹ * (r * z.2.2 i * c (i + 1) - r * z.2.2 (i + 1) * c i)) := by
      rw [q.letter_transition, joinedBallLetter_rotation_eq]
      rfl
    have hF : (q.transition (q.ballField (some j) f) : Outer → ℝ) z = q.amplitude z.1 *
        (c j + r * z.2.2 j / (1 + T) * (ballEulerField f : Cell → ℝ) Y) := by
      rw [← hYT]
      rfl
    have hid := frame_identity (u := c j) (v := c (j + 1)) (w := c (j + 2)) hr₀
      (by linarith : 1 + T ≠ 0) hrT hyy
    rw [← hE] at hid
    rw [hF, hid, h₁, ht, hX, hX, add_two_add_one]
    have h₂ := (q.kappa_pos z.1).ne'
    have h₃ := q.eps_pos.ne'
    have h₄ := q.S_pos.ne'
    have h₅ : Real.sinh (q.xi z.1) = r := rfl
    rw [h₅]
    field_simp
    ring

end First

end NLW
