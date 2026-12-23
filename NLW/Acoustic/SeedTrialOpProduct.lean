module

public import NLW.Radial.JoinedLinearDefsWave
public import NLW.Radial.JoinedLinearDefsOperator
public import NLW.Radial.JoinedLinearOrderPoint
import NLW.Radial.JoinedLinearDefsBallField
import NLW.Radial.JoinedLinearDefsOuterField
import NLW.Radial.JoinedLinearDefsPeriodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds of a second-order operator with bounded coefficients

Sections 5.1 and 6.1. At a point at which the derivatives of order at most `k` of the coefficients
of a small operator are at most `A`, the derivatives of order at most `k` of its value on a function
are at most `C ε ^ (-6) A` times the derivatives of order at most `k + 2` of the function. The
constant depends only on `k`.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

section Abstract

variable {A I J : Type*} [CommRing A] [Algebra ℝ A] [Fintype I] [Fintype J] {p : Seminorm ℝ A}
  {D : I → Derivation ℝ A A} {V : J → Derivation ℝ A A} {M : ℝ}

/-- The value of a second-order operator in fields which are bounded by the letters. -/
private theorem operator_le (hp : ∀ a b, p (a * b) ≤ p a * p b) (hM : 1 ≤ M)
    (hV : ∀ k n f, smallJet p D n (V k f) ≤ M * smallJet p D (n + 1) f) (k : ℕ) {a₂ : J → J → A}
    {a₁ : J → A} {a₀ : A} {Λ : ℝ} (h₂ : ∀ i j, smallJet p D k (a₂ i j) ≤ Λ)
    (h₁ : ∀ i, smallJet p D k (a₁ i) ≤ Λ) (h₀ : smallJet p D k a₀ ≤ Λ) (f : A) :
    smallJet p D k (∑ i, ∑ j, a₂ i j * V i (V j f) + ∑ i, a₁ i * V i f + a₀ * f) ≤
      (1 + 2 * Fintype.card I) ^ k * (Fintype.card J + 1) ^ 2 * M ^ 2 * (Λ * smallJet p D (k + 2) f) := by
  set N : ℝ := (1 + 2 * Fintype.card I) ^ k with hN
  set X : ℝ := smallJet p D (k + 2) f with hX
  have hN₀ : 0 ≤ N := by positivity
  have hX₀ : 0 ≤ X := smallJet_nonneg _ _ _ _
  have hΛ : 0 ≤ Λ := (smallJet_nonneg _ _ _ _).trans h₀
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hM₂ : M ≤ M ^ 2 := le_self_pow₀ hM two_ne_zero
  have hmul {a g : A} (ha : smallJet p D k a ≤ Λ) (hg : smallJet p D k g ≤ M ^ 2 * X) :
      smallJet p D k (a * g) ≤ N * (Λ * (M ^ 2 * X)) :=
    (smallJet_mul_le_of_bound hp ha g).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hΛ) hN₀)
  have hf₀ : smallJet p D k f ≤ M ^ 2 * X := (smallJet_mono p D (by omega) f).trans
    (le_mul_of_one_le_left hX₀ (hM.trans hM₂))
  have hf₁ (i : J) : smallJet p D k (V i f) ≤ M ^ 2 * X := (hV i k f).trans
    (mul_le_mul hM₂ (smallJet_mono p D (by omega) f) (smallJet_nonneg _ _ _ _) (sq_nonneg M))
  have hf₂ (i j : J) : smallJet p D k (V i (V j f)) ≤ M ^ 2 * X :=
    (hV i k _).trans ((mul_le_mul_of_nonneg_left (hV j (k + 1) f) hM₀).trans_eq (by ring))
  have hs₂ : smallJet p D k (∑ i, ∑ j, a₂ i j * V i (V j f)) ≤
      ∑ _i : J, ∑ _j : J, N * (Λ * (M ^ 2 * X)) :=
    (smallJet_sum_le p D _ k _).trans (sum_le_sum fun i _ => (smallJet_sum_le p D _ k _).trans
      (sum_le_sum fun j _ => hmul (h₂ i j) (hf₂ i j)))
  have hs₁ : smallJet p D k (∑ i, a₁ i * V i f) ≤ ∑ _i : J, N * (Λ * (M ^ 2 * X)) :=
    (smallJet_sum_le p D _ k _).trans (sum_le_sum fun i _ => hmul (h₁ i) (hf₁ i))
  have hs₀ := hmul h₀ hf₀
  have h := (smallJet_add_le p D k (∑ i, ∑ j, a₂ i j * V i (V j f) + ∑ i, a₁ i * V i f) (a₀ * f)).trans
    (add_le_add ((smallJet_add_le p D k _ _).trans (add_le_add hs₂ hs₁)) hs₀)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  refine h.trans ?_
  have hc : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have hP : 0 ≤ N * (Λ * (M ^ 2 * X)) := by positivity
  nlinarith only [mul_nonneg hc hP]

end Abstract

variable (q : JoinedParams)

/-- The clock factor is bounded by a power of `ε⁻¹`. -/
private theorem abs_omega_le (hΩ : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹) (hε : 2 ≤ q.ε⁻¹) :
    1 + |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ ^ 2 ∧ 1 + q.ε⁻¹ * (|q.Ω.1| + |q.Ω.2|) ≤ q.ε⁻¹ ^ 3 := by
  have h₀ : 0 ≤ q.ε⁻¹ := by linarith
  have h := mul_le_mul_of_nonneg_left hΩ h₀
  constructor
  · nlinarith only [hΩ, hε]
  · nlinarith only [h, hε, sq_nonneg q.ε⁻¹]

private theorem outerField_le (hΩ : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹) (hε : 2 ≤ q.ε⁻¹) (w : Outer) (k : Frame)
    (n : ℕ) (f : Smooth) : q.orderJet w n (q.outerField k f) ≤ q.ε⁻¹ ^ 3 * q.orderJet w (n + 1) f := by
  have hX : 0 ≤ q.orderJet w (n + 1) f := smallJet_nonneg _ _ _ _
  have h₁ : 1 ≤ q.ε⁻¹ ^ 3 := one_le_pow₀ (by linarith)
  have hletter (j : Option Letters) : q.orderJet w n (joinedLinearOrderLetter q.S j f) ≤
      q.orderJet w (n + 1) f := smallJet_field_le _ _ n j f
  rcases k with - | - | i
  · exact (hletter none).trans (le_mul_of_one_le_left hX h₁)
  · have h : q.outerField (some none) f = q.Ω.1 • joinedLinearOrderLetter q.S (some (Sum.inl 0)) f +
        q.Ω.2 • joinedLinearOrderLetter q.S (some (Sum.inl 1)) f := rfl
    rw [h]
    refine (smallJet_add_le _ _ n _ _).trans ?_
    rw [smallJet_smul, smallJet_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hletter _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hletter _) (abs_nonneg _))).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hX
    have h₂ : q.ε⁻¹ ^ 2 ≤ q.ε⁻¹ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [(abs_omega_le q hΩ hε).1]
  · exact (hletter (some (Sum.inr i))).trans (le_mul_of_one_le_left hX h₁)

private theorem ballField_le (hΩ : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹) (hε : 2 ≤ q.ε⁻¹) (y : Cell)
    (k : Option (Fin 3)) (n : ℕ) (f : Ball) :
    smallJet (joinedLinearPoint y) joinedLinearBallLetter n (q.ballField k f) ≤
      q.ε⁻¹ ^ 3 * smallJet (joinedLinearPoint y) joinedLinearBallLetter (n + 1) f := by
  have hX : 0 ≤ smallJet (joinedLinearPoint y) joinedLinearBallLetter (n + 1) f := smallJet_nonneg _ _ _ _
  have h₁ : 1 ≤ q.ε⁻¹ ^ 3 := one_le_pow₀ (by linarith)
  have hletter (j : Letters) : smallJet (joinedLinearPoint y) joinedLinearBallLetter n
      (joinedLinearBallLetter j f) ≤ smallJet (joinedLinearPoint y) joinedLinearBallLetter (n + 1) f :=
    smallJet_field_le _ _ n j f
  rcases k with - | i
  · have h : q.ballField none f = ballTimeField q.ε q.Ω f := rfl
    rw [h, ballTimeField_eq_letters]
    refine (smallJet_add_le _ _ n _ _).trans ?_
    rw [smallJet_smul, smallJet_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hletter _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hletter _) (abs_nonneg _))).trans ?_
    rw [← add_mul, abs_mul, abs_mul, ← mul_add, abs_of_nonneg (inv_nonneg.2 q.eps_pos.le)]
    refine mul_le_mul_of_nonneg_right ?_ hX
    linarith [(abs_omega_le q hΩ hε).2]
  · exact (hletter (Sum.inr i)).trans (le_mul_of_one_le_left hX h₁)

/-- The value of the outer part of a small operator at a point where the coefficients are bounded. -/
theorem exists_orderJet_smallOuter_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams),
    |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ → 2 ≤ q.ε⁻¹ → ∀ (E : JoinedSmallOperator) (w : Outer) {A : ℝ},
      E.OuterForall (fun e => q.orderJet w k e ≤ A) → ∀ F : Smooth,
        q.orderJet w k (q.smallOuter E F) ≤ C * q.ε⁻¹ ^ 6 * (A * q.orderJet w (k + 2) F) := by
  refine ⟨(1 + 2 * Fintype.card (Option Letters)) ^ k * (Fintype.card Frame + 1) ^ 2, by positivity,
    fun q hΩ hε E w A hE F => ?_⟩
  rw [q.smallOuter_apply]
  refine (operator_le (joinedLinearPoint_mul_le w) (M := q.ε⁻¹ ^ 3) (one_le_pow₀ (by linarith))
    (fun j n f => outerField_le q hΩ hε w j n f) k (fun i j => hE.1 i j) (fun i => hE.2.1 i) hE.2.2
      F).trans_eq ?_
  rw [← pow_mul]

/-- The value of the part of a small operator on the ball at a point where the coefficients are
bounded. -/
theorem exists_ballJet_smallBall_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams),
    |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ → 2 ≤ q.ε⁻¹ → ∀ (E : JoinedSmallOperator) (y : Cell) {A : ℝ},
      E.BallForall (fun e => smallJet (joinedLinearPoint y) joinedLinearBallLetter k e ≤ A) →
        ∀ f : Ball, smallJet (joinedLinearPoint y) joinedLinearBallLetter k (q.smallBall E f) ≤
          C * q.ε⁻¹ ^ 6 * (A * smallJet (joinedLinearPoint y) joinedLinearBallLetter (k + 2) f) := by
  refine ⟨(1 + 2 * Fintype.card Letters) ^ k * (Fintype.card (Option (Fin 3)) + 1) ^ 2, by positivity,
    fun q hΩ hε E y A hE f => ?_⟩
  rw [q.smallBall_apply]
  refine (operator_le (joinedLinearPoint_mul_le y) (M := q.ε⁻¹ ^ 3) (one_le_pow₀ (by linarith))
    (fun j n f => ballField_le q hΩ hε y j n f) k (fun i j => hE.1 i j) (fun i => hE.2.1 i) hE.2.2
      f).trans_eq ?_
  rw [← pow_mul]

end NLW
