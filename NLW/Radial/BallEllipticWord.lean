module

public import NLW.Radial.BallEllipticMeasure

import all NLW.Radial.BallEllipticFields
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Commuting letters on the ball

Section 5.5, (5.42) for `l = 0`. The operator `L_b` commutes with a finite set of derivations `Y_j`,
and `∂_τ` is a linear combination of them. There are two choices. One consists of the two torus
derivatives and the scaled rotations, the other of the single time derivative `Ω · ∂_Θ` and the
scaled rotations. In the second one only the derivative `∂_τ` in the torus variables occurs.
-/

public section

open Finset MeasureTheory
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

variable {J : Type*}

/-- The word `Y^b` of derivations in the ball. -/
@[expose] noncomputable def ballFieldWord (Y : J → Derivation ℝ Ball Ball) : List J → Ball →ₗ[ℝ] Ball
  | [] => LinearMap.id
  | j :: b => (Y j).toLinearMap ∘ₗ ballFieldWord Y b

/-- The sum of a functional over the words of length `k`. -/
@[expose] noncomputable def ballWordSum [Fintype J] (Y : J → Derivation ℝ Ball Ball) (Φ : Ball → ℝ≥0∞)
    (k : ℕ) (f : Ball) : ℝ≥0∞ :=
  ∑ b : Fin k → J, Φ (ballFieldWord Y (List.ofFn b) f)

/-- The derivations `Y_j` commute with the operator `L`, and `D` is a linear combination of
them whose coefficients have square sum at most `A`. -/
structure IsBallLetterSystem [Fintype J] (L : Ball →ₗ[ℝ] Ball) (D : Derivation ℝ Ball Ball)
    (Y : J → Derivation ℝ Ball Ball) (c : J → ℝ) (A : ℝ) : Prop where
  comm : ∀ j f, Y j (L f) = L (Y j f)
  time : ∀ f, D f = ∑ j, c j • Y j f
  coeff : ∑ j, c j ^ 2 ≤ A

section Words

variable [Fintype J] (Y : J → Derivation ℝ Ball Ball)

theorem ballWordSum_zero (Φ : Ball → ℝ≥0∞) (f : Ball) : ballWordSum Y Φ 0 f = Φ f := by
  simp [ballWordSum, ballFieldWord]

theorem ballWordSum_succ (Φ : Ball → ℝ≥0∞) (k : ℕ) (f : Ball) :
    ballWordSum Y Φ (k + 1) f = ∑ j, ballWordSum Y (fun u => Φ (Y j u)) k f := by
  unfold ballWordSum
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => J).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  have h : List.ofFn (Fin.cons j b : Fin (k + 1) → J) = j :: List.ofFn b := by
    simp [List.ofFn_succ]
  change Φ (ballFieldWord Y (List.ofFn (Fin.cons j b : Fin (k + 1) → J)) f) = _
  rw [h]
  rfl

theorem ballWordSum_mono {Φ Ψ : Ball → ℝ≥0∞} (h : ∀ u, Φ u ≤ Ψ u) (k : ℕ) (f : Ball) :
    ballWordSum Y Φ k f ≤ ballWordSum Y Ψ k f := Finset.sum_le_sum fun _ _ => h _

theorem ballWordSum_const_mul (a : ℝ≥0∞) (Φ : Ball → ℝ≥0∞) (k : ℕ) (f : Ball) :
    ballWordSum Y (fun u => a * Φ u) k f = a * ballWordSum Y Φ k f := by
  unfold ballWordSum
  rw [Finset.mul_sum]

theorem ballWordSum_sum {ι : Type*} (s : Finset ι) (Φ : ι → Ball → ℝ≥0∞) (k : ℕ) (f : Ball) :
    ballWordSum Y (fun u => ∑ i ∈ s, Φ i u) k f = ∑ i ∈ s, ballWordSum Y (Φ i) k f := by
  unfold ballWordSum
  rw [Finset.sum_comm]

/-- Words of length `n` applied to words of length `k`. -/
theorem ballWordSum_ballWordSum (n k : ℕ) (Φ : Ball → ℝ≥0∞) (f : Ball) :
    ballWordSum Y (ballWordSum Y Φ n) k f = ballWordSum Y Φ (n + k) f := by
  induction n generalizing Φ with
  | zero =>
    rw [zero_add]
    exact congrArg (fun Ψ => ballWordSum Y Ψ k f) (funext fun u => ballWordSum_zero Y Φ u)
  | succ n ih =>
    rw [Nat.succ_add, ballWordSum_succ]
    rw [show ballWordSum Y Φ (n + 1) = fun u => ∑ j, ballWordSum Y (fun u => Φ (Y j u)) n u from
      funext fun u => ballWordSum_succ Y Φ n u, ballWordSum_sum]
    exact Finset.sum_congr rfl fun j _ => ih _

omit [Fintype J] in
/-- A word commutes with an operator that commutes with the letters. -/
theorem ballFieldWord_comm {L : Ball →ₗ[ℝ] Ball} (h : ∀ j f, Y j (L f) = L (Y j f)) (b : List J)
    (f : Ball) : ballFieldWord Y b (L f) = L (ballFieldWord Y b f) := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    change Y j (ballFieldWord Y b (L f)) = L (Y j (ballFieldWord Y b f))
    rw [ih, h]

end Words

namespace IsBallLetterSystem

variable [Fintype J] {L : Ball →ₗ[ℝ] Ball} {D : Derivation ℝ Ball Ball}
  {Y : J → Derivation ℝ Ball Ball} {c : J → ℝ} {A : ℝ}

theorem time_comm (h : IsBallLetterSystem L D Y c A) (f : Ball) : D (L f) = L (D f) := by
  rw [h.time, h.time, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h.comm, map_smul]

theorem iterate_comm (h : IsBallLetterSystem L D Y c A) (n : ℕ) (f : Ball) :
    D^[n] (L f) = L (D^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h.time_comm]

/-- A power of `D` is bounded by the words of the same length for every functional
that is subadditive in the sense of square sums. -/
theorem iterate_le (h : IsBallLetterSystem L D Y c A) {Φ : Ball → ℝ≥0∞}
    (hΦ : ∀ (u : J → Ball), Φ (∑ j, c j • u j) ≤ ENNReal.ofReal A * ∑ j, Φ (u j)) (n : ℕ) (f : Ball) :
    Φ (D^[n] f) ≤ ENNReal.ofReal A ^ n * ballWordSum Y Φ n f := by
  induction n generalizing Φ with
  | zero => simp [ballWordSum_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', h.time, ballWordSum_succ]
    refine (hΦ _).trans ?_
    rw [pow_succ', mul_assoc, Finset.mul_sum (s := univ) (a := ENNReal.ofReal A ^ n)]
    refine mul_le_mul_right (Finset.sum_le_sum fun j _ => ih (Φ := fun u => Φ (Y j u)) fun u => ?_) _
    have h₁ : Y j (∑ i, c i • u i) = ∑ i, c i • Y j (u i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (Y j).map_smul _ _
    rw [h₁]
    exact hΦ _

end IsBallLetterSystem

section Instances

variable {v : ℝ → ℝ} (hv : IsBallProfile v)

private theorem timeField_eq (ε S : ℝ) (Ω : ℝ × ℝ) (f : Ball) : ballTimeField ε Ω f =
    (ε⁻¹ * Ω.1) • joinedBallLetter S (Sum.inl 0) f + (ε⁻¹ * Ω.2) • joinedBallLetter S (Sum.inl 1) f := by
  refine Subtype.ext <| funext fun y => ?_
  change fderiv ℝ (f : Cell → ℝ) y ((ε⁻¹ • Ω, 0) + 0) =
    (ε⁻¹ * Ω.1) * fderiv ℝ (f : Cell → ℝ) y (((1, 0), 0) + 0) +
      (ε⁻¹ * Ω.2) * fderiv ℝ (f : Cell → ℝ) y (((0, 1), 0) + 0)
  set T := fderiv ℝ (f : Cell → ℝ) y
  rw [← smul_eq_mul (ε⁻¹ * Ω.1), ← smul_eq_mul (ε⁻¹ * Ω.2), ← T.map_smul, ← T.map_smul, ← T.map_add]
  congr 1
  ext <;> simp

/-- The coefficients of `∂_τ` in the torus derivatives. -/
@[expose] noncomputable def ballTorusCoefficient (ε : ℝ) (Ω : ℝ × ℝ) : Fin 2 ⊕ Fin 3 → ℝ
  | Sum.inl i => ε⁻¹ * if i = 0 then Ω.1 else Ω.2
  | Sum.inr _ => 0

private theorem sq_add_sq_le {Ω : ℝ × ℝ} {Ω₀ : ℝ} (hΩ : |Ω.1| + |Ω.2| ≤ Ω₀) :
    Ω.1 ^ 2 + Ω.2 ^ 2 ≤ Ω₀ ^ 2 := by
  have h := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hΩ 2
  have h₁ := mul_nonneg (abs_nonneg Ω.1) (abs_nonneg Ω.2)
  rw [← sq_abs Ω.1, ← sq_abs Ω.2]
  linarith only [h, h₁, show (|Ω.1| + |Ω.2|) ^ 2 = |Ω.1| ^ 2 + |Ω.2| ^ 2 + 2 * (|Ω.1| * |Ω.2|) by ring]

/-- The torus derivatives and the scaled rotations as letters. -/
theorem isBallLetterSystem_torus (α ε S : ℝ) {Ω : ℝ × ℝ} {Ω₀ : ℝ} (hΩ : |Ω.1| + |Ω.2| ≤ Ω₀) :
    IsBallLetterSystem (ballActualOperator hv α ε Ω) (ballTimeField ε Ω) (joinedBallLetter S)
      (ballTorusCoefficient ε Ω) (ε⁻¹ ^ 2 * Ω₀ ^ 2) where
  comm := joinedBallLetter_actualOperator hv α ε Ω S
  time f := by
    rw [timeField_eq ε S]
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, ballTorusCoefficient]
  coeff := by
    have h : ∑ j, ballTorusCoefficient ε Ω j ^ 2 = ε⁻¹ ^ 2 * (Ω.1 ^ 2 + Ω.2 ^ 2) := by
      simp [Fintype.sum_sum_type, Fin.sum_univ_two, ballTorusCoefficient]
      ring
    rw [h]
    exact mul_le_mul_of_nonneg_left (sq_add_sq_le hΩ) (sq_nonneg _)

/-- The single time derivative `Ω · ∂_Θ` and the scaled rotations. -/
@[expose] noncomputable def ballTimeLetter (Ω : ℝ × ℝ) (S : ℝ) : Unit ⊕ Fin 3 → Derivation ℝ Ball Ball
  | Sum.inl _ => ballTimeField 1 Ω
  | Sum.inr i => joinedBallLetter S (Sum.inr i)

/-- The coefficients of `∂_τ` in the letters with a single time derivative. -/
@[expose] noncomputable def ballTimeCoefficient (ε : ℝ) : Unit ⊕ Fin 3 → ℝ
  | Sum.inl _ => ε⁻¹
  | Sum.inr _ => 0

/-- The derivative `Ω · ∂_Θ` and the scaled rotations as letters. No other
derivative in the torus variables occurs. -/
theorem isBallLetterSystem_time (α ε S : ℝ) (Ω : ℝ × ℝ) :
    IsBallLetterSystem (ballActualOperator hv α ε Ω) (ballTimeField ε Ω) (ballTimeLetter Ω S)
      (ballTimeCoefficient ε) (ε⁻¹ ^ 2) where
  comm j f := by
    cases j with
    | inl i =>
      change ballTimeField 1 Ω _ = ballActualOperator hv α ε Ω (ballTimeField 1 Ω f)
      rw [timeField_eq 1 S, timeField_eq 1 S, map_add, map_smul, map_smul,
        joinedBallLetter_actualOperator, joinedBallLetter_actualOperator]
    | inr i => exact joinedBallLetter_actualOperator hv α ε Ω S (Sum.inr i) f
  time f := by
    have h : ballTimeField ε Ω f = ε⁻¹ • ballTimeField 1 Ω f := by
      rw [timeField_eq ε S, timeField_eq 1 S, smul_add, smul_smul, smul_smul, inv_one, one_mul, one_mul]
    rw [h]
    simp [Fintype.sum_sum_type, ballTimeCoefficient, ballTimeLetter]
  coeff := by simp [Fintype.sum_sum_type, ballTimeCoefficient]

end Instances

end NLW
