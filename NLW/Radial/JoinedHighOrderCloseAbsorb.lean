module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The absorption at a fixed total order

Section 5.5, step 4 of the proof of Proposition 5.8. Let `S l k` be the sum of the energies of the
fields `θ^l ∂_x^l Y^b F` over the words `b` of length `k`. The commuted equations bound `S l k` by
`S (l + 1) (k - 1)` with a constant that is not small, by all the energies of the same total order
with a small constant, and by lower orders. Weighting by `η ^ k` absorbs the first term, and an
induction in the total order bounds the sum of all energies.
-/

public section

open Finset

namespace NLW

/-- The energies of total order `n`. -/
@[expose] def joinedOrderSum (S : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ z ∈ antidiagonal n, S z.1 z.2

/-- The energies of total order less than `n`. -/
@[expose] def joinedLowSum (S : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, joinedOrderSum S i

/-- The energy with one more radial and one fewer tangential derivative. It is
zero when there is no tangential derivative. -/
@[expose] def joinedShiftTerm (S : ℕ → ℕ → ℝ) (l : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => S (l + 1) k

variable {S : ℕ → ℕ → ℝ}

theorem joinedOrderSum_nonneg (hS : ∀ l k, 0 ≤ S l k) (n : ℕ) : 0 ≤ joinedOrderSum S n :=
  sum_nonneg fun _ _ => hS _ _

theorem joinedLowSum_nonneg (hS : ∀ l k, 0 ≤ S l k) (n : ℕ) : 0 ≤ joinedLowSum S n :=
  sum_nonneg fun _ _ => joinedOrderSum_nonneg hS _

theorem joinedLowSum_succ (S : ℕ → ℕ → ℝ) (n : ℕ) :
    joinedLowSum S (n + 1) = joinedLowSum S n + joinedOrderSum S n :=
  sum_range_succ _ _

theorem joinedLowSum_mono (hS : ∀ l k, 0 ≤ S l k) {i j : ℕ} (h : i ≤ j) :
    joinedLowSum S i ≤ joinedLowSum S j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => joinedOrderSum_nonneg hS _

theorem le_joinedOrderSum (hS : ∀ l k, 0 ≤ S l k) (l k : ℕ) :
    S l k ≤ joinedOrderSum S (l + k) :=
  single_le_sum (f := fun z : ℕ × ℕ => S z.1 z.2) (fun _ _ => hS _ _)
    (mem_antidiagonal.2 rfl : (l, k) ∈ antidiagonal (l + k))

/-- The weighted sum of the shifted terms gains one factor of the weight. -/
theorem sum_weight_joinedShiftTerm_le (hS : ∀ l k, 0 ≤ S l k) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    ∑ z ∈ antidiagonal n, η ^ z.2 * joinedShiftTerm S z.1 z.2 ≤
      η * ∑ z ∈ antidiagonal n, η ^ z.2 * S z.1 z.2 := by
  cases n with
  | zero =>
    simp only [Nat.antidiagonal_zero, sum_singleton, joinedShiftTerm, mul_zero]
    exact mul_nonneg hη (mul_nonneg (pow_nonneg hη _) (hS _ _))
  | succ n =>
    rw [Nat.sum_antidiagonal_succ' (f := fun z => η ^ z.2 * joinedShiftTerm S z.1 z.2),
      Nat.sum_antidiagonal_succ (f := fun z => η ^ z.2 * S z.1 z.2)]
    simp only [joinedShiftTerm, mul_zero, zero_add]
    rw [mul_add, mul_sum]
    have h : ∑ z ∈ antidiagonal n, η ^ (z.2 + 1) * S (z.1 + 1) z.2 =
        ∑ z ∈ antidiagonal n, η * (η ^ z.2 * S (z.1 + 1) z.2) :=
      sum_congr rfl fun _ _ => by ring
    rw [h]
    exact le_add_of_nonneg_left (mul_nonneg hη (mul_nonneg (pow_nonneg hη _) (hS _ _)))

/-- Section 5.5, step 4 of the proof of Proposition 5.8: absorption at one total order. The term
with one fewer tangential derivative has an arbitrary constant `C`. The other terms of the same
order have a constant `σ` that is small depending on `C` and the order. -/
theorem joinedOrderSum_le_of_commuted (hS : ∀ l k, 0 ≤ S l k) {C σ R : ℝ} (hC : 0 ≤ C)
    (hσ₀ : 0 ≤ σ) (hR : 0 ≤ R) {m n : ℕ} (hn : n ≤ m)
    (hσ : 4 * (m + 1) * (4 * (C + 1)) ^ m * σ ≤ 1)
    (h : ∀ l k, l + k = n →
      S l k ≤ C * joinedShiftTerm S l k + σ * joinedOrderSum S n + R) :
    joinedOrderSum S n ≤ 2 * (m + 1) * (4 * (C + 1)) ^ m * R := by
  set A : ℝ := 4 * (C + 1) with hA
  have hA₁ : 1 ≤ A := by linarith
  have hA₀ : 0 < A := by linarith
  set η : ℝ := A⁻¹ with hη
  have hη₀ : 0 < η := inv_pos.2 hA₀
  have hη₁ : η ≤ 1 := inv_le_one_of_one_le₀ hA₁
  have hCη : C * η ≤ 1 / 4 := by
    rw [hη, ← div_eq_mul_inv, div_le_iff₀ hA₀]
    linarith
  set W := ∑ z ∈ antidiagonal n, η ^ z.2 * S z.1 z.2 with hW
  set O := joinedOrderSum S n with hO
  have hO₀ : 0 ≤ O := joinedOrderSum_nonneg hS n
  have hW₀ : 0 ≤ W := sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hη₀.le _) (hS _ _)
  have hcard : (∑ _z ∈ antidiagonal n, (1 : ℝ)) ≤ m + 1 := by
    rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.succ_le_succ hn
  have hrest : 0 ≤ σ * O + R := add_nonneg (mul_nonneg hσ₀ hO₀) hR
  have hWle : W ≤ C * (η * W) + (m + 1) * (σ * O + R) := by
    calc
      W ≤ ∑ z ∈ antidiagonal n,
          (C * (η ^ z.2 * joinedShiftTerm S z.1 z.2) + 1 * (σ * O + R)) := by
        refine sum_le_sum fun z hz => ?_
        have h₁ := h z.1 z.2 (mem_antidiagonal.1 hz)
        have h₂ : η ^ z.2 * (σ * O + R) ≤ 1 * (σ * O + R) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hη₀.le hη₁) hrest
        have h₃ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hη₀.le z.2)
        calc
          _ ≤ _ := h₃
          _ = C * (η ^ z.2 * joinedShiftTerm S z.1 z.2) + η ^ z.2 * (σ * O + R) := by ring
          _ ≤ _ := by linarith
      _ = C * ∑ z ∈ antidiagonal n, η ^ z.2 * joinedShiftTerm S z.1 z.2 +
          (∑ _z ∈ antidiagonal n, (1 : ℝ)) * (σ * O + R) := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (sum_weight_joinedShiftTerm_le hS hη₀.le n) hC)
        (mul_le_mul_of_nonneg_right hcard hrest)
  have hOW : O ≤ A ^ m * W := by
    rw [hO, hW, joinedOrderSum, mul_sum]
    refine sum_le_sum fun z hz => ?_
    have hz₂ : z.2 ≤ m := by
      have := mem_antidiagonal.1 hz
      omega
    have hp : 1 ≤ A ^ m * η ^ z.2 := by
      have h₁ : A ^ z.2 * η ^ z.2 = 1 := by
        rw [← mul_pow, hη, mul_inv_cancel₀ hA₀.ne', one_pow]
      calc
        1 = A ^ z.2 * η ^ z.2 := h₁.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA₁ hz₂) (pow_nonneg hη₀.le _)
    calc
      S z.1 z.2 ≤ (A ^ m * η ^ z.2) * S z.1 z.2 := le_mul_of_one_le_left (hS _ _) hp
      _ = _ := by ring
  have hAm : 0 < A ^ m := pow_pos hA₀ m
  have h₁ : C * (η * W) ≤ 1 / 4 * W := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCη hW₀
  have h₂ : 3 / 4 * O ≤ (m + 1) * A ^ m * σ * O + (m + 1) * A ^ m * R := by
    have h₃ : 3 / 4 * W ≤ (m + 1) * (σ * O + R) := by linarith
    calc
      3 / 4 * O ≤ 3 / 4 * (A ^ m * W) := by linarith
      _ = A ^ m * (3 / 4 * W) := by ring
      _ ≤ A ^ m * ((m + 1) * (σ * O + R)) := mul_le_mul_of_nonneg_left h₃ hAm.le
      _ = _ := by ring
  have h₄ : (m + 1) * A ^ m * σ * O ≤ 1 / 4 * O :=
    mul_le_mul_of_nonneg_right (by linarith) hO₀
  linarith

/-- Section 5.5, step 4 of the proof of Proposition 5.8: the induction in the total order. If at
every order `n ≤ m` the energies satisfy the commuted estimate with lower orders multiplied by `D`
and a remainder `R`, then all the energies through order `m` are bounded by a polynomial in `D`
times `R`. -/
theorem joinedLowSum_le_of_commuted (hS : ∀ l k, 0 ≤ S l k) {C σ D R : ℝ} (hC : 0 ≤ C)
    (hσ₀ : 0 ≤ σ) (hD : 0 ≤ D) (hR : 0 ≤ R) {m : ℕ}
    (hσ : 4 * (m + 1) * (4 * (C + 1)) ^ m * σ ≤ 1)
    (h : ∀ l k, l + k ≤ m → S l k ≤ C * joinedShiftTerm S l k +
      σ * joinedOrderSum S (l + k) + D * joinedLowSum S (l + k) + R) :
    joinedLowSum S (m + 1) ≤
      (1 + 2 * (m + 1) * (4 * (C + 1)) ^ m * (D + 1)) ^ (m + 1) * R := by
  set G : ℝ := 2 * (m + 1) * (4 * (C + 1)) ^ m with hG
  have hG₀ : 0 ≤ G := by positivity
  set Q : ℝ := 1 + G * (D + 1) with hQ
  have hQ₀ : 0 ≤ Q := by positivity
  suffices hind : ∀ n ≤ m + 1, joinedLowSum S n + R ≤ Q ^ n * R from by
    have := hind (m + 1) le_rfl
    linarith
  intro n
  induction n with
  | zero =>
    intro _
    simp [joinedLowSum]
  | succ n ih =>
    intro hn
    have hL₀ := joinedLowSum_nonneg hS n
    have hrest : 0 ≤ D * joinedLowSum S n + R := add_nonneg (mul_nonneg hD hL₀) hR
    have h₁ : joinedOrderSum S n ≤ G * (D * joinedLowSum S n + R) :=
      joinedOrderSum_le_of_commuted hS hC hσ₀ hrest (Nat.le_of_succ_le_succ hn) hσ
        fun l k hlk => by
          have h₂ := h l k (by omega)
          rw [hlk] at h₂
          linarith
    have h₃ := ih (by omega)
    rw [joinedLowSum_succ, pow_succ']
    calc
      joinedLowSum S n + joinedOrderSum S n + R ≤
          joinedLowSum S n + G * (D * joinedLowSum S n + R) + R := by linarith
      _ ≤ Q * (joinedLowSum S n + R) := by
        have h₄ : 0 ≤ G * joinedLowSum S n := mul_nonneg hG₀ hL₀
        have h₅ : 0 ≤ G * D * R := mul_nonneg (mul_nonneg hG₀ hD) hR
        have h₆ : Q * (joinedLowSum S n + R) =
            joinedLowSum S n + G * (D * joinedLowSum S n + R) + R +
              (G * joinedLowSum S n + G * D * R) := by
          rw [hQ]
          ring
        linarith
      _ ≤ Q * (Q ^ n * R) := mul_le_mul_of_nonneg_left h₃ hQ₀
      _ = _ := by ring

end NLW
