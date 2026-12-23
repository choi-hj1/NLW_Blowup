module

public import NLW.Radial.JoinedHighOrderCloseRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sums over the terms of the norm of order `m`

Section 5.5. The norm of order `m` on the outer interval is a finite sum of terms, so that a bound
for every term gives a bound for the norm, and the norm is subadditive in the seminorm. The number
of terms depends only on `m` and on the number of letters.
-/

public section

open Finset

namespace NLW

namespace JoinedOuterCalculus

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A] (d : JoinedOuterCalculus J A)

/-- A bound for the number of terms of order at most `m`. -/
@[expose] def smallCount (J : Type*) [Fintype J] (m : ℕ) : ℝ :=
  (m + 1) * ((m + 1) * ((Fintype.card J : ℝ) + 1) ^ m)

theorem smallCount_nonneg (J : Type*) [Fintype J] (m : ℕ) : 0 ≤ smallCount J m := by
  unfold smallCount
  positivity

/-- A bound for the terms gives a bound for the norm of order `m`. -/
theorem orderNorm_le_of_terms {N : Seminorm ℝ A} {m : ℕ} {F : A} {V : ℝ} (hV : 0 ≤ V)
    (h : ∀ (i : ℕ) (b : List J), i + b.length ≤ m → d.orderTerm N F i b ≤ V) :
    d.orderNorm N m F ≤ smallCount J m * V := by
  have hJ : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have hword (i k : ℕ) (hik : i + k ≤ m) :
      joinedWordSum (d.orderTerm N F) i k ≤ ((Fintype.card J : ℝ) + 1) ^ m * V := by
    refine (sum_le_card_nsmul univ _ V fun b _ => h i _ (by rwa [List.length_ofFn])).trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hV
    push_cast
    exact (pow_le_pow_left₀ hJ (by linarith) k).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hord (n : ℕ) (hn : n ≤ m) : joinedOrderSum (joinedWordSum (d.orderTerm N F)) n ≤
      (m + 1) * (((Fintype.card J : ℝ) + 1) ^ m * V) := by
    refine (sum_le_card_nsmul (antidiagonal n) _ _ fun z hz =>
      hword z.1 z.2 (by have := mem_antidiagonal.1 hz; omega)).trans ?_
    rw [Nat.card_antidiagonal, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) (by positivity)
  refine (sum_le_card_nsmul (range (m + 1)) _ _ fun n hn =>
    hord n (by have := mem_range.1 hn; omega)).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul, smallCount]
  push_cast
  ring

/-- The norm of order `m` is subadditive in the seminorm. -/
theorem orderNorm_le_add {N N₁ N₂ : Seminorm ℝ A} (h : ∀ f, N f ≤ N₁ f + N₂ f) (m : ℕ) (F : A) :
    d.orderNorm N m F ≤ d.orderNorm N₁ m F + d.orderNorm N₂ m F := by
  have hterm (i : ℕ) (b : List J) :
      d.orderTerm N F i b ≤ d.orderTerm N₁ F i b + d.orderTerm N₂ F i b := by
    have h₄ : ∑ j, |d.rot j| * N (d.D i (d.Y j (d.W b F))) ≤
        ∑ j, |d.rot j| * N₁ (d.D i (d.Y j (d.W b F))) +
          ∑ j, |d.rot j| * N₂ (d.D i (d.Y j (d.W b F))) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
    unfold orderTerm
    linarith [h (d.D i (d.W b F)), h (d.D (i + 1) (d.W b F)), h (d.D i (d.D₀ (d.W b F)))]
  unfold orderNorm joinedLowSum
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  unfold joinedOrderSum
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  unfold joinedWordSum
  rw [← sum_add_distrib]
  exact sum_le_sum fun b _ => hterm _ _

end JoinedOuterCalculus

end NLW
