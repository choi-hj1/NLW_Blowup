module

public import NLW.Angular.LegendreBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for higher Legendre derivatives -/

public section

open scoped ContDiff

namespace NLW

/-- Differentiating the first derivative recurrence gives a recurrence for
all higher derivatives. -/
theorem iteratedDeriv_legendre_succ_degree (k n : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) (legendre (n + 1)) x =
      ((n : ℝ) + 1 + k) * iteratedDeriv k (legendre n) x +
        x * iteratedDeriv (k + 1) (legendre n) x := by
  induction k generalizing x with
  | zero =>
    simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero, add_zero] using
      deriv_legendre_succ n x
  | succ k ih =>
    let P := iteratedDeriv k (legendre n)
    let Q := iteratedDeriv (k + 1) (legendre n)
    have hP : HasDerivAt P (Q x) x := by
      have hd := ((contDiff_legendre n).differentiable_iteratedDeriv k
        (by exact_mod_cast ENat.natCast_lt_top k) x).hasDerivAt
      rw [← iteratedDeriv_succ] at hd
      exact hd
    have hQ : HasDerivAt Q (iteratedDeriv (k + 1 + 1) (legendre n) x) x := by
      have hd := ((contDiff_legendre n).differentiable_iteratedDeriv (k + 1)
        (by exact_mod_cast ENat.natCast_lt_top (k + 1)) x).hasDerivAt
      rw [← iteratedDeriv_succ] at hd
      exact hd
    have hEq : iteratedDeriv (k + 1) (legendre (n + 1)) =
        fun y => ((n : ℝ) + 1 + k) * P y + y * Q y := funext ih
    have hD := ((hP.const_mul ((n : ℝ) + 1 + k)).fun_add
      ((hasDerivAt_id' x).fun_mul hQ)).deriv
    rw [iteratedDeriv_succ, hEq, hD, Nat.cast_succ]
    change ((n : ℝ) + 1 + k) * Q x + (1 * Q x + x * iteratedDeriv (k + 1 + 1) (legendre n) x) = _
    ring

/-- Derivatives of order greater than the degree vanish identically. -/
theorem iteratedDeriv_legendre_eq_zero_of_lt {n k : ℕ} (hnk : n < k) (x : ℝ) :
    iteratedDeriv k (legendre n) x = 0 := by
  induction n generalizing k with
  | zero =>
    rw [show legendre 0 = (fun _ : ℝ => 1) from funext legendre_zero]
    rw [iteratedDeriv_const, ite_eq_right hnk.ne']
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [iteratedDeriv_legendre_succ_degree, ih (by omega), ih (by omega), mul_zero, mul_zero, add_zero]

/-- On the unit interval, each derivative of order `k` is bounded by
the degree scale to power `2 * k`. -/
theorem abs_iteratedDeriv_legendre_le (k n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |iteratedDeriv k (legendre n) x| ≤ ((n : ℝ) + 1) ^ (2 * k) := by
  induction k generalizing n with
  | zero => simpa only [iteratedDeriv_zero, Nat.mul_zero, pow_zero] using abs_legendre_le_one n hx
  | succ k hk =>
    induction n with
    | zero =>
      rw [iteratedDeriv_legendre_eq_zero_of_lt (Nat.succ_pos _), abs_zero]
      positivity
    | succ n hn =>
      by_cases hkn : k ≤ n
      · let N := (n : ℝ) + 1
        have hN : 0 ≤ N := add_nonneg (Nat.cast_nonneg _) zero_le_one
        have hcast : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
        have hcoeff : (n : ℝ) + 1 + k ≤ (N + 1) ^ 2 - N ^ 2 := by
          dsimp only [N]
          nlinarith only [hcast]
        have hcoeff₀ : 0 ≤ (n : ℝ) + 1 + k := add_nonneg hN (Nat.cast_nonneg _)
        rw [iteratedDeriv_legendre_succ_degree]
        calc
          _ ≤ |((n : ℝ) + 1 + k) * iteratedDeriv k (legendre n) x| +
              |x * iteratedDeriv (k + 1) (legendre n) x| := abs_add_le _ _
          _ ≤ ((N + 1) ^ 2 - N ^ 2) * N ^ (2 * k) + N ^ (2 * (k + 1)) := by
            rw [abs_mul, abs_of_nonneg hcoeff₀, abs_mul]
            exact add_le_add (mul_le_mul hcoeff (hk n) (abs_nonneg _) (hcoeff₀.trans hcoeff))
              (by simpa only [one_mul] using mul_le_mul hx hn (abs_nonneg _) zero_le_one)
          _ = (N + 1) ^ 2 * N ^ (2 * k) := by
            rw [Nat.mul_add, Nat.mul_one, pow_add]
            ring
          _ ≤ (N + 1) ^ 2 * (N + 1) ^ (2 * k) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hN (le_add_of_nonneg_right zero_le_one) _) (sq_nonneg _)
          _ = _ := by simp only [Nat.cast_succ, Nat.mul_add, Nat.mul_one, pow_add, N]; ring
      · rw [iteratedDeriv_legendre_eq_zero_of_lt (by omega : n + 1 < k + 1), abs_zero]
        positivity

end NLW
