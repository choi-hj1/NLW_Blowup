module

public import NLW.Angular.Legendre

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Legendre differential equation and parity -/

public section

open scoped ContDiff

namespace NLW

private theorem legendre_deriv_companion (n : ℕ) (x : ℝ) :
    x * deriv (legendre (n + 1)) x - deriv (legendre n) x =
      ((n : ℝ) + 1) * legendre (n + 1) x := by
  cases n with
  | zero =>
    rw [show legendre 0 = (fun _ : ℝ => 1) from funext legendre_zero,
      show legendre 1 = (id : ℝ → ℝ) from funext legendre_one, deriv_const, deriv_id]
    norm_num [id]
  | succ n =>
    simp only [Nat.cast_succ]
    have hFirst := deriv_legendre_succ (n + 1) x
    simp only [Nat.cast_succ] at hFirst
    linear_combination x * hFirst -
      one_sub_sq_mul_deriv_legendre_succ n x - legendre_succ_succ n x

/-- Legendre's differential equation holds on the full real line, including
the endpoints at which the second-derivative coefficient vanishes. -/
theorem legendre_ode (n : ℕ) (x : ℝ) :
    (1 - x ^ 2) * deriv (deriv (legendre n)) x - 2 * x * deriv (legendre n) x =
      -((n : ℝ) * ((n : ℝ) + 1)) * legendre n x := by
  cases n with
  | zero =>
    rw [show legendre 0 = (fun _ : ℝ => 1) from funext legendre_zero, deriv_const']
    norm_num [deriv_const]
  | succ n =>
    let P := legendre (n + 1)
    let Q := legendre n
    have hP : HasDerivAt P (deriv P x) x :=
      ((contDiff_legendre (n + 1)).differentiable (by simp) x).hasDerivAt
    have hQ : HasDerivAt Q (deriv Q x) x :=
      ((contDiff_legendre n).differentiable (by simp) x).hasDerivAt
    have hPd : HasDerivAt (deriv P) (deriv (deriv P) x) x :=
      (((contDiff_infty_iff_deriv.mp (contDiff_legendre (n + 1))).2).differentiable
        (by simp) x).hasDerivAt
    have hWeight : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
      refine (((hasDerivAt_id' x).fun_pow 2).const_sub 1).congr_deriv ?_
      simp
    have hLeft := (hWeight.fun_mul hPd).deriv
    have hRight := ((hQ.sub ((hasDerivAt_id' x).fun_mul hP)).const_mul ((n : ℝ) + 1)).deriv
    have heq : (fun t => (1 - t ^ 2) * deriv P t) =
        fun t => ((n : ℝ) + 1) * (Q t - t * P t) :=
      funext (one_sub_sq_mul_deriv_legendre_succ n)
    have hDiff := hLeft.symm.trans ((congrArg (fun f : ℝ → ℝ => deriv f x) heq).trans hRight)
    change (-2 * x) * deriv P x + (1 - x ^ 2) * deriv (deriv P) x =
      ((n : ℝ) + 1) * (deriv Q x - (1 * P x + x * deriv P x)) at hDiff
    have hComp : x * deriv P x - deriv Q x = ((n : ℝ) + 1) * P x :=
      legendre_deriv_companion n x
    simp only [Nat.cast_succ]
    change (1 - x ^ 2) * deriv (deriv P) x - 2 * x * deriv P x =
      -(((n : ℝ) + 1) * ((n : ℝ) + 1 + 1)) * P x
    linear_combination hDiff - ((n : ℝ) + 1) * hComp

/-- The parity of a Legendre function equals the parity of its degree. -/
theorem legendre_neg (n : ℕ) (x : ℝ) : legendre n (-x) = (-1 : ℝ) ^ n * legendre n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hn₁ =>
    have hNeg := legendre_succ_succ n (-x)
    rw [hn, hn₁] at hNeg
    have hden : (n : ℝ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hden
    rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
    rw [pow_succ] at hNeg
    linear_combination hNeg - ((-1 : ℝ) ^ n) * legendre_succ_succ n x

/-- The left endpoint is the parity sign of the degree. -/
@[simp] theorem legendre_apply_neg_one (n : ℕ) : legendre n (-1) = (-1 : ℝ) ^ n := by
  rw [legendre_neg, legendre_apply_one, mul_one]

end NLW
