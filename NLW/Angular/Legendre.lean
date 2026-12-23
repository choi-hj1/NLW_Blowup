module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real Legendre functions defined by Bonnet's recurrence -/

public section

open scoped ContDiff

namespace NLW

/-- The real Legendre function of degree `n`, defined by Bonnet's recurrence. -/
@[expose] noncomputable def legendre : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x =>
      ((2 * (n : ℝ) + 3) * x * legendre (n + 1) x - ((n : ℝ) + 1) * legendre n x) /
        ((n : ℝ) + 2)

/-- The Legendre function of degree zero is constant one. -/
@[simp] theorem legendre_zero (x : ℝ) : legendre 0 x = 1 := by rw [legendre]

/-- The Legendre function of degree one is the identity. -/
@[simp] theorem legendre_one (x : ℝ) : legendre 1 x = x := by rw [legendre]

private theorem legendre_succ_succ_apply (n : ℕ) (x : ℝ) :
    legendre (n + 2) x =
      ((2 * (n : ℝ) + 3) * x * legendre (n + 1) x - ((n : ℝ) + 1) * legendre n x) /
        ((n : ℝ) + 2) := by
  rw [legendre]

private theorem legendre_degree_add_two_ne_zero (n : ℕ) : (n : ℝ) + 2 ≠ 0 := by
  have h : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using h

/-- Bonnet's recurrence indexed by the lowest of its three degrees. -/
theorem legendre_succ_succ (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 2) * legendre (n + 2) x =
      (2 * (n : ℝ) + 3) * x * legendre (n + 1) x - ((n : ℝ) + 1) * legendre n x := by
  rw [legendre_succ_succ_apply, mul_div_cancel₀ _ (legendre_degree_add_two_ne_zero n)]

/-- Bonnet's recurrence indexed by the middle degree, including degree zero. -/
theorem legendre_recurrence (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) * legendre (n + 1) x =
      (2 * (n : ℝ) + 1) * x * legendre n x - (n : ℝ) * legendre (n - 1) x := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.cast_succ, Nat.succ_sub_one]
    linear_combination legendre_succ_succ n x

/-- Every real Legendre function is smooth on the whole real line. -/
theorem contDiff_legendre (n : ℕ) : ContDiff ℝ ∞ (legendre n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simpa only [show legendre 0 = (fun _ : ℝ => 1) from funext legendre_zero]
      using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)))
  | one =>
    simpa only [show legendre 1 = (id : ℝ → ℝ) from funext legendre_one]
      using (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ))
  | more n hn hn₁ =>
    have h := ((contDiff_const (c := 2 * (n : ℝ) + 3)).mul contDiff_id).mul hn₁
    have h' := (contDiff_const (c := (n : ℝ) + 1)).mul hn
    rw [show legendre (n + 2) = _ from funext (legendre_succ_succ_apply n)]
    exact (h.sub h').div_const ((n : ℝ) + 2)

/-- The Legendre functions are normalized to one at the right endpoint. -/
@[simp] theorem legendre_apply_one (n : ℕ) : legendre n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact legendre_zero 1
  | one => exact legendre_one 1
  | more n hn hn₁ =>
    have h := legendre_succ_succ n 1
    rw [hn, hn₁] at h
    apply mul_left_cancel₀ (legendre_degree_add_two_ne_zero n)
    linear_combination h

private theorem deriv_legendre_succ_succ (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 2) * deriv (legendre (n + 2)) x =
      (2 * (n : ℝ) + 3) * (legendre (n + 1) x + x * deriv (legendre (n + 1)) x) -
        ((n : ℝ) + 1) * deriv (legendre n) x := by
  have hn := ((contDiff_legendre n).differentiable (by simp)).differentiableAt (x := x)
  have hn₁ := ((contDiff_legendre (n + 1)).differentiable (by simp)).differentiableAt (x := x)
  have h := HasDerivAt.sub
    (((hasDerivAt_id' x).const_mul (2 * (n : ℝ) + 3)).mul hn₁.hasDerivAt)
    (hn.hasDerivAt.const_mul ((n : ℝ) + 1))
  have hd := (h.div_const ((n : ℝ) + 2)).deriv
  simp only [Pi.sub_apply, Pi.mul_apply] at hd
  rw [show legendre (n + 2) = _ from funext (legendre_succ_succ_apply n)]
  rw [hd, mul_div_cancel₀ _ (legendre_degree_add_two_ne_zero n)]
  ring

-- The companion identity supplies the cancellation in the differentiated recurrence.
private theorem legendre_deriv_identities (n : ℕ) (x : ℝ) :
    deriv (legendre (n + 1)) x = ((n : ℝ) + 1) * legendre n x + x * deriv (legendre n) x ∧
    (1 - x ^ 2) * deriv (legendre (n + 1)) x =
      ((n : ℝ) + 1) * (legendre n x - x * legendre (n + 1) x) ∧
    x * deriv (legendre (n + 1)) x - deriv (legendre n) x =
      ((n : ℝ) + 1) * legendre (n + 1) x := by
  induction n with
  | zero =>
    rw [show legendre 0 = (fun _ : ℝ => 1) from funext legendre_zero,
      show legendre 1 = (id : ℝ → ℝ) from funext legendre_one, deriv_const, deriv_id]
    norm_num [id]
    ring
  | succ n ih =>
    obtain ⟨_, hWeighted, hCompanion⟩ := ih
    simp only [Nat.cast_succ]
    have hRecurrence := legendre_succ_succ n x
    have hFirst : deriv (legendre (n + 2)) x =
        ((n : ℝ) + 1 + 1) * legendre (n + 1) x + x * deriv (legendre (n + 1)) x := by
      apply mul_left_cancel₀ (legendre_degree_add_two_ne_zero n)
      linear_combination deriv_legendre_succ_succ n x + ((n : ℝ) + 1) * hCompanion
    refine ⟨hFirst, ?_, ?_⟩
    · linear_combination (1 - x ^ 2) * hFirst + x * hWeighted + x * hRecurrence
    · linear_combination x * hFirst - hWeighted - hRecurrence

/-- The derivative of the next Legendre function in terms of the current degree. -/
theorem deriv_legendre_succ (n : ℕ) (x : ℝ) :
    deriv (legendre (n + 1)) x = ((n : ℝ) + 1) * legendre n x + x * deriv (legendre n) x :=
  (legendre_deriv_identities n x).1

/-- The weighted derivative identity for the next Legendre function, valid also at ±1. -/
theorem one_sub_sq_mul_deriv_legendre_succ (n : ℕ) (x : ℝ) :
    (1 - x ^ 2) * deriv (legendre (n + 1)) x =
      ((n : ℝ) + 1) * (legendre n x - x * legendre (n + 1) x) :=
  (legendre_deriv_identities n x).2.1

end NLW
