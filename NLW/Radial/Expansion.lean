module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The finite radial expansion in Section 3.2 -/

public section

open scoped BigOperators

namespace NLW

/-- The radial expansion through the term of order `D ^ n`. -/
@[expose] noncomputable def radialExpansion (D : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) * D ^ i / r ^ (i + 1)

private theorem hasDerivAt_radial_expansion_term (D : ℝ) (i : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => (i.factorial : ℝ) * D ^ i / x ^ (i + 1))
      (-((i + 1).factorial : ℝ) * D ^ i / r ^ (i + 2)) r := by
  have h := (hasDerivAt_const r ((i.factorial : ℝ) * D ^ i)).fun_div
    ((hasDerivAt_id' r).fun_pow (i + 1)) (pow_ne_zero (i + 1) hr)
  convert h using 1
  simp only [Nat.add_sub_cancel, mul_one, zero_mul, zero_sub, Nat.factorial_succ, Nat.cast_mul,
    show i + 2 = (i + 1) + 1 from rfl, pow_succ' r]
  field_simp [hr, pow_ne_zero i hr]

/-- The derivative of the finite radial expansion, term by term. -/
theorem hasDerivAt_radial_expansion (D : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialExpansion D n)
      (∑ i ∈ Finset.range (n + 1), -((i + 1).factorial : ℝ) * D ^ i / r ^ (i + 2)) r := by
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_radial_expansion_term D i hr.ne'

/-- The damped radial operator returns `1 / r` minus the first omitted term. -/
theorem radial_expansion_residual (D : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    D * deriv (radialExpansion D n) r + radialExpansion D n r =
      1 / r - ((n + 1).factorial : ℝ) * D ^ (n + 1) / r ^ (n + 2) := by
  rw [(hasDerivAt_radial_expansion D n hr).deriv]
  induction n with
  | zero =>
      simp only [radialExpansion, Nat.zero_add, Finset.sum_range_one, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, one_mul]
      ring
  | succ n ih =>
      unfold radialExpansion at ih ⊢
      simp only [Finset.sum_range_succ (n := n + 1)]
      calc
        _ = (D * (∑ i ∈ Finset.range (n + 1),
              -((i + 1).factorial : ℝ) * D ^ i / r ^ (i + 2)) +
              ∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) * D ^ i / r ^ (i + 1)) +
            ((n + 1).factorial : ℝ) * D ^ (n + 1) / r ^ (n + 2) +
            D * (-((n + 2).factorial : ℝ) * D ^ (n + 1) / r ^ (n + 3)) := by
              ring
        _ = _ := by
          rw [ih, pow_succ D (n + 1)]
          ring

end NLW
