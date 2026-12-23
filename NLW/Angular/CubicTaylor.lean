module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cubic Taylor remainder bound -/

public section

open scoped ContDiff
open Set

namespace NLW

/-- A bound on the fourth derivative between two real points bounds the absolute
error of the cubic Taylor polynomial by that bound times the fourth power of
the displacement. -/
theorem abs_cubic_taylor_error_le {m : ℝ → ℝ} {x y B : ℝ}
    (hm : ContDiff ℝ 4 m)
    (hB : ∀ z ∈ uIcc x y, |deriv (deriv (deriv (deriv m))) z| ≤ B) :
    |m y - (m x + deriv m x * (y - x) + deriv (deriv m) x / 2 * (y - x) ^ 2 +
      deriv (deriv (deriv m)) x / 6 * (y - x) ^ 3)| ≤ B * (y - x) ^ 4 := by
  by_cases hxy : x = y
  · subst y
    simp
  have hwithin (i : ℕ) (hi : i ≤ 4) :
      iteratedDerivWithin i m (uIcc x y) x = iteratedDeriv i m x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
      ((hm.of_le (Nat.cast_le.mpr hi)).contDiffAt) left_mem_uIcc
  have hpoly : taylorWithinEval m 3 (uIcc x y) x y =
      m x + deriv m x * (y - x) + deriv (deriv m) x / 2 * (y - x) ^ 2 +
        deriv (deriv (deriv m)) x / 6 * (y - x) ^ 3 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hwithin, iteratedDeriv_succ, iteratedDeriv_zero,
      Nat.factorial, smul_eq_mul]
    ring
  obtain ⟨z, hz, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hxy hm.contDiffOn
  have hzB := hB z (uIoo_subset_uIcc_self hz)
  have hpow : 0 ≤ (y - x) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    exact sq_nonneg _
  rw [← hpoly, hrem, abs_div, abs_mul, abs_of_nonneg hpow]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  calc
    _ ≤ |deriv (deriv (deriv (deriv m))) z| * (y - x) ^ 4 :=
      div_le_self (mul_nonneg (abs_nonneg _) hpow) (by norm_num [Nat.factorial])
    _ ≤ B * (y - x) ^ 4 := mul_le_mul_of_nonneg_right hzB hpow

end NLW
