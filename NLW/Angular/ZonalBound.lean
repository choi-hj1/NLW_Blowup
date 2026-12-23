module

public import NLW.Angular.LegendreBound
public import NLW.Angular.LegendreSum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Value and tangential derivative bounds for zonal sums -/

public section

open scoped BigOperators ContDiff

namespace NLW

private theorem sum_zonal_weights (L : ℕ) :
    (∑ l ∈ Finset.range L, (2 * (l : ℝ) + 1)) = (L : ℝ) ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem abs_sum_zonal_weights_mul_le {L : ℕ} {a g : ℕ → ℝ} {A G : ℝ}
    (ha : ∀ l < L, |a l| ≤ A) (hg : ∀ l < L, |g l| ≤ G) :
    |∑ l ∈ Finset.range L, (2 * (l : ℝ) + 1) * a l * g l| ≤
      (L : ℝ) ^ 2 * (A * G) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← sum_zonal_weights, Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlL := Finset.mem_range.mp hl
  have hw : 0 ≤ 2 * (l : ℝ) + 1 :=
    add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one
  rw [mul_assoc, abs_mul, abs_of_nonneg hw, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (ha l hlL) (hg l hlL) (abs_nonneg _) ((abs_nonneg _).trans (ha l hlL))) hw

/-- A coefficient bound gives a pointwise bound of order `L²` on the zonal sum. -/
theorem abs_zonalSum_le {L : ℕ} {a : ℕ → ℝ} {A x : ℝ}
    (ha : ∀ l < L, |a l| ≤ A) (hx : |x| ≤ 1) :
    |zonalSum L a x| ≤ (L : ℝ) ^ 2 * A := by
  simpa only [zonalSum, mul_one] using
    abs_sum_zonal_weights_mul_le ha (fun l _ => abs_legendre_le_one l hx)

/-- The ordinary derivative acts termwise on the finite zonal sum. -/
theorem deriv_zonalSum (L : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    deriv (zonalSum L a) x =
      ∑ l ∈ Finset.range L, (2 * (l : ℝ) + 1) * a l * deriv (legendre l) x := by
  have hd (l : ℕ) : DifferentiableAt ℝ (legendre l) x :=
    (contDiff_legendre l).differentiable (by simp) x
  unfold zonalSum
  rw [deriv_fun_sum (fun l _ => (hd l).const_mul ((2 * (l : ℝ) + 1) * a l))]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact ((hd l).hasDerivAt.const_mul _).deriv

/-- The derivative weighted by `√(1-x²)` has a bound of order `L³`. -/
theorem sqrt_mul_abs_deriv_zonalSum_le {L : ℕ} {a : ℕ → ℝ} {A x : ℝ}
    (ha : ∀ l < L, |a l| ≤ A) (hx : |x| ≤ 1) :
    Real.sqrt (1 - x ^ 2) * |deriv (zonalSum L a) x| ≤ (L : ℝ) ^ 3 * A := by
  let s := Real.sqrt (1 - x ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hw : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hx)
  let g := fun l => s * deriv (legendre l) x
  have hg (l : ℕ) (hl : l < L) : |g l| ≤ (L : ℝ) := by
    rw [show g l = s * deriv (legendre l) x from rfl, abs_mul, abs_of_nonneg hs]
    apply (sq_le_sq₀ (mul_nonneg hs (abs_nonneg _)) (Nat.cast_nonneg L)).mp
    rw [mul_pow, sq_abs, show s ^ 2 = 1 - x ^ 2 from Real.sq_sqrt hw]
    calc
      _ ≤ (l : ℝ) * ((l : ℝ) + 1) := one_sub_sq_mul_sq_deriv_legendre_le l hx
      _ ≤ (L : ℝ) ^ 2 := by
        rw [pow_two]
        exact mul_le_mul (Nat.cast_le.mpr hl.le) (by
          simpa only [Nat.cast_succ] using (Nat.cast_le.mpr (Nat.succ_le_of_lt hl) :
            (l.succ : ℝ) ≤ (L : ℝ))) (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (Nat.cast_nonneg _)
  change s * |deriv (zonalSum L a) x| ≤ _
  rw [← abs_of_nonneg hs, ← abs_mul, deriv_zonalSum, Finset.mul_sum]
  calc
    _ = |∑ l ∈ Finset.range L, (2 * (l : ℝ) + 1) * a l * g l| := by
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [g]
      ring
    _ ≤ (L : ℝ) ^ 2 * (A * (L : ℝ)) := abs_sum_zonal_weights_mul_le ha hg
    _ = _ := by ring

/-- Coefficient bounds after `p` differences yield the bounds for the
weighted zonal function and its weighted derivative. -/
theorem one_sub_pow_mul_zonalSum_bounds {L p : ℕ} {a : ℕ → ℝ} {A x : ℝ}
    (hsupport : ∀ l ≥ L, a l = 0) (ha : ∀ l < L + p, |(zonalDifference^[p]) a l| ≤ A)
    (hx : |x| ≤ 1) :
    |(1 - x) ^ p * zonalSum L a x| ≤ ((L + p : ℕ) : ℝ) ^ 2 * A ∧
      Real.sqrt (1 - x ^ 2) * |deriv (fun y => (1 - y) ^ p * zonalSum L a y) x| ≤
        ((L + p : ℕ) : ℝ) ^ 3 * A := by
  have heq : (fun y => (1 - y) ^ p * zonalSum L a y) =
      zonalSum (L + p) ((zonalDifference^[p]) a) := funext fun y =>
    one_sub_pow_mul_zonal_sum hsupport y p
  exact ⟨(one_sub_pow_mul_zonal_sum hsupport x p).symm ▸ abs_zonalSum_le ha hx,
    heq.symm ▸ sqrt_mul_abs_deriv_zonalSum_le ha hx⟩

end NLW
