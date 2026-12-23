module

public import NLW.Angular.Legendre
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Iterate

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite Legendre sums and their coefficient differences -/

public section

open scoped BigOperators

namespace NLW

/-- The finite Legendre expansion with coefficients weighted by `2l + 1`. -/
@[expose] noncomputable def zonalSum (L : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range L, (2 * (l : ℝ) + 1) * a l * legendre l x

/-- The coefficient difference associated with multiplication by `1 - x`. -/
@[expose] noncomputable def zonalDifference (a : ℕ → ℝ) (l : ℕ) : ℝ :=
  a l - ((l : ℝ) * a (l - 1) + ((l : ℝ) + 1) * a (l + 1)) / (2 * (l : ℝ) + 1)

/-- A coefficient sequence vanishing from degree `L` has difference vanishing from `L + 1`. -/
theorem zonal_difference_eq_zero {L : ℕ} {a : ℕ → ℝ} (ha : ∀ n ≥ L, a n = 0) :
    ∀ n ≥ L + 1, zonalDifference a n = 0 := by
  intro n hn
  simp only [zonalDifference, ha n (by omega), ha (n - 1) (by omega),
    ha (n + 1) (by omega), mul_zero, add_zero, zero_div, sub_zero]

private theorem x_mul_zonal_sum {L : ℕ} {a : ℕ → ℝ} (ha : ∀ n ≥ L, a n = 0) (x : ℝ) :
    x * zonalSum L a x =
      ∑ l ∈ Finset.range (L + 1),
        ((l : ℝ) * a (l - 1) + ((l : ℝ) + 1) * a (l + 1)) * legendre l x := by
  have hUp :
      (∑ l ∈ Finset.range L, ((l : ℝ) + 1) * a l * legendre (l + 1) x) =
        ∑ l ∈ Finset.range (L + 1), (l : ℝ) * a (l - 1) * legendre l x := by
    rw [Finset.sum_range_succ' (fun l => (l : ℝ) * a (l - 1) * legendre l x) L]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero]
  have hDown :
      (∑ l ∈ Finset.range L, (l : ℝ) * a l * legendre (l - 1) x) =
        ∑ l ∈ Finset.range (L + 1), ((l : ℝ) + 1) * a (l + 1) * legendre l x := by
    calc
      _ = ∑ l ∈ Finset.range (L + 1), (l : ℝ) * a l * legendre (l - 1) x := by
        rw [Finset.sum_range_succ (fun l => (l : ℝ) * a l * legendre (l - 1) x) L]
        simp only [ha L le_rfl, mul_zero, zero_mul, add_zero]
      _ = ∑ l ∈ Finset.range L, ((l : ℝ) + 1) * a (l + 1) * legendre l x := by
        rw [Finset.sum_range_succ' (fun l => (l : ℝ) * a l * legendre (l - 1) x) L]
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero]
      _ = _ := by
        rw [Finset.sum_range_succ (fun l => ((l : ℝ) + 1) * a (l + 1) * legendre l x) L]
        simp only [ha (L + 1) (by omega), mul_zero, zero_mul, add_zero]
  calc
    x * zonalSum L a x = ∑ l ∈ Finset.range L,
        (((l : ℝ) + 1) * a l * legendre (l + 1) x + (l : ℝ) * a l * legendre (l - 1) x) := by
      unfold zonalSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      linear_combination -a l * legendre_recurrence l x
    _ = _ := by
      rw [Finset.sum_add_distrib, hUp, hDown, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => (add_mul _ _ _).symm

/-- Multiplication by `1 - x` applies one coefficient difference and extends the cutoff by one. -/
theorem one_sub_mul_zonal_sum {L : ℕ} {a : ℕ → ℝ} (ha : ∀ n ≥ L, a n = 0) (x : ℝ) :
    (1 - x) * zonalSum L a x = zonalSum (L + 1) (zonalDifference a) x := by
  have hPad : zonalSum (L + 1) a x = zonalSum L a x := by
    unfold zonalSum
    rw [Finset.sum_range_succ (fun l => (2 * (l : ℝ) + 1) * a l * legendre l x) L]
    simp only [ha L le_rfl, mul_zero, zero_mul, add_zero]
  rw [sub_mul, one_mul, x_mul_zonal_sum ha, ← hPad]
  simp only [zonalSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have hw : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  simp only [zonalDifference, mul_sub, mul_div_cancel₀ _ hw]
  ring

/-- After `k` differences the coefficient sequence vanishes from degree `L + k`. -/
theorem iterate_zonal_difference_eq_zero {L : ℕ} {a : ℕ → ℝ}
    (ha : ∀ n ≥ L, a n = 0) (k : ℕ) :
    ∀ n ≥ L + k, (zonalDifference^[k]) a n = 0 := by
  induction k with
  | zero => simpa only [Nat.add_zero, Function.iterate_zero_apply] using ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact zonal_difference_eq_zero ih

/-- Multiplication by `(1 - x)^k` applies `k` coefficient differences. -/
theorem one_sub_pow_mul_zonal_sum {L : ℕ} {a : ℕ → ℝ} (ha : ∀ n ≥ L, a n = 0)
    (x : ℝ) (k : ℕ) :
    (1 - x) ^ k * zonalSum L a x = zonalSum (L + k) ((zonalDifference^[k]) a) x := by
  induction k with
  | zero => simp only [pow_zero, one_mul, Nat.add_zero, Function.iterate_zero_apply]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, Function.iterate_succ_apply']
    exact one_sub_mul_zonal_sum (iterate_zonal_difference_eq_zero ha k) x

end NLW
