module

public import NLW.Radial.SeriesJet

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Changing the order of a radial Taylor truncation -/

public section

open scoped BigOperators

namespace NLW

/-- The degree-`m` radial truncation depends only on coefficients through `m`. -/
theorem radialTaylorValue_congr {n m : ℕ} {c d : ℕ → ℝ} (_hn : m ≤ n)
    (h : ∀ i ≤ m, c i = d i) : radialTaylorValue c m = radialTaylorValue d m := by
  funext t
  unfold radialTaylorValue
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- A remainder bound at degree `n` yields a remainder bound at any degree `m ≤ n`,
uniformly for the evaluation point in `(0, 1]`. -/
theorem exists_radialTaylorValue_truncation_bound (c : ℕ → ℝ) {n m : ℕ}
    (hn : m ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (y t : ℝ), t ∈ Set.Ioc 0 1 →
      |y - radialTaylorValue c n t| ≤ A * t ^ (n + 1) →
      |y - radialTaylorValue c m t| ≤ B * t ^ (m + 1) := by
  let C := ∑ i ∈ Finset.Ico (m + 1) (n + 1), |c i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg (c i)
  refine ⟨A + C, add_nonneg hA hC, ?_⟩
  intro y t ht hy
  have ht₀ : 0 ≤ t := le_of_lt ht.1
  have htail : |radialTaylorValue c n t - radialTaylorValue c m t| ≤
      C * t ^ (m + 1) := by
    unfold radialTaylorValue
    rw [← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hn)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    change _ ≤ (∑ i ∈ Finset.Ico (m + 1) (n + 1), |c i|) * t ^ (m + 1)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht₀ i)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht₀ ht.2 (Finset.mem_Ico.mp hi).1) (abs_nonneg _)
  have hy' : |y - radialTaylorValue c n t| ≤ A * t ^ (m + 1) :=
    hy.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht₀ ht.2 (Nat.succ_le_succ hn)) hA)
  calc
    _ ≤ |y - radialTaylorValue c n t| + |radialTaylorValue c n t - radialTaylorValue c m t| :=
      abs_sub_le y (radialTaylorValue c n t) (radialTaylorValue c m t)
    _ ≤ A * t ^ (m + 1) + C * t ^ (m + 1) := add_le_add hy' htail
    _ = _ := (add_mul _ _ _).symm

end NLW
