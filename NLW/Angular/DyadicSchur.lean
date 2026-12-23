module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite Schur bounds for dyadic interactions -/

public section

open Finset

namespace NLW

/-- Uniform bounds on the sums of absolute entries in the rows and columns give a
bilinear bound with respect to the finite Euclidean norms. -/
theorem abs_sum_mul_mul_le_of_row_col_bounds {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (K : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i ∈ s, ∑ j ∈ t, |K i j| ≤ C)
    (hcol : ∀ j ∈ t, ∑ i ∈ s, |K i j| ≤ C) :
    |∑ i ∈ s, ∑ j ∈ t, K i j * a i * b j| ≤
      C * Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ j ∈ t, b j ^ 2) := by
  let f (p : ι × κ) := |K p.1 p.2| * a p.1 ^ 2
  let g (p : ι × κ) := |K p.1 p.2| * b p.2 ^ 2
  have hf (p : ι × κ) : 0 ≤ f p := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hg (p : ι × κ) : 0 ≤ g p := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hleft : ∑ p ∈ s ×ˢ t, f p ≤ C * ∑ i ∈ s, a i ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    simpa only [f, ← Finset.sum_mul] using
      mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg (a i))
  have hright : ∑ p ∈ s ×ˢ t, g p ≤ C * ∑ j ∈ t, b j ^ 2 := by
    rw [Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    simpa only [g, ← Finset.sum_mul] using
      mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg (b j))
  rw [← Finset.sum_product']
  calc
    _ ≤ ∑ p ∈ s ×ˢ t, |K p.1 p.2 * a p.1 * b p.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ s ×ˢ t, Real.sqrt (f p) * Real.sqrt (g p) := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [f, g]
      rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (abs_nonneg _),
        Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, mul_mul_mul_comm,
        Real.mul_self_sqrt (abs_nonneg _), abs_mul, abs_mul, mul_assoc]
    _ ≤ Real.sqrt (∑ p ∈ s ×ˢ t, f p) * Real.sqrt (∑ p ∈ s ×ˢ t, g p) :=
      Real.sum_sqrt_mul_sqrt_le _ hf hg
    _ ≤ Real.sqrt (C * ∑ i ∈ s, a i ^ 2) * Real.sqrt (C * ∑ j ∈ t, b j ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hleft) (Real.sqrt_le_sqrt hright)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hC, mul_mul_mul_comm, Real.mul_self_sqrt hC,
        mul_assoc]

private theorem dyadic_decay_zpow (n : ℕ) :
    (2 : ℝ) ^ (-(2 * (n : ℤ))) = (1 / 4 : ℝ) ^ n := by
  rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by simp only [Nat.cast_mul, Nat.cast_ofNat],
    zpow_neg, zpow_natCast, pow_mul, ← inv_pow]
  norm_num

/-- A row of a dyadic interaction matrix has absolute sum at most (292/3).
The inequalities (m le l+1) and (l le m+1) specify the three near diagonals. -/
theorem sum_abs_dyadic_row_le (t : Finset ℕ) (m : ℕ) (k : ℕ → ℝ)
    (hnear : ∀ l ∈ t, m ≤ l + 1 ∧ l ≤ m + 1 → |k l| ≤ 32)
    (hfar : ∀ l ∈ t, ¬ (m ≤ l + 1 ∧ l ≤ m + 1) →
      |k l| ≤ (2 : ℝ) ^ (-(2 * (↑(max m l) : ℤ)))) :
    ∑ l ∈ t, |k l| ≤ (292 / 3 : ℝ) := by
  have hcard : (t.filter fun l => m ≤ l + 1 ∧ l ≤ m + 1).card ≤ 3 := by
    refine (Finset.card_le_card (t := {m - 1, m, m + 1}) ?_).trans Finset.card_le_three
    intro l hl
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hnearSum : ∑ l ∈ t.filter (fun l => m ≤ l + 1 ∧ l ≤ m + 1), |k l| ≤ (96 : ℝ) := by
    calc
      _ ≤ ∑ _l ∈ t.filter (fun l => m ≤ l + 1 ∧ l ≤ m + 1), (32 : ℝ) :=
        Finset.sum_le_sum fun l hl => hnear l (Finset.mem_filter.mp hl).1
          (Finset.mem_filter.mp hl).2
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hcast : ((t.filter fun l => m ≤ l + 1 ∧ l ≤ m + 1).card : ℝ) ≤ 3 := by
          exact_mod_cast hcard
        linarith only [hcast]
  obtain ⟨N, hN⟩ := t.exists_nat_subset_range
  have hgeom : ∑ l ∈ range N, (1 / 4 : ℝ) ^ l ≤ 4 / 3 := by
    have h := geom_sum_mul_neg (1 / 4 : ℝ) N
    have hn : 0 ≤ (1 / 4 : ℝ) ^ N := pow_nonneg (by norm_num) _
    linarith only [h, hn]
  have hfarSum : ∑ l ∈ t.filter (fun l => ¬ (m ≤ l + 1 ∧ l ≤ m + 1)), |k l| ≤ 4 / 3 := by
    calc
      _ ≤ ∑ l ∈ t.filter (fun l => ¬ (m ≤ l + 1 ∧ l ≤ m + 1)), (1 / 4 : ℝ) ^ l := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨hlt, hnot⟩ := Finset.mem_filter.mp hl
        exact (hfar l hlt hnot).trans (by
          rw [dyadic_decay_zpow]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right m l))
      _ ≤ ∑ l ∈ range N, (1 / 4 : ℝ) ^ l :=
        Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset _ _).trans hN) fun l _ _ => pow_nonneg (by norm_num) _
      _ ≤ _ := hgeom
  rw [← Finset.sum_filter_add_sum_filter_not t (fun l => m ≤ l + 1 ∧ l ≤ m + 1)]
  linarith only [hnearSum, hfarSum]

/-- A real dyadic matrix bounded by (32) for (|m-l| le 1) and by
(2^{-2max(m,l)}) otherwise has a bilinear bound uniform over both finite index sets. -/
theorem abs_sum_mul_mul_le_dyadic (s t : Finset ℕ)
    (K : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (hnear : ∀ m ∈ s, ∀ l ∈ t, m ≤ l + 1 ∧ l ≤ m + 1 → |K m l| ≤ 32)
    (hfar : ∀ m ∈ s, ∀ l ∈ t, ¬ (m ≤ l + 1 ∧ l ≤ m + 1) →
      |K m l| ≤ (2 : ℝ) ^ (-(2 * (↑(max m l) : ℤ)))) :
    |∑ m ∈ s, ∑ l ∈ t, K m l * a m * b l| ≤
      (292 / 3 : ℝ) * Real.sqrt (∑ m ∈ s, a m ^ 2) * Real.sqrt (∑ l ∈ t, b l ^ 2) := by
  refine abs_sum_mul_mul_le_of_row_col_bounds s t K a b (by norm_num)
    (fun m hm => sum_abs_dyadic_row_le t m (K m) (hnear m hm) (hfar m hm)) ?_
  intro l hl
  apply sum_abs_dyadic_row_le s l (fun m => K m l)
  · intro m hm h
    exact hnear m hm l hl ⟨h.2, h.1⟩
  · intro m hm h
    rw [max_comm l m]
    exact hfar m hm l hl fun h' => h ⟨h'.2, h'.1⟩

end NLW
