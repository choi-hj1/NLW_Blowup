module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Derivative bounds for a band heat multiplier -/

public section

open Filter Topology
open scoped BigOperators

namespace NLW

/-- Strictly below the lower cutoff, every iterated derivative of the heat-weighted
symbol vanishes by eventual equality with zero. -/
theorem iteratedDeriv_heat_mul_eq_zero_of_lt {g : ℝ → ℝ} {a : ℝ}
    (hzero : ∀ x ≤ a, g x = 0) (t : ℝ) (n : ℕ) {x : ℝ} (hx : x < a) :
    iteratedDeriv n (fun y => Real.exp (-t * y) * g y) x = 0 := by
  have hloc : (fun y => Real.exp (-t * y) * g y) =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    show Real.exp (-t * y) * g y = 0
    rw [hzero y (le_of_lt hy), mul_zero]
  rw [hloc.iteratedDeriv_eq n, iteratedDeriv_const_zero]

/-- On the nonnegative half-line, the order-`n` derivative of a heat-weighted symbol
vanishing on `(-∞, a]` gains the factor `exp (-t * a)` at a cost of `(1 + t)^n`. -/
theorem abs_iteratedDeriv_heat_mul_le {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g)
    {a B t : ℝ} (hzero : ∀ x ≤ a, g x = 0)
    (hB : ∀ k ≤ n, ∀ x ≥ 0, |iteratedDeriv k g x| ≤ B) (ht : 0 ≤ t)
    {x : ℝ} (hx : 0 ≤ x) :
    |iteratedDeriv n (fun y => Real.exp (-t * y) * g y) x| ≤
      B * (1 + t) ^ n * Real.exp (-t * a) := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le n) x hx)
  by_cases hxa : x < a
  · rw [iteratedDeriv_heat_mul_eq_zero_of_lt hzero t n hxa, abs_zero]
    exact mul_nonneg (mul_nonneg hB₀ (pow_nonneg (add_nonneg zero_le_one ht) _))
      (Real.exp_pos _).le
  · have hexp : ContDiff ℝ n (fun y : ℝ => Real.exp (-t * y)) :=
      (contDiff_const.mul contDiff_id).exp
    have hexp_le : Real.exp (-t * x) ≤ Real.exp (-t * a) :=
      Real.exp_le_exp_of_le (mul_le_mul_of_nonpos_left (le_of_not_gt hxa) (neg_nonpos.mpr ht))
    rw [iteratedDeriv_fun_mul hexp.contDiffAt hg.contDiffAt]
    simp only [iteratedDeriv_exp_const_mul]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * ((-t) ^ i * Real.exp (-t * x)) *
            iteratedDeriv (n - i) g x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          ((n.choose i : ℝ) * t ^ i) * (Real.exp (-t * a) * B) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg ht,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
          mul_assoc ((n.choose i : ℝ) * t ^ i)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hexp_le (hB (n - i) (Nat.sub_le n i) x hx)
            (abs_nonneg _) (Real.exp_pos _).le)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _))
      _ = B * (1 + t) ^ n * Real.exp (-t * a) := by
        have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * t ^ i) =
            (1 + t) ^ n := by
          rw [add_comm 1 t, add_pow]
          apply Finset.sum_congr rfl
          intro i _
          simp only [one_pow, mul_one, mul_comm]
        rw [← Finset.sum_mul, hsum]
        ring

/-- Multiplication by `exp (-t * x)` preserves the `C⁴` regularity and upper cutoff of
a band symbol. The values and the second through fourth derivatives satisfy the
bounds used for compact zonal symbols. -/
theorem band_heat_symbol_bounds {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    (hlo : ∀ x ≤ 1 / 4, g x = 0) (hhi : ∀ x ≥ 2, g x = 0)
    {B t : ℝ} (ht : 0 ≤ t)
    (hB : ∀ x ≥ 0, |g x| ≤ B ∧ |deriv g x| ≤ B ∧ |deriv (deriv g) x| ≤ B ∧
      |deriv (deriv (deriv g)) x| ≤ B ∧ |deriv (deriv (deriv (deriv g))) x| ≤ B) :
    let m := fun x => Real.exp (-t * x) * g x
    let C := 16 * B * (1 + t) ^ 4 * Real.exp (-t / 4)
    ContDiff ℝ 4 m ∧ (∀ x ≥ 2, m x = 0) ∧
      ∀ x ≥ 0, |m x| ≤ C ∧ |deriv (deriv m) x| ≤ C ∧
        |deriv (deriv (deriv m)) x| ≤ C ∧ |deriv (deriv (deriv (deriv m))) x| ≤ C := by
  intro m C
  have hexp : ContDiff ℝ 4 (fun x : ℝ => Real.exp (-t * x)) :=
    (contDiff_const.mul contDiff_id).exp
  refine ⟨hexp.mul hg, (fun x hx => mul_eq_zero_of_right _ (hhi x hx)), ?_⟩
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  have hiter (k : ℕ) (hk : k ≤ 4) (x : ℝ) (hx : 0 ≤ x) :
      |iteratedDeriv k g x| ≤ B := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · simpa only [iteratedDeriv_zero] using (hB x hx).1
    · simpa only [iteratedDeriv_one] using (hB x hx).2.1
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (hB x hx).2.2.1
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (hB x hx).2.2.2.1
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (hB x hx).2.2.2.2
  intro x hx
  have hbound (k : ℕ) (hk : k ≤ 4) : |iteratedDeriv k m x| ≤ C := by
    have hgk : ContDiff ℝ k g := hg.of_le (by exact_mod_cast hk)
    have hpow : (1 + t) ^ k ≤ (1 + t) ^ 4 :=
      pow_le_pow_right₀ (le_add_of_nonneg_right ht) hk
    have harg : -t * (1 / 4) = -t / 4 := by ring
    calc
      _ ≤ B * (1 + t) ^ k * Real.exp (-t / 4) := by
        rw [← harg]
        exact abs_iteratedDeriv_heat_mul_le hgk hlo
          (fun j hj => hiter j (hj.trans hk)) ht hx
      _ ≤ B * (1 + t) ^ 4 * Real.exp (-t / 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB₀) (Real.exp_pos _).le
      _ ≤ C := by
        dsimp only [C]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB₀ (by norm_num))
            (pow_nonneg (add_nonneg zero_le_one ht) _))
          (Real.exp_pos _).le
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    And.intro (hbound 0 (by decide))
      (And.intro (hbound 2 (by decide)) (And.intro (hbound 3 (by decide)) (hbound 4 le_rfl)))

end NLW
