module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decay of the dyadic heat series -/

public section

namespace NLW

private theorem exp_neg_quarter_weight_bound (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 4 * Real.exp (-x / 4) ≤
      (Real.exp (1 / 4) * (4 : ℝ) ^ (4 + (j + 2)) * (Nat.factorial (4 + (j + 2)) : ℝ)) /
        (1 + x) ^ (j + 2) := by
  have hx1 : 0 < 1 + x := by positivity
  have hfactorial : 0 < (Nat.factorial (4 + (j + 2)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := Real.pow_div_factorial_le_exp (x := (1 + x) / 4) (by positivity) (4 + (j + 2))
  rw [div_pow, div_div] at h
  have hp := (div_le_iff₀ (mul_pos (by positivity : 0 < (4 : ℝ) ^ (4 + (j + 2))) hfactorial)).mp h
  rw [show -x / 4 = 1 / 4 - (1 + x) / 4 by ring, Real.exp_sub]
  apply (le_div_iff₀ (pow_pos hx1 _)).mpr
  calc
    (1 + x) ^ 4 * (Real.exp (1 / 4) / Real.exp ((1 + x) / 4)) * (1 + x) ^ (j + 2) =
        (1 + x) ^ (4 + (j + 2)) * (Real.exp (1 / 4) / Real.exp ((1 + x) / 4)) := by
      rw [pow_add (1 + x) 4 (j + 2)]
      ac_rfl
    _ ≤ (Real.exp ((1 + x) / 4) *
          ((4 : ℝ) ^ (4 + (j + 2)) * (Nat.factorial (4 + (j + 2)) : ℝ))) *
          (Real.exp (1 / 4) / Real.exp ((1 + x) / 4)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by field_simp [ne_of_gt (Real.exp_pos ((1 + x) / 4))]

private theorem dyadic_heat_tsum_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      Summable (fun n : ℕ => (1 + (4 : ℝ) ^ n * t) ^ 4 * Real.exp (-((4 : ℝ) ^ n * t) / 4)) ∧
      (∑' n : ℕ, (1 + (4 : ℝ) ^ n * t) ^ 4 * Real.exp (-((4 : ℝ) ^ n * t) / 4)) ≤
        C / ((1 + t) ^ j * t ^ 2) := by
  let A : ℝ := Real.exp (1 / 4) * (4 : ℝ) ^ (4 + (j + 2)) * (Nat.factorial (4 + (j + 2)) : ℝ)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hgeom : Summable (fun n : ℕ => (1 / 16 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨A * (1 - 1 / 16)⁻¹, mul_nonneg hA (by norm_num), fun t ht => ?_⟩
  have hmajorant (n : ℕ) :
      (1 + (4 : ℝ) ^ n * t) ^ 4 * Real.exp (-((4 : ℝ) ^ n * t) / 4) ≤
        (A / ((1 + t) ^ j * t ^ 2)) * (1 / 16 : ℝ) ^ n := by
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have hx : 0 ≤ (4 : ℝ) ^ n * t := by positivity
    have hbase : 1 + t ≤ 1 + (4 : ℝ) ^ n * t := by
      simpa only [one_mul] using
        add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_right h4 ht.le)
    have hdenom :
        (1 + t) ^ j * ((4 : ℝ) ^ n * t) ^ 2 ≤ (1 + (4 : ℝ) ^ n * t) ^ (j + 2) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _)
        (pow_le_pow_left₀ hx (le_add_of_nonneg_left zero_le_one) _)
        (by positivity) (by positivity)
    calc
      _ ≤ A / (1 + (4 : ℝ) ^ n * t) ^ (j + 2) := exp_neg_quarter_weight_bound j hx
      _ ≤ A / ((1 + t) ^ j * ((4 : ℝ) ^ n * t) ^ 2) :=
        div_le_div_of_nonneg_left hA (by positivity) hdenom
      _ = _ := by
        have hpow : ((4 : ℝ) ^ n * t) ^ 2 = (16 : ℝ) ^ n * t ^ 2 := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
          norm_num
        rw [hpow, div_pow, one_pow]
        field_simp
  have hsum := (hgeom.mul_left (A / ((1 + t) ^ j * t ^ 2))).of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (Real.exp_pos _).le) hmajorant
  refine ⟨hsum, (hsum.tsum_le_tsum hmajorant (hgeom.mul_left _)).trans_eq ?_⟩
  rw [hgeom.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- The dyadic heat series is summable for times at least one, with its sum bounded by
a constant divided by the prescribed power of one plus time. -/
theorem summable_dyadic_heat_and_tsum_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      Summable (fun n : ℕ => (1 + (4 : ℝ) ^ n * t) ^ 4 * Real.exp (-((4 : ℝ) ^ n * t) / 4)) ∧
      (∑' n : ℕ, (1 + (4 : ℝ) ^ n * t) ^ 4 * Real.exp (-((4 : ℝ) ^ n * t) / 4)) ≤
        C / (1 + t) ^ j := by
  obtain ⟨C, hC, h⟩ := dyadic_heat_tsum_bound j
  refine ⟨C, hC, fun t ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hs, hb⟩ := h t ht0
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  refine ⟨hs, hb.trans (div_le_div_of_nonneg_left hC (by positivity) ?_)⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ht2 (by positivity : 0 ≤ (1 + t) ^ j)

/-- At every positive time the dyadic heat series is summable and bounded by a fixed
constant times the inverse square of time. -/
theorem summable_dyadic_heat_and_tsum_le_inv_sq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      Summable (fun n : ℕ => (1 + (4 : ℝ) ^ n * t) ^ 4 * Real.exp (-((4 : ℝ) ^ n * t) / 4)) ∧
      (∑' n : ℕ, (1 + (4 : ℝ) ^ n * t) ^ 4 * Real.exp (-((4 : ℝ) ^ n * t) / 4)) ≤
        C / t ^ 2 := by
  simpa only [pow_zero, one_mul] using dyadic_heat_tsum_bound 0

end NLW
