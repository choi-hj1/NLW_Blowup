module

public import NLW.Scalar.Thresholds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fixed-time bounds for the threshold weights -/

public section

open scoped BigOperators

namespace NLW

/-- Below the earliest scaled threshold, the plus weight is the base exponential. -/
theorem thresholdWeightPlus_eq_exp_of_lt {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ C H freq Kmin : ℝ} (hC : 1 ≤ C) (hK : ∀ i ∈ levels, Kmin ≤ K i)
    (hfreq : H * freq < Kmin / C) :
    thresholdWeightPlus levels K Δ F₀ C H freq = Real.exp F₀ := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hempty : thresholdLevels levels K C⁻¹ (H * freq) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi, htest⟩ := mem_thresholdLevels.mp hi
    rw [inv_mul_eq_div] at htest
    exact (not_lt_of_ge htest) (hfreq.trans_le (div_le_div_of_nonneg_right (hK i hi) hCpos.le))
  simp only [thresholdWeightPlus, thresholdWeight, hempty, Finset.sum_empty, add_zero]

/-- The available level count bounds the weight even when every level contributes. -/
theorem thresholdWeight_le_exp_mul_rpow {levels : Finset ℕ} {K Δ : ℕ → ℝ}
    {F₀ s H freq : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hΔ : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32) :
    thresholdWeight levels K Δ F₀ s H freq ≤ Real.exp F₀ * H ^ (-(levels.card : ℝ) / 32) := by
  let selected := thresholdLevels levels K s (H * freq)
  have hsubset : selected ⊆ levels := fun _ hi ↦ (mem_thresholdLevels.mp hi).1
  have hcap : 0 ≤ Real.log H⁻¹ / 32 := by
    rw [Real.log_inv]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hH.le hH₁)) (by norm_num)
  have hcard : (selected.card : ℝ) ≤ levels.card := Nat.cast_le.mpr (Finset.card_le_card hsubset)
  rw [thresholdWeight, Real.rpow_def_of_pos hH, ← Real.exp_add, Real.exp_le_exp]
  apply add_le_add_right
  change ∑ i ∈ selected, Δ i ≤ Real.log H * (-(levels.card : ℝ) / 32)
  calc
    _ ≤ ∑ _i ∈ selected, Real.log H⁻¹ / 32 :=
      Finset.sum_le_sum fun i hi ↦ hΔ i (hsubset hi)
    _ = (selected.card : ℝ) * (Real.log H⁻¹ / 32) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (levels.card : ℝ) * (Real.log H⁻¹ / 32) := mul_le_mul_of_nonneg_right hcard hcap
    _ = _ := by rw [Real.log_inv]; ring

end NLW
