module

public import NLW.Scalar.FrequencySum
public import NLW.Scalar.Thresholds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NLW.Scalar.WeightCost

/-! # The pointwise product weight bound for frequency sums

At each fixed time, the estimate holds for any finite set of active levels.
Its constant is independent of the choice of activation delays.
-/

public section

namespace NLW

open scoped BigOperators

/-- For a nonempty sum of at most `p + 1` frequencies, the output weight
`W_+ d₄` is bounded by `(p + 1)^4 H^(-1/32)` times `W_o d₄` at a largest
input bracket. Each active increment is bounded by `(δ / 32) * a`. -/
theorem exists_max_japaneseBracket_weighted_sum_le
    {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (hs : s.Nonempty) (ξ : ι → E) (p : ℕ)
    (hp : 1 ≤ p) (hcard : s.card ≤ p + 1)
    {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ C h δ a : ℝ}
    (hC : 1 ≤ C) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hK : ∀ i, 0 ≤ K i)
    (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hΔ : ∀ i ∈ levels, 0 ≤ Δ i ∧ Δ i ≤ (δ / 32) * a) :
    let H := h * Real.exp (-δ * a)
    ∃ i ∈ s, (∀ j ∈ s, japaneseBracket (ξ j) ≤ japaneseBracket (ξ i)) ∧
      thresholdWeightPlus levels K Δ F₀ C H (japaneseBracket (∑ j ∈ s, ξ j)) *
          thresholdD4 H (japaneseBracket (∑ j ∈ s, ξ j)) ≤
        ((p : ℝ) + 1) ^ 4 * H ^ (-(1 / 32) : ℝ) *
          thresholdWeightOut levels K Δ F₀ C H (japaneseBracket (ξ i)) *
          thresholdD4 H (japaneseBracket (ξ i)) := by
  intro H
  obtain ⟨i, hi, hmax, hsum⟩ := exists_max_japaneseBracket_sum_le s hs ξ
  have hcardReal : (s.card : ℝ) ≤ (p : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le.mpr hcard : (s.card : ℝ) ≤ ((p + 1 : ℕ) : ℝ))
  have hfreq : japaneseBracket (∑ j ∈ s, ξ j) ≤ ((p : ℝ) + 1) * japaneseBracket (ξ i) :=
    (japaneseBracket_sum_le s hs ξ).trans
      (hsum.trans (mul_le_mul_of_nonneg_right hcardReal (japaneseBracket_pos (ξ i)).le))
  have hH : 0 ≤ H := (mul_pos hh (Real.exp_pos _)).le
  have hpReal : (1 : ℝ) ≤ p := by
    simpa only [Nat.cast_one] using (Nat.cast_le.mpr hp : ((1 : ℕ) : ℝ) ≤ p)
  have hsep (j k : ℕ) (hjk : j < k) : 4 * ((p : ℝ) + 1) * C ^ 2 * K j ≤ K k :=
    (threshold_separations_of_succ hC hpReal hK hgap hjk).2
  have hcost : Real.exp ((δ / 32) * a) ≤ H ^ (-(1 / 32) : ℝ) :=
    exp_increment_le_rpow_scale hh hh₁
  have hweight : 0 ≤ thresholdWeightOut levels K Δ F₀ C H (japaneseBracket (ξ i)) :=
    (Real.exp_pos _).le
  have hd4 : 0 ≤ thresholdD4 H (japaneseBracket (ξ i)) :=
    add_nonneg zero_le_one (pow_nonneg (mul_nonneg (pow_nonneg hH _) (japaneseBracket_pos _).le) _)
  refine ⟨i, hi, hmax, ?_⟩
  calc
    _ ≤ ((p : ℝ) + 1) ^ 4 * Real.exp ((δ / 32) * a) *
          thresholdWeightOut levels K Δ F₀ C H (japaneseBracket (ξ i)) *
          thresholdD4 H (japaneseBracket (ξ i)) :=
      threshold_product_weight (zero_lt_one.trans_le hC) hH (Nat.cast_nonneg p)
        (japaneseBracket_pos _).le hfreq (mul_nonneg (div_nonneg hδ (by norm_num)) ha) hΔ
        (fun j _ k _ hjk ↦ hsep j k hjk)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcost (pow_nonneg (add_nonneg (Nat.cast_nonneg p) zero_le_one) _))
        hweight) hd4

end NLW
