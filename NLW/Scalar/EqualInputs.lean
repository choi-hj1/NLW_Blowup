module

public import NLW.Scalar.WeightedFrequencySum
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fintype.Fin

/-! # The product weight bound for equal input frequencies -/

public section

namespace NLW

open scoped BigOperators

/-- The Section 9.4 product weight bound for `n` identical input frequencies, each equal to `x`
scaled by `1 / n`. The output frequency is `x`. -/
theorem japaneseBracket_weighted_sum_le_of_equal_inputs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (hcard : n ≤ p + 1)
    {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ C h δ a : ℝ}
    (hC : 1 ≤ C) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hK : ∀ i, 0 ≤ K i)
    (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hΔ : ∀ i ∈ levels, 0 ≤ Δ i ∧ Δ i ≤ (δ / 32) * a) :
    let H := h * Real.exp (-δ * a)
    let U := fun r : ℝ => thresholdWeightPlus levels K Δ F₀ C H r * thresholdD4 H r
    let V := fun r : ℝ => thresholdWeightOut levels K Δ F₀ C H r * thresholdD4 H r
    let A := ((p : ℝ) + 1) ^ 4 * H ^ (-(1 / 32) : ℝ)
    U (japaneseBracket x) ≤ A * V (japaneseBracket ((n : ℝ)⁻¹ • x)) := by
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hnReal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsum : (∑ _j : Fin n, (n : ℝ)⁻¹ • x) = x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ hnReal x
  obtain ⟨_, _, _, hle⟩ := exists_max_japaneseBracket_weighted_sum_le Finset.univ hnonempty
    (fun _ => (n : ℝ)⁻¹ • x) p hp (by simpa only [Finset.card_univ, Fintype.card_fin] using hcard)
    hC hh hh₁ hδ ha hK hgap hΔ
  simpa only [hsum, mul_assoc] using hle

end NLW
