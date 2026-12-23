module

public import NLW.Scalar.SourceNorm

/-! # Finite sums in the weighted source space -/

public section

open MeasureTheory

namespace NLW

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure (ℝ × Space)} {scale exponent : ℝ → ℝ} {W : ℝ × Space → ℝ}
variable {u : ι → ℝ × Space → E}

/-- A finite sum preserves both weighted `L²` memberships, and its source norm
is bounded by the sum of the individual source norms. -/
theorem memLp_sourceX_sum_le (s : Finset ι)
    (h₀ : ∀ i ∈ s, MemLp (sourceX0Profile scale W (u i)) 2 μ)
    (h₁ : ∀ i ∈ s, MemLp (sourceHighProfile scale exponent (u i)) 2 μ) :
    MemLp (sourceX0Profile scale W (∑ i ∈ s, u i)) 2 μ ∧
      MemLp (sourceHighProfile scale exponent (∑ i ∈ s, u i)) 2 μ ∧
      sourceX μ scale exponent W (∑ i ∈ s, u i) ≤
        ∑ i ∈ s, sourceX μ scale exponent W (u i) := by
  have hfull : sourceX0Profile scale W (∑ i ∈ s, u i) =
      ∑ i ∈ s, sourceX0Profile scale W (u i) := by
    funext z
    simp only [sourceX0Profile, Finset.sum_apply, Finset.smul_sum]
  have hhigh : sourceHighProfile scale exponent (∑ i ∈ s, u i) =
      ∑ i ∈ s, sourceHighProfile scale exponent (u i) := by
    funext z
    by_cases hz : z ∈ sourceHighSet scale
    · simp only [sourceHighProfile, Set.indicator_of_mem hz, Finset.sum_apply, Finset.smul_sum]
    · simp only [sourceHighProfile, Set.indicator_of_notMem hz, Finset.sum_apply,
        Finset.sum_const_zero]
  refine ⟨hfull ▸ memLp_finsetSum' s h₀, hhigh ▸ memLp_finsetSum' s h₁, ?_⟩
  unfold sourceX sourceX0 sourceXHigh
  rw [hfull, hhigh, Finset.sum_add_distrib]
  exact add_le_add (lpNorm_sum_le h₀ one_le_two) (lpNorm_sum_le h₁ one_le_two)

/-- A common bound for the summands gives a source norm bound with the
cardinality of the index set as a factor, with both weighted `L²` memberships. -/
theorem memLp_sourceX_sum_le_card_mul (s : Finset ι) {C : ℝ}
    (h₀ : ∀ i ∈ s, MemLp (sourceX0Profile scale W (u i)) 2 μ)
    (h₁ : ∀ i ∈ s, MemLp (sourceHighProfile scale exponent (u i)) 2 μ)
    (hC : ∀ i ∈ s, sourceX μ scale exponent W (u i) ≤ C) :
    MemLp (sourceX0Profile scale W (∑ i ∈ s, u i)) 2 μ ∧
      MemLp (sourceHighProfile scale exponent (∑ i ∈ s, u i)) 2 μ ∧
      sourceX μ scale exponent W (∑ i ∈ s, u i) ≤ (s.card : ℝ) * C := by
  obtain ⟨hfull, hhigh, hsum⟩ := memLp_sourceX_sum_le s h₀ h₁
  refine ⟨hfull, hhigh, hsum.trans ?_⟩
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hC

end NLW
