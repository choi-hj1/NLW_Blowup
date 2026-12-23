module

public import NLW.Statement

/-! # Nonextension from compact spatial support and endpoint blowup -/

public section

open Set

namespace NLW

/-- If a real-valued field vanishes outside a fixed compact spatial set and has
unbounded absolute values near `T`, no continuous function on `[0, T] × K` can
agree with its restriction to `[0, T) × K`. -/
theorem no_continuous_extension_of_compact_support_limsup {X : Type*} [TopologicalSpace X]
    {T : ℝ} {K : Set X} {u : ℝ → X → ℝ} (hT : 0 < T) (hK : IsCompact K)
    (hzero : ∀ t ∈ Ico 0 T, ∀ x ∉ K, u t x = 0)
    (hlimsup : ∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) :
    ¬ ∃ v : ℝ × X → ℝ, ContinuousOn v (Icc 0 T ×ˢ K) ∧
      EqOn v (Function.uncurry u) (Ico 0 T ×ˢ K) := by
  rintro ⟨v, hv, hagree⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).bddAbove_image hv.abs
  obtain ⟨t, ht, _, x, hlarge⟩ := hlimsup (max 0 B) T hT
  have hx : x ∈ K := by
    by_contra hx
    rw [hzero t ht x hx, abs_zero] at hlarge
    exact (not_lt_of_ge (le_max_left 0 B)) hlarge
  have heq : v (t, x) = u t x := hagree (show (t, x) ∈ Ico 0 T ×ˢ K from ⟨ht, hx⟩)
  have hbound : |v (t, x)| ≤ B := hB ⟨(t, x), ⟨⟨ht.1, ht.2.le⟩, hx⟩, rfl⟩
  rw [heq] at hbound
  exact (not_lt_of_ge (hbound.trans (le_max_right 0 B))) hlarge

/-- The spatial limsup condition of Theorem 1 precludes a longer smooth forward
solution with the same data when the original field has uniform compact spatial support. -/
theorem no_forward_extension_of_compact_support_limsup {p : ℕ} {u₀ u₁ : Space → ℝ}
    {T : ℝ} {K : Set Space} {u : ℝ → Space → ℝ} (hT : 0 < T) (hK : IsCompact K)
    (hzero : ∀ t ∈ Ico 0 T, ∀ x ∉ K, u t x = 0)
    (hlimsup : ∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) :
    ¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
      T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
      ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x := by
  rintro ⟨S, v, hTS, hv, hagree⟩
  apply no_continuous_extension_of_compact_support_limsup hT hK hzero hlimsup
  refine ⟨Function.uncurry v, hv.2.1.continuousOn.mono ?_, ?_⟩
  · intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.trans_lt hTS⟩, mem_univ z.2⟩
  · intro z hz
    exact hagree z.1 hz.1 z.2

end NLW

end
