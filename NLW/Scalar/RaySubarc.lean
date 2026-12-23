module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Set.Disjoint
import Mathlib.Tactic.Linarith

/-! # A ray subarc outside the visited balls

An arclength interval argument for Section 7.4. It uses five equally spaced test intervals.
-/

public section

namespace NLW

/-- If each bad-time set has diameter at most `3 * d / 5` and distinct sets are
separated by at least `d / 2`, a closed subinterval of `[0, 2 * d]` of length
`d / 10` avoids their union. -/
theorem exists_ray_subarc_disjoint_iUnion {ι : Type*} (bad : ι → Set ℝ)
    {d : ℝ} (hd : 0 < d)
    (hdiam : ∀ i ⦃s t⦄, s ∈ bad i → t ∈ bad i → |s - t| ≤ 3 * d / 5)
    (hsep : ∀ ⦃i j⦄, i ≠ j → ∀ ⦃s t⦄, s ∈ bad i → t ∈ bad j → d / 2 ≤ |s - t|) :
    ∃ a, Set.Icc a (a + d / 10) ⊆ Set.Icc 0 (2 * d) ∧
      Disjoint (Set.Icc a (a + d / 10)) (⋃ i, bad i) := by
  by_contra hnone
  have hit (a : ℝ) (ha : 0 ≤ a) (harc : a + d / 10 ≤ 2 * d) :
      ∃ t i, t ∈ Set.Icc a (a + d / 10) ∧ t ∈ bad i := by
    by_contra hmiss
    apply hnone
    refine ⟨a, Set.Icc_subset_Icc ha harc, Set.disjoint_left.mpr ?_⟩
    intro t ht hbad
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hbad
    exact hmiss ⟨t, i, ht, hi⟩
  have same_index {a b s t : ℝ} {i j : ι} (hab : b - a = d / 4)
      (hs : s ∈ Set.Icc a (a + d / 10)) (ht : t ∈ Set.Icc b (b + d / 10))
      (hsi : s ∈ bad i) (htj : t ∈ bad j) : i = j := by
    have hclose : |s - t| < d / 2 := abs_lt.mpr
      ⟨by linarith only [hd, hab, hs.1, ht.2], by linarith only [hd, hab, hs.2, ht.1]⟩
    by_contra hne
    exact (not_le_of_gt hclose) (hsep hne hsi htj)
  obtain ⟨t₀, i₀, ht₀, hi₀⟩ := hit 0 le_rfl (by linarith only [hd])
  obtain ⟨t₁, i₁, ht₁, hi₁⟩ := hit (d / 4) (by linarith only [hd]) (by linarith only [hd])
  obtain ⟨t₂, i₂, ht₂, hi₂⟩ := hit (d / 2) (by linarith only [hd]) (by linarith only [hd])
  obtain ⟨t₃, i₃, ht₃, hi₃⟩ := hit (3 * d / 4) (by linarith only [hd]) (by linarith only [hd])
  obtain ⟨t₄, i₄, ht₄, hi₄⟩ := hit d hd.le (by linarith only [hd])
  have h04 : i₀ = i₄ := calc
    i₀ = i₁ := same_index (by linarith only) ht₀ ht₁ hi₀ hi₁
    _ = i₂ := same_index (by linarith only) ht₁ ht₂ hi₁ hi₂
    _ = i₃ := same_index (by linarith only) ht₂ ht₃ hi₂ hi₃
    _ = i₄ := same_index (by linarith only) ht₃ ht₄ hi₃ hi₄
  rw [← h04] at hi₄
  have hspan := (le_abs_self (t₄ - t₀)).trans (hdiam i₀ hi₄ hi₀)
  linarith only [hd, ht₀.2, ht₄.1, hspan]

end NLW
