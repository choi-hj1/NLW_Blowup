module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section

namespace NLW

open Set

/-- An attainable time exists at the horizon if attainability is preserved by
shortening and extends strictly past every bound below which all times are attainable. -/
theorem exists_at_horizon_of_strict_extension {a D : ℝ} (haD : a < D)
    {P : ℝ → Prop} (hinit : ∃ t, a < t ∧ P t)
    (hshort : ∀ s t, a < s → s ≤ t → P t → P s)
    (hext : ∀ b, a < b → b ≤ D → (∀ t ∈ Ioo a b, P t) →
      ∃ d, b < d ∧ P d) : P D := by
  let S : Set ℝ := {t | t ∈ Ioc a D ∧ P t}
  have hS : S.Nonempty := by
    obtain ⟨t, hat, ht⟩ := hinit
    by_cases htD : t ≤ D
    · exact ⟨t, ⟨⟨hat, htD⟩, ht⟩⟩
    · exact ⟨D, ⟨⟨haD, le_rfl⟩, hshort D t haD (le_of_lt (lt_of_not_ge htD)) ht⟩⟩
  have hbound : ∀ x ∈ S, x ≤ D := by
    intro x hx
    exact hx.1.2
  have hB : BddAbove S := ⟨D, hbound⟩
  let b : ℝ := sSup S
  have hab : a < b := by
    obtain ⟨x, hx⟩ := hS
    exact lt_of_lt_of_le hx.1.1 (le_csSup hB hx)
  have hbD : b ≤ D := csSup_le hS hbound
  have habove : ∀ t, t < b → ∃ x ∈ S, t < x := by
    intro t htb
    by_contra hn
    have hub : ∀ x ∈ S, x ≤ t := by
      intro x hx
      exact le_of_not_gt (fun htx => hn ⟨x, hx, htx⟩)
    exact (not_lt_of_ge (csSup_le hS hub)) htb
  have hbelow : ∀ t ∈ Ioo a b, P t := by
    intro t ht
    obtain ⟨x, hx, htx⟩ := habove t ht.2
    exact hshort t x ht.1 (le_of_lt htx) hx.2
  obtain ⟨d, hbd, hd⟩ := hext b hab hbD hbelow
  have hDd : D ≤ d := by
    by_contra hn
    have hdS : d ∈ S :=
      ⟨⟨lt_trans hab hbd, le_of_lt (lt_of_not_ge hn)⟩, hd⟩
    exact (not_lt_of_ge (le_csSup hB hdS)) hbd
  exact hshort D d haD hDd hd

end NLW
