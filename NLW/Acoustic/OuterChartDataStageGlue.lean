module

public import NLW.Acoustic.OuterChartDataSlope
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! # A sequence of families in one family

The constants of Section 4.4 are chosen before the length of the inward history. For this a sequence
of families of functions, one for each number `n`, is considered as one family. Its derivatives
through order `m` are bounded if each family has bounds of its own and if the bounds of the families
with `n ≥ m` have a common constant. The second condition holds for small `ε`, when for each order
there is a common constant for small `ε`: the number `n` is large compared with the order, up to
finitely many `n`.
-/

public section

namespace NLW

open Set
open scoped BigOperators ContDiff

variable {P : ℕ → Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The families `g n` as one family. Each has bounded derivatives through order `m`, and `C` is a common bound
of the families with `n ≥ m`. -/
theorem OuterChartJetBounded.sigma {m : ℕ} {V K : ∀ n, P n → Set E} {g : ∀ n, P n → E → ℝ}
    (h : ∀ n, OuterChartJetBounded m (V n) (K n) (g n)) {C : ℝ}
    (hC : ∀ n, m ≤ n → ∀ i, ∀ z ∈ K n i, ∀ l ≤ m, ‖iteratedFDeriv ℝ l (g n i) z‖ ≤ C) :
    OuterChartJetBounded m (fun p : Σ n, P n ↦ V p.1 p.2) (fun p ↦ K p.1 p.2) fun p ↦ g p.1 p.2 := by
  choose hs D hD using h
  refine ⟨fun p ↦ hs p.1 p.2, |C| + ∑ n ∈ Finset.range m, |D n|, fun l hl p z hz ↦ ?_⟩
  have h₀ : 0 ≤ ∑ n ∈ Finset.range m, |D n| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hp : m ≤ p.1
  · linarith [hC p.1 hp p.2 z hz l hl, le_abs_self C]
  · have h₁ := Finset.single_le_sum (f := fun n ↦ |D n|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (not_le.mp hp))
    linarith [hD p.1 l hl p.2 z hz, le_abs_self (D p.1), abs_nonneg C]

/-- If for all `n` and `m` a condition holds for all numbers below a threshold, then for each `n` there is one
threshold for the conditions with `m ≤ n`. -/
theorem exists_outerChart_thresholds {Q : ℕ → ℕ → ℝ → Prop}
    (hQ : ∀ n m, ∃ t > (0 : ℝ), ∀ s ≤ t, Q n m s) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ ∀ n m, m ≤ n → ∀ s ≤ e n, Q n m s := by
  choose t ht hQ using hQ
  have hne (n : ℕ) : (Finset.range (n + 1)).Nonempty := Finset.nonempty_range_add_one
  refine ⟨fun n ↦ (Finset.range (n + 1)).inf' (hne n) (t n), fun n ↦
    (Finset.lt_inf'_iff _).mpr fun m _ ↦ ht n m, fun n m hm s hs ↦ hQ n m s (hs.trans ?_)⟩
  exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

end NLW
