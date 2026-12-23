module

public import NLW.Acoustic.OuterChartDataTransition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Input bounds uniform in the initial radius

Section 4.3: the outgoing data with both sums (4.18), for all charts and all initial radii `R₀ = n +
2` with `ε ≤ e n`, satisfy the input bounds of the chart system. The numbers `e n` are chosen after
the bounds for the transition layer near `R₀`; the resulting constants do not depend on `R₀`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ : ℝ} {X : OuterChartTransition P}

/-- The pairs of an initial radius and a chart with `ε` below the number `e n`. -/
abbrev OuterChartIndexed (e : ℕ → ℝ) (ε : P → ℝ) : Type _ := {p : ℕ × P // ε p.2 ≤ e p.1}

/-- The coefficients of the combined free trace. -/
@[expose] noncomputable def outerChartFullCoeff (N Λ : ℕ) (ε : P → ℝ) (lam : P → ℝ × ℝ → ℝ)
    (Y₁ : P → Set (ℝ × ℝ)) (χ heat : P → ℝ × ℝ → ℝ) (E : OuterChartEntry P)
    (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ) (X : OuterChartTransition P) {e : ℕ → ℝ}
    (p : OuterChartIndexed e ε) : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ
  | false => outerChartCombined (ε p.1.2)
      (outerChartRefCoeff (10 * N) Λ (ε p.1.2) (outerChartFirstValue χ f p.1.2))
      (outerChartRefCoeff (10 * N) Λ (ε p.1.2)
        (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X p.1.1 p.1.2))
  | true => outerChartRefCoeff (10 * N) Λ (ε p.1.2) fun _ ↦ 0

/-- The outgoing data for an initial radius and a chart. -/
@[expose] noncomputable def outerChartFull (N Λ : ℕ) (ε : P → ℝ) (lam : P → ℝ × ℝ → ℝ)
    (Y₁ : P → Set (ℝ × ℝ)) (χ heat : P → ℝ × ℝ → ℝ) (E : OuterChartEntry P)
    (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ) (X : OuterChartTransition P) (e : ℕ → ℝ) :
    OuterChartIndexed e ε → OuterChartInput :=
  outerChartMatched (fun p ↦ ε p.1.2) (fun p ↦ lam p.1.2) (fun p ↦ Y₁ p.1.2)
    (fun p ↦ χ p.1.2) (fun p ↦ E.mean p.1.2) (fun p ↦ heat p.1.2) (fun p ↦ f p.1.2) ℓ
      (outerChartFullCoeff N Λ ε lam Y₁ χ heat E f ℓ X)

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X)
include H hN hΛ hX

/-- There are numbers `e n`, at most the thresholds of the transition layers, such
that the outgoing data for all initial radii and all charts with `ε ≤ e n` satisfy the
input bounds. The constants do not depend on the initial radius. -/
theorem exists_uniform (ℓ : ℝ) : ∃ e : ℕ → ℝ,
    (∀ n, 0 < e n ∧ e n ≤ X.threshold n) ∧
      OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
        (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e) := by
  choose hs B hB hd using fun n ↦ H.second_decay hN hΛ hX ℓ n
  obtain ⟨e, he, hS⟩ := exists_outerChartDiagonal B hB
  let e' : ℕ → ℝ := fun n ↦ min (e n) (X.threshold n)
  refine ⟨e', fun n ↦ ⟨lt_min (he n).1 (hX.threshold_pos n), min_le_right _ _⟩, ?_⟩
  let j : OuterChartIndexed e' ε → P := fun p ↦ p.1.2
  have H' := H.reindex j
  have ht : OuterChartTraces fun p : OuterChartIndexed e' ε ↦
      outerChartRefCoeff (10 * N) Λ (ε (j p)) (outerChartFirstValue χ f (j p)) :=
    (outerChartFirstValue_traces H.cutoffs H.entry.isOpen H.first H.first_turn N Λ ε).reindex j
  refine outerChartMatched_bounds H'.entry.small H'.entry.envelopes H'.isOpen H'.entry.isOpen
    H'.subset H'.cutoffs H'.heat H'.first ℓ fun b ↦ match b with
      | true => outerChartTraces_zero _ _ _
      | false => outerChartCombined_traces ht
          (fun p m ↦ hs p.1.1 p.1.2 (p.2.trans (min_le_right _ _)) m) fun i d ↦ ?_
  obtain ⟨S, hS₀, hSb⟩ := hS i d
  refine ⟨S, hS₀, fun p m y ↦ ?_⟩
  have hε := H.entry.small p.1.2
  have h₁ := hd p.1.1 p.1.2 (p.2.trans (min_le_right _ _)) i d m y
  have h₂ := hSb p.1.1 (ε p.1.2) hε.1.le (p.2.trans (min_le_left _ _))
  have h₃ : |ε (j p)| = ε p.1.2 := abs_of_pos hε.1
  rw [h₃]
  refine (mul_le_mul_of_nonneg_left h₁ hε.1.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (outerChartLabelWeight_nonneg m)

/-- The potential with the combined trace is the potential with the two traces. -/
theorem full_potential (ℓ : ℝ) {e : ℕ → ℝ} (he : ∀ n, e n ≤ X.threshold n)
    (p : OuterChartIndexed e ε) (x : OutgoingJetPoint) :
    outerChartPotential N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) x =
      outerChartPotential N Λ (ε p.1.2) (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ
        (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X p.1.1) p.1.2) x := by
  let v : {i // ε i ≤ X.threshold p.1.1} → P := Subtype.val
  have H' := H.reindex v
  have hL := hX.landing H.entry.isOpen H.entry.small p.1.1
  have ht₁ := (outerChartFirstValue_traces H.cutoffs H.entry.isOpen H.first H.first_turn N Λ
    ε).reindex v
  have ht₂ := H'.second_traces ℓ hN hΛ (fun i ↦ hX.small p.1.1 i.1 i.2) hL
  have h₁ := outerChartTrace_combined (ε := fun i ↦ ε (v i)) ht₁ ht₂ (10 * N) Λ
    ⟨p.1.2, p.2.trans (he _)⟩ x
  rw [outerChartPotential_split, outerChartPotential_split (I := outerChartFirstInput N Λ ε lam
    Y₁ χ heat E f ℓ (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X p.1.1) p.1.2)]
  have h₂ : outerChartTrace (10 * N) Λ (ε p.1.2)
      ((outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p).c true) x = 0 :=
    outerChartTrace_ref_zero _ _ _
  have h₃ : outerChartTrace (10 * N) Λ (ε p.1.2)
      ((outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p).c false) x =
      outerChartTrace (10 * N) Λ (ε p.1.2) ((outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ
        (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X p.1.1) p.1.2).c false) x +
      ε p.1.2 * outerChartTrace (10 * N) Λ (ε p.1.2) ((outerChartFirstInput N Λ ε lam Y₁ χ
        heat E f ℓ (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X p.1.1) p.1.2).c true) x := h₁
  rw [h₂, h₃]
  change _ + _ + _ + _ = outerChartPotential N Λ (ε p.1.2) (outerChartBare (lam p.1.2)) x + _ +
    _ + _
  change outerChartPotential N Λ (ε p.1.2) (outerChartBare (lam p.1.2)) x + _ + _ + _ = _
  have h₄ : (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p).mean x.2.1 =
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ
        (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X p.1.1) p.1.2).mean x.2.1 := rfl
  rw [h₄]
  ring

end OuterChartArrival

end NLW
