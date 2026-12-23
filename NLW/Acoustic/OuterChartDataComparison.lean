module

public import NLW.Acoustic.OuterChartDataCollar

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison with the transition layer at the initial section

Section 4.3, (4.16) and the data (4.24). This file defines the velocity gap and the potential gap
between the transition layer and the outgoing data. It also proves auxiliary bounds for words of
derivatives and the smoothness of the potential gap. The comparison functions of
`OuterInitialLayer.Matches` are constructed in `OuterChartDataLayerMatch`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₂ Y₁ Y : P → Set (ℝ × ℝ)} {χ χ₂ heat Γ : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ γ₀ Γmax ℓ : ℝ} {X : OuterChartTransition P}
  {e : ℕ → ℝ}

/-- The velocity of the transition layer minus the outgoing velocity on the graphs,
as a function of `r = s / ε²`. -/
@[expose] noncomputable def outerChartVelocityGap (N Λ : ℕ) (ε : P → ℝ) (lam : P → ℝ × ℝ → ℝ)
    (Y₁ : P → Set (ℝ × ℝ)) (χ heat Γ : P → ℝ × ℝ → ℝ) (E : OuterChartEntry P)
    (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ) (X : OuterChartTransition P) (e : ℕ → ℝ)
    (p : OuterChartIndexed e ε) (q : OuterChartPoint) : ℝ :=
  outerChartLayerVelocity ε E X (fun i z ↦ Γ i z.1) p.1.1 p.1.2 q -
    outerChartVelocity N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p)
      (ε p.1.2 * X.graph p.1.1 p.1.2 q, q.2)

/-- The potential of the transition layer minus the outgoing potential on the
graphs, as a function of `r = s / ε²`. -/
@[expose] noncomputable def outerChartPotentialGap (N Λ : ℕ) (ε : P → ℝ)
    (lam : P → ℝ × ℝ → ℝ) (Y₁ : P → Set (ℝ × ℝ)) (χ heat : P → ℝ × ℝ → ℝ)
    (E : OuterChartEntry P) (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ)
    (X : OuterChartTransition P) (e : ℕ → ℝ) (p : OuterChartIndexed e ε)
    (q : OuterChartPoint) : ℝ :=
  outerChartLayerPotential ε E X p.1.1 p.1.2 q -
    outerChartPotential N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p)
      (ε p.1.2 * X.graph p.1.1 p.1.2 q, q.2)

/-- Words in the coordinate directions of a family with bounded derivatives. -/
theorem outerChart_word_bounded {P : Type*} {g : P → InwardTraceParameters → ℝ}
    (hs : ∀ i, ContDiff ℝ ∞ (g i)) (hb : ∀ k : ℕ, ∃ C, ∀ i z, ‖iteratedFDeriv ℝ k (g i) z‖ ≤ C)
    (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ i x, ∀ u : List BootLetter, u.length ≤ m →
      |outerChartWord outerChartDirection u (g i) x| ≤ C := by
  choose C hC using hb
  refine ⟨∑ k ∈ Finset.range (m + 1), |C k| * 8 ^ k,
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun i x u hu ↦ ?_⟩
  refine (abs_outerChartWord_le_iteratedFDeriv (hs i) u norm_outerChartDirection_le x).trans ?_
  refine (mul_le_mul_of_nonneg_right ((hC _ i x).trans (le_abs_self _)) (by positivity)).trans ?_
  exact Finset.single_le_sum (f := fun k ↦ |C k| * (8 : ℝ) ^ k) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))

/-- A uniform bound for finitely many orders. -/
theorem outerChart_finite_orders {P F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : P → F → ℝ} (m : ℕ) (hb : ∀ k, 1 ≤ k → ∃ C, ∀ i z, ‖iteratedFDeriv ℝ k (g i) z‖ ≤ C) :
    ∃ C, 0 ≤ C ∧ ∀ k, 1 ≤ k → k ≤ m → ∀ i z, ‖iteratedFDeriv ℝ k (g i) z‖ ≤ C := by
  choose! C hC using hb
  refine ⟨∑ k ∈ Finset.range (m + 1), |C k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun k h₁ hk i z ↦ ((hC k h₁ i z).trans (le_abs_self _)).trans (Finset.single_le_sum
      (f := fun k ↦ |C k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))⟩

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X)
include H hN hΛ hX

/-- The potential gap is smooth near the initial section over the charts. -/
theorem contDiffOn_potentialGap (he : ∀ n, e n ≤ X.threshold n)
    (hI : OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e)) (p : OuterChartIndexed e ε) :
    ContDiffOn ℝ ∞ (outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p)
      (outerChartBand (outerChartStart p.1.1) (Y p.1.2)) := by
  let v : {i // ε i ≤ X.threshold p.1.1} → P := Subtype.val
  have H' := H.reindex v
  let i₀ : {i // ε i ≤ X.threshold p.1.1} := ⟨p.1.2, p.2.trans (he _)⟩
  have hM := fun i : {i // ε i ≤ X.threshold p.1.1} ↦ hX.small p.1.1 i.1 i.2
  have hb : ∀ i : {i // ε i ≤ X.threshold p.1.1}, |ε i.1| ≤ 1 := fun i ↦ by
    rw [abs_of_pos (H.entry.small i.1).1]
    exact (H.entry.small i.1).2
  have hA := ((hX.moving p.1.1).graph_bounded (fun i ↦ H.entry.isOpen i.1) hb 0).1 i₀
  have hpt : ContDiffOn ℝ ∞ (fun q : OuterChartPoint ↦
      ((ε p.1.2 * X.graph p.1.1 p.1.2 q, q.2) : OutgoingJetPoint))
        (outerChartBand (outerChartStart p.1.1) (Y p.1.2)) :=
    (contDiffOn_const.mul hA).prodMk contDiff_snd.contDiffOn
  have hmem (q) (hq : q ∈ outerChartBand (outerChartStart p.1.1) (Y p.1.2)) :
      ((X.graph p.1.1 p.1.2 q, q.2) : OutgoingJetPoint) ∈
        outerChartStrip (X.size p.1.1) (Y p.1.2) :=
    ⟨(hX.moving p.1.1).graph_mem i₀ q hq, hq.2⟩
  have h₁ := (H.entry.inward_smooth p.1.2).comp hpt fun q hq ↦
    (H'.entry.stretch_near hM i₀ (hmem q hq)).1
  have h₂ : ContDiffOn ℝ ∞ (outerChartPotential N Λ (ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p)) (outerChartJetDomain (ε p.1.2)) :=
    fun x hx ↦ (hI.potential_smooth hN hΛ p hx).contDiffWithinAt
  have h₃ := h₂.comp hpt fun q hq ↦ H'.entry.stretch_jet hM i₀ (hmem q hq)
  exact (h₁.add (contDiffOn_const.mul ((hX.pot p.1.1 0).1 i₀))).sub h₃

end OuterChartArrival

end NLW
