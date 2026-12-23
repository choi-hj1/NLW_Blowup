module

public import NLW.Acoustic.OuterChartDataUniform
public import NLW.Acoustic.OuterChartDataStart

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The differences to the outgoing profile near the initial section

Section 4.3, Lemma 4.5(ii), for the combined trace: the difference of the velocities and the gap of
the potentials, in the variable `r = s / ε²`, for all initial radii.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ : ℝ} {X : OuterChartTransition P}

/-- The velocity of the transition layer on the graphs, as a function of `r`. -/
@[expose] noncomputable def outerChartLayerVelocity (ε : P → ℝ) (E : OuterChartEntry P)
    (X : OuterChartTransition P) (Γ : P → InwardTraceParameters → ℝ) (n : ℕ) (i : P)
    (q : OuterChartPoint) : ℝ :=
  1 + ε i * E.wave i (ε i * X.graph n i q, q.2) -
    ε i ^ 2 * (layerRoot (Γ i q.2) q.1 + ε i * X.layer n i q)

/-- The potential of the transition layer on the graphs, as a function of `r`. -/
@[expose] noncomputable def outerChartLayerPotential (ε : P → ℝ) (E : OuterChartEntry P)
    (X : OuterChartTransition P) (n : ℕ) (i : P) (q : OuterChartPoint) : ℝ :=
  E.inward i (ε i * X.graph n i q, q.2) + ε i ^ 4 * X.pot n i q

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X)
include H hN hΛ hX

/-- The velocity with the combined trace is the velocity with the two traces. -/
theorem full_velocity (ℓ : ℝ) {e : ℕ → ℝ} (he : ∀ n, e n ≤ X.threshold n)
    (hI : OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e))
    (p : OuterChartIndexed e ε) {x : OutgoingJetPoint}
    (hx : x ∈ outerChartJetDomain (ε p.1.2)) :
    outerChartVelocity N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) x =
      outerChartVelocity N Λ (ε p.1.2) (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ
        (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X p.1.1) p.1.2) x := by
  let v : {i // ε i ≤ X.threshold p.1.1} → P := Subtype.val
  have H' := H.reindex v
  have hL := hX.landing H.entry.isOpen H.entry.small p.1.1
  have hI' := H'.input_bounds ℓ (H'.second_traces ℓ hN hΛ (fun i ↦ hX.small p.1.1 i.1 i.2) hL)
  have h₁ := hI.velocity_eq hN hΛ p (outerChartJetDomain_subset _ hx)
  have h₂ := hI'.velocity_eq hN hΛ ⟨p.1.2, p.2.trans (he _)⟩ (outerChartJetDomain_subset _ hx)
  have h₃ : outerChartPotential N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) =
      outerChartPotential N Λ (ε p.1.2) (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ
        (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X p.1.1) p.1.2) :=
    funext fun x ↦ H.full_potential hN hΛ hX ℓ he p x
  rw [← h₁, h₃]
  exact h₂

/-- Section 4.3, (4.16), for the combined trace. For each initial radius `R₀ = n + 2` the velocity
of the transition layer minus the outgoing velocity on the graphs over `|r - R₀| < 1` is `ε² (r -
R̂₀ + β) + ε³ r'` where `r'` has bounded derivatives of every order. The bounds for `r'` may depend
on `n`. -/
theorem full_match (Γ : P → InwardTraceParameters → ℝ) (ℓ : ℝ) {e : ℕ → ℝ}
    (he : ∀ n, e n ≤ X.threshold n)
    (hI : OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e)) (n : ℕ) :
    ∃ r : {i // ε i ≤ X.threshold n} → OuterChartPoint → ℝ,
      OuterChartBandBounded (outerChartStart n) (fun i ↦ Y i.1) r ∧
      ∀ i (hi : ε i ≤ e n), ∀ q ∈ outerChartBand (outerChartStart n) (Y i),
        outerChartLayerVelocity ε E X Γ n i q - outerChartVelocity N Λ (ε i)
          (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e ⟨(n, i), hi⟩)
            (ε i * X.graph n i q, q.2) =
          ε i ^ 2 * (outerLayerDefect (Γ i) q + outerChartMatchConstant N Λ ε E
            (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) Q₀ c₀ i q.2) +
              ε i ^ 3 * r ⟨i, hi.trans (he n)⟩ q := by
  let v : {i // ε i ≤ X.threshold n} → P := Subtype.val
  have H' := H.reindex v
  have hL := hX.landing H.entry.isOpen H.entry.small n
  have hM := fun i : {i // ε i ≤ X.threshold n} ↦ hX.small n i.1 i.2
  obtain ⟨r, hr, h⟩ := H'.exists_match (ℓ := ℓ) hN hΛ hM (hX.moving n)
    (H'.second_traces ℓ hN hΛ hM hL) fun i ↦ Γ i.1
  refine ⟨r, hr, fun i hi q hq ↦ ?_⟩
  have hx : ((ε i * X.graph n i q, q.2) : OutgoingJetPoint) ∈ outerChartJetDomain (ε i) :=
    H'.entry.stretch_jet hM ⟨i, hi.trans (he n)⟩ (x := (X.graph n i q, q.2))
      ⟨(hX.moving n).graph_mem ⟨i, hi.trans (he n)⟩ q hq, hq.2⟩
  rw [H.full_velocity hN hΛ hX ℓ he hI ⟨(n, i), hi⟩ hx]
  exact h ⟨i, hi.trans (he n)⟩ q hq

/-- The gap of the potentials on the initial section for the combined trace. -/
theorem full_gap (ℓ : ℝ) {e : ℕ → ℝ} (he : ∀ n, e n ≤ X.threshold n) (n : ℕ) :
    ∃ (μ : {i // ε i ≤ X.threshold n} → ℝ × ℝ → ℝ)
      (r : {i // ε i ≤ X.threshold n} → InwardTraceParameters → ℝ),
      (∀ i, ContDiff ℝ ∞ (μ i)) ∧ (∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (μ i) y‖ ≤ C) ∧
      OuterChartSlabBounded (fun i ↦ Y i.1) r ∧
      ∀ i (hi : ε i ≤ e n), ∀ z ∈ outerChartSlab (Y₁ i),
        outerChartLayerPotential ε E X n i (outerChartStart n, z) -
          outerChartPotential N Λ (ε i) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e
            ⟨(n, i), hi⟩) (ε i * X.graph n i (outerChartStart n, z), z) =
          ε i ^ 4 * μ ⟨i, hi.trans (he n)⟩ z.1 + ε i ^ 5 * r ⟨i, hi.trans (he n)⟩ z := by
  let v : {i // ε i ≤ X.threshold n} → P := Subtype.val
  have H' := H.reindex v
  have hL := hX.landing H.entry.isOpen H.entry.small n
  have hM := fun i : {i // ε i ≤ X.threshold n} ↦ hX.small n i.1 i.2
  obtain ⟨r, hr, h⟩ := H'.exists_gap ℓ hN hΛ hM hL
  have hb := H'.section_bounded ℓ hN hΛ hM hL
  have hs := fun i ↦ H'.cutoffs.contDiff_cut H'.entry.isOpen i ((hb 0).1 i)
  refine ⟨_, r, fun i ↦ contDiff_outerChartAngleMean (hs i), outerChartAngleMean_bounded hs
    (H'.cutoffs.cut_bounded H'.entry.isOpen hb), hr, fun i hi z hz ↦ ?_⟩
  rw [H.full_potential hN hΛ hX ℓ he ⟨(n, i), hi⟩]
  exact h ⟨i, hi.trans (he n)⟩ z hz

end OuterChartArrival

end NLW
