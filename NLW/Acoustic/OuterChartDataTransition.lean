module

public import NLW.Acoustic.OuterChartDataReindex

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing data for all initial radii

Section 4.3. The transition layer is assumed to be given near every initial radius `R₀ = n + 2`, for
scales `ε` below a number depending on `n`, with bounds which may depend on `n`
(`OuterChartTransitionBounds`). This file defines the second free trace and bounds its coefficients
at a fixed initial radius. Input bounds uniform in `R₀` are proved in `OuterChartDataUniform`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ : ℝ}

/-- The initial radius with index `n`. -/
@[expose] def outerChartStart (n : ℕ) : ℝ := n + 2

/-- The transition layers near the initial radii `n + 2`: the threshold for `ε`, a bound for the
graphs, the graphs `(κ - 1) / ε² = graph`, their part of order `ε`, the relative velocity `R̂₀ + ε
layer` and the potential `h = pot`. -/
structure OuterChartTransition (P : Type*) where
  threshold : ℕ → ℝ
  size : ℕ → ℝ
  graph : ℕ → P → OuterChartPoint → ℝ
  lower : ℕ → P → OuterChartPoint → ℝ
  layer : ℕ → P → OuterChartPoint → ℝ
  pot : ℕ → P → OuterChartPoint → ℝ

/-- Bounds for the transition layers near each initial radius, for the charts with
`ε` below the threshold. The constants may depend on the initial radius. -/
structure OuterChartTransitionBounds (ε : P → ℝ) (Y : P → Set (ℝ × ℝ))
    (Q₀ : P → InwardTraceParameters → ℝ) (c₀ : ℝ) (X : OuterChartTransition P) : Prop where
  threshold_pos : ∀ n, 0 < X.threshold n
  small : ∀ n i, ε i ≤ X.threshold n → ε i * X.size n ≤ 2
  moving : ∀ n, OuterChartMoving (fun i : {i // ε i ≤ X.threshold n} ↦ ε i.1) (X.size n)
    (outerChartStart n) c₀ (fun i ↦ Y i.1) (fun i ↦ Q₀ i.1) (fun i ↦ X.graph n i.1)
      (fun i ↦ X.lower n i.1) fun i ↦ X.layer n i.1
  pot : ∀ n, OuterChartBandBounded (outerChartStart n)
    (fun i : {i // ε i ≤ X.threshold n} ↦ Y i.1) fun i ↦ X.pot n i.1
  graph_turn : ∀ n i, ε i ≤ X.threshold n → ∀ z ∈ outerChartSlab (Y i), ∀ k,
    X.graph n i (outerChartStart n, z + (outerChartTurn k).2) =
      X.graph n i (outerChartStart n, z)
  pot_turn : ∀ n i, ε i ≤ X.threshold n → ∀ z ∈ outerChartSlab (Y i), ∀ k,
    X.pot n i (outerChartStart n, z + (outerChartTurn k).2) = X.pot n i (outerChartStart n, z)

/-- The graph and the potential on the initial section. -/
theorem OuterChartTransitionBounds.landing {X : OuterChartTransition P}
    (h : OuterChartTransitionBounds ε Y Q₀ c₀ X) (hY : ∀ i, IsOpen (Y i))
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (n : ℕ) :
    OuterChartLanding (X.size n) (fun i : {i // ε i ≤ X.threshold n} ↦ Y i.1)
      (fun i z ↦ X.graph n i.1 (outerChartStart n, z))
        fun i z ↦ X.pot n i.1 (outerChartStart n, z) := by
  have hm (i : P) {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i)) :
      ((outerChartStart n, z) : OuterChartPoint) ∈ outerChartBand (outerChartStart n) (Y i) :=
    ⟨⟨by linarith, by linarith⟩, hz⟩
  have key {g : {i // ε i ≤ X.threshold n} → OuterChartPoint → ℝ}
      (hg : OuterChartBandBounded (outerChartStart n)
        (fun i : {i // ε i ≤ X.threshold n} ↦ Y i.1) g) :
      OuterChartSlabBounded (fun i : {i // ε i ≤ X.threshold n} ↦ Y i.1)
        fun i z ↦ g i (outerChartStart n, z) := fun m ↦ by
    have ho (i : {i // ε i ≤ X.threshold n}) := isOpen_outerChartSlab (hY i.1)
    have hs (i : {i // ε i ≤ X.threshold n}) :
        outerChartSlab (Y i.1) ⊆ outerChartSlab (Y i.1) := subset_rfl
    exact (hg m).comp_slope ((OuterChartJetSlope.const fun _ ↦ outerChartStart n).prodMk
      (OuterChartJetSlope.linear (fun _ ↦ ContinuousLinearMap.id ℝ InwardTraceParameters)
        fun _ ↦ le_rfl) ho hs) (fun i ↦ isOpen_outerChartBand (hY i.1)) (fun _ ↦ subset_rfl)
          ho hs (fun i _ hz ↦ hm i.1 hz) fun i _ hz ↦ hm i.1 hz
  exact ⟨(h.moving n).one_lt, key ((h.moving n).graph_bounded (fun i ↦ hY i.1) fun i ↦ by
      rw [abs_of_pos (hε i.1).1]
      exact (hε i.1).2),
    fun i z hz ↦ (h.moving n).graph_mem i _ (hm i.1 hz), fun i z hz k ↦ h.graph_turn n i.1 i.2 z hz k,
    key (h.pot n), fun i z hz k ↦ h.pot_turn n i.1 i.2 z hz k⟩

/-- The value of the second free trace for the initial radius with index `n`. -/
@[expose] noncomputable def outerChartSecond (N Λ : ℕ) (ε : P → ℝ) (lam : P → ℝ × ℝ → ℝ)
    (Y₁ : P → Set (ℝ × ℝ)) (χ heat : P → ℝ × ℝ → ℝ) (E : OuterChartEntry P)
    (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ) (X : OuterChartTransition P) (n : ℕ) :
    P → InwardTraceParameters → ℝ :=
  outerChartSecondValue N Λ ε lam Y₁ χ heat E f ℓ
    (fun i z ↦ X.graph n i (outerChartStart n, z)) fun i z ↦ X.pot n i (outerChartStart n, z)

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  {X : OuterChartTransition P} (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X)
include H hN hΛ hX

/-- The coefficients of the second trace at a fixed initial radius are bounded in
every order, for the charts with `ε` below the threshold. -/
theorem second_decay (ℓ : ℝ) (n : ℕ) : (∀ i, ε i ≤ X.threshold n → ∀ m, ContDiff ℝ ∞ fun y ↦
      outerChartRefCoeff (10 * N) Λ (ε i) (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X n i) y m) ∧
    ∃ B : ℕ → ℕ → ℝ, (∀ j d, 0 ≤ B j d) ∧ ∀ i, ε i ≤ X.threshold n → ∀ j d m y,
      (1 + quadHeight m.val) ^ d * ‖iteratedFDeriv ℝ j (fun z ↦ outerChartRefCoeff (10 * N) Λ
        (ε i) (outerChartSecond N Λ ε lam Y₁ χ heat E f ℓ X n i) z m) y‖ ≤
          B j d * outerChartLabelWeight m := by
  let v : {i // ε i ≤ X.threshold n} → P := Subtype.val
  have H' := H.reindex v
  have hL := hX.landing H.entry.isOpen H.entry.small n
  have hM : ∀ i : {i // ε i ≤ X.threshold n}, ε i.1 * X.size n ≤ 2 :=
    fun i ↦ hX.small n i.1 i.2
  have hb := H'.section_bounded ℓ hN hΛ hM hL
  have ht := fun i z hz k ↦ H'.section_turn ℓ hN hΛ hM hL (z := z) i hz k
  have h₁ := outerChartFirstValue_smooth H'.cutoffs H'.entry.isOpen hb
  obtain ⟨B, hB, hd⟩ := exists_outerChartRefCoeff_le (10 * N) Λ (fun i ↦ ε (v i)) h₁
    (outerChartFirstValue_bounded H'.cutoffs H'.entry.isOpen hb)
    (outerChartFirstValue_periodic H'.cutoffs ht)
  exact ⟨fun i hi m ↦ contDiff_outerChartRefCoeff _ _ _ (h₁ ⟨i, hi⟩) m, B, hB,
    fun i hi ↦ hd ⟨i, hi⟩⟩

end OuterChartArrival

end NLW
