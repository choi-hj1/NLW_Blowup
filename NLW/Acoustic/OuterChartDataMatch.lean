module

public import NLW.Acoustic.OuterChartDataGapMean
public import NLW.Acoustic.OuterChartDataLayer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition velocity and the outgoing velocity near the initial section

Section 4.3, (4.16): this file defines the function `β` (`outerChartMatchConstant`) and proves its
bounds, which are independent of `R₀`. The expansion, that for `r` in a neighbourhood of `R₀` the
velocity of the transition layer minus the outgoing velocity on the graphs is `ε² (r - R̂₀(r) + β)`
plus `ε³` times a function which is bounded with its derivatives in `r`, in the slow position and in
the angles, is proved in `OuterChartDataMatchError` (`exists_match`).
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P} {M ℓ R c₀ : ℝ}
  {f v Q₀ : P → InwardTraceParameters → ℝ} {A A₁ u₁ : P → OuterChartPoint → ℝ}
  {Γ : P → InwardTraceParameters → ℝ}

/-- The points with `|r - R| < 1` over a set of slow positions. -/
@[expose] def outerChartBand (R : ℝ) (Y : Set (ℝ × ℝ)) : Set OuterChartPoint :=
  {q | q.1 ∈ Ioo (R - 1) (R + 1) ∧ q.2.1 ∈ Y}

theorem isOpen_outerChartBand {Y : Set (ℝ × ℝ)} (hY : IsOpen Y) : IsOpen (outerChartBand R Y) :=
  (isOpen_Ioo.preimage continuous_fst).inter (hY.preimage continuous_snd.fst)

/-- Derivatives bounded in every order on the bands. -/
@[expose] def OuterChartBandBounded (R : ℝ) (Y : P → Set (ℝ × ℝ))
    (f : P → OuterChartPoint → ℝ) : Prop :=
  ∀ n, OuterChartJetBounded n (fun i ↦ outerChartBand R (Y i)) (fun i ↦ outerChartBand R (Y i)) f

/-- The graphs `ξ = A` for `|r - R₀| < 1`, with `A = -r + Q + c₀ + ε A₁`, and the relative velocity
`R̂₀ + ε u₁` of the transition layer. The bounds for `A₁` and `u₁` may depend on `R₀`; those for `Q`
do not involve `R₀`. -/
structure OuterChartMoving (ε : P → ℝ) (M R c₀ : ℝ) (Y : P → Set (ℝ × ℝ))
    (Q₀ : P → InwardTraceParameters → ℝ) (A A₁ u₁ : P → OuterChartPoint → ℝ) : Prop where
  one_lt : 1 < M
  shape : OuterChartSlabBounded Y Q₀
  lower : OuterChartBandBounded R Y A₁
  layer : OuterChartBandBounded R Y u₁
  graph_mem : ∀ i, ∀ q ∈ outerChartBand R (Y i), A i q ∈ Ioo (-M) 0
  graph_eq : ∀ i, ∀ q ∈ outerChartBand R (Y i), A i q = -q.1 + Q₀ i q.2 + c₀ + ε i * A₁ i q

/-- The function `β` of (4.16). It involves only the first free trace. -/
@[expose] noncomputable def outerChartMatchConstant (N Λ : ℕ) (ε : P → ℝ)
    (E : OuterChartEntry P) (I : P → OuterChartInput) (Q₀ : P → InwardTraceParameters → ℝ)
    (c₀ : ℝ) (i : P) (z : InwardTraceParameters) : ℝ :=
  E.value i z - Q₀ i z - c₀ - outerChartCorrection N Λ (ε i) (I i) (-ε i, z)

namespace OuterChartMoving

variable (h : OuterChartMoving ε M R c₀ Y Q₀ A A₁ u₁) (hY : ∀ i, IsOpen (Y i))
  (hε : ∀ i, |ε i| ≤ 1)
include h hY hε

omit h hε in
/-- Functions of the slow position and the angles on the bands. -/
theorem _root_.NLW.OuterChartSlabBounded.band {g : P → InwardTraceParameters → ℝ}
    (hg : OuterChartSlabBounded Y g) :
    OuterChartBandBounded R Y fun i q ↦ g i q.2 := fun n ↦
  (hg n).comp_slope (OuterChartJetSlope.linear (fun _ : P ↦
    ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters) fun _ ↦ le_rfl)
      (fun i ↦ isOpen_outerChartSlab (hY i)) (fun _ ↦ subset_rfl)
        (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl) (fun _ _ hq ↦ hq.2)
          fun _ _ hq ↦ hq.2

/-- The graphs are bounded with their derivatives; the constants depend on `R₀`. -/
theorem graph_bounded : OuterChartBandBounded R Y A := by
  intro n
  have ho (i : P) := isOpen_outerChartBand (R := R) (hY i)
  have hs (i : P) : outerChartBand R (Y i) ⊆ outerChartBand R (Y i) := subset_rfl
  have hr : OuterChartJetBounded n (fun i ↦ outerChartBand R (Y i))
      (fun i ↦ outerChartBand R (Y i)) fun (_ : P) (q : OuterChartPoint) ↦ q.1 := by
    refine (OuterChartJetSlope.linear (fun _ : P ↦ ContinuousLinearMap.fst ℝ ℝ
      InwardTraceParameters) fun _ ↦ le_rfl).bounded (C := |R| + 1) fun i q hq ↦ ?_
    change |q.1| ≤ |R| + 1
    have h₁ := hq.1
    have h₂ := abs_sub_abs_le_abs_sub q.1 R
    have h₃ : |q.1 - R| < 1 := abs_lt.mpr ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    linarith
  refine ((((hr.const_mul ho hs (c := fun _ ↦ -1) (C := 1) fun _ ↦ by simp).add
    (h.shape.band hY n) ho hs).add (OuterChartJetBounded.const (c := fun _ ↦ c₀)
      fun _ ↦ le_rfl) ho hs).add ((h.lower n).const_mul ho hs hε) ho hs).congr ho hs
        fun i q hq ↦ ?_
  dsimp only
  rw [h.graph_eq i q hq]
  ring

end OuterChartMoving

/-- The base point at the reference radius and the increment to the graph. -/
theorem outerChart_band_ray (hY : ∀ i, IsOpen (Y i)) (hA : OuterChartBandBounded R Y A)
    {C : ℝ} (hc : ∀ i, |ε i| ≤ C) (n : ℕ) :
    OuterChartJetSlope n (fun i ↦ outerChartBand R (Y i)) (fun i ↦ outerChartBand R (Y i))
      fun i (q : OuterChartPoint) ↦
        ((((-ε i, q.2) : OutgoingJetPoint), ε i * (A i q + 1)) : OutgoingJetPoint × ℝ) := by
  have ho (i : P) := isOpen_outerChartBand (R := R) (hY i)
  have hs (i : P) : outerChartBand R (Y i) ⊆ outerChartBand R (Y i) := subset_rfl
  have hz : OuterChartJetSlope n (fun i ↦ outerChartBand R (Y i))
      (fun i ↦ outerChartBand R (Y i)) fun (_ : P) (q : OuterChartPoint) ↦ q.2 :=
    OuterChartJetSlope.linear (fun _ : P ↦ ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)
      fun _ ↦ le_rfl
  exact ((OuterChartJetSlope.const fun i ↦ -ε i).prodMk hz ho hs).prodMk
    (((hA n).add (OuterChartJetBounded.const (c := fun _ ↦ 1) fun _ ↦ abs_one.le)
      ho hs).const_mul ho hs hc).slope ho hs

/-- The point of the graph in the scaled radius. -/
theorem outerChart_band_point (hY : ∀ i, IsOpen (Y i)) (hA : OuterChartBandBounded R Y A)
    {C : ℝ} (hc : ∀ i, |ε i| ≤ C) (n : ℕ) :
    OuterChartJetSlope n (fun i ↦ outerChartBand R (Y i)) (fun i ↦ outerChartBand R (Y i))
      fun i (q : OuterChartPoint) ↦ ((ε i * A i q, q.2) : OutgoingJetPoint) := by
  have ho (i : P) := isOpen_outerChartBand (R := R) (hY i)
  have hs (i : P) : outerChartBand R (Y i) ⊆ outerChartBand R (Y i) := subset_rfl
  exact ((hA n).const_mul ho hs hc).slope.prodMk (OuterChartJetSlope.linear (fun _ : P ↦
    ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters) fun _ ↦ le_rfl) ho hs

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hM : ∀ i, ε i * M ≤ 2) (hB : OuterChartMoving ε M R c₀ Y Q₀ A A₁ u₁)
include H hN hΛ

/-- The function `β` of (4.16) is bounded with all derivatives over the charts. The hypotheses do
not involve `R₀`. -/
theorem matchConstant_bounded (hQ : OuterChartSlabBounded Y Q₀) (c₀ ℓ : ℝ) :
    OuterChartSlabBounded Y (outerChartMatchConstant N Λ ε E
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) Q₀ c₀) := by
  intro n
  have ho := H.entry.isOpen_slab
  have hs (i : P) : outerChartSlab (Y i) ⊆ outerChartSlab (Y i) := subset_rfl
  have hI := H.input_bounds ℓ (v := fun _ _ ↦ 0) (outerChartTraces_zero _ _ _)
  have hz : OuterChartJetSlope n (fun i ↦ outerChartSlab (Y i)) (fun i ↦ outerChartSlab (Y i))
      fun i (z : InwardTraceParameters) ↦ ((-ε i, z) : OutgoingJetPoint) :=
    (OuterChartJetSlope.const fun i ↦ -ε i).prodMk (OuterChartJetSlope.linear (fun _ : P ↦
      ContinuousLinearMap.id ℝ InwardTraceParameters) fun _ ↦ le_rfl) ho hs
  have hm (i : P) (z : InwardTraceParameters) :
      ((-ε i, z) : OutgoingJetPoint) ∈ outerChartJetDomain (ε i) := by
    have h₁ := H.entry.small i
    constructor <;> dsimp only <;> nlinarith
  have hC := (hI.correction_bounded (n := n) hN hΛ).comp_slope hz
    (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl) ho hs (fun i z _ ↦ hm i z)
      fun i z _ ↦ hm i z
  have h₁ : ∀ _ : P, |(-1 : ℝ)| ≤ 1 := fun _ ↦ by simp
  refine ((((H.entry.value n).add ((hQ n).const_mul ho hs h₁) ho hs).add
    (OuterChartJetBounded.const (c := fun _ ↦ -c₀) fun _ ↦ le_rfl) ho hs).add
      (hC.const_mul ho hs h₁) ho hs).congr ho hs fun i z _ ↦ ?_
  unfold outerChartMatchConstant
  ring

end OuterChartArrival

end NLW
