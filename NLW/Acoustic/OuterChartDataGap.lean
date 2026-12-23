module

public import NLW.Acoustic.OuterChartDataSection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The potentials on the initial section

Section 4.3: on the initial section the transition potential is `G^in + ε⁴ h`. The graph and the
function `h` are assumed to have bounds for all derivatives (`OuterChartLanding`). With the first
free trace only, the difference to the outgoing potential is computed in terms of a section value
which is bounded with all derivatives. The second trace and the final gap are treated in
`OuterChartDataSection` and `OuterChartDataGapMean`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P} {M ℓ : ℝ}
  {f A h : P → InwardTraceParameters → ℝ}

/-- The graph `ξ = A` and the potential `h` of the transition layer on the initial
section, over the slow positions `Y i`. The bounds may depend on `R₀`. -/
structure OuterChartLanding (M : ℝ) (Y : P → Set (ℝ × ℝ))
    (A h : P → InwardTraceParameters → ℝ) : Prop where
  one_lt : 1 < M
  graph : OuterChartSlabBounded Y A
  graph_mem : ∀ i, ∀ z ∈ outerChartSlab (Y i), A i z ∈ Ioo (-M) 0
  graph_turn : ∀ i, ∀ z ∈ outerChartSlab (Y i), ∀ k, A i (z + (outerChartTurn k).2) = A i z
  layer : OuterChartSlabBounded Y h
  layer_turn : ∀ i, ∀ z ∈ outerChartSlab (Y i), ∀ k, h i (z + (outerChartTurn k).2) = h i z

/-- The outgoing data with the first trace only. -/
@[expose] noncomputable def outerChartFirstInput (N Λ : ℕ) (ε : P → ℝ) (lam : P → ℝ × ℝ → ℝ)
    (Y₁ : P → Set (ℝ × ℝ)) (χ heat : P → ℝ × ℝ → ℝ) (E : OuterChartEntry P)
    (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ) (v : P → InwardTraceParameters → ℝ) :
    P → OuterChartInput :=
  outerChartMatched ε lam Y₁ χ E.mean heat f ℓ
    (outerChartPairCoeff N Λ ε (outerChartFirstValue χ f) v)

/-- The difference of the transition potential to the outgoing potential with the
first trace, divided by `ε⁴`, on the initial section. -/
@[expose] noncomputable def outerChartSectionValue (N Λ : ℕ) (ε : P → ℝ) (E : OuterChartEntry P)
    (I : P → OuterChartInput) (A h : P → InwardTraceParameters → ℝ) (i : P)
    (z : InwardTraceParameters) : ℝ :=
  1 / 2 * ((A i z - -1) * ∫ t in (0 : ℝ)..1, outerChartPhi N Λ ε E I i
    (((-1, z) : OutgoingJetPoint) + (t * (A i z - -1)) • outgoingFlatRadial)) + h i z

/-- The pairs of a base point at the constant radius `a` and the increment to
another radius. -/
theorem outerChart_ray_slope {a : ℝ} (hY : ∀ i, IsOpen (Y i)) (hA : OuterChartSlabBounded Y A)
    (c : P → ℝ) {C : ℝ} (hc : ∀ i, |c i| ≤ C) (n : ℕ) :
    OuterChartJetSlope n (fun i ↦ outerChartSlab (Y i)) (fun i ↦ outerChartSlab (Y i))
      fun i (z : InwardTraceParameters) ↦
        ((((c i * a, z) : OutgoingJetPoint), c i * (A i z - a)) : OutgoingJetPoint × ℝ) := by
  have ho (i : P) := isOpen_outerChartSlab (hY i)
  have hs (i : P) : outerChartSlab (Y i) ⊆ outerChartSlab (Y i) := subset_rfl
  have hz : OuterChartJetSlope n (fun i ↦ outerChartSlab (Y i)) (fun i ↦ outerChartSlab (Y i))
      fun (_ : P) (z : InwardTraceParameters) ↦ z :=
    OuterChartJetSlope.linear (fun _ : P ↦ ContinuousLinearMap.id ℝ InwardTraceParameters)
      fun _ ↦ le_rfl
  have h₁ : OuterChartJetBounded n (fun i ↦ outerChartSlab (Y i)) (fun i ↦ outerChartSlab (Y i))
      fun i z ↦ c i * (A i z + -a) :=
    ((hA n).add (OuterChartJetBounded.const (c := fun _ ↦ -a) fun _ ↦ le_rfl) ho hs).const_mul
      ho hs hc
  exact ((OuterChartJetSlope.const fun i ↦ c i * a).prodMk hz ho hs).prodMk
    (h₁.slope.congr ho hs fun i z _ ↦ by dsimp only; ring) ho hs

namespace OuterChartEntryBounds

variable (hE : OuterChartEntryBounds N Λ ε lam Y E) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hM : ∀ i, ε i * M ≤ 2) (hL : OuterChartLanding M Y A h) {I : P → OuterChartInput}
  (hI : OuterChartInputBounds ε I) (hl : ∀ i, (I i).lam = lam i)
include hE hN hΛ hM hL hI

omit hE hN hΛ hM hI in
private theorem ray_mem (i : P) {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i)) :
    ((((-1, z) : OutgoingJetPoint), A i z - -1) : OutgoingJetPoint × ℝ) ∈
      outerChartSegmentDomain outgoingFlatRadial (outerChartStrip M (Y i)) := by
  have h₁ := hL.one_lt
  refine ⟨⟨⟨by linarith, by norm_num⟩, hz⟩, ?_⟩
  have h₂ : ((-1, z) : OutgoingJetPoint) + (A i z - -1) • outgoingFlatRadial = (A i z, z) := by
    simp [outgoingFlatRadial]
  change ((-1, z) : OutgoingJetPoint) + (A i z - -1) • outgoingFlatRadial ∈ _
  rw [h₂]
  exact ⟨hL.graph_mem i z hz, hz⟩

/-- The section value is bounded with all derivatives over the charts. -/
theorem sectionValue_bounded :
    OuterChartSlabBounded Y (outerChartSectionValue N Λ ε E I A h) := by
  intro n
  have ho := hE.isOpen_slab
  have hs (i : P) : outerChartSlab (Y i) ⊆ outerChartSlab (Y i) := subset_rfl
  have h₁ := ((hE.phi_bounded hI hN hΛ hM n).segment
    (fun i ↦ isOpen_outerChartStrip (hE.isOpen i)) (fun i ↦ convex_outerChartStrip (hE.convex i))
      outgoingFlatRadial).comp_slope ((outerChart_ray_slope (a := -1) hE.isOpen hL.graph
        (fun _ ↦ 1) (fun _ ↦ abs_one.le) n).congr ho hs (h' := fun i z ↦
          (((-1, z) : OutgoingJetPoint), A i z - -1)) fun i z _ ↦ by simp)
      (fun i ↦ isOpen_outerChartSegmentDomain _ (isOpen_outerChartStrip (hE.isOpen i)))
      (fun _ ↦ subset_rfl) ho hs (fun i _ hz ↦ ray_mem hL i hz)
        fun i _ hz ↦ ray_mem hL i hz
  have h₂ := ((hL.graph n).add (OuterChartJetBounded.const (c := fun _ ↦ 1)
    fun _ ↦ abs_one.le) ho hs).mul h₁ ho hs
  exact ((h₂.const_mul ho hs (c := fun _ ↦ 1 / 2) fun _ ↦ le_rfl).add (hL.layer n) ho hs).congr
    ho hs fun i z _ ↦ by
      unfold outerChartSectionValue
      dsimp only
      rw [sub_neg_eq_add]

include hl

/-- The section value in terms of the potentials. -/
theorem sectionValue_eq (i : P) {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i)) :
    E.inward i (ε i * A i z, z) - outerChartPotential N Λ (ε i) (I i) (ε i * A i z, z) =
      E.inward i (-ε i, z) - outerChartPotential N Λ (ε i) (I i) (-ε i, z) +
        ε i ^ 4 * (outerChartSectionValue N Λ ε E I A h i z - h i z) := by
  have h₁ := hL.one_lt
  have h₂ := hE.potential_step hI hl hN hΛ hM i (a := -1) (b := A i z)
    ⟨by linarith, by norm_num⟩ (hL.graph_mem i z hz) hz
  rw [mul_neg_one] at h₂
  rw [h₂]
  unfold outerChartSectionValue
  ring

/-- The section value is a function on the angle torus. -/
theorem sectionValue_turn (i : P) {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i))
    (k : Fin 2) : outerChartSectionValue N Λ ε E I A h i (z + (outerChartTurn k).2) =
      outerChartSectionValue N Λ ε E I A h i z := by
  have hε := (hE.small i).1.ne'
  have hM₁ := hL.one_lt
  have hz' : z + (outerChartTurn k).2 ∈ outerChartSlab (Y i) := by
    change z.1 + 0 ∈ Y i
    rw [add_zero]
    exact hz
  have key {r : ℝ} (hr : r ∈ Ioo (-M) 0) :
      E.inward i (ε i * r, z + (outerChartTurn k).2) -
        outerChartPotential N Λ (ε i) (I i) (ε i * r, z + (outerChartTurn k).2) =
      E.inward i (ε i * r, z) - outerChartPotential N Λ (ε i) (I i) (ε i * r, z) := by
    have hx : ((r, z) : OutgoingJetPoint) ∈ outerChartStrip M (Y i) := ⟨hr, hz⟩
    have h₀ : ((ε i * r, z + (outerChartTurn k).2) : OutgoingJetPoint) =
        outerChartStretch (ε i) (r, z) + outerChartTurn k := Prod.ext (add_zero _).symm rfl
    rw [h₀, hE.inward_turn i _ (hE.stretch_near hM i hx).1 k,
      hI.potential_torus hN hΛ i _ (hE.stretch_jet hM i hx) k]
    rfl
  have h₁ := hE.sectionValue_eq hN hΛ hM hL hI hl i hz
  have h₂ := hE.sectionValue_eq hN hΛ hM hL hI hl i hz'
  have h₃ := key (r := -1) ⟨by linarith, by norm_num⟩
  rw [mul_neg_one] at h₃
  rw [hL.graph_turn i z hz k, key (hL.graph_mem i z hz), h₃, h₁, hL.layer_turn i z hz k] at h₂
  have h₄ := mul_left_cancel₀ (pow_ne_zero 4 hε) (add_left_cancel h₂)
  linear_combination -h₄

end OuterChartEntryBounds

end NLW
