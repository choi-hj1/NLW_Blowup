module

public import NLW.Acoustic.OuterChartDataEntry
public import NLW.Acoustic.OuterChartDataMatch
public import NLW.Acoustic.SeedTaperTraces

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The classes of the layer construction in the outgoing charts

Sections 4.2 and 4.3. The layer is constructed in the coordinates `((x, y), θ)` with classes of
functions bounded by powers of a weight. On a bounded interval the weight is bounded, so these
classes give bounds for all derivatives in the coordinates `(x, (y, θ))` of the outgoing charts.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The point `(x, (y, θ))` in the order `((x, y), θ)`. -/
@[expose] def outerChartLiftPoint (x : OutgoingJetPoint) : Lift := ((x.1, x.2.1), x.2.2)

/-- The change of the order as a linear map. -/
noncomputable def outerChartLiftMap : OutgoingJetPoint →L[ℝ] Lift :=
  ((ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))).prod
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))))).prod
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))))

theorem outerChartLiftMap_apply (x : OutgoingJetPoint) :
    outerChartLiftMap x = outerChartLiftPoint x := by
  unfold outerChartLiftMap outerChartLiftPoint
  rfl

variable {K : Type*} {W : SeedTaperWindow K} {F : K → Lift → ℝ} {lo hi : ℝ}

/-- Functions of the class are bounded with all derivatives on every bounded
interval of the first variable, in the order of the outgoing charts. -/
theorem SeedTaperClass.outerChart_bounded (h : SeedTaperClass W F)
    (hlo : ∀ k, W.lo k ≤ lo) (hhi : hi ≤ W.hi) (n : ℕ) :
    OuterChartJetBounded n (fun k ↦ {x : OutgoingJetPoint | x.1 ∈ Ioo lo hi ∧ x.2.1 ∈ W.disk k})
      (fun k ↦ {x : OutgoingJetPoint | x.1 ∈ Ioo lo hi ∧ x.2.1 ∈ W.disk k})
        fun k x ↦ F k (outerChartLiftPoint x) := by
  obtain ⟨hr, C, hC, b, hb⟩ := h n
  let V : K → Set Lift := fun k ↦ (Ioo lo hi ×ˢ W.disk k) ×ˢ univ
  have hV (k : K) : IsOpen (V k) := (isOpen_Ioo.prod (W.disk_open k)).prod isOpen_univ
  have hsub (k : K) : V k ⊆ W.dom k := fun q hq ↦
    ⟨⟨⟨(hlo k).trans_lt hq.1.1.1, hq.1.1.2.trans_le hhi⟩, hq.1.2⟩, mem_univ _⟩
  have h₁ : OuterChartJetBounded n V V F := by
    refine ⟨fun k ↦ (hr.smooth k).mono (hsub k), C * (1 + W.hi - lo) ^ b, fun m hm k q hq ↦ ?_⟩
    have h₂ := W.one_le_wt (hsub k hq)
    refine (hb k q (hsub k hq) m hm).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans h₂) ?_ b) hC)
    unfold SeedTaperWindow.wt
    linarith [hq.1.1.1]
  have ho (k : K) : IsOpen {x : OutgoingJetPoint | x.1 ∈ Ioo lo hi ∧ x.2.1 ∈ W.disk k} :=
    (isOpen_Ioo.preimage continuous_fst).inter ((W.disk_open k).preimage continuous_snd.fst)
  have hm (k : K) (x : OutgoingJetPoint) (hx : x.1 ∈ Ioo lo hi ∧ x.2.1 ∈ W.disk k) :
      outerChartLiftMap x ∈ V k := by
    rw [outerChartLiftMap_apply]
    exact ⟨⟨hx.1, hx.2⟩, mem_univ _⟩
  refine (h₁.comp_slope (OuterChartJetSlope.linear (fun _ : K ↦ outerChartLiftMap)
    fun _ ↦ le_rfl) hV (fun _ ↦ subset_rfl) ho (fun _ ↦ subset_rfl) hm hm).congr ho
      (fun _ ↦ subset_rfl) fun k x _ ↦ ?_
  dsimp only
  rw [outerChartLiftMap_apply]

/-- The angles of a function of the class are defined on the torus. -/
theorem SeedTaperReg.outerChart_turn (h : SeedTaperReg W F) (k : K) {x : OutgoingJetPoint}
    (hx : outerChartLiftPoint x ∈ W.dom k) (j : Fin 2) :
    F k (outerChartLiftPoint (x + outerChartTurn j)) = F k (outerChartLiftPoint x) := by
  obtain ⟨r, y, a, b⟩ := x
  have hz : ((r, y) : ℝ × (ℝ × ℝ)) ∈ W.slab k := hx.1
  match j with
  | 0 =>
    have h₁ := h.per₁ k _ hz b a
    have h₂ : outerChartLiftPoint (((r, y, a, b) : OutgoingJetPoint) + outerChartTurn 0) =
        ((r, y), (a + 2 * Real.pi, b)) := by simp [outerChartLiftPoint, outerChartTurn]
    rw [h₂]
    exact h₁
  | 1 =>
    have h₁ := h.per₂ k _ hz a b
    have h₂ : outerChartLiftPoint (((r, y, a, b) : OutgoingJetPoint) + outerChartTurn 1) =
        ((r, y), (a, b + 2 * Real.pi)) := by simp [outerChartLiftPoint, outerChartTurn]
    rw [h₂]
    exact h₁

/-- The values at one point of the first variable, as functions of the slow
position and the angles. -/
theorem SeedTaperClass.outerChart_slice (h : SeedTaperClass W F) {r : ℝ}
    (hhi : r < W.hi) {lo' : ℝ} (hlo' : ∀ k, W.lo k ≤ lo')
    (hr : lo' < r) : OuterChartSlabBounded W.disk
      fun k z ↦ F k (outerChartLiftPoint ((r, z) : OutgoingJetPoint)) := by
  intro n
  have ho (k : K) := isOpen_outerChartSlab (W.disk_open k)
  have hs (k : K) : outerChartSlab (W.disk k) ⊆ outerChartSlab (W.disk k) := subset_rfl
  exact (h.outerChart_bounded hlo' le_rfl n).comp_slope
    ((OuterChartJetSlope.const fun _ ↦ r).prodMk (OuterChartJetSlope.linear (fun _ : K ↦
      ContinuousLinearMap.id ℝ InwardTraceParameters) fun _ ↦ le_rfl) ho hs)
    (fun k ↦ (isOpen_Ioo.preimage continuous_fst).inter
      ((W.disk_open k).preimage continuous_snd.fst)) (fun _ ↦ subset_rfl) ho hs
    (fun _ _ hz ↦ ⟨⟨hr, hhi⟩, hz⟩) fun _ _ hz ↦ ⟨⟨hr, hhi⟩, hz⟩

end NLW
