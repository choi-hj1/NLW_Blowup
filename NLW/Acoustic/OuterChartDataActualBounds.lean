module

public import NLW.Acoustic.OuterChartDataActual

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the actual outgoing profiles

Section 4.4, after (4.20): the normalized profiles of the outgoing problem on the displaced graphs
are bounded with their fixed derivatives in `∂` and `ε ∂_s`. The constants are uniform over the
family of charts, envelopes and scales. The bounds assume `OuterChartInputBounds`,
`OuterChartShiftBounds`, `N ≥ 2457600`, `Λ ≥ 4`, a clamp `OuterChartLevel C χ` with `ε² (C + 1) ≤ 1
/ 4`, and for the profiles of the full problem that the outgoing velocity lies in `[3 / 4, 5 / 4]`.
-/

public section

namespace NLW

open Set Filter Function
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε a : P → ℝ} {I : P → OuterChartInput} {g : P → OuterChartShift}
  {χ : ℝ → ℝ} {C : ℝ}

/-- A fixed smooth function of a bounded family is a bounded family. -/
theorem OuterBounded.comp_real {Ω : P → Set OuterChartPoint} {f : P → OuterChartPoint → ℝ}
    (hf : OuterBounded n ε Ω f) (hχ : ContDiff ℝ ∞ χ) :
    OuterBounded n ε Ω fun i z ↦ χ (f i z) := by
  obtain ⟨D, -, hD⟩ := hf.bound
  exact OuterChartJetBounded.comp (κ := Unit) (V := fun _ ↦ univ) (K := fun _ ↦ Icc (-D) D)
    (OuterChartJetBounded.of_compact isOpen_univ isCompact_Icc (subset_univ _) hχ.contDiffOn n)
    (fun _ ↦ isOpen_univ) (fun _ ↦ subset_univ _) (u := fun _ ↦ f) (fun _ ↦ hf.slope)
    (fun _ ↦ (1 : ℝ)) (fun i z ↦ by simp) (fun _ _ ↦ mem_univ _)
    fun i z hz ↦ abs_le.mp (hD i z hz)

/-- The coefficients of the directions of the outgoing problem are bounded. -/
theorem outerChartFrame_bound (F : OuterFrame) (hε : ∀ i, |ε i| ≤ 1) :
    ∃ C, ∀ i j, |outerCoeff F.D j| ≤ C ∧ ∀ v, |outerCoeff (F.Y (ε i) v) j| ≤ C := by
  have hA : 0 ≤ ∑ j, |outerCoeff F.D j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB (v : Fin 2) : 0 ≤ ∑ j, |outerCoeff (0, F.fast v) j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB' : 0 ≤ ∑ v, ∑ j, |outerCoeff (0, F.fast v) j| := Finset.sum_nonneg fun v _ ↦ hB v
  refine ⟨(∑ j, |outerCoeff F.D j|) + (∑ v, ∑ j, |outerCoeff (0, F.fast v) j|) + 1,
    fun i j ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · linarith [Finset.single_le_sum (f := fun j ↦ |outerCoeff F.D j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)]
  · cases j with
    | inl k =>
      have h₁ : |outerCoeff (F.Y (ε i) v) (Sum.inl k)| ≤ ∑ j, |outerCoeff (0, F.fast v) j| :=
        Finset.single_le_sum (f := fun j ↦ |outerCoeff (0, F.fast v) j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (Sum.inl k))
      linarith [Finset.single_le_sum (f := fun v ↦ ∑ j, |outerCoeff (0, F.fast v) j|)
        (fun v _ ↦ hB v) (Finset.mem_univ v)]
    | inr k =>
      have h₁ : |outerCoeff (F.Y (ε i) v) (Sum.inr k)| ≤ 1 := by
        fin_cases k <;> fin_cases v <;> simp [outerCoeff, OuterFrame.Y, hε i]
      linarith

section

variable (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hg : OuterChartShiftBounds N Λ ε a I g) (hχ : OuterChartLevel C χ)
  (hs : ∀ i, ε i ^ 2 * (C + 1) ≤ 1 / 4)
include h hN hΛ hg hχ

theorem outerChartLift_bounded : OuterBounded n ε (fun i ↦ outerChartGraphRegion (a i))
    fun i ↦ outerChartLift N Λ (ε i) (I i) (g i) χ :=
  ((outerChartRise_bounded h hN hΛ hg).comp_real hχ.smooth).const_mul h.abs_le

include hs

/-- A bounded family of functions of the scaled radius, on the graphs. -/
theorem OuterChartScaledBounded.on_actual {G : P → OutgoingJetPoint → ℝ} (hG : OuterChartScaledBounded n ε G) :
    OuterBounded n ε (fun i ↦ outerChartGraphRegion (a i))
      fun i z ↦ G i (outerChartGraphPoint N Λ (ε i) (I i) (g i) χ z) :=
  OuterChartJetBounded.on_graph (x := fun i z ↦ outerChartRadius (ε i) (g i).σ z +
      outerChartLift N Λ (ε i) (I i) (g i) χ z) hG (fun _ ↦ isOpen_outerChartJetDomain _)
    (fun _ ↦ Subset.rfl) ((slope_outerChartRadius (fun i ↦ (h.small i).1) hg.clamp).add
      (outerChartLift_bounded h hN hΛ hg hχ).slope)
    (outerChartGraphPoint_mem h hg hχ hs) fun i z _ ↦ outerChartGraphPoint_mem h hg hχ hs i z

theorem outerChartSlopeAverage_bounded : OuterBounded n ε (fun i ↦ outerChartGraphRegion (a i))
    fun i ↦ outerChartSlopeAverage N Λ (ε i) (I i) (g i) χ := by
  have h₁ : OuterChartScaledBounded n ε fun i ↦ outgoingFlatD outgoingFlatRadial (outerChartLead N Λ (ε i) (I i)) :=
    OuterChartScaledBounded.dir (h.lead_bounded (n := n + 1) hN hΛ) (fun _ ↦ outgoingFlatRadial)
      fun _ ↦ le_rfl
  exact OuterChartJetBounded.on_graph_segment (x := fun i ↦ outerChartRadius (ε i) (g i).σ)
    (h := fun i ↦ outerChartLift N Λ (ε i) (I i) (g i) χ)
    (OuterChartJetBounded.segment h₁ (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ convex_outerChartJetDomain _)
      outgoingFlatRadial)
    (fun _ ↦ isOpen_outerChartSegmentDomain _ (isOpen_outerChartJetDomain _)) (fun _ ↦ Subset.rfl)
    (slope_outerChartRadius (fun i ↦ (h.small i).1) hg.clamp) (outerChartLift_bounded h hN hΛ hg hχ).slope
    (outerChartSegment_mem h hg hχ hs) fun i z _ ↦ outerChartSegment_mem h hg hχ hs i z

/-- The normalized profiles of the actual outgoing problem satisfy the bounds
of the chart system, with constants uniform over the family, provided the outgoing velocity lies in
`[3 / 4, 5 / 4]`. -/
theorem outerChartActual_bounds (hv : ∀ i, ∀ x ∈ outerChartJetDomain (ε i),
      outerChartVelocity N Λ (ε i) (I i) x ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    OuterProfileBounds n ε (fun i ↦ outerChartGraphRegion (a i))
      (fun i ↦ outerChartActual N Λ (ε i) (I i) (g i) χ) fun _ ↦ outerChartActualFrame N Λ where
  small := h.small
  Q := outerChartRise_bounded h hN hΛ hg
  r := by
    obtain ⟨D, hD⟩ := outerChartFrame_bound (outerChartActualFrame N Λ) h.abs_le
    have h₁ : OuterBounded (n + 1) ε (fun i ↦ outerChartGraphRegion (a i)) fun i ↦
        outerDir (outerChartActualFrame N Λ).D (g i).H := (hg.H (n + 2)).dir fun i j ↦ (hD i j).1
    exact (((h.correction_bounded hN hΛ).on_actual h hN hΛ hg hχ hs).add
      (h₁.const_mul (c := fun _ ↦ -1) (C := 1) fun _ ↦ by simp)).add
        (((outerChartRise_bounded h hN hΛ hg).comp_real hχ.smooth).mul
          (outerChartSlopeAverage_bounded h hN hΛ hg hχ hs))
  e := (h.remainder_bounded hN hΛ hv).on_actual h hN hΛ hg hχ hs
  frame := outerChartFrame_bound _ h.abs_le
  ne_zero i z := by
    rw [outerChartActual_speed h hg hχ hs hN hΛ]
    exact ((by norm_num : (0 : ℝ) < 3 / 4).trans_le
      (hv i _ (outerChartGraphPoint_mem h hg hχ hs i z)).1).ne'
  speed i z _ := by
    rw [outerChartActual_speed h hg hχ hs hN hΛ]
    have h₁ := hv i _ (outerChartGraphPoint_mem h hg hχ hs i z)
    exact ⟨h₁.1, h₁.2.trans (by norm_num)⟩

end

end NLW
