module

public import NLW.Acoustic.OuterChartDataActualBounds

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual outgoing profiles for small scales

Section 4.4, after (4.20): for a family satisfying `OuterChartInputBounds` and
`OuterChartShiftBounds`, with `N ≥ 2457600` and `Λ ≥ 4`, the outgoing profiles on the graphs are
periodic, and the torus mean of the height varies slowly. There are a clamp and a threshold for `ε`,
depending only on the uniform bounds of the family, below which the profiles satisfy the bounds of
the difference system, and on the graph region they are the outgoing velocity and the flat residual
on the graph.
-/

public section

namespace NLW

open Set Filter Function
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε a : P → ℝ} {I : P → OuterChartInput} {g : P → OuterChartShift}
  {χ : ℝ → ℝ} {C : ℝ}

section

variable (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hg : OuterChartShiftBounds N Λ ε a I g) (hχ : OuterChartLevel C χ)
  (hs : ∀ i, ε i ^ 2 * (C + 1) ≤ 1 / 4)

include hg in
theorem outerChartLift_periodic (i : P) : OuterChartPeriodic (outerChartLift N Λ (ε i) (I i) (g i) χ) :=
  (outerChartRise_periodic hg i).map₂ (outerChartPeriodic_const (0 : ℝ)) fun u _ ↦ ε i * χ u

include h hg hχ hs

/-- A torus function on the graph is periodic. -/
theorem OuterChartTorusOn.on_actual {G : OutgoingJetPoint → ℝ} (i : P) (hG : OuterChartTorusOn (ε i) G) :
    OuterChartPeriodic fun z ↦ G (outerChartGraphPoint N Λ (ε i) (I i) (g i) χ z) :=
  hG.on_graph ((outerChartRadius_periodic _ _).map₂ (outerChartLift_periodic hg i) (· + ·))
    (outerChartGraphPoint_mem h hg hχ hs i)

include hN hΛ

theorem outerChartSlopeAverage_periodic (i : P) :
    OuterChartPeriodic (outerChartSlopeAverage N Λ (ε i) (I i) (g i) χ) := by
  have hG : OuterChartTorusOn (ε i) (outgoingFlatD outgoingFlatRadial (outerChartLead N Λ (ε i) (I i))) :=
    (h.lead_torus hN hΛ i).dir _
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : OuterChartPeriodic fun z : OuterChartPoint ↦
      fderiv ℝ (outerChartLead N Λ (ε i) (I i)) ((outerChartRadius (ε i) (g i).σ z, z.2) +
        (t * outerChartLift N Λ (ε i) (I i) (g i) χ z) • outgoingFlatRadial) outgoingFlatRadial := by
    have hx : OuterChartPeriodic fun z ↦ outerChartRadius (ε i) (g i).σ z +
        t * outerChartLift N Λ (ε i) (I i) (g i) χ z :=
      (outerChartRadius_periodic _ _).map₂ (outerChartLift_periodic hg i) fun u v ↦ u + t * v
    have he (z : OuterChartPoint) : (outerChartRadius (ε i) (g i).σ z +
        t * outerChartLift N Λ (ε i) (I i) (g i) χ z, z.2) =
        ((outerChartRadius (ε i) (g i).σ z, z.2) : OutgoingJetPoint) +
          (t * outerChartLift N Λ (ε i) (I i) (g i) χ z) • outgoingFlatRadial := by
      simp [outgoingFlatRadial]
    have hm (z : OuterChartPoint) : (outerChartRadius (ε i) (g i).σ z +
        t * outerChartLift N Λ (ε i) (I i) (g i) χ z, z.2) ∈ outerChartJetDomain (ε i) := by
      have h₁ := outerChartSegment_mem h hg hχ hs i z
      have h₂ := (convex_outerChartJetDomain (ε i)).add_smul_mem h₁.1 h₁.2 ht
      rwa [smul_smul, ← he z] at h₂
    have h₃ := hG.on_graph hx hm
    simp only [he] at h₃
    exact h₃
  constructor
  · intro s y b α
    exact intervalIntegral.integral_congr fun t hti ↦
      (ht t (by rwa [uIcc_of_le zero_le_one] at hti)).first s y b α
  · intro s y α b
    exact intervalIntegral.integral_congr fun t hti ↦
      (ht t (by rwa [uIcc_of_le zero_le_one] at hti)).second s y α b

/-- The profiles are periodic and the torus mean of the height varies slowly. -/
theorem outerChartActual_slow (hv : ∀ i, ∀ x ∈ outerChartJetDomain (ε i),
      outerChartVelocity N Λ (ε i) (I i) x ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    OuterProfileSlow n ε (fun i ↦ outerChartGraphRegion (a i))
      fun i ↦ outerChartActual N Λ (ε i) (I i) (g i) χ where
  Q := outerChartRise_periodic hg
  r i := (((h.correction_torus hN hΛ i).on_actual h hg hχ hs i).map₂
      ((hg.periodic i).directional _) fun u v ↦ u + (-1) * v).map₂
    ((outerChartRise_periodic hg i).map₂ (outerChartSlopeAverage_periodic h hN hΛ hg hχ hs i)
      fun u v ↦ χ u * v) (· + ·)
  e i := (h.remainder_torus hN hΛ i fun x hx ↦
    ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hv i x hx).1).ne').on_actual h hg hχ hs i
  tube _ := isPhaseTube_outerChartGraphRegion _
  slow := outerChartRise_slow h hN hΛ hg

end

/-- The outgoing velocity is close to one for small `ε`, uniformly over the family. -/
theorem OuterChartInputBounds.exists_velocity_mem (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N)
    (hΛ : 4 ≤ Λ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ i, ε i ≤ ε₀ → ∀ x ∈ outerChartJetDomain (ε i),
      outerChartVelocity N Λ (ε i) (I i) x ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  obtain ⟨C, hC₀, hC⟩ := OuterChartJetBounded.bound (h.lead_bounded (n := 0) hN hΛ)
  obtain ⟨D, hD₀, hD⟩ := OuterChartJetBounded.bound (h.correction_bounded (n := 0) hN hΛ)
  refine ⟨(4 * (C + D + 1))⁻¹, by positivity, fun i hi x hx ↦ ?_⟩
  obtain ⟨hp, h₁⟩ := h.small i
  have h₂ : ε i * (C + D) ≤ 1 / 4 := by
    have h₃ := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 4 * (C + D + 1))
    rw [inv_mul_cancel₀ (by positivity)] at h₃
    linarith
  have h₄ : |ε i * outerChartLead N Λ (ε i) (I i) x| ≤ ε i * C := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hC i x hx) hp.le
  have h₅ : |ε i ^ 2 * outerChartCorrection N Λ (ε i) (I i) x| ≤ ε i * D := by
    rw [abs_mul, abs_of_pos (pow_pos hp 2)]
    refine mul_le_mul ?_ (hD i x hx) (abs_nonneg _) hp.le
    calc ε i ^ 2 = ε i * ε i := sq _
      _ ≤ ε i * 1 := mul_le_mul_of_nonneg_left h₁ hp.le
      _ = ε i := mul_one _
  unfold outerChartVelocity
  have h₆ := _root_.abs_le.mp h₄
  have h₇ := _root_.abs_le.mp h₅
  constructor <;> linarith [h₆.1, h₆.2, h₇.1, h₇.2]

/-- Passing to a subfamily keeps the bounds. -/
theorem OuterChartInputBounds.comp (h : OuterChartInputBounds ε I) {P' : Type*} (j : P' → P) :
    OuterChartInputBounds (fun i ↦ ε (j i)) fun i ↦ I (j i) where
  small i := h.small (j i)
  envelopes := ⟨fun i ↦ h.envelopes.smooth (j i), fun i ↦ h.envelopes.range (j i),
    fun m ↦ (h.envelopes.jets m).imp fun _ hC i ↦ hC (j i)⟩
  mean i := h.mean (j i)
  isOpen_disk i := h.isOpen_disk (j i)
  laplacian i := h.laplacian (j i)
  bend i := h.bend (j i)
  bend_jets m := (h.bend_jets m).imp fun _ hC i ↦ hC (j i)
  source := h.source.imp fun _ hC i ↦ hC (j i)
  traces b := ⟨fun i ↦ (h.traces b).smooth (j i),
    (h.traces b).moments.imp fun _ hM ↦ ⟨hM.1, hM.2.1, fun i ↦ hM.2.2 (j i)⟩⟩

theorem OuterChartShiftBounds.comp (hg : OuterChartShiftBounds N Λ ε a I g) {P' : Type*} (j : P' → P) :
    OuterChartShiftBounds N Λ (fun i ↦ ε (j i)) (fun i ↦ a (j i)) (fun i ↦ I (j i))
      fun i ↦ g (j i) where
  clamp i := hg.clamp (j i)
  const := hg.const.imp fun _ hC i ↦ hC (j i)
  H n := ⟨fun i ↦ (hg.H n).1 (j i), (hg.H n).2.imp fun _ hC w hw i ↦ hC w hw (j i)⟩
  periodic i := hg.periodic (j i)
  top i := hg.top (j i)

/-- On the graph region the clamps disappear: the graph point has physical
radius `B(s)`. -/
theorem outerChartGraphPoint_eq (h : OuterChartInputBounds ε I) (hg : OuterChartShiftBounds N Λ ε a I g)
    (hχ : OuterChartLevel C χ) (i : P) {z : OuterChartPoint} (hz : z ∈ outerChartGraphRegion (a i))
    (hr : outerChartRise N Λ (ε i) (I i) (g i) z ∈ Icc (-C) (-1)) :
    outerChartGraphPoint N Λ (ε i) (I i) (g i) χ z =
      (((outerChartActual N Λ (ε i) (I i) (g i) χ).height (ε i) z - 1) / ε i, z.2) := by
  have hε := (h.small i).1.ne'
  unfold outerChartGraphPoint outerChartLift outerChartRadius OuterProfile.height outerChartActual
  rw [hχ.eq _ hr, (hg.clamp i).eq z.1 (Ioo_subset_Icc_self hz)]
  refine Prod.ext ?_ rfl
  dsimp only
  field_simp
  ring

/-- On the graph region the displacement is the primitive for `∂_Ω` of the leading velocity at
radius `1 - s`; the clamp does not enter. -/
theorem outerChartShape_eq (h : OuterChartInputBounds ε I) (hg : OuterChartShiftBounds N Λ ε a I g) (i : P)
    {z : OuterChartPoint} (hz : z ∈ outerChartGraphRegion (a i)) :
    outerChartShape N Λ (ε i) (I i) (g i).σ z = outerPrimitive (10 * N) (ε i)
      (fun q ↦ outerChartLead N Λ (ε i) (I i) (-q.1 / ε i, q.2)) z := by
  refine outerChart_outerPrimitive_congr (h.small i).1.ne' fun θ ↦ ?_
  unfold outerChartSource outerChartRadius
  rw [(hg.clamp i).eq z.1 (Ioo_subset_Icc_self hz)]

/-- Section 4.4, (4.20), for the actual outgoing problem. There are clamps and a threshold `ε₀`,
depending only on the uniform bounds of the family, such that for the members of scale at most `ε₀`
the normalized profiles satisfy the bounds of the chart system in every order, are periodic with
slowly varying mean height, and on the graph region `a < s < 13 / 8` give the outgoing velocity and
the flat residual at the radius `B = 1 - s + ε² (Q^out + c₀) + ε³ B₁`. -/
theorem exists_outerChartActual (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hg : OuterChartShiftBounds N Λ ε a I g) : ∃ χ : ℝ → ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ n, OuterProfileBounds n (fun i : {i // ε i ≤ ε₀} ↦ ε i.1)
        (fun i ↦ outerChartGraphRegion (a i.1))
        (fun i ↦ outerChartActual N Λ (ε i.1) (I i.1) (g i.1) χ) fun _ ↦ outerChartActualFrame N Λ) ∧
      (∀ n, OuterProfileSlow n (fun i : {i // ε i ≤ ε₀} ↦ ε i.1)
        (fun i ↦ outerChartGraphRegion (a i.1))
        fun i ↦ outerChartActual N Λ (ε i.1) (I i.1) (g i.1) χ) ∧
      (∀ i, ε i ≤ ε₀ → ∀ z, 3 / 4 ≤
        (outerChartActual N Λ (ε i) (I i) (g i) χ).speed (outerChartActualFrame N Λ) (ε i) z) ∧
      ∀ i, ε i ≤ ε₀ → ∀ z ∈ outerChartGraphRegion (a i), ∀ x : OutgoingJetPoint,
        x = (((outerChartActual N Λ (ε i) (I i) (g i) χ).height (ε i) z - 1) / ε i, z.2) →
        x ∈ outerChartJetDomain (ε i) ∧ outerChartVelocity N Λ (ε i) (I i) x ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
        (outerChartActual N Λ (ε i) (I i) (g i) χ).speed (outerChartActualFrame N Λ) (ε i) z =
          outerChartVelocity N Λ (ε i) (I i) x ∧
        (outerChartActual N Λ (ε i) (I i) (g i) χ).e z = outerChartRemainder N Λ (ε i) (I i) x := by
  obtain ⟨C, hC, ε₁, hε₁, h₁⟩ := exists_outerChartRise_mem h hN hΛ hg
  obtain ⟨χ, hχ⟩ := exists_outerChartLevel hC
  obtain ⟨ε₂, hε₂, h₂⟩ := h.exists_velocity_mem hN hΛ
  have hC₄ : 0 < (4 * (C + 1))⁻¹ := by positivity
  have hs (i) (hi : ε i ≤ min (min ε₁ ε₂) (4 * (C + 1))⁻¹) : ε i ^ 2 * (C + 1) ≤ 1 / 4 := by
    obtain ⟨hp, hp'⟩ := h.small i
    have h₃ := mul_le_mul_of_nonneg_right (hi.trans (min_le_right _ _))
      (by positivity : 0 ≤ 4 * (C + 1))
    rw [inv_mul_cancel₀ (by positivity)] at h₃
    have h₄ : ε i ^ 2 ≤ ε i := by
      rw [sq]
      exact mul_le_of_le_one_left hp.le hp'
    have h₅ := mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ C + 1)
    linarith
  refine ⟨χ, min (min ε₁ ε₂) (4 * (C + 1))⁻¹, lt_min (lt_min hε₁ hε₂) hC₄, fun n ↦ ?_,
    fun n ↦ ?_, fun i hi z ↦ ?_, fun i hi z hz x hx ↦ ?_⟩
  · exact outerChartActual_bounds (h.comp Subtype.val) hN hΛ (hg.comp Subtype.val) hχ
      (fun i ↦ hs i.1 i.2) fun i ↦ h₂ i.1 (i.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
  · exact outerChartActual_slow (h.comp Subtype.val) hN hΛ (hg.comp Subtype.val) hχ
      (fun i ↦ hs i.1 i.2) fun i ↦ h₂ i.1 (i.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
  · let j : Unit → P := fun _ ↦ i
    have hv := outerChartActual_speed (h.comp j) (hg.comp j) hχ (fun _ ↦ hs i hi) hN hΛ () z
    dsimp only [j] at hv
    rw [hv]
    exact (h₂ i (hi.trans ((min_le_left _ _).trans (min_le_right _ _))) _
      (outerChartGraphPoint_mem (h.comp j) (hg.comp j) hχ (fun _ ↦ hs i hi) () z)).1
  · let j : Unit → P := fun _ ↦ i
    have hm := outerChartGraphPoint_mem (h.comp j) (hg.comp j) hχ (fun _ ↦ hs i hi) () z
    have he := outerChartGraphPoint_eq h hg hχ i hz
      (h₁ i (hi.trans ((min_le_left _ _).trans (min_le_left _ _))) z hz)
    have hv := outerChartActual_speed (h.comp j) (hg.comp j) hχ (fun _ ↦ hs i hi) hN hΛ () z
    dsimp only [j] at hm hv
    rw [he, ← hx] at hm hv
    refine ⟨hm, h₂ i (hi.trans ((min_le_left _ _).trans (min_le_right _ _))) x hm, hv, ?_⟩
    change outerChartRemainder N Λ (ε i) (I i) (outerChartGraphPoint N Λ (ε i) (I i) (g i) χ z) = _
    rw [he, ← hx]

end NLW
