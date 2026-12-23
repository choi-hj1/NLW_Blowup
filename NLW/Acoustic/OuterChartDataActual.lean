module

public import NLW.Acoustic.OuterChartDataRise

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing profiles on the displaced graphs

Section 4.4, (4.20): on the graph `B = 1 - s + ε² Q` the outgoing velocity is `1 + ε ∂_Ω Q + ε² r`.
Here `r` is the velocity correction minus `∂_Ω B₁` plus the radial increment of `q^out` divided by
`ε`. The height is clamped to a fixed interval so that all graphs stay on the strict outgoing side;
the clamp is the identity on the region used.
-/

public section

namespace NLW

open Set Filter Function
open scoped BigOperators Topology ContDiff

/-- A smooth function with values in `(-C - 1, 0)`, equal to the identity on `[-C, -1]`. -/
structure OuterChartLevel (C : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  eq : ∀ q ∈ Icc (-C) (-1), χ q = q
  mem : ∀ q, χ q ∈ Ioo (-C - 1) 0

theorem exists_outerChartLevel {C : ℝ} (hC : 1 ≤ C) : ∃ χ, OuterChartLevel C χ := by
  obtain ⟨χ, h₁, h₂, h₃⟩ := exists_outerChartClamp (a := -C - 1) (a' := -C) (b' := -1) (b := 0)
    (by linarith) (by linarith) (by norm_num)
  exact ⟨χ, h₁, h₂, h₃⟩

theorem convex_outerChartJetDomain (e : ℝ) : Convex ℝ (outerChartJetDomain e) := by
  intro x hx y hy s t hs ht hst
  have h := convex_Ioo (-1 : ℝ) 1 hx hy hs ht hst
  change 1 + e * (s * x.1 + t * y.1) ∈ Ioo (-1 : ℝ) 1
  have he : s • (1 + e * x.1) + t • (1 + e * y.1) = 1 + e * (s * x.1 + t * y.1) := by
    simp only [smul_eq_mul]
    linear_combination hst
  rwa [he] at h

/-- The displacement of the scaled radius on the graph. -/
@[expose] noncomputable def outerChartLift (N Λ : ℕ) (e : ℝ) (I : OuterChartInput) (g : OuterChartShift)
    (χ : ℝ → ℝ) (z : OuterChartPoint) : ℝ := e * χ (outerChartRise N Λ e I g z)

/-- The point of the graph in the scaled radius, the slow position and the angles. -/
@[expose] noncomputable def outerChartGraphPoint (N Λ : ℕ) (e : ℝ) (I : OuterChartInput) (g : OuterChartShift)
    (χ : ℝ → ℝ) (z : OuterChartPoint) : OutgoingJetPoint :=
  (outerChartRadius e g.σ z + outerChartLift N Λ e I g χ z, z.2)

/-- The average over the displacement of the radial derivative of `q^out`. -/
@[expose] noncomputable def outerChartSlopeAverage (N Λ : ℕ) (e : ℝ) (I : OuterChartInput) (g : OuterChartShift)
    (χ : ℝ → ℝ) (z : OuterChartPoint) : ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (outerChartLead N Λ e I)
    ((outerChartRadius e g.σ z, z.2) + (t * outerChartLift N Λ e I g χ z) • outgoingFlatRadial)
      outgoingFlatRadial

/-- The normalized profiles of the actual outgoing problem. -/
@[expose] noncomputable def outerChartActual (N Λ : ℕ) (e : ℝ) (I : OuterChartInput) (g : OuterChartShift)
    (χ : ℝ → ℝ) : OuterProfile where
  Q := outerChartRise N Λ e I g
  r := fun z ↦ (outerChartCorrection N Λ e I (outerChartGraphPoint N Λ e I g χ z) +
    (-1) * outerDir (0, (1 / ((10 * N : ℕ) : ℝ), √2 / ((10 * N : ℕ) : ℝ))) g.H z) +
      χ (outerChartRise N Λ e I g z) * outerChartSlopeAverage N Λ e I g χ z
  e := fun z ↦ outerChartRemainder N Λ e I (outerChartGraphPoint N Λ e I g χ z)

/-- The directions of `∂_Ω` and `𝒦` for the angular denominator `J`. -/
@[expose] noncomputable def outerChartActualFrame (N Λ : ℕ) : OuterFrame where
  time := (1 / ((10 * N : ℕ) : ℝ), √2 / ((10 * N : ℕ) : ℝ))
  fast v := (outgoingFlatAngular (10 * N) Λ v).2.2

variable {P : Type*} {n N Λ : ℕ} {ε a : P → ℝ} {I : P → OuterChartInput} {g : P → OuterChartShift}
  {χ : ℝ → ℝ} {C : ℝ}

section

variable (h : OuterChartInputBounds ε I) (hg : OuterChartShiftBounds N Λ ε a I g) (hχ : OuterChartLevel C χ)
  (hs : ∀ i, ε i ^ 2 * (C + 1) ≤ 1 / 4)
include h hg hχ hs

theorem outerChartGraphPoint_mem (i : P) (z : OuterChartPoint) :
    outerChartGraphPoint N Λ (ε i) (I i) (g i) χ z ∈ outerChartJetDomain (ε i) := by
  have h₁ := outerChartRadius_one (h.small i).1.ne' (g i).σ z
  have h₂ := hχ.mem (outerChartRise N Λ (ε i) (I i) (g i) z)
  have h₃ := (hg.clamp i).mem z.1
  have h₄ : 1 + ε i * (outerChartRadius (ε i) (g i).σ z + outerChartLift N Λ (ε i) (I i) (g i) χ z) =
      1 - (g i).σ z.1 + ε i ^ 2 * χ (outerChartRise N Λ (ε i) (I i) (g i) z) := by
    unfold outerChartLift
    linear_combination h₁
  have hp : 0 < ε i ^ 2 := pow_pos (h.small i).1 2
  change 1 + ε i * (outerChartRadius (ε i) (g i).σ z + outerChartLift N Λ (ε i) (I i) (g i) χ z) ∈
    Ioo (-1 : ℝ) 1
  rw [h₄]
  have h₅ : ε i ^ 2 * (-C - 1) < ε i ^ 2 * χ (outerChartRise N Λ (ε i) (I i) (g i) z) :=
    mul_lt_mul_of_pos_left h₂.1 hp
  have h₆ : ε i ^ 2 * χ (outerChartRise N Λ (ε i) (I i) (g i) z) < 0 := mul_neg_of_pos_of_neg hp h₂.2
  constructor <;> linarith [hs i, h₃.1, h₃.2]

theorem outerChartSegment_mem (i : P) (z : OuterChartPoint) :
    ((outerChartRadius (ε i) (g i).σ z, z.2), outerChartLift N Λ (ε i) (I i) (g i) χ z) ∈
      outerChartSegmentDomain outgoingFlatRadial (outerChartJetDomain (ε i)) := by
  refine ⟨outerChartRadius_mem (h.small i).1.ne' (hg.clamp i) z, ?_⟩
  have h₁ := outerChartGraphPoint_mem h hg hχ hs i z
  have h₂ : (outerChartRadius (ε i) (g i).σ z, z.2) +
      outerChartLift N Λ (ε i) (I i) (g i) χ z • outgoingFlatRadial =
        outerChartGraphPoint N Λ (ε i) (I i) (g i) χ z := by
    simp [outerChartGraphPoint, outgoingFlatRadial]
  change (outerChartRadius (ε i) (g i).σ z, z.2) +
      outerChartLift N Λ (ε i) (I i) (g i) χ z • outgoingFlatRadial ∈ outerChartJetDomain (ε i)
  rwa [h₂]

/-- The velocity of the profile is the outgoing velocity on the graph. -/
theorem outerChartActual_speed (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (i : P) (z : OuterChartPoint) :
    (outerChartActual N Λ (ε i) (I i) (g i) χ).speed (outerChartActualFrame N Λ) (ε i) z =
      outerChartVelocity N Λ (ε i) (I i) (outerChartGraphPoint N Λ (ε i) (I i) (g i) χ z) := by
  have h₁ := outerChartRise_time h hN hΛ hg i z
  have h₂ := outerChart_sub_eq_segment (isOpen_outerChartJetDomain (ε i)) (convex_outerChartJetDomain (ε i))
    ((h.lead_bounded (n := 0) hN hΛ).1 i) outgoingFlatRadial (outerChartSegment_mem h hg hχ hs i z)
  have h₃ : (outerChartRadius (ε i) (g i).σ z, z.2) +
      outerChartLift N Λ (ε i) (I i) (g i) χ z • outgoingFlatRadial =
        outerChartGraphPoint N Λ (ε i) (I i) (g i) χ z := by
    simp [outerChartGraphPoint, outgoingFlatRadial]
  dsimp only at h₂
  rw [h₃] at h₂
  have h₄ : outerChartLead N Λ (ε i) (I i) (outerChartGraphPoint N Λ (ε i) (I i) (g i) χ z) -
      outerChartSource N Λ (ε i) (I i) (g i).σ z =
        ε i * χ (outerChartRise N Λ (ε i) (I i) (g i) z) *
          outerChartSlopeAverage N Λ (ε i) (I i) (g i) χ z := h₂
  unfold OuterProfile.speed outerChartVelocity
  change 1 + ε i * outerDir (0, (1 / ((10 * N : ℕ) : ℝ), √2 / ((10 * N : ℕ) : ℝ)))
    (outerChartRise N Λ (ε i) (I i) (g i)) z + ε i ^ 2 * _ = _
  rw [h₁]
  unfold outerChartActual
  linear_combination (-ε i) * h₄

end

end NLW
