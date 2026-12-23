module

public import NLW.Acoustic.BaseFamilyOuterGlobalProfile
public import NLW.Acoustic.OuterExactQuietGeom
import NLW.Angular.LayerSphericalOutgoingPrimitive
import NLW.Acoustic.BaseFamilyOuterGlobalPhase
import NLW.Angular.FrameSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The clock primitive of the outgoing velocity vanishes away from the packets

Section 4.1, the displacement bound in (4.6), and Section 4.5. The characteristics of the outgoing
equation move the position by at most two units on the whole range of the capped radius, so that
`Q^out` is identically zero near every point whose distance from all packet centers is at least `d /
10 + 3`. No decay estimate is used.
-/

public section

open Set Filter
open scoped Topology

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint

variable {N Λ : ℕ} {aStar J D d : ℝ}

/-- The clock primitive of one mode vanishes at the points whose footpoint is not in the support. -/
private theorem timeMode_eq_zero {lam : ℝ × ℝ → ℝ} {i : AngularIndex N} {κ φ : ℝ} {y : ℝ × ℝ}
    (h : y - outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) κ ∉ tsupport lam) :
    outerGlobalTimeMode N Λ lam i (κ, y, φ) = 0 := by
  unfold outerGlobalTimeMode outgoingAngularPrimitive
  rw [outgoingIncidentPrimitive_eq_zero_of_translated_amplitude, mul_zero]
  simp only [incidentAmplitude, image_eq_zero_of_notMem_tsupport h, mul_zero, zero_div]

/-- Near a point away from the packets every chart is either outside the taper or its chart position
has planar distance more than two from the support of the envelope. -/
theorem eventually_outerExactQuiet_chart (P : InwardPacketData N Λ aStar J D d) (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 3) / J ≤ dist v q) (k : Fin P.count) :
    ∀ᶠ x : Space in 𝓝 (v : Space),
      radialCutoff P.taper_pos P.taper_lt (x - (P.centers k : Space)) = 0 ∨
        OuterExactQuietAt (P.envelope k) (frameProjection (P.centers k) (J • x)) := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by linarith only [(div_pos_iff_of_pos_right hJ).mp P.taper_pos]
  by_cases hactive : dist v (P.centers k) ≤ 4 * D / J
  · have hchart : frameChart (P.centers k) J (frameProjection (P.centers k) (J • (v : Space))) =
        J • (v : Space) :=
      InwardSequenceStage.frameChart_frameProjection_of_mem_inward_taper P k v hactive
    have hy : frameChartPlanarNorm (frameProjection (P.centers k) (J • (v : Space))) ≤ 5 * D := by
      refine (frameChart_planarNorm_le_chord (P.centers k) J _).trans ?_
      rw [hchart, ← dist_eq_norm]
      change dist (sphereDilation hJ v) (sphereDilation hJ (P.centers k)) ≤ _
      rw [dist_sphereDilation, mul_comm]
      linarith only [(le_div_iff₀ hJ).mp hactive, hD]
    have hq := outerExactQuietAt_of_far P v hfar k hy hchart
    have hc : Continuous fun x : Space ↦ frameProjection (P.centers k) (J • x) := by
      have h : (fun x : Space ↦ frameProjection (P.centers k) (J • x)) =
          outerGlobalProjection (P.centers k) J :=
        funext fun x ↦ (outerGlobalProjection_apply _ J x).symm
      rw [h]
      exact (outerGlobalProjection (P.centers k) J).continuous
    exact (hc.continuousAt.eventually ((isOpen_outerExactQuietAt (P.envelope_compact k)).mem_nhds hq)).mono
      fun _ h ↦ Or.inr h
  · have h : 4 * D / J < ‖(v : Space) - (P.centers k : Space)‖ := by
      rw [← dist_eq_norm]
      exact not_le.mp hactive
    have hc : Continuous fun x : Space ↦ ‖x - (P.centers k : Space)‖ := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono
      fun x hx ↦ Or.inl (radialCutoff_eq_zero _ _ hx.le)

/-- Section 4.1, the displacement bound in (4.6): for a short enough extension `η` beyond the
transition the clock primitive `Q^out` is identically zero near every point `(s, θ, v)` whose
direction has distance at least `d / 10 + 3` from all packet centers on the sphere of radius `J`.
The bound for `η` depends on `N` and `Λ` alone, and all graph parameters `s` are allowed. -/
theorem exists_outerExactQuiet_outerGlobalPrimitive_eq_zero (hN : 1 ≤ N) (hΛ : 0 < Λ) :
    ∃ η₀ > (0 : ℝ), ∀ {η : ℝ} (hη : 0 < η), η ≤ η₀ → ∀ {aStar J D d : ℝ}
      (P : InwardPacketData N Λ aStar J D d) (ε s : ℝ) (θ : ℝ × ℝ) (v : UnitSphere),
      (∀ i q, q ∈ P.packets i → (d / 10 + 3) / J ≤ dist v q) →
        ∀ᶠ x : Phys in 𝓝 (s, θ, (v : Space)), outerGlobalPrimitive P ε η hη x = 0 := by
  obtain ⟨δ, hδ, hshift⟩ := exists_layer_outgoing_translation_slab hN hΛ
  refine ⟨min (1 / 4) (δ / 2), by positivity, fun {η} hη hηδ {aStar J D d} P ε s θ v hfar ↦ ?_⟩
  have h₁ : ∀ᶠ x : Space in 𝓝 (v : Space), ∀ k,
      radialCutoff P.taper_pos P.taper_lt (x - (P.centers k : Space)) = 0 ∨
        OuterExactQuietAt (P.envelope k) (frameProjection (P.centers k) (J • x)) :=
    eventually_all.mpr fun k ↦ eventually_outerExactQuiet_chart P v hfar k
  have hc : ContinuousAt (fun x : Phys ↦ x.2.2) (s, θ, (v : Space)) := by fun_prop
  filter_upwards [hc.eventually h₁] with x hx
  unfold outerGlobalPrimitive outerGlobalModeSum
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  rw [outerGlobalModePoint_eq]
  unfold outerGlobalChartMode
  rcases hx k with h | h
  · exact mul_eq_zero_of_left h _
  · refine mul_eq_zero_of_right _ ?_
    refine timeMode_eq_zero ?_
    rw [outerGlobalProjection_apply]
    refine h.sub_notMem (hshift i _ ?_)
    have h₂ := outerGlobalCap_mem_Icc hη (1 - x.1)
    have h₃ : η ≤ 1 / 4 := hηδ.trans (min_le_left _ _)
    have h₄ : η ≤ δ / 2 := hηδ.trans (min_le_right _ _)
    exact ⟨by linarith only [h₂.1, h₃], by linarith only [h₂.2, h₄]⟩

end NLW
