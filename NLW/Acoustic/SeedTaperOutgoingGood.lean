module

public import NLW.Acoustic.SeedTaperOutgoing
import NLW.Angular.FrameSupport
import NLW.Angular.PacketBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing primitive on the packet atlas

Section 4.1. On the charts of a family of packets the tapered sum of the outgoing primitives is the
primitive of the packet of the chart, and zero on the charts away from the tapers. So, for `2457600
≤ N`, `0 < Λ`, common derivative bounds of the envelopes and small `ε`, it is a family of functions
on the sphere which belongs to the class of the slices `|x| < 2`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {N Λ : ℕ} {aStar : ℝ}

namespace SeedTaperPacketFamily

variable {ι : Type*} (P : SeedTaperPacketFamily ι N Λ aStar)

/-- The outgoing primitive in the charts of the packet atlas. -/
@[expose] def outgoing : P.ChartIndex → Lift → ℝ
  | ⟨i, .inl k⟩, q =>
      layerActualOutgoingPrimitive N Λ ((P.packet i).envelope k) (P.eps i) q
  | ⟨_, .inr _⟩, _ => 0

/-- The chart position of a point of the atlas. -/
private theorem point_dist (k : P.ChartIndex) {y : ℝ × ℝ} (hy : y ∈ P.atlas.disk k)
    (c : UnitSphere) :
    dist (P.atlas.point k y : Space) (c : Space) =
      dist ((P.J k.1)⁻¹ • frameChart (P.chartCenter k) (P.J k.1) y) (c : Space) :=
  congrArg (dist · (c : Space)) (P.atlas.coe_point hy)

/-- In the chart of one packet the tapers of the other packets vanish. -/
private theorem other_cutoff {i : ι} {k l : Fin (P.packet i).count} (hkl : k ≠ l) {y : ℝ × ℝ}
    (hy : y ∈ P.atlas.disk ⟨i, .inl l⟩) :
    radialCutoff (P.packet i).taper_pos (P.packet i).taper_lt
      ((P.atlas.point ⟨i, .inl l⟩ y : Space) - ((P.packet i).centers k : Space)) = 0 := by
  have hJ := P.J_pos i
  have hD : 0 < P.D i := by linarith only [P.D_ge i]
  apply radialCutoff_eq_zero
  rw [← dist_eq_norm]
  have h1 : frameChartPlanarNorm y < 5 * P.D i := hy
  have h2 : ‖frameChart ((P.packet i).centers l) (P.J i) y -
      P.J i • ((P.packet i).centers l : Space)‖ ≤ 8 * P.D i := by
    have h3 := norm_frameChart_sub_center_sq_le ((P.packet i).centers l) (J := P.J i) (y := y)
      (by linarith only [h1, P.J_ge i, hD])
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h3.trans ?_)
    nlinarith only [h4, hD]
  have h3 : dist (P.atlas.point ⟨i, .inl l⟩ y : Space) ((P.packet i).centers l : Space) ≤
      8 * (P.D i / P.J i) := by
    rw [P.point_dist _ hy, dist_eq_norm]
    have h4 : (P.J i)⁻¹ • frameChart ((P.packet i).centers l) (P.J i) y -
        ((P.packet i).centers l : Space) = (P.J i)⁻¹ • (frameChart ((P.packet i).centers l)
          (P.J i) y - P.J i • ((P.packet i).centers l : Space)) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
    change ‖(P.J i)⁻¹ • frameChart ((P.packet i).centers l) (P.J i) y -
      ((P.packet i).centers l : Space)‖ ≤ _
    rw [h4, norm_smul, norm_inv, Real.norm_of_nonneg hJ.le]
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hJ.le)).trans_eq ?_
    field_simp
  have h4 := (P.packet i).geometry.outer_separated hkl
  change 20 * (P.D i / P.J i) ≤
    dist ((P.packet i).centers k : Space) ((P.packet i).centers l : Space) at h4
  have h5 := dist_triangle_left ((P.packet i).centers k : Space)
    ((P.packet i).centers l : Space) (P.atlas.point ⟨i, .inl l⟩ y : Space)
  have h6 : 0 < P.D i / P.J i := div_pos hD hJ
  rw [mul_div_assoc]
  linarith only [h3, h4, h5, h6]

/-- The outgoing primitive on the charts comes from the tapered sum on the
sphere, for all small `ε`. -/
theorem exists_outgoing_eq_pull (hN : 1 ≤ N) (hΛ : 0 < Λ) :
    ∃ η > 0, ∀ {ι : Type*} (P : SeedTaperPacketFamily ι N Λ aStar), (∀ i, P.eps i ≤ η) →
      ∀ k, EqOn (P.outgoing k) (P.atlas.pull (fun i x θ v ↦
        layerSphericalOutgoingPrimitive (P.packet i) (P.eps i) x (v : Space) θ) k)
          (P.atlas.dom k) := by
  obtain ⟨δ, hδ, hplateau⟩ := exists_layer_outgoing_chord_plateau hN hΛ
  refine ⟨min 1 (δ / 4), lt_min one_pos (by positivity), fun {ι} P hP k q hq ↦ ?_⟩
  have hy : q.1.2 ∈ P.atlas.disk k := hq.1.2
  obtain ⟨i, l | c⟩ := k
  · have hJ := P.J_pos i
    have he := P.eps_pos i
    let v := P.atlas.point ⟨i, .inl l⟩ q.1.2
    have hv : P.J i • (v : Space) = frameChart ((P.packet i).centers l) (P.J i) q.1.2 := by
      have h1 := P.atlas.coe_point hy
      change (v : Space) = (P.J i)⁻¹ • frameChart ((P.packet i).centers l) (P.J i) q.1.2 at h1
      rw [h1, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
    have hproj : frameProjection ((P.packet i).centers l) (P.J i • (v : Space)) = q.1.2 := by
      rw [hv, frameProjection_frameChart]
    have hfront : P.J i • (v : Space) ∈ frameChartHemisphere ((P.packet i).centers l) (P.J i) := by
      rw [hv]
      exact frameChart_mem_hemisphere _ (P.atlas.mem_chartDisk hy)
    symm
    change (∑ k, radialCutoff (P.packet i).taper_pos (P.packet i).taper_lt
      ((v : Space) - ((P.packet i).centers k : Space)) *
        layerActualOutgoingPrimitive N Λ ((P.packet i).envelope k) (P.eps i)
          ((q.1.1, frameProjection ((P.packet i).centers k) (P.J i • (v : Space))),
            q.2 - ((Λ : ℝ) / (10 * (N : ℝ)) / P.eps i) • q.1.2 +
              ((Λ : ℝ) / (10 * (N : ℝ)) / P.eps i) •
                frameProjection ((P.packet i).centers k) (P.J i • (v : Space)))) =
      layerActualOutgoingPrimitive N Λ ((P.packet i).envelope l) (P.eps i) q
    rw [Finset.sum_eq_single l (fun k _ hk ↦ by rw [P.other_cutoff hk hy, zero_mul])
      (fun h ↦ (h (Finset.mem_univ l)).elim), hproj, sub_add_cancel]
    change _ * layerActualOutgoingPrimitive N Λ ((P.packet i).envelope l) (P.eps i) q = _
    by_cases hs : ∃ j : AngularIndex N, q.1.2 -
        outgoingIncidentTranslation (angularTemporal N j) (angularWaveVector N Λ j)
          (1 + P.eps i * q.1.1) ∈ tsupport ((P.packet i).envelope l)
    · obtain ⟨j, hj⟩ := hs
      have hκ : 1 + P.eps i * q.1.1 ∈ Icc (-1 : ℝ) (1 + δ) := by
        have h1 : -2 < q.1.1 := hq.1.1.1
        have h2 : q.1.1 < 2 := hq.1.1.2
        have h3 := P.eps_le_one i
        have h4 : P.eps i ≤ δ / 4 := (hP i).trans (min_le_right _ _)
        have h5 := mul_le_mul_of_nonneg_left h1.le he.le
        have h6 := mul_le_mul_of_nonneg_left h2.le he.le
        exact ⟨by linarith only [h3, h5], by linarith only [h4, h6, hδ]⟩
      have h1 := (hplateau (P.packet i) (P.D_ge i) l v j _ hκ hfront
        (by rw [hproj]; exact hj)).self_of_nhds
      rw [h1, one_mul]
    · have h1 : layerActualOutgoingPrimitive N Λ ((P.packet i).envelope l) (P.eps i) q = 0 :=
        layer_actual_outgoing_primitive_eq_zero_off_translated_support _ _ q.1.1 q.1.2 q.2
          (fun j hj ↦ hs ⟨j, hj⟩)
      rw [h1, mul_zero]
  · symm
    change (∑ k, radialCutoff (P.packet i).taper_pos (P.packet i).taper_lt
      ((P.atlas.point ⟨i, .inr c⟩ q.1.2 : Space) - ((P.packet i).centers k : Space)) *
        layerActualOutgoingPrimitive N Λ ((P.packet i).envelope k) (P.eps i) _) = 0
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h1 : radialCutoff (P.packet i).taper_pos (P.packet i).taper_lt
        ((P.atlas.point ⟨i, .inr c⟩ q.1.2 : Space) - ((P.packet i).centers k : Space)) = 0 := by
      apply radialCutoff_eq_zero
      rw [← dist_eq_norm, P.point_dist _ hy]
      exact (c.2.2.2 q.1.2 hy k).le
    exact mul_eq_zero_of_left h1 _

/-- Section 4.1: for envelopes with common bounds of their derivatives, the outgoing primitive
belongs to the class of the slices `|x| < 2` for a common range of `ε`. -/
theorem exists_outgoing_good (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) :
    ∃ η > 0, ∀ {ι : Type*} (P : SeedTaperPacketFamily ι N Λ aStar), (∀ i, P.eps i ≤ η) →
      (∀ i k j y, ‖iteratedFDeriv ℝ j ((P.packet i).envelope k) y‖ ≤ B j) →
        P.atlas.Good P.outgoing := by
  obtain ⟨η₁, hη₁, hpull⟩ := exists_outgoing_eq_pull (aStar := aStar) (by omega : 1 ≤ N) hΛ
  obtain ⟨η₂, hη₂, C, hC, hjets⟩ := exists_seedTaperOutgoing_jets hN hΛ B hB
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun {ι} P hP henv ↦ ⟨fun n ↦ ?_, _,
    hpull P fun i ↦ (hP i).trans (min_le_left _ _)⟩⟩
  have key (i : ι) (k : Fin (P.packet i).count) (q : Lift) (hq : q.1.1 ∈ Ioo (-2 : ℝ) 2) :=
    hjets ((P.packet i).envelope k) ((P.packet i).envelope_smooth k)
      ((P.packet i).envelope_range k) (henv i k) (P.eps i)
      ⟨P.eps_pos i, (hP i).trans (min_le_right _ _)⟩ q (Ioo_subset_Icc_self hq)
  refine ⟨⟨fun k ↦ ?_, fun k z hz t s ↦ ?_, fun k z hz s t ↦ ?_⟩,
    ∑ j ∈ Finset.range (n + 1), C j, Finset.sum_nonneg fun j _ ↦ hC j, 0, fun k q hq j hj ↦ ?_⟩
  · obtain ⟨i, l | c⟩ := k
    · exact fun q hq ↦ (key i l q hq.1.1).1.contDiffWithinAt
    · exact contDiffOn_const
  · obtain ⟨i, l | c⟩ := k
    · have h1 := (key i l (z, (s, t)) hz.1).2.2 (1, 0)
      simp only [Prod.mk_add_mk, add_zero, Int.cast_one, one_mul, Int.cast_zero, zero_mul] at h1
      exact h1
    · rfl
  · obtain ⟨i, l | c⟩ := k
    · have h1 := (key i l (z, (s, t)) hz.1).2.2 (0, 1)
      simp only [Prod.mk_add_mk, add_zero, Int.cast_one, one_mul, Int.cast_zero, zero_mul] at h1
      exact h1
    · rfl
  · rw [pow_zero, mul_one]
    obtain ⟨i, l | c⟩ := k
    · exact ((key i l q hq.1.1).2.1 j).trans (Finset.single_le_sum (f := C) (fun k _ ↦ hC k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    · change ‖iteratedFDeriv ℝ j (fun _ : Lift ↦ (0 : ℝ)) q‖ ≤ _
      rw [iteratedFDeriv_fun_zero]
      exact norm_zero.trans_le (Finset.sum_nonneg fun j _ ↦ hC j)

end SeedTaperPacketFamily

end NLW
