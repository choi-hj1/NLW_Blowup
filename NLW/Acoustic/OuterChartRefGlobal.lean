module

public import NLW.Acoustic.OuterChartRefPacket
public import NLW.Acoustic.OuterChartRefPrimitive
import NLW.Angular.LayerSphericalOutgoingPrimitive
import NLW.Angular.FrameSupport
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The clock primitive of the packets in the chart about one packet

Sections 4.1 and 4.3. Over the disk of radius `5 D` about the center of a packet the primitive
`Q^out` of all packets on the sphere is the Fourier primitive `∂_Ω⁻¹ q^out` of the envelope of this
packet, in the chart position and the translated angles, for all graph parameters `0 < s ≤ 3 / 2`.
-/

public section

open Set Filter
open scoped BigOperators ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ

variable {N Λ : ℕ} {aStar Q D d : ℝ}

/-- The envelopes of a packet construction have bounded derivatives. -/
theorem outerChartRef_envelope_jets (P : InwardPacketData N Λ aStar Q D d) (l : Fin P.count) (m : ℕ) :
    ∃ C, ∀ y, ‖iteratedFDeriv ℝ m (P.envelope l) y‖ ≤ C :=
  ((P.envelope_smooth l).continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    ((P.envelope_compact l).iteratedFDeriv m)

/-- A direction whose chord to the center is at most `5 D / Q` is on the hemisphere of the chart. -/
theorem outerChartRef_mem_hemisphere (P : InwardPacketData N Λ aStar Q D d) (l : Fin P.count) {y : UnitSphere}
    (hy : Q * ‖(y : Space) - P.centers l‖ ≤ 5 * D) :
    Q • (y : Space) ∈ frameChartHemisphere (P.centers l) Q := by
  have hQ : 0 < Q := zero_lt_one.trans_le P.radius_ge_one
  apply mem_frameChartHemisphere_of_dist_lt hQ (P.centers l) (sphereDilation hQ y)
  change dist (Q • (y : Space)) (Q • (P.centers l : Space)) < Q
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hQ.le]
  have hD := P.chart_pos
  linarith only [hy, P.chart_inside, hD]

/-- Over the disk about one packet the tapers of the other packets vanish. -/
private theorem other_taper (P : InwardPacketData N Λ aStar Q D d) {k l : Fin P.count} (hkl : k ≠ l)
    {y : UnitSphere} (hy : Q * ‖(y : Space) - P.centers l‖ ≤ 5 * D) :
    radialCutoff P.taper_pos P.taper_lt ((y : Space) - (P.centers k : Space)) = 0 := by
  have hQ : 0 < Q := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by linarith only [P.chart_pos]
  apply radialCutoff_eq_zero
  have h₁ : ‖(y : Space) - P.centers l‖ ≤ 5 * (D / Q) := by
    rw [← mul_div_assoc, le_div_iff₀ hQ, mul_comm]
    exact hy
  have h₂ := P.geometry.outer_separated hkl
  change 20 * (D / Q) ≤ dist (P.centers k : Space) (P.centers l : Space) at h₂
  have h₃ := dist_triangle_left (P.centers k : Space) (P.centers l : Space) (y : Space)
  rw [dist_eq_norm (y : Space), dist_eq_norm (y : Space)] at h₃
  have h₄ : 0 < D / Q := div_pos hD hQ
  rw [mul_div_assoc]
  linarith only [h₁, h₂, h₃, h₄]

/-- Sections 4.1 and 4.3: over the disk of radius `5 D` about the center of the packet `l`, the
clock primitive of all packets is the Fourier primitive of the packet `l` in its chart, for `0 < s ≤
3 / 2`. -/
theorem outerChartRef_globalPrimitive (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (P : InwardPacketData N Λ aStar Q D d)
    (hD : 20 ≤ D) {ε η : ℝ} (hε : 0 < ε ∧ ε ≤ 1) (hη : 0 < η) (l : Fin P.count) {y : UnitSphere}
    (hy : Q * ‖(y : Space) - P.centers l‖ ≤ 5 * D) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (3 / 2)) (θ : Angles) :
    let z := frameProjection (P.centers l) (Q • (y : Space))
    outerGlobalPrimitive P ε η hη (s, (θ, (y : Space))) = outerPrimitive (10 * N) ε
      (outerChartFlatSource N Λ (P.envelope l) ε)
        (s, (z, (2 * Real.pi) • θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • z)) := by
  intro z
  have hN₁ : 1 ≤ N := by omega
  obtain ⟨δ, hδ, hplateau⟩ := exists_layer_outgoing_chord_plateau hN₁ (by omega : 0 < Λ)
  rw [outerGlobalPrimitive_eq P hη hε.1.ne' ⟨hs.1.le, hs.2⟩,
    ← outerChartRef_layerPrimitive_graph hN hΛ (P.envelope_smooth l) (P.envelope_range l)
      (outerChartRef_envelope_jets P l) hε ⟨hs.1, by linarith only [hs.2]⟩]
  change (∑ k, radialCutoff P.taper_pos P.taper_lt ((y : Space) - (P.centers k : Space)) *
    layerActualOutgoingPrimitive N Λ (P.envelope k) ε ((-s / ε, frameProjection (P.centers k) (Q • (y : Space))),
      (2 * Real.pi) • θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • frameProjection (P.centers k) (Q • (y : Space)))) = _
  rw [Finset.sum_eq_single l (fun k _ hk ↦ by rw [other_taper P hk hy, zero_mul])
    (fun h ↦ (h (Finset.mem_univ l)).elim)]
  by_cases h : ∃ j : AngularIndex N, z - outgoingIncidentTranslation (angularTemporal N j)
      (angularWaveVector N Λ j) (1 + ε * (-s / ε)) ∈ tsupport (P.envelope l)
  · obtain ⟨j, hj⟩ := h
    have hκ : 1 + ε * (-s / ε) ∈ Icc (-1 : ℝ) (1 + δ) := by
      rw [mul_div_cancel₀ _ hε.1.ne']
      exact ⟨by linarith only [hs.2], by linarith only [hs.1, hδ]⟩
    rw [(hplateau P hD l y j _ hκ (outerChartRef_mem_hemisphere P l hy) hj).self_of_nhds, one_mul]
  · have h₁ := layer_actual_outgoing_primitive_eq_zero_off_translated_support (P.envelope l) ε (-s / ε) z
      ((2 * Real.pi) • θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • z) (fun j hj ↦ h ⟨j, hj⟩)
    change _ * layerActualOutgoingPrimitive N Λ (P.envelope l) ε ((-s / ε, z), _) = _
    rw [h₁, mul_zero]

end NLW
