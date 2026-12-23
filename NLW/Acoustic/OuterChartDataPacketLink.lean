module

public import NLW.Acoustic.OuterChartDataPacketPrimitive
public import NLW.Acoustic.OuterChartDataPackets
public import NLW.Acoustic.SeedTaperPacketTraces

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The link for the charts of a family of packets

Sections 4.1 and 4.3. For the packet atlas of the layer construction the outgoing primitive of the
traces is the time primitive of the outgoing velocity with the envelope of the chart. The link to
the outgoing profiles then follows from facts on the inward potential: its value at `κ = 1`, its
periodicity, the heat trace of its mean, and the choice of `c₀`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι : Type*} {N Λ : ℕ} {aStar : ℝ} (P : SeedTaperPacketFamily ι N Λ aStar)

/-- The envelope of a chart of the packet atlas. It vanishes on the empty charts. -/
@[expose] noncomputable def outerChartPacketEnvelope : P.ChartIndex → ℝ × ℝ → ℝ
  | ⟨i, .inl k⟩ => (P.packet i).envelope k
  | ⟨_, .inr _⟩ => fun _ ↦ 0

/-- The envelopes of all charts satisfy the uniform bounds, when the packets satisfy the derivative
bounds of Lemma 3.7 with common constants. -/
theorem outerChartPacketEnvelope_bounds {B C : ℕ → ℝ} (hC : ∀ m, 0 ≤ C m)
    (h : ∀ i, (P.packet i).OuterChartBounds B C) :
    OuterChartEnvelopes (outerChartPacketEnvelope P) := by
  refine ⟨fun k ↦ ?_, fun k y ↦ ?_, fun m ↦ ⟨C m, fun k y ↦ ?_⟩⟩
  · obtain ⟨i, k | c⟩ := k
    · exact (P.packet i).envelope_smooth k
    · exact contDiff_const
  · obtain ⟨i, k | c⟩ := k
    · exact (P.packet i).envelope_range k y
    · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨i, k | c⟩ := k
    · exact (h i).envelope k m y
    · change ‖iteratedFDeriv ℝ m (fun _ : ℝ × ℝ ↦ (0 : ℝ)) y‖ ≤ C m
      rw [iteratedFDeriv_fun_zero]
      exact norm_zero.le.trans (hC m)

/-- For `κ < 1` the outgoing primitive of the packet atlas is `∂_Ω⁻¹ q^out`. -/
theorem outerChartPacket_outgoing_eq (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hE : OuterChartEnvelopes (outerChartPacketEnvelope P)) (k : P.ChartIndex) {q : Lift}
    (hq : q ∈ P.atlas.dom k) (hx : q.1.1 < 0) : P.outgoing k q =
      outerPrimitive (10 * N) (outerChartScale P.atlas k) (outerChartFlatSource N Λ
        (outerChartPacketEnvelope P k) (outerChartScale P.atlas k))
          (-(outerChartScale P.atlas k * q.1.1), (q.1.2, q.2)) := by
  have hx₂ : -2 < q.1.1 := hq.1.1.1
  have h₁ := layerActualOutgoingPrimitive_eq_outerPrimitive hN hΛ (hE.smooth k) (hE.range k)
    (fun m ↦ (hE.jets m).imp fun _ hC ↦ hC k) (outerChartScale_mem P.atlas k) hx₂ hx q.1.2 q.2
  rw [← h₁]
  obtain ⟨i, k | c⟩ := k
  · rfl
  · change 0 = _
    unfold layerActualOutgoingPrimitive
    refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
    have h₂ : outgoingAngularPrimitive N Λ (outerChartPacketEnvelope P ⟨i, .inr c⟩) a
        (1 + outerChartScale P.atlas ⟨i, .inr c⟩ * q.1.1, q.1.2, outgoingAngularPhase N Λ
          (outerChartScale P.atlas ⟨i, .inr c⟩) a
            (1 + outerChartScale P.atlas ⟨i, .inr c⟩ * q.1.1) q.2) = 0 := by
      have hε := outerChartScale_mem P.atlas (⟨i, .inr c⟩ : P.ChartIndex)
      have hκ : 1 + outerChartScale P.atlas ⟨i, .inr c⟩ * q.1.1 ≤ 1 := by nlinarith [hε.1]
      unfold outgoingAngularPrimitive
      rw [outgoingIncidentPrimitive_eq_outerChart (outerChartAngular_pos hN hΛ a).1.ne' hκ
        (abs_outerChartAngular_slope_le hN hΛ hE a ⟨i, .inr c⟩ hκ _)]
      unfold outerChartPrimitiveProfile outerChartFoot incidentAmplitude outerChartPacketEnvelope
      simp
    rw [h₂, mul_zero]

/-- What the matching with the outgoing problem needs of an inward potential `G`, given
as a function of `((κ, y), θ)` in the charts of the packet atlas. The value at
`κ = 1` is `mean + ε² F₀^out + ε³ rest` with a bounded function `rest`; the potential and `rest`
are functions on the angle torus; the Laplacian of `mean` is `ε² heat` with a bounded
function `heat`; and `c₀ ≤ -2 - Q^out(s)` for `0 < s < 13 / 8`. All bounds are uniform over
the charts and the scales. -/
structure OuterChartInwardValue (P : SeedTaperPacketFamily ι N Λ aStar)
    (G : P.ChartIndex → Lift → ℝ) (c₀ : ℝ) (mean heat : P.ChartIndex → ℝ × ℝ → ℝ)
    (rest : P.ChartIndex → InwardTraceParameters → ℝ) : Prop where
  one : ∀ k, ∀ z ∈ outerChartSlab (P.atlas.disk k), G k ((1, z.1), z.2) = mean k z.1 +
    outerChartScale P.atlas k ^ 2 * outerChartPrimitiveSum N Λ (outerChartPacketEnvelope P k)
      (outerChartScale P.atlas k) 1 z + outerChartScale P.atlas k ^ 3 * rest k z
  rest_bounded : OuterChartSlabBounded P.atlas.disk rest
  rest_turn : ∀ k, ∀ z ∈ outerChartSlab (P.atlas.disk k), ∀ j,
    rest k (z + (outerChartTurn j).2) = rest k z
  turn : ∀ k, ∀ q ∈ P.atlas.dom k, ∀ j, G k
    ((1 + outerChartScale P.atlas k * q.1.1, q.1.2), q.2 + (outerChartTurn j).2.2) =
      G k ((1 + outerChartScale P.atlas k * q.1.1, q.1.2), q.2)
  heat_trace : OuterChartHeat (outerChartScale P.atlas) P.atlas.disk mean heat
  shift_le : ∀ k, ∀ z : OuterChartPoint, z.1 ∈ Ioo (0 : ℝ) (13 / 8) →
    outerPrimitive (10 * N) (outerChartScale P.atlas k) (outerChartFlatSource N Λ
      (outerChartPacketEnvelope P k) (outerChartScale P.atlas k)) z + c₀ ≤ -2

variable {P}

/-- The link between the traces of the layer construction and the outgoing profiles,
for traces on the packet atlas with the outgoing primitive of the atlas. -/
theorem OuterChartInwardValue.seedLink {T : SeedTaperTraces P.atlas}
    {mean heat : P.ChartIndex → ℝ × ℝ → ℝ} {rest : P.ChartIndex → InwardTraceParameters → ℝ}
    (h : OuterChartInwardValue P T.inward T.shift mean heat rest) (hT : T.outgoing = P.outgoing)
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hE : OuterChartEnvelopes (outerChartPacketEnvelope P)) :
    OuterChartSeedLink T N Λ (outerChartPacketEnvelope P) mean heat rest where
  time := rfl
  envelopes := hE
  outgoing_eq k q hq hx := by
    rw [hT]
    exact outerChartPacket_outgoing_eq P hN hΛ hE k hq hx
  one := h.one
  rest_bounded := h.rest_bounded
  rest_turn := h.rest_turn
  inward_turn := h.turn
  heat_trace := h.heat_trace
  shift_le := h.shift_le

end NLW
