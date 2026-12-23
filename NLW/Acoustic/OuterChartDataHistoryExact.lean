module

public import NLW.Acoustic.OuterChartDataHistoryScale
public import NLW.Acoustic.SeedTaperActual

/-! # The matching data of the actual inward histories

Section 4.1, the choice of `c₀`, and Section 4.3. Traces with the inward potential of an actual
history (Proposition 3.9) and the outgoing primitive of its packets are linked at `κ = 1` to the
outgoing profiles on all charts of the packet atlas (`outerChart_seedLink`), if the constant `c₀` of
the graphs satisfies `OuterChartShiftLE`. Every `c₀` below a number which depends on the history
only satisfies it.
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NLW

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The condition on the constant `c₀` of the graphs in `OuterChartInwardValue`. -/
@[expose] def OuterChartShiftLE (c₀ : ℝ) : Prop :=
  ∀ k, ∀ z : OuterChartPoint, z.1 ∈ Ioo (0 : ℝ) (13 / 8) →
    outerPrimitive (10 * N) (outerChartScale H.family.atlas k) (outerChartFlatSource N Λ
      (outerChartPacketEnvelope H.family k) (outerChartScale H.family.atlas k)) z + c₀ ≤ -2

/-- Section 4.1, the choice of `c₀`: every constant below a number which depends on the history only
satisfies the condition. -/
theorem exists_outerChartShiftLE (hNl : 2457600 ≤ N) :
    ∃ C, 0 ≤ C ∧ ∀ c₀ ≤ -2 - C, H.OuterChartShiftLE c₀ :=
  exists_outerChartShiftChoice H.family hNl hΛ H.outerChart_envelopes

/-- The condition on `c₀` passes to every smaller range of `ε`. -/
theorem OuterChartShiftLE.shrink {c₀ : ℝ} (h : H.OuterChartShiftLE c₀) {η : ℝ} (hη : 0 < η) :
    (H.shrink η hη).OuterChartShiftLE c₀ := by
  rintro ⟨u, c | e⟩ z hz
  · exact h ⟨u.embed (min_le_left _ _), .inl c⟩ z hz
  · exact h ⟨u.embed (min_le_left _ _), .inr e⟩ z hz

/-- The value of the inward potential of a history at `κ = 1` for a given constant `c₀`. -/
theorem outerChartInwardValue_of_shift {c₀ : ℝ} (h : H.OuterChartShiftLE c₀) :
    OuterChartInwardValue H.family H.potential c₀ H.outerChartMean H.outerChartHeatTrace
      H.outerChartRest where
  one k _ hz := H.outerChart_potential_one k hz
  rest_bounded := H.outerChartRest_bounded
  rest_turn k _ hz j := H.outerChartRest_turn k hz j
  turn k _ hq j := H.outerChart_potential_turn k hq j
  heat_trace := H.outerChart_heat
  shift_le := h

/-- The link at `κ = 1` between traces with the inward potential of a history and the outgoing
profiles. -/
theorem outerChart_seedLink {T : SeedTaperTraces H.family.atlas} (hin : T.inward = H.potential)
    (hout : T.outgoing = H.family.outgoing) (hshift : H.OuterChartShiftLE T.shift)
    (hNl : 2457600 ≤ N) : OuterChartSeedLink T N Λ (outerChartPacketEnvelope H.family)
      H.outerChartMean H.outerChartHeatTrace H.outerChartRest := by
  have h := H.outerChartInwardValue_of_shift hshift
  rw [← hin] at h
  exact h.seedLink hout hNl hΛ H.outerChart_envelopes

end SeedTaperHistory

end NLW
