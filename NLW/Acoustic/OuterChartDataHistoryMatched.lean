module

public import NLW.Acoustic.OuterChartDataHistoryExact
public import NLW.Acoustic.OuterChartDataHistoryResidual
public import NLW.Acoustic.OuterChartDataStageUniform
public import NLW.Acoustic.SeedStageBounds
import NLW.Angular.InwardCoreResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The exact outgoing solution for the actual inward histories

Sections 3.4 and 3.5, Proposition 3.9, (3.33), Section 4.2, (4.10) and Section 4.4, Proposition 4.6.
For the inward histories constructed in Sections 3.4 and 3.5, on the charts about the packets, the
exact solution of the flat equation is started on the section `s₀ = ε² R₀` from a transition layer
and exists up to `s = 3 / 2`, for large `R₀` and small `ε`, on the disks described in
`OuterChartLayerMatched`. The traces and the layer are arguments. The constant of the bounds and the
lower bound for `R₀` precede the length of the history. They depend on it only through the bounds
`OuterChartStageBounds` of the traces.
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NLW

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ}

/-- Section 4.4, Proposition 4.6, started from a given transition layer, for all inward histories
whose traces have given bounds `B` and `c`. The hypotheses on the parameters are `N ≥ 2457600`, `ℓ >
0`, `m ≥ 22` and `a > m + 4`. There is a number `K`, depending on the parameters, the orders and the
bounds, with the following property. Let `H` be a history of any length with the pointwise bounds
`OuterChartResidualBounds` near `κ = 1` for the accuracy `a`, and `T` traces with the inward
potential of `H`, the outgoing primitive of the packets, a constant `c₀` satisfying
`OuterChartShiftLE`, and the bounds `B` and `c`. Then for `R₀ = n + 2`, `n ≥ K`, and for every
transition layer over `T` for `R₀` with residual of order `J ≥ m + 2` there are exact outgoing
solutions which start from this layer, with constants at most `K`, on the charts about the packets,
for `ε` below a number depending on `H`, `T` and the layer. The outgoing potentials of these
solutions are those of one family of outgoing data, whose mean is `H.outerChartMean` up to a
correction of size `ε³`, in the sense of `OuterChartLayerMatchedInput`. -/
theorem exists_outerChart_matchedInput_of_bounds (hNl : 2457600 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar) {a : ℝ}
    {m : ℕ} (hm : 22 ≤ m) (ha : (m : ℝ) + 4 < a) (B : ℕ → ℝ) (c : ℝ) : ∃ K : ℕ,
      ∀ {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), H.OuterChartResidualBounds a →
      ∀ T : SeedTaperTraces H.family.atlas, T.inward = H.potential → T.outgoing = H.family.outgoing →
        H.OuterChartShiftLE T.shift → OuterChartStageBounds T (outerChartPacketEnvelope H.family)
          H.outerChartHeatTrace H.outerChartRest B c →
        ∀ n, K ≤ n → ∀ J, m + 2 ≤ J → ∀ D : OuterChartLayer T J n,
          OuterChartLayerMatchedInput N Λ (outerChartPacketEnvelope H.family) H.outerChartMean
            H.outerChartIndex H.outerChartRadiusOf (seedTaperEll N Λ aStar) m K D := by
  obtain ⟨K, hK⟩ := OuterChartStage.exists_layerMatchedInput hNl hΛ (seedTaperEll N Λ aStar) (J := m + 2)
    (q := m + 4) hm (by omega) (by omega) B c
  refine ⟨K, fun H hres T hin hout hshift hB n hn J hJ D ↦ ?_⟩
  have hsh : H.family.atlas.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ) := by
    push_cast
    rfl
  let A : OuterChartStage N Λ (seedTaperEll N Λ aStar) (m + 4) B c :=
    { ι := _
      K := _
      P := _
      S := H.family.atlas
      T := T
      lam := outerChartPacketEnvelope H.family
      mean := H.outerChartMean
      heat := H.outerChartHeatTrace
      rest := H.outerChartRest
      j := H.outerChartIndex
      r := H.outerChartRadiusOf
      link := H.outerChart_seedLink hin hout hshift hNl
      shear := hsh
      one_le := H.one_le_outerChartRadiusOf
      disk_eq := H.outerChart_disk_eq
      flat := H.outerChart_flatScale hℓ
      growth := H.outerChart_mean_growth.reindex H.outerChartIndex
      residual := H.outerChart_inwardResidual hℓ (by push_cast; exact ha) hres hin
      bounds := hB }
  exact (hK n hn A (D.lower hJ)).of_lower hJ

/-- The statement `exists_outerChart_matchedInput_of_bounds` without the outgoing data. -/
theorem exists_outerChart_matched_of_bounds (hNl : 2457600 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar) {a : ℝ}
    {m : ℕ} (hm : 22 ≤ m) (ha : (m : ℝ) + 4 < a) (B : ℕ → ℝ) (c : ℝ) : ∃ K : ℕ,
      ∀ {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), H.OuterChartResidualBounds a →
      ∀ T : SeedTaperTraces H.family.atlas, T.inward = H.potential → T.outgoing = H.family.outgoing →
        H.OuterChartShiftLE T.shift → OuterChartStageBounds T (outerChartPacketEnvelope H.family)
          H.outerChartHeatTrace H.outerChartRest B c →
        ∀ n, K ≤ n → ∀ J, m + 2 ≤ J → ∀ D : OuterChartLayer T J n,
          OuterChartLayerMatched N Λ (outerChartPacketEnvelope H.family) H.outerChartIndex
            H.outerChartRadiusOf (seedTaperEll N Λ aStar) m K D := by
  obtain ⟨K, hK⟩ := exists_outerChart_matchedInput_of_bounds (hN := hN) (hΛ := hΛ) (d := d) hNl hℓ hm ha B c
  exact ⟨K, fun H h₁ T h₂ h₃ h₄ h₅ n hn J hJ D ↦ (hK H h₁ T h₂ h₃ h₄ h₅ n hn J hJ D).matched⟩

/-- Section 4.4, Proposition 4.6, for the actual inward histories. The order of the choices is:
`aStar` and `Λ₀`; the order `m ≥ 22` of the control and a number `M₀`; `N`, `Λ ≥ Λ₀` and the packet
constant `d`; the histories `E` of all lengths, with common packets and first coefficients, the
bounds `Be` of the envelopes and a number `C`; the constant `c₀ ≤ -2 - C` of the graphs; the bounds
`B` of the traces and the number `K`; and only then the length `2 M - 2` of the history with `M ≥
M₀`, the range `ε < η` and the transition layer. For each such history there are traces `T` with the
inward potential, the scaled inward velocity and the outgoing primitive of the history and the
constant `c₀`. They satisfy the bounds `B`, they are linked at `κ = 1` to the outgoing profiles, and
for `R₀ = n + 2`, `n ≥ K`, and every transition layer over `T` for `R₀` with residual of order `J ≥
m + 2` there are exact outgoing solutions which start from this layer, with constants at most `K`.
The length and the right end of the layer and its relative velocity are part of the layer. The
outgoing potentials of the solutions are those of one family of outgoing data, in the sense of
`OuterChartLayerMatchedInput`; `OuterChartLayerMatchedInput.matched` gives the statement without
these data. The statement is uniform over the charts about the packets and the pairs of an `ε`,
below a number depending on the history and on the layer, and an odd exponent in the rounding
window. -/
theorem exists_outerChart_history_matched :
    ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧ ∀ m ≥ 22, ∃ M₀ : ℕ,
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ), Λ₀ ≤ Λ → ∀ d : ℝ, 1 ≤ d →
        ∃ (E : SeedStageHistories (N := N) (Λ := Λ)
            ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ aStar d) (Be : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
          0 < E.lower ∧ ∀ c₀ ≤ -2 - C, ∃ (B : ℕ → ℝ) (K : ℕ), ∀ M ≥ M₀, ∃ η₀ > (0 : ℝ),
            ∀ (η : ℝ) (hη : 0 < η), η ≤ η₀ → ((E.level (2 * M - 2)).shrink η hη).HasTraces Be ∧
              ∃ T : SeedTaperTraces ((E.level (2 * M - 2)).shrink η hη).family.atlas,
                T.inward = ((E.level (2 * M - 2)).shrink η hη).potential ∧
                T.wave = ((E.level (2 * M - 2)).shrink η hη).wave ∧
                T.outgoing = ((E.level (2 * M - 2)).shrink η hη).family.outgoing ∧ T.shift = c₀ ∧
                ((E.level (2 * M - 2)).shrink η hη).OuterExactQuietTraces T 0 ∧
                T.SeedInnerBounds B E.lower ∧
                OuterChartStageBounds T
                  (outerChartPacketEnvelope ((E.level (2 * M - 2)).shrink η hη).family)
                  ((E.level (2 * M - 2)).shrink η hη).outerChartHeatTrace
                    ((E.level (2 * M - 2)).shrink η hη).outerChartRest B E.lower ∧
                OuterChartSeedLink T N Λ
                  (outerChartPacketEnvelope ((E.level (2 * M - 2)).shrink η hη).family)
                  ((E.level (2 * M - 2)).shrink η hη).outerChartMean
                  ((E.level (2 * M - 2)).shrink η hη).outerChartHeatTrace
                    ((E.level (2 * M - 2)).shrink η hη).outerChartRest ∧
                ∀ n, K ≤ n → ∀ J, m + 2 ≤ J → ∀ D : OuterChartLayer T J n, OuterChartLayerMatchedInput N Λ
                  (outerChartPacketEnvelope ((E.level (2 * M - 2)).shrink η hη).family)
                  ((E.level (2 * M - 2)).shrink η hη).outerChartMean
                  ((E.level (2 * M - 2)).shrink η hη).outerChartIndex
                  ((E.level (2 * M - 2)).shrink η hη).outerChartRadiusOf (seedTaperEll N Λ aStar) m K D := by
  obtain ⟨aStar, Λ₀, m₀, ha, ha₁, hΛ₀, h⟩ := exists_seedStage_traces
  refine ⟨aStar, Λ₀, ha, ha₁, hΛ₀, fun m hm ↦ ?_⟩
  let a : ℝ := (m : ℝ) + 5
  refine ⟨max (max 1 m₀) (max (m + 6) (inwardCoreResidualStage 0 a)), fun {N Λ} hN hΛ hΛ' d hd ↦ ?_⟩
  obtain ⟨E, Be, -, hlow, h⟩ := h hN hΛ hΛ' d hd
  have hNl : 2457600 ≤ N := by omega
  have hℓ : 0 < seedTaperEll N Λ aStar := by
    have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.mpr (by omega)
    unfold seedTaperEll
    positivity
  obtain ⟨C, hC, hshift⟩ := E.toSeedTaperHistory.exists_outerChartShiftLE hNl
  refine ⟨E, Be, C, hC, hlow, fun c₀ hc ↦ ?_⟩
  obtain ⟨B, -, h⟩ := h c₀
  obtain ⟨K, hK⟩ := exists_outerChart_matchedInput_of_bounds (hN := by omega) (hΛ := hΛ) (d := d) hNl hℓ hm
    (a := a) (by change (m : ℝ) + 4 < (m : ℝ) + 5; linarith) B E.lower
  refine ⟨B, K, fun M hM ↦ ?_⟩
  have hM₁ : 1 ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM₂ : m₀ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM₃ : m + 6 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM₄ : inwardCoreResidualStage 0 a ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  obtain ⟨η₀, hη₀, htr⟩ := h M hM₂
  obtain ⟨η₁, hη₁, hres⟩ := (E.level (2 * M - 2)).exists_outerChartResidualBounds
    (zero_lt_one.trans_le hd) hℓ hM₁ rfl (a := a) (by
      have h₁ : ((m + 6 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hM₃
      push_cast at h₁
      change (m : ℝ) + 5 + 1 ≤ M
      linarith) (by omega)
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun η hη hηη ↦ ?_⟩
  obtain ⟨hBe, T, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := htr η hη (hηη.trans (min_le_left _ _))
  have hs : ((E.level (2 * M - 2)).shrink η hη).OuterChartShiftLE T.shift := by
    rw [h₄]
    exact (show (E.level (2 * M - 2)).OuterChartShiftLE c₀ from hshift c₀ hc).shrink _ hη
  exact ⟨hBe, T, h₁, h₂, h₃, h₄, h₅, h₆, h₇, SeedTaperHistory.outerChart_seedLink _ h₁ h₃ hs hNl,
    hK _ (hres η hη (hηη.trans (min_le_right _ _))) T h₁ h₃ hs h₇⟩

end NLW
