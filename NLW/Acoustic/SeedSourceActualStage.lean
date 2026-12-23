module

public import NLW.Acoustic.SeedSourceActualFinal
public import NLW.Acoustic.SeedStageBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The source of the seed problem with constants chosen before the number of stages

Section 3.5, Corollary 4.4 and Section 6.1. The histories of all lengths of `SeedStageHistories`
have a common bound of the gap. So the position `M₁` of the interior taper of the layer is chosen
before the accuracy of the source and before the number of stages. The traces are those of
`exists_seedStage_traces`, with their common bounds. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- Section 6.1 for the actual inward histories, in the order of the choices of the final
comparison, for an arbitrary layer `w` with `SeedSourceExpansion J` (such layers exist by
`exists_seedSourceExpansion`). The order is: `aStar` and `Λ₀`; `N`, `Λ ≥ Λ₀` and the packet constant
`d`; the histories `Y` of all lengths; the constant `c₀` of the graphs; the common bounds `Bs` of
the traces and the bound `D` of the gap; the order `k` of the wave coefficient and of the source and
the position `M₁ > (k + 4) D` of the interior taper; then the exponent `a` of the outer
representation, the exponent `N₀` of the localization and the accuracy `B`; then the number `m ≥ m₀`
of the stages `2 m - 2`, the range `ε < η`, the bounds `Bd` of the history, the class `W` of the
waves, the traces `T` and the constant `C₀`; then the layer, on an interval of length `M > m₀ D` and
with residual of order `J ≥ m₀` (`SeedSourceExpansion` contains `hi > 3`); then the threshold for
`ε`. The approximation with this layer satisfies `SeedSourceData` for every odd exponent of the
rounding interval. -/
theorem exists_seedSourceData_stage :
    ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ), Λ₀ ≤ Λ → ∀ d : ℝ, 1 ≤ d →
        ∃ (Y : SeedStageHistories (N := N) (Λ := Λ)
            ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ aStar d) (Be : ℕ → ℝ), (∀ j, 0 ≤ Be j) ∧
          0 < Y.lower ∧ ∀ c₀ : ℝ, ∃ (Bs : ℕ → ℝ) (D : ℝ), (∀ n, 0 ≤ Bs n) ∧ 0 < D ∧
          ∀ (k : ℕ) (M₁ : ℝ), ((k : ℝ) + 4) * D < M₁ → ∀ a N₀ B : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
            ∃ η₀ > (0 : ℝ), ∀ (η : ℝ) (hη : 0 < η), η ≤ η₀ →
              ((Y.level (2 * m - 2)).shrink η hη).HasTraces Be ∧
              ∃ (Bd : ℕ → ℕ → ℕ → ℕ → ℝ) (W : JoinedWaveClass N)
                (T : SeedTaperTraces ((Y.level (2 * m - 2)).shrink η hη).family.atlas) (C₀ : ℝ),
                (∀ n j b s, 0 ≤ Bd n j b s) ∧ 0 ≤ C₀ ∧
                T.inward = ((Y.level (2 * m - 2)).shrink η hη).potential ∧
                T.wave = ((Y.level (2 * m - 2)).shrink η hη).wave ∧
                T.outgoing = ((Y.level (2 * m - 2)).shrink η hη).family.outgoing ∧ T.shift = c₀ ∧
                ((Y.level (2 * m - 2)).shrink η hη).OuterExactQuietTraces T 0 ∧
                T.SeedInnerBounds Bs Y.lower ∧
                OuterChartStageBounds T
                  (outerChartPacketEnvelope ((Y.level (2 * m - 2)).shrink η hη).family)
                  ((Y.level (2 * m - 2)).shrink η hη).outerChartHeatTrace
                    ((Y.level (2 * m - 2)).shrink η hη).outerChartRest Bs Y.lower ∧
                (∀ k, ∀ q ∈ ((Y.level (2 * m - 2)).shrink η hη).family.atlas.dom k,
                  Y.lower ≤ T.gap k q ∧ T.gap k q ≤ D) ∧
                ∀ {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
                  (hs : T.Small M hi ε₀ hM hhi hε₀), (m₀ : ℝ) * D < M → ∀ {J : ℕ}, m₀ ≤ J →
                ∀ {w : {k // ((Y.level (2 * m - 2)).shrink η hη).family.atlas.eps
                    (((Y.level (2 * m - 2)).shrink η hη).family.atlas.base k) ≤ ε₀} → Lift → ℝ}
                  (hw : hs.SeedSourceExpansion J w), ∃ η₁ > (0 : ℝ),
                  ∀ u : ((Y.level (2 * m - 2)).shrink η hη).Index, u.eps < η₁ →
                    ((Y.level (2 * m - 2)).shrink η hη).SeedSourceData k a N₀ B Bd W M₁ C₀ u
                      (hs.seedSourceLayer hw.good M₁ u) := by
  obtain ⟨aStar, Λ₀, m₁, ha, ha₁, hΛ₀, h⟩ := exists_seedStage_traces
  refine ⟨aStar, Λ₀, ha, ha₁, hΛ₀, fun {N Λ} hN hΛ hΛN d hd ↦ ?_⟩
  obtain ⟨Y, Be, hBe, hlow, h⟩ := h hN hΛ hΛN d hd
  refine ⟨Y, Be, hBe, hlow, fun c₀ ↦ ?_⟩
  obtain ⟨Bs, hBs, h⟩ := h c₀
  have hD : 0 < max (Bs 0) 1 := lt_max_of_lt_right one_pos
  refine ⟨Bs, max (Bs 0) 1, hBs, hD, fun k M₁ hkM a N₀ B ↦ ?_⟩
  obtain ⟨E, hE⟩ := exists_seedSourceData_of_layer k a N₀ B
  refine ⟨max m₁ (max (E + 1) (inwardCoreResidualStage 0 E + 1)), fun m hm ↦ ?_⟩
  have hE₀ : E + 1 ≤ max m₁ (max (E + 1) (inwardCoreResidualStage 0 E + 1)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hm₂ : inwardCoreResidualStage 0 E + 1 ≤ m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hm₁ : E + 1 ≤ m := hE₀.trans hm
  obtain ⟨η₀, hη₀, h⟩ := h m ((le_max_left _ _).trans hm)
  refine ⟨η₀, hη₀, fun η hη hηη ↦ ?_⟩
  obtain ⟨htr, T, hT, hTw, hTo, hTs, hquiet, hinner, houter, hgap⟩ := h η hη hηη
  obtain ⟨Bd, W, hBd, hE⟩ := hE hN ((Y.level (2 * m - 2)).shrink η hη) (zero_lt_one.trans_le hd)
    htr.ell_pos (m := m) rfl hm₁ (by omega)
  obtain ⟨C₀, hC₀, hE⟩ := hE T hT
  have hup : ∀ k, ∀ q ∈ ((Y.level (2 * m - 2)).shrink η hη).family.atlas.dom k,
      T.gap k q ≤ max (Bs 0) 1 := fun k q hq ↦ (hgap k q hq).2.trans (le_max_left _ _)
  refine ⟨htr, Bd, W, T, C₀, hBd, hC₀, hT, hTw, hTo, hTs, hquiet, hinner, houter,
    fun k q hq ↦ ⟨(hgap k q hq).1, hup k q hq⟩, fun {M hi ε₀ hM hhi hε₀} hs hMD {J} hJ {w} hw ↦ ?_⟩
  have hM₁ : 0 < M₁ := lt_of_le_of_lt (by positivity) hkM
  refine hE hD hM₁ hup ((lt_div_iff₀ hD).2 hkM) hs ((lt_div_iff₀ hD).2 (lt_of_le_of_lt ?_ hMD))
    ((Nat.le_succ E).trans (hE₀.trans hJ)) hw
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ E).trans hE₀) hD.le

end NLW
