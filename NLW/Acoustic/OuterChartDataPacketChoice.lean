module

public import NLW.Acoustic.OuterChartDataPacketLink
public import NLW.Acoustic.OuterChartDataSeedControl

import NLW.Angular.FrameSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The packet charts and the choice of the constant of the graphs

Section 4.1: the constant `c₀` is chosen below `-2 - sup |Q^out|`, where the supremum is over all
charts, all slow positions, the angles and `0 < s < 13 / 8`. The bound for `Q^out` depends only on
the bounds of the envelopes, so the choice precedes `ε`. The charts around the packets are disks of
radius `5 D`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {K : Type*} {N Λ : ℕ} {ε : K → ℝ} {lam : K → ℝ × ℝ → ℝ}

/-- The outgoing primitive `Q^out(s)`, for `0 < s < 13 / 8`, is bounded uniformly over a
family of envelopes with uniform bounds and over the scales. -/
theorem exists_outerChartPrimitive_le (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hε : ∀ k, 0 < ε k ∧ ε k ≤ 1) (hl : OuterChartEnvelopes lam) : ∃ C, 0 ≤ C ∧
      ∀ k, ∀ z : OuterChartPoint, z.1 ∈ Ioo (0 : ℝ) (13 / 8) →
        |outerPrimitive (10 * N) (ε k) (outerChartFlatSource N Λ (lam k) (ε k)) z| ≤ C := by
  let Q := K × {a : ℝ // 0 < a ∧ a ≤ 1}
  have hB : OuterChartInputBounds (fun p : Q ↦ ε p.1) fun p ↦ outerChartBare (lam p.1) :=
    outerChartBare_bounds (fun p ↦ hε p.1)
      ⟨fun p ↦ hl.smooth p.1, fun p ↦ hl.range p.1, fun m ↦ (hl.jets m).imp fun _ hC p ↦ hC p.1⟩
  choose σ hσ using fun p : Q ↦ exists_isOuterChartClamp p.2.2.1 p.2.2.2
  obtain ⟨C, hC, hb⟩ := (hB.shape_bounded (n := 0) hN hΛ hσ).bound
  refine ⟨C, hC, fun k z hz ↦ ?_⟩
  let a := min (z.1 / 2) 1
  have ha : 0 < a ∧ a ≤ 1 := ⟨lt_min (half_pos hz.1) one_pos, min_le_right _ _⟩
  have ha₁ : a < z.1 := (min_le_left _ _).trans_lt (half_lt_self hz.1)
  let p : Q := (k, ⟨a, ha⟩)
  have h₁ := hb p z ⟨ha₁, hz.2⟩
  have h₂ : outerChartShape N Λ (ε k) (outerChartBare (lam k)) (σ p) z =
      outerPrimitive (10 * N) (ε k) (outerChartFlatSource N Λ (lam k) (ε k)) z := by
    refine outerChart_outerPrimitive_congr (hε k).1.ne' fun θ ↦ ?_
    unfold outerChartSource outerChartRadius outerChartFlatSource
    rw [(hσ p).eq z.1 ⟨ha₁.le, hz.2.le⟩]
  rwa [← h₂]

/-- Section 4.1, the choice of `c₀`. For the packet atlas every constant below a number which
depends only on the bounds of the envelopes satisfies the condition of `OuterChartInwardValue`. The
number is independent of the charts and the scales. -/
theorem exists_outerChartShiftChoice {ι : Type*} {aStar : ℝ}
    (P : SeedTaperPacketFamily ι N Λ aStar) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hE : OuterChartEnvelopes (outerChartPacketEnvelope P)) : ∃ C, 0 ≤ C ∧ ∀ c₀ ≤ -2 - C,
      ∀ k, ∀ z : OuterChartPoint, z.1 ∈ Ioo (0 : ℝ) (13 / 8) →
        outerPrimitive (10 * N) (outerChartScale P.atlas k) (outerChartFlatSource N Λ
          (outerChartPacketEnvelope P k) (outerChartScale P.atlas k)) z + c₀ ≤ -2 := by
  obtain ⟨C, hC, h⟩ := exists_outerChartPrimitive_le hN hΛ (outerChartScale_mem P.atlas) hE
  refine ⟨C, hC, fun c₀ hc k z hz ↦ ?_⟩
  linarith [(abs_le.mp (h k z hz)).2]

/-- The chart around a packet is the disk of radius `5 D`. -/
theorem outerChartPacket_disk {ι : Type*} {aStar : ℝ} (P : SeedTaperPacketFamily ι N Λ aStar)
    (i : ι) (k : Fin (P.packet i).count) :
    P.atlas.disk (⟨i, .inl k⟩ : P.ChartIndex) = outerChartDisk (5 * P.D i) := by
  have hD : 0 ≤ 5 * P.D i := by linarith [P.D_ge i]
  ext y
  change frameChartPlanarNorm y < 5 * P.D i ↔ y.1 ^ 2 + y.2 ^ 2 < (5 * P.D i) ^ 2
  rw [← frameChart_pair_norm_sq]
  exact (sq_lt_sq₀ (norm_nonneg _) hD).symm

end NLW
