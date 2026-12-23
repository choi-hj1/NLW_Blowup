module

public import NLW.Acoustic.VanishCloseLowActualSlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The low limits over the position measure of the basic extraction

Lemma 8.11. The basic extraction gives the slow limits of the fields `⟨ξ⟩ ŵ`. For the actual members
the fast limits of the two signed fields exist along a subsequence and reconstruct the position
measure which belongs to these slow limits. No limit of the position component is assumed.

* `exists_nonempty_vanishCloseLowFast_of_bracket`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The position measure enters `VanishCloseLowFast` only by the tests of the low window. -/
theorem VanishCloseLowFast.exists_change_position {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {p : ℕ}
    {P g : ℝ → ℝ} {hP : Continuous P} {hg : Continuous g} {δ c N : ℝ} {ν ν' : Measure Ray}
    (F : VanishCloseLowFast L p hP hg δ c N ν)
    (h : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} → ∫ x, f x ∂ν' = ∫ x, f x ∂ν) :
    ∃ F' : VanishCloseLowFast L p hP hg δ c N ν', F'.η = F.η :=
  ⟨{  η := F.η
      finite := F.finite
      mem := F.mem
      orthogonal := F.orthogonal
      gram := fun f hf hfc hfs ↦
        (congrArg (fun a : ℝ ↦ (a : ℂ)) (h f hf hfc hfs)).trans (F.gram f hf hfc hfs)
      evolution := F.evolution }, rfl⟩

/-- (8.17), Lemma 8.11 and (7.1), for the field `low` of `GraphJoinPlateauLowCopyFaceData`. For
exponents above a numerical bound, for the actual members, and for a measure `μ` of the slow limits
of the fields `⟨ξ⟩ ŵ` in the frozen metric, the fast-angle limits of the two signed fields exist
along a subsequence. They reconstruct every measure `ν` on the ray states which has on the low
window the integrals of `⟨d, B d⟩ μ`. -/
theorem exists_nonempty_vanishCloseLowFast_of_bracket :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {outer r κ D δ c C₁ Λ K₁ N : ℝ} {K : Set Space} {y₀ : Space} {χ χ₀ ζ σ : ℝ → ℝ}
        {ρ : Bool → ℝ × ℝ → ℂ} {u v : Bool → Bool → ℝ × ℝ → ℂ} {phase : ℕ → ℝ → WeylPhaseAmbient}
        {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space} {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ}
        {θ : ℕ → ℝ → Circle} {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ}
        {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ} (hO : 0 < outer) (L : GraphJoinPlateauLimitSymbols outer),
        IsCompact K → y₀ ∉ K → closedBall (0 : Space) (outer + 1) ⊆ K → 0 < κ → 0 ≤ δ →
        1 ≤ K₁ → 1 / 4 ≤ K₁ * √(min 1 κ) → VanishCloseLowActualCutoffProfile K₁ (2 * K₁) χ₀ →
        (∀ a, χ₀ a ∈ Icc (0 : ℝ) 1) → VanishCloseLowActualCutoff p hPc hgc χ ζ Λ →
        VanishCloseLowActualRowCutoff p hPc hgc χ σ ρ →
        VanishCloseLowActualDriftCutoff p hPc hgc χ c δ u v →
        VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w →
        (∀ θ ∈ torusPhaseSet, ∀ y v, 2 * κ * ‖v‖ ^ 2 ≤ ⟪v, L.b (0, (θ, y)) v⟫_ℝ) →
        classTwoThreshold ≤ 2 * Real.pi * N →
        let H := fun k ↦ carrierScale (h k) δ
        ∀ {μ : Measure (Carrier outer)}, IsFiniteMeasure μ →
        (∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q → Tendsto (vanishCloseLowSlowPairing hO
          (vanishCloseLowFrozenMetric L) phase H (fun k ↦ rowsBracketField (w k)) q) atTop
            (𝓝 (∫ x : Carrier outer, q x ∂μ))) →
        ∀ {ν : Measure Ray}, (∀ f : Ray → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          ∫ x, f x ∂ν = ∫ x : Carrier outer, vanishCloseLowTest f x * ⟪x.val.2.2.1,
            vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∂μ) →
        let Y := fun (j : Bool) (k : ℕ) ↦ vanishCloseLowTwoPi (vanishCloseLowActualSigned y₀
          (vanishCloseLowActualFrame p hPc hgc χ j) (A k) (H k) (Θ k)
          (vanishCloseLowActualU p P g χ₀ H Θ B c δ w k)
          (vanishCloseLowActualV p P g χ₀ H Θ B c δ w k))
        ∃ (τ : ℕ → ℕ) (_ : StrictMono τ) (μY : Fin 4 → Measure (Carrier outer))
          (F : VanishCloseGapFastExtraction hO (vanishCloseLowFrozenMetric L)
            (fun k ↦ phase (τ k)) (fun k ↦ H (τ k)) (fun k ↦ θ (τ k))
            (fun k ↦ Y true (τ k)) (fun k ↦ Y false (τ k)) μY)
          (F' : VanishCloseLowFast L p hPc hgc δ c N ν),
          ∀ j, F'.η j = vanishCloseLowLimitMeasure N (F.ν j) := by
  obtain ⟨p₀, hp₀, hmain⟩ := exists_nonempty_vanishCloseLowFast_of_members
  refine ⟨p₀, hp₀, ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc outer r κ D δ c C₁ Λ K₁ N K y₀ χ χ₀ ζ σ ρ u v
    phase A A' b b' h Θ θ B G W w hO L hK hy₀ hKo hκ hδ hK₁ hK₂ hχ hχb hC hR hu M hEll hN H μ hfin
    hμ ν hν Y
  obtain ⟨τ, position, hτ, hfin', hpos⟩ := M.exists_slow_limit hO hK hy₀ hκ hδ
  have M' := M.comp hτ.tendsto_atTop
  obtain ⟨k₀, μY, F, F', hF'⟩ := hmain hp hodd hP hg h₀ heven hanti hO L hK hy₀ hKo hκ hδ hK₁ hK₂ hχ
    hχb hC hR hu M' hEll hN hfin' one_pos (contDiff_const (c := ContinuousLinearMap.id ℝ Space))
    (fun q _ y v ↦ by
      change 1 * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
      rw [real_inner_self_eq_norm_sq, one_mul]) hpos
  obtain ⟨F'', hF''⟩ := F'.exists_change_position (ν' := ν) fun f hf hfc hfs ↦ (hν f hf hfc hfs).trans
    (M'.integral_slow_limit hO hK hy₀ hKo hκ hδ (by linarith only [hκ]) hEll
      (fun q hq ↦ (hμ q hq).comp hτ.tendsto_atTop) hpos hf hfc hfs).symm
  exact ⟨fun k ↦ τ (k + k₀), fun i j hij ↦ hτ (Nat.add_lt_add_right hij k₀), μY, F, F'',
    fun j ↦ (congrFun hF'' j).trans (hF' j)⟩

end NLW
