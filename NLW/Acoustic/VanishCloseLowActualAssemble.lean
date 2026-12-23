module

public import NLW.Acoustic.VanishCloseAssembleFaceBasic
public import NLW.Acoustic.VanishCloseLowActualLow
public import NLW.Acoustic.VanishCloseLowActualMembers
public import NLW.Acoustic.VanishClosePositiveBasic
public import NLW.Acoustic.VanishCloseSymbolsCompare
public import NLW.Acoustic.VanishCloseSymbolsLocal

import NLW.Acoustic.VanishCloseLowActualCurrentMembers
import NLW.Acoustic.VanishCloseLowActualDriftMatrix
import NLW.Acoustic.VanishCloseLowActualFrame
import NLW.Acoustic.VanishCloseLowActualMemberFields
import NLW.Acoustic.VanishCloseLowActualRow
import NLW.Acoustic.VanishCloseLowActualCurrentRow
import NLW.Acoustic.VanishCloseLowActualWeighted
import NLW.Acoustic.VanishCloseLowLimitFace
import NLW.Acoustic.VanishCloseLowPreMetricExtraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The low limits of the actual members for the measures of a basic extraction

(8.17), Lemma 8.11 and (7.1). For a sequence of actual members let `μ` be the slow limits, in a
smooth comparison metric, of the polarizations of the field `⟨ξ⟩ ŵ` and of the velocity cut off at
the frequencies `η / H`. The fast limits of the two signed fields reconstruct the position measure
`⟨d, B d⟩ μ 0` in the frozen metric, and on the window `b₀ < k < k_-` the difference of the two
copies is the current of the pair.

* `exists_lowActual_assemble`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Lemma 8.11. For exponents above a numerical bound, for actual members, and for the slow limits
`μ` in a smooth elliptic comparison metric of the basic pair with the cutoff level `η`, small with
respect to `b₀` and to the bound `D` of the metric: there are limits of the low system for the
position measure of the pair, and the difference of the two copies is the current of the pair on the
window `b₀ < k < k_-`. -/
theorem exists_lowActual_assemble :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {outer r κ κ' D δ c C₁ b₀ η N : ℝ} {K : Set Space} {y₀ : Space}
        {phase : ℕ → ℝ → WeylPhaseAmbient} {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space}
        {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {B : ℕ → Fin 3 → CT → ℝ}
        {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ} (hO : 0 < outer)
        (L : GraphJoinPlateauLimitSymbols (outer + 1)) {Bcomp : Metric₃},
        IsCompact K → y₀ ∉ K → closedBall (0 : Space) (outer + 1) ⊆ K → 0 < κ → 0 ≤ δ →
        (∀ θ ∈ torusPhaseSet, ∀ y v, 2 * κ * ‖v‖ ^ 2 ≤ ⟪v, L.b (0, (θ, y)) v⟫_ℝ) →
        0 < κ' → ContDiff ℝ ∞ Bcomp →
        (∀ q ∈ weylPhaseTorus, ∀ y v, κ' * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (q, y) v⟫_ℝ) →
        0 < b₀ → 0 < η → η ≤ 1 → η * (4 * Real.pi * √(1 + |D|)) ≤ b₀ →
        classTwoThreshold ≤ 2 * Real.pi * N →
        VanishCloseLowActualMembers (L.mono (le_add_of_nonneg_right zero_le_one) :
          GraphJoinPlateauLimitSymbols outer) outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w →
        ∀ {μ : Fin 4 → Measure (Carrier outer)}, (∀ j, IsFiniteMeasure (μ j)) →
        (∀ j : Fin 4, j ≠ 2 → ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
          Tendsto (vanishCloseLowSlowPairing hO Bcomp phase (fun k ↦ carrierScale (h k) δ)
            (fun k ↦ weylLpPolarization (rowsBracketField (w k))
              (vanishClosePositiveTransport η (carrierScale (h k) δ) (B k) (w k)) j) q) atTop
                (𝓝 (∫ x : Carrier outer, q x ∂μ j))) →
        ∃ F : VanishCloseLowFast (L.mono (le_add_of_nonneg_right zero_le_one) :
            GraphJoinPlateauLimitSymbols outer) p hPc hgc δ c N (vanishCloseFiniteMeasure outer
              ((assembleFacePosition L (μ 0)).map (vanishCloseRescale L Bcomp)) fun _ ↦ 1),
          ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            tsupport f ⊆ {x | b₀ < 2 * Real.pi * x 10 ∧ 2 * Real.pi * x 10 < classTwoThreshold} →
            let I := fun j ↦ ∫ x : Carrier outer, vanishCloseLowTest f x * √⟪x.val.2.2.1,
              vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ
                ∂(μ j).map (vanishCloseRescale L Bcomp)
            (I 3 - I 0 - I 1) / 2 = (∫ x, f x ∂vanishCloseLowCopies F.η true) -
              ∫ x, f x ∂vanishCloseLowCopies F.η false := by
  obtain ⟨p₁, hp₁, hlow⟩ := exists_nonempty_vanishCloseLowFast_of_bracket
  obtain ⟨p₂, -, hcutoff⟩ := exists_vanishCloseLowActualCutoff
  obtain ⟨p₃, -, hrow⟩ := exists_vanishCloseLowActualRowCutoff
  obtain ⟨p₄, -, hdrift⟩ := exists_vanishCloseLowActualDriftCutoff
  obtain ⟨p₅, -, hcurrent⟩ := exists_vanishCloseLowActualCurrentCutoff
  refine ⟨p₁ + (p₂ + (p₃ + (p₄ + p₅))), hp₁.trans (Nat.le_add_right _ _), ?_⟩
  intro p P g hp ho hP hg h₀ heven hanti hPc hgc outer r κ κ' D δ c C₁ b₀ η N K y₀ phase A A' b b' h Θ θ B
    G W w hO L Bcomp hK hy₀ hKo hκ hδ hEll hκ' hBc hEllc hb₀ hη hη₁ hηb hN M μ hfin hμ
  have hp₁' : p₁ ≤ p := by omega
  have hp₂' : 1 < p := (Nat.lt_of_lt_of_le one_lt_two hp₁).trans_le hp₁'
  obtain ⟨χ, ζ, Λ, -, hC⟩ := hcutoff (p := p) (by omega) ho hP hg h₀ heven hanti
  obtain ⟨σ, ρ, hR⟩ := hrow (p := p) (by omega) ho hP hg h₀ heven hanti hC
  obtain ⟨u, v, hu⟩ := hdrift (p := p) (by omega) ho hP hg h₀ heven hanti c δ hC
  obtain ⟨e, τ₀, hT⟩ := hcurrent (p := p) (by omega) ho hP hg h₀ heven hanti hC hR b₀ hb₀
  -- the cutoff of the displacements
  have hκ₁ : 0 < √(min 1 κ) := Real.sqrt_pos.2 (lt_min one_pos hκ)
  let K₁ := max 1 (1 / 4 / √(min 1 κ))
  have hK₁ : 1 ≤ K₁ := le_max_left _ _
  have hK₂ : 1 / 4 ≤ K₁ * √(min 1 κ) := (div_le_iff₀ hκ₁).1 (le_max_right _ _)
  obtain ⟨χ₀, hχ, hχb⟩ := exists_lowActual_cutoffProfile (one_pos.trans_le hK₁)
  -- the slow limits in the frozen metric
  have Q := M.displacements
  have hL₀ : L.p₀ = 0 := M.symbolic.frozen
  have hB₈ : ContDiff ℝ 8 (vanishCloseLowFrozenMetric L) :=
    contDiff_vanishCloseLowFrozenMetric M.symbolic.smooth
  have hell := vanishCloseLowFrozenMetric_elliptic hEll
  have hfacts (j : Fin 4) := M.basic_facts hK hp₂' ho hP hg h₀.ne' hanti hδ hη hη₁ j
  have hunit (j : Fin 4) (hj : j ≠ 2) := ae_unit_direction_and_faces_of_forward (ho := hO) (B := Bcomp)
    Q.scale_pos Q.tendsto_scale hδ (hfacts j).2.1 (hμ j hj)
  have hLb : ∀ q ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) (outer + 1),
      vanishCloseLowFrozenMetric L (q, y) = L.b (L.p₀, graphJoinChartPhase q, y) := fun q _ y _ ↦ by
    rw [hL₀, vanishCloseLowFrozenMetric]
  have hμ' (j : Fin 4) (hj : j ≠ 2) (q : WeylTestAmbient → ℝ) (hq : ContDiff ℝ ∞ q) :
      Tendsto (vanishCloseLowSlowPairing hO (vanishCloseLowFrozenMetric L) phase
        (fun k ↦ carrierScale (h k) δ) (fun k ↦ weylLpPolarization (rowsBracketField (w k))
          (vanishClosePositiveTransport η (carrierScale (h k) δ) (B k) (w k)) j) q) atTop
            (𝓝 (∫ x : Carrier outer, q x ∂(μ j).map (vanishCloseRescale L Bcomp))) := by
    rw [← map_lowPreCarrierMap_eq_vanishCloseRescale (B := vanishCloseLowFrozenMetric L) L hκ' hEllc hLb
      (hunit j hj).1]
    exact tendsto_vanishCloseLowPre_slow_change_metric (ho := hO) (hunit j hj).1
      (by positivity : 0 < 2 * κ) hκ' hB₈ (fun q y hy ↦ M.symbolic.exterior _ _ _ hy) hell hBc hEllc
      (fun k ↦ (M.scales.phase_smooth k).continuous.measurable) M.scales.phase_mem
      (fun k ↦ (M.scales.scale_smooth k).continuous.measurable)
      (fun k t ↦ (M.scales.scale_pos k t).le) (hfacts j).1 (hfacts j).2.2 (hμ j hj) hq
  have hfin' (j : Fin 4) : IsFiniteMeasure ((μ j).map (vanishCloseRescale L Bcomp)) :=
    Measure.isFiniteMeasure_map _ _
  obtain ⟨τ, hτ, μY, F, F', hF'⟩ := hlow hp₁' ho hP hg h₀ heven hanti hO
    (L.mono (le_add_of_nonneg_right zero_le_one) : GraphJoinPlateauLimitSymbols outer) hK hy₀ hKo hκ
    hδ hK₁ hK₂ hχ hχb hC hR hu M hEll hN (hfin' 0) (hμ' 0 (by decide))
    (ν := vanishCloseFiniteMeasure outer
      ((assembleFacePosition L (μ 0)).map (vanishCloseRescale L Bcomp)) fun _ ↦ 1)
    fun f hf _ hfs ↦ integral_lowActual_assemblePosition L hBc.continuous (hunit 0 (by decide)).1 hL₀
      (hunit 0 (by decide)).2 hf.continuous hfs
  refine ⟨F', fun f hf hfc hfs ↦ ?_⟩
  have hF'' : F'.η = fun j ↦ vanishCloseLowLimitMeasure N (F.ν j) := funext hF'
  rw [hF'']
  exact M.integral_current_eq hO hK hy₀ hKo hκ hδ hp₂' ho hP hg h₀.ne' hanti hK₁ hK₂ hχ hχb hC hR hT hb₀ hη
    hη₁ hηb (fun θ hθ y v ↦ (mul_le_mul_of_nonneg_right (by linarith only [hκ]) (sq_nonneg _)).trans
      (hEll θ hθ y v)) hN hμ' hτ.tendsto_atTop F hf hfc hfs

end NLW
