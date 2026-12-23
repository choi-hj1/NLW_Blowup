module

public import NLW.Acoustic.TimeLineTubeInputsNext

/-! # Cutoff `L^2` and lift-norm reductions for the time-line right inverse

(5.40) and Theorem 3(ii). Continuing `NLW.Acoustic.TimeLineTubeInputsNext`, this module:

1. proves that any smooth compactly supported transverse cutoff `χ` belongs to
   `L^2` on the chart measure `timeLineChartMeasure v e r`, and has `Lp` norm
   at most `1` there whenever its rescaled planar `L^2` norm is `1`;
2. proves the lift-norm bound
   `‖timeLineLiftLp μ₀ (timeLineChartMeasure v e r) χ u‖ ≤ ‖hu.toLp u‖`;
3. restates `graphCarrierTimeLineRightInverse_of_tubeBasicB_lift` with the
   `MemLp χ 2 ν` hypothesis discharged from the existing smoothness and
   compact-support hypotheses on `χ`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section CutoffLp

/-- A smooth compactly supported transverse cutoff belongs to `L^2` on the
chart measure `timeLineChartMeasure v e r`. -/
theorem memLp_timeLineChartCutoff {v e : ℝ × ℝ} {r : ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    MemLp χ 2 (timeLineChartMeasure v e r) := by
  have : IsLocallyFiniteMeasure (timeLineChartMeasure v e r) := by
    have : IsLocallyFiniteMeasure
        (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) :=
      (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
    dsimp only [timeLineChartMeasure]
    infer_instance
  rw [memLp_two_iff_integrable_sq hχ.continuous.aestronglyMeasurable]
  exact ((continuous_pow 2).comp hχ.continuous).integrable_of_hasCompactSupport
    (hc.comp_left (g := fun x : ℝ ↦ x ^ 2) (by norm_num))

/-- A smooth compactly supported transverse cutoff with unit `L^2` norm under
the rescaled planar measure `ENNReal.ofReal |planarDet v e| • volume` has `Lp`
norm at most `1` on `timeLineChartMeasure v e r`. -/
theorem norm_toLp_timeLineChartCutoff_le_one {v e : ℝ × ℝ} {r : ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hn : eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1) :
    ‖(memLp_timeLineChartCutoff (v := v) (e := e) (r := r) hχ hc).toLp χ‖ ≤ 1 := by
  rw [Lp.norm_toLp]
  have hle : timeLineChartMeasure v e r ≤
      ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ) := by
    dsimp only [timeLineChartMeasure]
    exact Measure.restrict_le_self
  calc (eLpNorm χ 2 (timeLineChartMeasure v e r)).toReal
      ≤ (eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume)).toReal :=
        ENNReal.toReal_mono (by rw [hn]; exact ENNReal.one_ne_top)
          (eLpNorm_mono_measure χ hle)
    _ = 1 := by rw [hn]; simp

/-- Lifting a function `u ∈ L^2(μ₀)` against a smooth compactly supported
transverse cutoff with unit rescaled planar `L^2` norm does not increase the
`L^2` norm on `μ₀.prod (timeLineChartMeasure v e r)`. -/
theorem norm_timeLineLiftLp_le_of_timeLineChartCutoff
    {X : Type*} [MeasurableSpace X] {μ₀ : Measure X} [SFinite μ₀]
    {v e : ℝ × ℝ} {r : ℝ} {u : X → ℝ} {χ : ℝ → ℝ}
    (hu : MemLp u 2 μ₀) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hn : eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1) :
    ‖timeLineLiftLp μ₀ (timeLineChartMeasure v e r) χ u‖ ≤ ‖hu.toLp u‖ := by
  have : SFinite (timeLineChartMeasure v e r) := by
    have : IsLocallyFiniteMeasure (timeLineChartMeasure v e r) := by
      have : IsLocallyFiniteMeasure
          (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) :=
        (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
      dsimp only [timeLineChartMeasure]
      infer_instance
    infer_instance
  exact norm_timeLineLiftLp_le hu (memLp_timeLineChartCutoff hχ hc)
    (norm_toLp_timeLineChartCutoff_le_one hχ hc hn)

end CutoffLp

section TimeLine

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
local notation "Q" => TubeJetIndex (Fin 4)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

/-- Theorem 3(ii), at order 40. Restates `graphCarrierTimeLineRightInverse_of_tubeBasicB_lift` with
the `MemLp χ 2 ν` hypothesis discharged from `ContDiff ℝ ∞ χ` and `HasCompactSupport χ` via
`memLp_timeLineChartCutoff`. -/
theorem graphCarrierTimeLineRightInverse_of_tubeBasicB_lift_cutoff
    {ι E S H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup H]
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α R : ℝ} {profile : ℝ → ST → ℝ}
    {δmax γmax ε C εB k Cb s ρ σ : ℝ}
    (hδ : 0 < δmax) (hγ : 0 < γmax) (hε : 0 < ε) (hC : 0 ≤ C)
    (hεB : 0 < εB) (hk : 0 ≤ k) (hsB : 0 ≤ s) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hks : 0 < k + s)
    (hSetup : let B := Metric.ball (0 : Space) R
      let Ω := (univ : Set ℝ) ×ˢ B
      ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ Ω →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (ψ - profile δ) Ω z‖ ≤ ε) →
      let a := graphTrialTimeLineCoefficient α δ γ ψ
      ∃ a₀ : Q → Tube → ℝ, (∀ q, Measurable (a₀ q)) ∧
        (∀ n : ℕ, ∀ q, ContinuousOn (a₀ q)
          ((Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall 0 R) ×ˢ univ)) ∧
        (∀ q, Continuous (fun z ↦ a q z - a₀ q (z, 0))) ∧
        (∀ q, MemLp (a q) ∞ (volume.restrict Ω)) ∧
        ∀ F : AcousticSegmentJet 40 univ B,
          (∀ (p q : AcousticMultiIndex 40) i, p.IsSuccessor q i → AcousticSegmentIBP Ω i (F p) (F q)) →
          ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
          InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
          ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
          eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
          let μ₀ := volume.restrict (I[n] ×ˢ B)
          let ν := timeLineChartMeasure v e r
          let μ := μ₀.prod ν
          let core : Set Tube := {z | |z.2| < r / 2}
          let a₁ := acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r a₀
            (fun q z ↦ a q z - a₀ q (z, 0))
          let b : Q → Lp ℝ ∞ μ := fun q ↦ timeLineCoreCoefficientLp μ core (a₁ q)
          let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
          ∃ (G : S →L[ℝ] E) (P : ι → E →L[ℝ] S) (D : Set S)
            (read : E →L[ℝ] AcousticWeakTubeJet 41 I[n] B ν)
            (test : ι → Lp ℝ 2 μ → AcousticWeakTubeJet 41 I[n] B ν →L[ℝ] ℝ)
            (rhs : S →L[ℝ] Lp ℝ 2 μ) (f : S) (l : Filter ι),
            l.NeBot ∧ Dense D ∧
            (∀ i, IsCompactOperator (P i)) ∧ TubeBasicB H G P D εB k Cb s ρ σ ∧
            (∀ g, IsAcousticDirichletTubeJet chart[r] (read (G g))) ∧
            (∀ y, Tendsto (fun i ↦ test i y) l
              (𝓝 ((innerSL ℝ y).comp (acousticWeakTubeOperator (by decide : 2 ≤ 41) b)))) ∧
            (∀ i y g, test i y (read (G g)) = ⟪y, rhs (g + P i (G g))⟫_ℝ) ∧
            MemLp (Fs (AcousticMultiIndex.zero 40)) 2 μ₀ ∧
            rhs f = timeLineLiftLp μ₀ ν χ (Fs (AcousticMultiIndex.zero 40)) ∧
            ‖read‖ * (ρ * (32 * (k + s) / εB) * σ) * ‖f‖ ≤ C * ‖Fs‖) :
    GraphCarrierTimeLineRightInverse α R profile := by
  refine graphCarrierTimeLineRightInverse_of_tubeBasicB_lift
    (ι := ι) (E := E) (S := S) (H := H) (Cb := Cb)
    hv hirr he hδ hγ hε hC hεB hk hsB hρ hσ hks ?_
  intro B Ω δ hδ' γ hγ' ψ hψ hclose
  obtain ⟨a₀, ha₀, hcont, hdiff, hbound, hchart⟩ := hSetup δ hδ' γ hγ' ψ hψ hclose
  refine ⟨a₀, ha₀, hcont, hdiff, hbound, ?_⟩
  intro F hF n r χ hr hi hχ hc hs hn
  obtain ⟨G, P, D, read, test, rhs, f, l, hl, hD, hP, hB, hd, ht, heq,
    hFsLp, hfEq, hbudget⟩ := hchart F hF n r χ hr hi hχ hc hs hn
  exact ⟨G, P, D, read, test, rhs, f, l, hl, hD, hP, hB, hd, ht, heq,
    hFsLp, memLp_timeLineChartCutoff hχ hc, hfEq, hbudget⟩

end TimeLine

end NLW
