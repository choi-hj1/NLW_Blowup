module

public import NLW.Acoustic.TimeLineTubeInputsFurther

/-! # Lift-norm budget reductions for the time-line right inverse

(5.40) and Theorem 3(ii). Continuing `NLW.Acoustic.TimeLineTubeInputsFurther`, this module:

1. combines the cutoff lift-norm bound `norm_timeLineLiftLp_le_of_timeLineChartCutoff`
   with a source bound `‖f‖ ≤ M * ‖rhs f‖` and a zeroth-order component bound
   `‖hu.toLp u‖ ≤ Fnorm` to factor the chartwise budget
   `‖read‖ * K * ‖f‖ ≤ C * Fnorm` into the uniform operator-norm budget
   `‖read‖ * K * M ≤ C`;
2. provides the unit-factor specialization `M = 1` when `‖f‖ ≤ ‖rhs f‖`;
3. restates `graphCarrierTimeLineRightInverse_of_tubeBasicB_lift_cutoff` with the
   chartwise forcing-norm budget discharged in favor of the uniform operator-norm
   budget, the source bound on `rhs f`, and the zeroth-order jet-norm bound.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section LiftBudget

/-- A source bound `‖f‖ ≤ M * ‖timeLineLiftLp μ₀ (timeLineChartMeasure v e r) χ u‖`
reduces via the cutoff lift-norm bound to `‖f‖ ≤ M * ‖hu.toLp u‖`. -/
theorem norm_le_mul_of_timeLineLiftLp
    {X S : Type*} [MeasurableSpace X] {μ₀ : Measure X} [SFinite μ₀]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    {v e : ℝ × ℝ} {r : ℝ} {u : X → ℝ} {χ : ℝ → ℝ}
    {rhs : S →L[ℝ] Lp ℝ 2 (μ₀.prod (timeLineChartMeasure v e r))}
    {f : S} {M : ℝ} (hM : 0 ≤ M)
    (hu : MemLp u 2 μ₀) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hn : eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1)
    (hfEq : rhs f = timeLineLiftLp μ₀ (timeLineChartMeasure v e r) χ u)
    (hfLe : ‖f‖ ≤ M * ‖rhs f‖) :
    ‖f‖ ≤ M * ‖hu.toLp u‖ := by
  calc ‖f‖ ≤ M * ‖rhs f‖ := hfLe
    _ = M * ‖timeLineLiftLp μ₀ (timeLineChartMeasure v e r) χ u‖ := by rw [hfEq]
    _ ≤ M * ‖hu.toLp u‖ :=
        mul_le_mul_of_nonneg_left
          (norm_timeLineLiftLp_le_of_timeLineChartCutoff hu hχ hc hn) hM

/-- Factors the chartwise time-line norm budget `‖read‖ * K * ‖f‖ ≤ C * Fnorm`
into the uniform operator-norm budget `‖read‖ * K * M ≤ C`, a source bound
`‖f‖ ≤ M * ‖rhs f‖`, and a component bound `‖hu.toLp u‖ ≤ Fnorm`. -/
theorem timeLineTubeBudget_of_lift_bound
    {X E S W : Type*} [MeasurableSpace X] {μ₀ : Measure X} [SFinite μ₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v e : ℝ × ℝ} {r : ℝ} {u : X → ℝ} {χ : ℝ → ℝ}
    {read : E →L[ℝ] W}
    {rhs : S →L[ℝ] Lp ℝ 2 (μ₀.prod (timeLineChartMeasure v e r))}
    {f : S} {K M C Fnorm : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hu : MemLp u 2 μ₀) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hn : eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1)
    (hfEq : rhs f = timeLineLiftLp μ₀ (timeLineChartMeasure v e r) χ u)
    (hfLe : ‖f‖ ≤ M * ‖rhs f‖)
    (huLe : ‖hu.toLp u‖ ≤ Fnorm)
    (hbudget : ‖read‖ * K * M ≤ C) :
    ‖read‖ * K * ‖f‖ ≤ C * Fnorm := by
  have hfnorm : ‖f‖ ≤ M * Fnorm :=
    (norm_le_mul_of_timeLineLiftLp hM hu hχ hc hn hfEq hfLe).trans
      (mul_le_mul_of_nonneg_left huLe hM)
  have hRK : 0 ≤ ‖read‖ * K := mul_nonneg (norm_nonneg read) hK
  have hFnonneg : 0 ≤ Fnorm := (norm_nonneg (hu.toLp u)).trans huLe
  calc ‖read‖ * K * ‖f‖
      ≤ ‖read‖ * K * (M * Fnorm) := mul_le_mul_of_nonneg_left hfnorm hRK
    _ = (‖read‖ * K * M) * Fnorm := by ring
    _ ≤ C * Fnorm := mul_le_mul_of_nonneg_right hbudget hFnonneg

/-- Unit-factor specialization of `timeLineTubeBudget_of_lift_bound` when
`‖f‖ ≤ ‖rhs f‖`. -/
theorem timeLineTubeBudget_of_lift_contraction
    {X E S W : Type*} [MeasurableSpace X] {μ₀ : Measure X} [SFinite μ₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v e : ℝ × ℝ} {r : ℝ} {u : X → ℝ} {χ : ℝ → ℝ}
    {read : E →L[ℝ] W}
    {rhs : S →L[ℝ] Lp ℝ 2 (μ₀.prod (timeLineChartMeasure v e r))}
    {f : S} {K C Fnorm : ℝ}
    (hK : 0 ≤ K)
    (hu : MemLp u 2 μ₀) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hn : eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1)
    (hfEq : rhs f = timeLineLiftLp μ₀ (timeLineChartMeasure v e r) χ u)
    (hfLe : ‖f‖ ≤ ‖rhs f‖)
    (huLe : ‖hu.toLp u‖ ≤ Fnorm)
    (hbudget : ‖read‖ * K ≤ C) :
    ‖read‖ * K * ‖f‖ ≤ C * Fnorm :=
  timeLineTubeBudget_of_lift_bound hK zero_le_one hu hχ hc hn hfEq
    (by simpa only [one_mul] using hfLe) huLe
    (by simpa only [mul_one] using hbudget)

end LiftBudget

section TimeLine

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
local notation "Q" => TubeJetIndex (Fin 4)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

/-- Theorem 3(ii), at order 40. Restates
`graphCarrierTimeLineRightInverse_of_tubeBasicB_lift_cutoff` with the chartwise forcing budget
`‖read‖ * (ρ * (32 * (k + s) / εB) * σ) * ‖f‖ ≤ C * ‖Fs‖` discharged via
`timeLineTubeBudget_of_lift_bound` from:

- a source bound `‖f‖ ≤ M * ‖rhs f‖` with `0 ≤ M`;
- the zeroth-order component bound `‖hFsLp.toLp (Fs (AcousticMultiIndex.zero 40))‖ ≤ ‖Fs‖`;
- the uniform operator-norm budget `‖read‖ * (ρ * (32 * (k + s) / εB) * σ) * M ≤ C`. -/
theorem graphCarrierTimeLineRightInverse_of_tubeBasicB_lift_budget
    {ι E S H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup H]
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α R : ℝ} {profile : ℝ → ST → ℝ}
    {δmax γmax ε C M εB k Cb s ρ σ : ℝ}
    (hδ : 0 < δmax) (hγ : 0 < γmax) (hε : 0 < ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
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
            ∃ (hFsLp : MemLp (Fs (AcousticMultiIndex.zero 40)) 2 μ₀),
              rhs f = timeLineLiftLp μ₀ ν χ (Fs (AcousticMultiIndex.zero 40)) ∧
              ‖f‖ ≤ M * ‖rhs f‖ ∧
              ‖hFsLp.toLp (Fs (AcousticMultiIndex.zero 40))‖ ≤ ‖Fs‖ ∧
              ‖read‖ * (ρ * (32 * (k + s) / εB) * σ) * M ≤ C) :
    GraphCarrierTimeLineRightInverse α R profile := by
  refine graphCarrierTimeLineRightInverse_of_tubeBasicB_lift_cutoff
    (ι := ι) (E := E) (S := S) (H := H) (Cb := Cb)
    hv hirr he hδ hγ hε hC hεB hk hsB hρ hσ hks ?_
  intro B Ω δ hδ' γ hγ' ψ hψ hclose
  obtain ⟨a₀, ha₀, hcont, hdiff, hbound, hchart⟩ := hSetup δ hδ' γ hγ' ψ hψ hclose
  refine ⟨a₀, ha₀, hcont, hdiff, hbound, ?_⟩
  intro F hF n r χ hr hi hχ hc hs hn
  obtain ⟨G, P, D, read, test, rhs, f, l, hl, hD, hP, hB, hd, ht, heq,
    hFsLp, hfEq, hfLe, huLe, hbudget⟩ := hchart F hF n r χ hr hi hχ hc hs hn
  have hK : 0 ≤ ρ * (32 * (k + s) / εB) * σ :=
    (tubeBasicBConst_pos hεB hρ hσ hks).le
  refine ⟨G, P, D, read, test, rhs, f, l, hl, hD, hP, hB, hd, ht, heq,
    hFsLp, hfEq, ?_⟩
  exact timeLineTubeBudget_of_lift_bound hK hM hFsLp hχ hc hn hfEq hfLe huLe hbudget

end TimeLine

end NLW
