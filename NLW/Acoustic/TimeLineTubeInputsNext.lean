module

public import NLW.Acoustic.TimeLineTubeInputs

/-! # Further input reductions for the time-line right inverse

Section 5.4, (5.40) and Section 6.5, Theorem 3(ii). Continuing `NLW.Acoustic.TimeLineTubeInputs`,
this module:

1. proves positivity of the (5.40) constant `ρ * (32 * (k + s) / εB) * σ` from positivity of its
   factors;
2. establishes `L^2` membership for separable lifts `z ↦ χ z.2 * u z.1` on
   product measures `μ.prod ν`, packages the lift into `Lp ℝ 2 (μ.prod ν)`
   via `timeLineLiftLp`, proves the exact tensor-product `L^2` norm identity
   `‖timeLineLiftLp μ ν χ u‖ = ‖hu.toLp u‖ * ‖hχ.toLp χ‖`, and bounds the
   lift norm by `‖hu.toLp u‖` whenever `‖hχ.toLp χ‖ ≤ 1`;
3. restates `graphCarrierTimeLineRightInverse_of_tubeBasicB` with the positivity obligation on the
   (5.40) constant discharged and the lifted forcing condition expressed via `timeLineLiftLp`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section BasicBConst

/-- Positivity of the uniform (5.40) operator-norm bound constant `ρ * (32 * (k + s) / εB) * σ`. -/
theorem tubeBasicBConst_pos {εB k s ρ σ : ℝ}
    (hεB : 0 < εB) (hρ : 0 < ρ) (hσ : 0 < σ) (hks : 0 < k + s) :
    0 < ρ * (32 * (k + s) / εB) * σ := by
  positivity

end BasicBConst

section LiftLp

/-- `L^2` membership of a separable lift `z ↦ χ z.2 * u z.1` on `μ.prod ν`. -/
theorem memLp_acousticLift {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {u : X → ℝ} {χ : Y → ℝ}
    (hu : MemLp u 2 μ) (hχ : MemLp χ 2 ν) :
    MemLp (fun z : X × Y ↦ χ z.2 * u z.1) 2 (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun z : X × Y ↦ χ z.2 * u z.1) (μ.prod ν) :=
    (hχ.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
  rw [memLp_two_iff_integrable_sq hmeas]
  have hfun : (fun z : X × Y ↦ (χ z.2 * u z.1) ^ 2) =
      fun z : X × Y ↦ u z.1 ^ 2 * χ z.2 ^ 2 := by
    ext z
    ring
  rw [hfun]
  exact hu.integrable_sq.mul_prod hχ.integrable_sq

/-- The lifted forcing function packaged as an element of `Lp ℝ 2 (μ.prod ν)`,
with zero fallback when the `MemLp` condition does not hold. -/
noncomputable def timeLineLiftLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (χ : Y → ℝ) (u : X → ℝ) : Lp ℝ 2 (μ.prod ν) :=
  open Classical in
  if h : MemLp (fun z : X × Y ↦ χ z.2 * u z.1) 2 (μ.prod ν) then h.toLp _ else 0

/-- Almost-everywhere representative of `timeLineLiftLp` when both factors lie
in `L^2`. -/
theorem coeFn_timeLineLiftLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {u : X → ℝ} {χ : Y → ℝ} (hu : MemLp u 2 μ) (hχ : MemLp χ 2 ν) :
    (timeLineLiftLp μ ν χ u : X × Y → ℝ) =ᵐ[μ.prod ν] fun z ↦ χ z.2 * u z.1 := by
  have h : MemLp (fun z : X × Y ↦ χ z.2 * u z.1) 2 (μ.prod ν) :=
    memLp_acousticLift hu hχ
  simp only [timeLineLiftLp, h, ↓reduceDIte]
  exact h.coeFn_toLp

/-- Squared `L^2` norm factorization for `timeLineLiftLp`. -/
theorem norm_timeLineLiftLp_sq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {u : X → ℝ} {χ : Y → ℝ} (hu : MemLp u 2 μ) (hχ : MemLp χ 2 ν) :
    ‖timeLineLiftLp μ ν χ u‖ ^ 2 = (∫ x, u x ^ 2 ∂μ) * (∫ y, χ y ^ 2 ∂ν) := by
  have hcoe : (timeLineLiftLp μ ν χ u : X × Y → ℝ) =ᵐ[μ.prod ν]
      fun z ↦ χ z.2 * u z.1 := coeFn_timeLineLiftLp hu hχ
  have hnorm : ‖timeLineLiftLp μ ν χ u‖ ^ 2 =
      ∫ z, (timeLineLiftLp μ ν χ u z) ^ 2 ∂(μ.prod ν) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hcongr : (fun z : X × Y ↦ (timeLineLiftLp μ ν χ u z) ^ 2) =ᵐ[μ.prod ν]
      fun z ↦ u z.1 ^ 2 * χ z.2 ^ 2 := by
    filter_upwards [hcoe] with z hz
    rw [hz]
    ring
  rw [integral_congr_ae hcongr]
  exact integral_prod_mul (fun x ↦ u x ^ 2) (fun y ↦ χ y ^ 2)

/-- Exact `Lp` norm factorization of `timeLineLiftLp` when both factors lie
in `L^2`. -/
theorem norm_timeLineLiftLp_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {u : X → ℝ} {χ : Y → ℝ} (hu : MemLp u 2 μ) (hχ : MemLp χ 2 ν) :
    ‖timeLineLiftLp μ ν χ u‖ = ‖hu.toLp u‖ * ‖hχ.toLp χ‖ := by
  have hsq : ‖timeLineLiftLp μ ν χ u‖ ^ 2 = (‖hu.toLp u‖ * ‖hχ.toLp χ‖) ^ 2 := by
    rw [norm_timeLineLiftLp_sq hu hχ, mul_pow]
    have hu_sq : ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [hx]
    have hχ_sq : ‖hχ.toLp χ‖ ^ 2 = ∫ y, χ y ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      refine integral_congr_ae ?_
      filter_upwards [hχ.coeFn_toLp] with y hy
      rw [hy]
    rw [hu_sq, hχ_sq]
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- When `‖hχ.toLp χ‖ ≤ 1`, the `Lp` norm of `timeLineLiftLp μ ν χ u` is
bounded by `‖hu.toLp u‖`. -/
theorem norm_timeLineLiftLp_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {u : X → ℝ} {χ : Y → ℝ} (hu : MemLp u 2 μ) (hχ : MemLp χ 2 ν)
    (hχ1 : ‖hχ.toLp χ‖ ≤ 1) :
    ‖timeLineLiftLp μ ν χ u‖ ≤ ‖hu.toLp u‖ := by
  rw [norm_timeLineLiftLp_eq hu hχ]
  exact mul_le_of_le_one_right (norm_nonneg _) hχ1

end LiftLp

section TimeLine

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
local notation "Q" => TubeJetIndex (Fin 4)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

/-- Section 6.5, Theorem 3(ii), at order 40. Restates
`graphCarrierTimeLineRightInverse_of_tubeBasicB` with:

- positivity of `ρ * (32 * (k + s) / εB) * σ` discharged from `0 < εB`,
  `0 < ρ`, `0 < σ`, and `0 < k + s`;
- the `L^2` lifted forcing condition expressed via `timeLineLiftLp`,
  discharging the `a.e.` identity whenever `Fs (AcousticMultiIndex.zero 40)`
  and `χ` lie in `L^2` on their respective factor measures. -/
theorem graphCarrierTimeLineRightInverse_of_tubeBasicB_lift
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
            MemLp χ 2 ν ∧
            rhs f = timeLineLiftLp μ₀ ν χ (Fs (AcousticMultiIndex.zero 40)) ∧
            ‖read‖ * (ρ * (32 * (k + s) / εB) * σ) * ‖f‖ ≤ C * ‖Fs‖) :
    GraphCarrierTimeLineRightInverse α R profile := by
  refine graphCarrierTimeLineRightInverse_of_tubeBasicB
    (ι := ι) (E := E) (S := S) (H := H) (Cb := Cb)
    hv hirr he hδ hγ hε hC hεB hk hsB hρ.le
    (tubeBasicBConst_pos hεB hρ hσ hks) ?_
  intro B Ω δ hδ' γ hγ' ψ hψ hclose
  obtain ⟨a₀, ha₀, hcont, hdiff, hbound, hchart⟩ := hSetup δ hδ' γ hγ' ψ hψ hclose
  refine ⟨a₀, ha₀, hcont, hdiff, hbound, ?_⟩
  intro F hF n r χ hr hi hχ hc hs hn
  obtain ⟨G, P, D, read, test, rhs, f, l, hl, hD, hP, hB, hd, ht, heq,
    hFsLp, hχLp, hfEq, hbudget⟩ := hchart F hF n r χ hr hi hχ hc hs hn
  have hSfin : SFinite (timeLineChartMeasure v e r) := by
    have : IsLocallyFiniteMeasure (timeLineChartMeasure v e r) := by
      have : IsLocallyFiniteMeasure
          (ENNReal.ofReal |planarDet v e| • (volume : Measure ℝ)) :=
        (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
      dsimp only [timeLineChartMeasure]
      infer_instance
    infer_instance
  refine ⟨G, P, D, read, test, rhs, f, l, hl, hD, hP, hB, hd, ht, heq, ?_, hbudget⟩
  rw [hfEq]
  exact coeFn_timeLineLiftLp hFsLp hχLp

end TimeLine

end NLW
