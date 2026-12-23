module

public import NLW.Acoustic.GraphTrialJoinInputs
public import NLW.Acoustic.GraphTrialJoinResidualJets
public import NLW.Acoustic.GraphJoinReconstructionOrder

import NLW.Acoustic.GraphTrialEvaluatedJets
import NLW.Acoustic.GraphTrialUncutBounds
import Mathlib.Tactic.Ring

/-! # Joint realization of the graph trial and the reconstruction schedule

The normalized recursion fixes the graph and wave coefficients before the scale
is chosen. The reconstruction budget and both trial thresholds are imposed at
that choice. The independent residual then controls the physical source on the
entire trial cylinder.
-/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set WithLp
open scoped ContDiff FourierTransform SchwartzMap ComplexConjugate Topology Matrix
  Matrix.Norms.Elementwise RealInnerProductSpace

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- The normalization has only one starting scale constraint once the graph and
residual thresholds have been intersected. The clock scale decreases onwards. -/
theorem sourceScheduleScale_le_initial {h δ t₀ a : ℝ}
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) (ha : t₀ ≤ a) :
    sourceScheduleScale h δ a ≤ sourceScheduleScale h δ t₀ :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hδ))) hh

private theorem physical_source_jets
    {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]
    {p : ℕ} (hp : 1 < p) (rate : E) {h δ t₀ b : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (graph : RegularGraphTrial h δ t₀) (hscale : sourceScheduleScale h δ t₀ ≤ min 1 b)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {Pwave : W → ℝ} {wave : ℕ → W → ℝ}
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hfBd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ j ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ j (trialGraphCoefficient base corr i) y‖ ≤ C)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ j ≤ 200, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ j (wave i) y‖ ≤ C)
    (hP : ContDiff ℝ ∞ graph.P) (hangle : ∀ q, Pwave (Q q) = graph.P q.1.2)
    {B J : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j) (hJ : ∀ j, 0 ≤ J j) :
    let H := sourceScheduleScale h δ
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let profile := graphTrialSmoothedProfile Q Pwave wave
    let residual := graphTrialIndependentResidual p rate h δ Ψ profile
    (graph.ψ = fun q : ST ↦ Ψ ((q.1 • rate, acousticScale h δ q.1), q)) →
    graph.V = profile ∘ graphTrialClock rate h δ →
    (∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r,
      ContDiffAt ℝ ∞ profile (graphTrialClock rate h δ z)) →
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
      ContDiffOn ℝ ∞ (fun y ↦ residual ((η, s, θ), (a, y))) (ball 0 graph.r)) →
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ, ∀ j ≤ 100,
      ∀ x ∈ ball (0 : Space) graph.r,
        ‖iteratedFDeriv ℝ j (fun y ↦ residual ((η, s, θ), (a, y))) x‖ ≤ B j * s ^ (201 : ℕ)) →
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ, ∀ j : ℕ,
      ∀ x ∈ ball (0 : Space) graph.r,
        ‖iteratedFDeriv ℝ j (fun y ↦ residual ((η, s, θ), (a, y))) x‖ ≤ J j * s ^ (-(j : ℝ) / 2)) →
    let source := graphCorrectionTrialSource p graph.ψ h δ graph.V
    (∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r,
      source z = -(H z.1 ^ 2)⁻¹ * (physicalGraphSigma p graph.ψ z ^ (1 / 2 : ℝ) *
        residual (graphTrialClock rate h δ z))) ∧
    ∃ C D : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ (∀ j, 0 ≤ D j) ∧
      (∀ a > t₀, ∀ j ≤ 100, ∀ x ∈ ball (0 : Space) graph.r,
        ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ C j * H a ^ (199 : ℕ)) ∧
      ∀ a > t₀, ∀ j : ℕ, ∀ x ∈ ball (0 : Space) graph.r,
        ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ D j * H a ^ (-2 - (j : ℝ) / 2) := by
  intro H Ψ profile residual hψ hV hProfile hEsmooth hEsmall hEjets source
  have hpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hle (a : ℝ) (ha : t₀ < a) : H a ≤ min 1 b :=
    (sourceScheduleScale_le_initial hh.le hδ.le ha.le).trans hscale
  have hH₁ (a : ℝ) (ha : t₀ < a) : H a ≤ 1 := (hle a ha).trans (min_le_left _ _)
  have hHb (a : ℝ) (ha : t₀ < a) : H a ∈ Ioc (0 : ℝ) b :=
    ⟨hpos a, (hle a ha).trans (min_le_right _ _)⟩
  have hsource (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :
      source z = -(H z.1 ^ 2)⁻¹ * (physicalGraphSigma p graph.ψ z ^ (1 / 2 : ℝ) *
        residual (graphTrialClock rate h δ z)) := by
    change graphCorrectionTrialSource p graph.ψ h δ graph.V z = _
    rw [hV]
    exact graphCorrectionTrialSource_eq_independentResidual hp rate hh Ψ
      (isOpen_Ioi.prod isOpen_ball) hψ graph.phase_smooth
      (fun q hq ↦ (pow_pos graph.gap_pos 2).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap q hq)))
      (fun q hq ↦ graph.min_slope_pos.trans_le (graph.slope_bounds q hq).1) hProfile hz
  refine ⟨hsource, ?_⟩
  obtain ⟨_, hfixed, hgrowing⟩ :=
    graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH₁ L hf hfBd
  rw [← hψ] at hfixed hgrowing
  obtain ⟨MP, hPbound⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hP.continuous).exists_norm_le
  have hPabs (θ : ℝ) : |graph.P θ| ≤ MP := hPbound _ (mem_range_self θ)
  have hfast (a : ℝ) : acousticFastPhase h δ a = 1 / (δ * H a) :=
    acoustic_fast_phase_eq_inv_scale hδ.ne' a
  have htrial := graph_trial_evaluated_profile_jets (R := graph.r) rate hh hH₁ Q hangle
    ((abs_nonneg _).trans (hPabs 0)) hPabs hwave hwaveBd
  dsimp only at htrial
  have hVeq : graph.V = graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ := hV
  simp only [← hVeq, hfast] at htrial
  have hlow : GraphTrialSpatialJets graph graph.r (fun _ ↦ 1) 100 :=
    ⟨hfixed.1.spatial, hfixed.2.1, hfixed.2.2, htrial.1⟩
  have hall : GraphTrialSpatialJets graph graph.r (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ :=
    ⟨hgrowing.1.spatial, hgrowing.2.1, hgrowing.2.2, htrial.2.2.1⟩
  have hρ (a : ℝ) (ha : t₀ < a) : 1 ≤ H a ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hpos a) (hH₁ a ha) (by norm_num)
  have hσlow := graph_trial_sqrt_sigma_spatial_jets hp graph (fun _ _ ↦ le_rfl)
    graph.spacelike_gap graph.slope_bounds hlow
  have hσall := graph_trial_sqrt_sigma_spatial_jets hp graph hρ
    graph.spacelike_gap graph.slope_bounds hall
  obtain ⟨A₀, hA₀, hAlow⟩ := hσlow.bounds
  obtain ⟨A₁, hA₁, hAall⟩ := hσall.bounds
  let S (a : Ioi t₀) (y : Space) := physicalGraphSigma p graph.ψ (a, y) ^ (1 / 2 : ℝ)
  let F (a : Ioi t₀) (y : Space) := residual (graphTrialClock rate h δ (a, y))
  obtain ⟨C, D, hC, hD, hsmall, hjets⟩ := exists_spatial_trial_source_bounds
    (H := fun a : Ioi t₀ ↦ H a) (S := S) (E₀ := F) isOpen_ball (fun a ↦ hpos a)
    (fun a ↦ hσall.smooth a a.property)
    (fun a ↦ hEsmooth a a.property (H a) (hHb a a.property) (a.val • rate) (acousticFastPhase h δ a))
    hA₀ hB hA₁ hJ
    (fun a j hj x hx ↦ by
      simpa only [one_pow, mul_one] using hAlow j (WithTop.coe_le_coe.mpr hj) a a.property x hx)
    (fun a j hj x hx ↦ hEsmall a a.property (H a) (hHb a a.property)
      (a.val • rate) (acousticFastPhase h δ a) j hj x hx)
    (fun a j x hx ↦ by
      have he : (-1 / 2 : ℝ) * (j : ℝ) = -(j : ℝ) / 2 := by ring
      have hq := hAall j le_top a a.property x hx
      rwa [← Real.rpow_mul_natCast (hpos a).le, he] at hq)
    (fun a j x hx ↦ hEjets a a.property (H a) (hHb a a.property)
      (a.val • rate) (acousticFastPhase h δ a) j x hx)
  have hslice (a : Ioi t₀) (j : ℕ) (x : Space) (hx : x ∈ ball (0 : Space) graph.r) :
      iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x =
        iteratedFDeriv ℝ j (fun y ↦ -(H a ^ 2)⁻¹ * (S a y * F a y)) x := by
    have heq : (fun y ↦ source (a, y)) =ᶠ[𝓝 x]
        (fun y ↦ -(H a ^ 2)⁻¹ * (S a y * F a y)) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun y hy ↦ hsource (a, y) ⟨a.property, hy⟩
    exact (heq.iteratedFDeriv ℝ j).eq_of_nhds
  refine ⟨C, D, hC, hD, ?_, ?_⟩
  · intro a ha j hj x hx
    rw [hslice ⟨a, ha⟩ j x hx]
    exact hsmall ⟨a, ha⟩ j hj x hx
  · intro a ha j x hx
    rw [hslice ⟨a, ha⟩ j x hx]
    exact hjets ⟨a, ha⟩ j x hx

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "J[" a "]" => jointConjReflection (ν[a])
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 μ[a]

variable {G W : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The normalized graph and wave recursion realizes the full oscillator
reconstruction schedule. A single scale bound serves the regular trial and the
independent residual. The oscillator, charts, and extended coefficients are
fixed before the stage-zero budget selects the starting scale. The centered
residual fixes the jet constants at any positive normalization of the clock,
and a prescribed positive cap can also constrain the selected scale. -/
theorem exists_normalized_graph_trial_reconstruction_schedule :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      let volumeSpace : Measure Space := volume
      ∀ {p : ℕ}, Odd p → p₀ ≤ p →
    ∀ (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : W ≃L[ℝ] Wave)
    {L₁ L₂ δ a₀ r R ε w M : ℝ},
    0 < L₁ → 0 < L₂ → ∀ (hδ : 0 < δ),
    1 < r → r < R → 0 < ε → 0 < w →
    ∀ (base : Slow → ℝ),
    ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) base →
    (∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M) →
    let periods : Set Angles := {(L₁, 0), (0, L₂)}
    let ps := (fun a : Angles ↦ (a, (0 : Space))) '' periods
    let baseAt := fun η ↦ graphTrialBallSlowSlice rate η base
    (∀ η ∈ periods, Periodic base (η, 0)) →
    (∀ η y, y ∈ closedBall (0 : Space) R →
      0 < graphTrialSlope δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
      0 < graphTrialMassSq δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) = 0) →
    (∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets ps (trialWaveBallOrder n) b B →
      ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ TrialSlowJets ps (trialPhaseBallOrder (n - 1)) u K ∧
        ∀ η y, y ∈ closedBall (0 : Space) R →
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
            (((n - 1 : ℕ) : ℝ) * δ) (baseAt η)
            (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y)) →
    ∃ P v : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧ 0 < P 0 ∧ v 0 = 0 ∧
      ∃ (hP : ∀ θ, HasDerivAt P (v θ) θ),
      (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) ∧
      Function.Even P ∧ Antiperiodic P Real.pi ∧
      IsLeast {τ : ℝ | 0 < τ ∧ Periodic P τ} (2 * Real.pi) ∧
      ∃ (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ),
        corr 1 = 0 ∧ wave 0 = (fun x ↦ P x.1.2) ∧ wave 1 = 0 ∧
        let Bext := trialBallCoefficientExtension eG 2060 R base
        let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
        let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
        let L := graphTrialBallGraphChart eG
        let Q := graphTrialBallWaveChart eW
        let Pwave := P ∘ graphTrialBallFastAngle eW
        let Lg := L.comp (graphTrialSlowArgument rate)
        let Lv := graphTrialCenteredProfileArgument rate Q
        let Ψ := graphTrialIndependentSmoothedGraph L Bext Fext
        let profile := graphTrialSmoothedProfile Q Pwave Uext
        EqOn (Bext ∘ eG.symm) base (trialBallDomain Angles R) ∧
        (∀ i ∈ Finset.Icc 2 199, EqOn (Fext i ∘ eG.symm) (corr i) (trialBallDomain Angles R)) ∧
        (∀ i ∈ Finset.Icc 2 200, EqOn (Uext i ∘ eW.symm) (wave i) (trialBallDomain (Angles × ℝ) R)) ∧
        (∀ η ∈ periods, ∀ H > 0, Periodic (trialSmoothedGraph Bext Fext H) (eG.symm (η, 0))) ∧
        (∀ η ∈ insert (0, 2 * Real.pi) ((fun a : Angles ↦ (a, (0 : ℝ))) '' periods),
          ∀ H > 0, Periodic (trialSmoothedWave Pwave Uext H) (eW.symm (η, 0))) ∧
        (∀ (η : Angles) (a θ : ℝ) z, z ∈ Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) r →
          let cg := L (η, (a, 0))
          let cv := Q ((η, 0), (a, 0))
          let B := graphTrialCenteredBase Lg cg Bext
          let f := graphTrialCenteredGraphCoeffs Lg cg Fext
          let U := graphTrialCenteredWaveCoeffs Lv cv P Uext
          let T := graphTrialActualFormalData p δ B
          let v := trialProfileCoefficientOrbit Lv cv (fun H x ↦
            Pwave x + trialUnsmoothedSum (Finset.Icc 2 200) id Uext H x)
          graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ B q.1) (z, 0) = 0 ∧
          (∀ n ≤ 200, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ
            (trialGraphCoefficientOrbit Lg cg (trialGraphOrbitPolynomial Bext Fext)) v θ (z, H)) n = 0) ∧
          ∀ n, 2 ≤ n → n ≤ 200 →
            graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U n) +
              (T.angle (U 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
                T.lowerResidualCoeff p f U n)) = 0) ∧
        ∃ (t₀ h₀ bScale : ℝ), a₀ ≤ t₀ ∧ 0 ≤ t₀ ∧ 0 < h₀ ∧ 0 < bScale ∧ bScale ≤ 1 ∧
        let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
        let hV : Continuous V :=
          continuous_const.mul ((continuous_iff_continuousAt.mpr fun θ => (hP θ).continuousAt).pow _)
        let ηosc := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        let a := stripWidth (pulseExponent p) / ηosc
        ((p : ℝ) + 1) / Real.pi ≤ ηosc ∧ ηosc ≤ ((p : ℝ) + 3) / Real.pi ∧
        ContDiff ℝ ∞ V ∧ Function.Periodic V Real.pi ∧ 0 < a ∧
        (∃ Vℂ : ℂ → ℂ, DifferentiableOn ℂ Vℂ (horizontalStrip a) ∧
          (∀ θ : ℝ, Vℂ (θ : ℂ) = (V θ : ℂ)) ∧
          EqOn (fun z : ℂ => Vℂ (z + (Real.pi : ℂ))) Vℂ (horizontalStrip a) ∧
          ∀ ⦃R₀ : ℝ⦄ ⦃W : ℂ → ℂ⦄, DifferentiableOn ℂ W (horizontalStrip R₀) →
            (∀ᶠ θ : ℝ in 𝓝 0, W (θ : ℂ) = (V θ : ℂ)) → R₀ ≤ a) ∧
        ∃ (n widths : ℕ → ℝ) (Rband : ℕ → ℝ → ℝ → Mat) (cₚ Cₚ : ℝ),
          let I := fun j => Icc (n j - 4 * widths j) (n j + 4 * widths j)
          let multiplier := fun j => annularGapMultiplier (n j + 4 * widths j) (cₚ * widths j)
          let S := fun j k θ => annularGapForm (multiplier j) k (Rband j k θ)
          (0 < cₚ ∧ 0 < Cₚ ∧ StrictMono n ∧ n 0 ∈ Icc (2 / 3) 2 ∧
          Tendsto n atTop atTop ∧ Tendsto (fun j => n (j + 1) / n j) atTop (𝓝 1) ∧
          (∀ j, 2 / 3 ≤ n (j + 1) - n j ∧ n (j + 1) / n j ≤ M₀) ∧
          Pairwise (fun i j => Disjoint (I i) (I j))) ∧
          (∀ j,
            0 < widths j ∧ cₚ * Real.exp (-2 * a * n j) ≤ widths j ∧ widths j ≤ Cₚ / n j ∧
            I j ⊆ connectedComponentIn (hillInstabilitySet hV) (n j) ∧
            IsGreatest {J : Set ℝ | IsOpen J ∧ OrdConnected J ∧ n j ∈ J ∧
              J ⊆ hillInstabilitySet hV} (connectedComponentIn (hillInstabilitySet hV) (n j)) ∧
            (∀ θ, ContDiffOn ℝ ∞ (fun k => Rband j k θ) (Ioi 0)) ∧
            ∀ k ∈ I j,
              Function.Periodic (Rband j k) Real.pi ∧ (∀ θ, (Rband j k θ).IsSymm) ∧
              (∀ r : ℕ, ContDiff ℝ ∞ (fun θ =>
                iteratedDeriv r (fun q => Rband j q θ) k)) ∧
              ∀ (θ : ℝ) (x : Fin 2 → ℝ),
                let A := scaledHillGenerator k (V θ)
                cₚ * widths j * ‖toLp 2 x‖ ^ 2 ≤
                  x ⬝ᵥ ((deriv (Rband j k) θ + Aᵀ * Rband j k θ + Rband j k θ * A) *ᵥ x)) ∧
          (∀ m r : ℕ, ∃ D > (0 : ℝ), ∀ j k, k ∈ I j → ∀ θ,
            ‖iteratedDeriv m (fun t => iteratedDeriv r (fun q => Rband j q t) k) θ‖ ≤
              D * (1 + n j) ^ m) ∧
          (∀ j, 0 < n j - 4 * widths j ∧ 0 < multiplier j ∧
            (∀ θ, ContDiffOn ℝ ∞ (fun k => S j k θ) (Ioi 0)) ∧
            ∀ k ∈ I j,
              ContDiff ℝ ∞ (S j k) ∧ Function.Periodic (S j k) Real.pi ∧
              (∀ θ, (S j k θ).IsSymm) ∧
              (∀ (θ : ℝ) (x : Fin 2 → ℝ),
                let A₂ := annularHillGenerator k (V θ)
                2 * ‖toLp 2 x‖ ^ 2 ≤
                  x ⬝ᵥ ((deriv (S j k) θ + A₂ᵀ * S j k θ + S j k θ * A₂) *ᵥ x)) ∧
              let T := fun θ =>
                let A₂ := annularHillGenerator k (V θ)
                deriv (S j k) θ + A₂ᵀ * S j k θ + S j k θ * A₂ - 1
              ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef) ∧
          ∀ (Drec₀ η εwidth hCap : ℝ) (hη : 0 < η), 0 < εwidth → 0 < hCap →
            ∃ (h : ℝ) (hh : 0 < h) (hh₁ : h < 1), h < h₀ ∧ h < hCap ∧
              sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
              (levelReconstructionSum (fun _ ↦ Drec₀) 0) ^ 2 ≤ levelDelayLog h δ 0 ∧
              (∀ s > t₀, sourceScheduleScale h δ s ≤ 1) ∧
              ∃ graph : RegularGraphTrial h δ t₀,
                graph.r = r ∧ graph.ε = ε / 2 ∧ graph.wMin = w / 2 ∧
                graph.wMax = max w M + 1 ∧ graph.P = P ∧ graph.τ = 2 * Real.pi ∧
                graph.ψ = (fun q : ST ↦ Ψ ((q.1 • rate, acousticScale h δ q.1), q)) ∧
                graph.V = profile ∘ graphTrialClock rate h δ ∧
                let H := sourceScheduleScale h δ
                let E₀ := graphTrialIndependentResidual p rate h δ Ψ profile
                let source := graphCorrectionTrialSource p graph.ψ h δ graph.V
                (∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r,
                  source z = -(H z.1 ^ 2)⁻¹ * (physicalGraphSigma p graph.ψ z ^ (1 / 2 : ℝ) *
                    E₀ (graphTrialClock rate h δ z))) ∧
                (∃ C D : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ (∀ j, 0 ≤ D j) ∧
                  (∀ a > t₀, ∀ j ≤ 100, ∀ x ∈ ball (0 : Space) graph.r,
                    ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ C j * H a ^ (199 : ℕ)) ∧
                  ∀ a > t₀, ∀ j : ℕ, ∀ x ∈ ball (0 : Space) graph.r,
                    ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ D j * H a ^ (-2 - (j : ℝ) / 2)) ∧
                let g := graph.joinGeometry
                let inner := graph.joinPlateauTrial.restrictBall g.one_lt_r₀
                  (g.r₀_lt_r₁.le.trans graph.joinPlateauTrial_radius.ge)
                let χsrc := g.χ₀
                let residual := graphSourceExtend t₀ χsrc (graphCorrectionTrialSource p graph.ψ h δ graph.V)
                let coeff := fun l ↦ graphSourceExtend t₀ χsrc (graphPhysicalBinomial p graph.ψ graph.V l)
                let aCoeff := t₀ + 2 * η
                let T := Ioi aCoeff
                let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
                let hrR := graph.joinCoefficientRadius_lt
                let B := graphGlobalDrift t₀ η hr hrR graph.ψ
                let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
                let P₀ := fun s ↦ graph.P (1 / (δ * H s))
                let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀
                let V₀ := fun s ↦ (p : ℝ) * P₀ s ^ (p - 1)
                let b := graphTrialDensityRate p δ
                let χ := fun x : Space ↦ (graph.joinGeometry.χ₁ x).re
                let χout := fun x : Space ↦ (graph.joinGeometry.ψ x).re
                let dInf : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = j then 1 else 0
                let U := fun j (q : ST) ↦ JoinTemporalCoefficient.coefficient j (-b) B d (curry W) q.1 q.2
                let ext := fun j ↦ JoinTemporalCoefficient.exteriorConstant j (-b) 0 0 dInf 0
                let ext₂ := fun (i : I₂) s ↦ joinT2JetSlot (fun j ↦ ext j s) i
                let c₁ := fun (i : I₁) ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1))
                  (U (joinT1JetIndex i)) (ext (joinT1JetIndex i))
                let c₂ := fun (i : I₂) ↦ joinRealCycleDensity
                  (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)))
                  (fun q ↦ joinT2JetSlot (fun j ↦ U j q) i) (ext₂ i)
                let c := Sum.elim c₁ c₂
                let atom := fun i s ↦ ((joinTransportCoefficientScale i * ext (joinT1JetIndex i) s : ℝ) : ℂ)
                ∃ (C_b : ℝ) (σ : ℕ → ℕ) (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ) (εsrc : ℕ → ℝ),
                  (10 ≤ C_b ∧ StrictMono σ ∧ (∀ i, εsrc i ∈ Ioc (0 : ℝ) 1)) ∧
                  let K := n ∘ σ
                  let width := widths ∘ σ
                  let Sσ := S ∘ σ
                  (StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C_b < K 0 ∧
                  (∀ s, V₀ s = V (1 / (δ * H s))) ∧
                  (∀ i, 1 ≤ K i ∧ 2 * a * K i ≤ εwidth * K i ^ 16 ∧ 0 < width i) ∧
                  (∀ i, 10 ^ 5 * (p : ℝ) * C_b ^ 4 * K i < K (i + 1)) ∧
                  (∀ i j, i < j → C_b ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * C_b ^ 2 * K i ≤ K j)) ∧
                              (∀ i k, k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                                k ∈ Ioo (K i - 4 * width i) (K i + 4 * width i) ∧
                                ContDiff ℝ ∞ (Sσ i k) ∧ Function.Periodic (Sσ i k) Real.pi ∧
                                (∀ θ, (Sσ i k θ).IsSymm) ∧
                                (∀ (θ : ℝ) (x : Fin 2 → ℝ),
                                  let A₂ := annularHillGenerator k (V θ)
                                  2 * ‖toLp 2 x‖ ^ 2 ≤
                                    x ⬝ᵥ ((deriv (Sσ i k) θ + A₂ᵀ * Sσ i k θ + Sσ i k θ * A₂) *ᵥ x)) ∧
                                let T := fun θ =>
                                  let A₂ := annularHillGenerator k (V θ)
                                  deriv (Sσ i k) θ + A₂ᵀ * Sσ i k θ + Sσ i k θ * A₂ - 1
                                ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef) ∧
                              (∀ i s, aCoeff < s → ∀ x ξ : Space,
                                let H := sourceScheduleScale h δ s
                                let k := Real.sqrt (levelMetricSq (levelScheduleMetric d s x) (H • ξ))
                                k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                                H * japaneseBracket ξ ∈ Ioo (10 * K i / C_b) (C_b * K i / 10)) ∧
                ∃ (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hscale : ∀ s ∈ T, H s ∈ Ioc (0 : ℝ) 1),
                (∀ s x, backwardHalfDivergenceShift B (-b) (s, x) =
                  (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 + b) ∧
                (∀ s x, fderiv ℝ (backwardHalfDivergenceShift B (-b)) (s, x) (1, 0) =
                  (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (s, y) (1, 0)) i) x
                    (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2) ∧
                ∃ (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
                  (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice)
                  (Q : ℝ → TemporalCoefficientSlice)
                  (u₁ ud : TemporalT1Index → TemporalPhysicalCoefficient H T)
                  (u₂ : TemporalT2Index → TemporalPhysicalCoefficient H T)
                  (Dt Mt M N D₀ D₁ : ℝ) (C : ℕ → ℝ) (envelope : Space → ℝ) (εt : ℕ → ℝ),
                  (0 ≤ Dt ∧ 0 ≤ Mt ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
                  (∀ n, 0 ≤ C n) ∧ (∀ i, εt i ∈ Ioc (0 : ℝ) 1)) ∧
                  ((∀ s i, (P i s).physical = fun x ↦ (B (s, x) i : ℂ)) ∧
                  (∀ s i, (Pt i s).physical = fun x ↦ ((fderiv ℝ B (s, x) (1, 0)) i : ℂ)) ∧
                  (∀ s i j, (D i j s).physical = fun x ↦ (d j i (s, x) : ℂ)) ∧
                  (∀ s, (Q s).physical = fun x ↦ (W (s, x) : ℂ))) ∧
                  (∀ s ∈ T,
                    (∀ j, (temporalT1Coefficients (-b) (fun i ↦ P i s) j).physical = (u₁ j).value s) ∧
                    (∀ j, (temporalDtT1Coefficients (fun i ↦ Pt i s) j).physical = (ud j).value s) ∧
                    (∀ j, (temporalT2Coefficients (-b) (fun i ↦ P i s) (fun i ↦ Pt i s)
                      (fun i j ↦ D i j s) (Q s) j).physical = (u₂ j).value s)) ∧
                  (∀ (ν : Measure ℝ) (levels : ℝ → Finset ℕ),
                    (∀ᵐ s ∂ν, s ∈ T ∧ H s ≤ εt (levels s).card) →
                    (∀ j, ((u₁ j).toFourier (temporalT1Derivatives j).length).MomentBounds
                      ν H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
                    (∀ j, ((ud j).toFourier (temporalT1Derivatives j).length).MomentBounds
                      ν H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
                    (∀ j, ((u₂ j).toFourier (temporalT2Derivatives j).length).MomentBounds
                      ν H levels (temporalT2Derivatives j).length (C_b / 4) Dt Mt 1) ∧
                    ((TemporalPhysicalCoefficient.ofCutoff χ hχ hχc hscale).toFourier 0).MomentBounds
                      ν H levels 0 (C_b / 4) Dt Mt 1) ∧
                  (∀ a ≥ aCoeff, JoinWavePotentialBounds (tsupport χout) a D₀ D₁ (fun x ↦ (χout x : ℂ))
                    (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W (s, x) : ℂ))) ∧
                  (∀ j, ∀ᵐ s ∂volume.restrict T,
                    Integrable (fun z ↦ ‖z‖ * ‖c j (s, z)‖) ∧ (∫ z, ‖z‖ * ‖c j (s, z)‖) ≤ M) ∧
                  (∀ j n, ∀ᵐ s ∂volume.restrict T,
                    Integrable (fun z ↦ japaneseBracket z ^ n * ‖c j (s, z)‖) ∧
                    (∫ z, japaneseBracket z ^ n * ‖c j (s, z)‖) ≤ C n * H s ^ (-(((n + 5 : ℕ) : ℝ) / 2))) ∧
                  (∀ᵐ s ∂volume.restrict T, ∀ᵐ z ∂joinMainShiftMeasure,
                    ‖joinMainShiftCoefficient c₁ atom none (s, z)‖ +
                      (1 + japaneseBracket z / 2) *
                        ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ atom) (s, z)‖ ≤ envelope z) ∧
                  (∀ n ∈ ({2, 4} : Set ℕ),
                    Integrable (fun z ↦ envelope z * (2 * japaneseBracket z) ^ n) joinMainShiftMeasure ∧
                    (∫ z, envelope z * (2 * japaneseBracket z) ^ n ∂joinMainShiftMeasure) ≤ N) ∧

                  ∀ (k R₀ : ℕ) (c₀ : ℝ), 0 < c₀ →
                  ∀ (prescribed delayWitness delayFixedPoint εWitness : ℕ → ℝ) (aMomentWitness : ℝ),
                    (∀ i, 0 < εWitness i) →
                    ∃ (εcoef εbranch : ℕ → ℝ) (delayCoeff delayBranch : ℕ → ℝ)
                      (aMoment Ttemporal Ctemporal Dbranch Derror Cpot Creg : ℝ)
                      (Vprofile : ℝ → 𝓢(Space, ℂ)),
                      ((∀ i, εcoef i ∈ Ioc (0 : ℝ) 1 ∧ εcoef i ≤ εt i) ∧
                      (∀ i, εbranch i ∈ Ioc (0 : ℝ) 1) ∧
                      (∀ i, prescribed i ≤ delayCoeff i ∧ max (delayWitness i) (delayFixedPoint i) ≤ delayBranch i) ∧
                      max aCoeff 0 ≤ aMoment ∧ aMoment ≤ Ttemporal ∧
                      0 ≤ Ctemporal ∧ 0 ≤ Dbranch ∧ 0 ≤ Derror ∧ 0 ≤ Cpot ∧ 0 ≤ Creg) ∧
                      (Continuous Vprofile ∧
                        (∀ s x, backwardBesselPhysicalCoefficient 0 (Vprofile s) x = (W (s, x) : ℂ))) ∧
                      let Ccomm := joinUniformCommConstant g.ψ Dbranch Ctemporal
                      let Cweighted := joinUniformCommConstant g.ψ Derror Ctemporal
                      0 ≤ Ccomm ∧ 0 ≤ Cweighted ∧
                      let εcommon := fun i ↦ min (εcoef i) (εbranch i)
                      ∀ (Drec S hShift τ Msrc : ℕ → ℝ) (cSrc aRequested : ℝ),
                        1 ≤ Drec 0 → Drec 0 ≤ Drec₀ →
                        (∀ i, 1 ≤ S i) → (∀ i, 0 < hShift i) → (∀ i, 0 < τ i) →
                        ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
                          (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
                          (ht : ∀ i, 0 < t i),
                      (max aRequested 0 ≤ aₛ ∧ (∀ i, 4 < A i) ∧
                      StrictMono A ∧ Tendsto A atTop atTop ∧
                      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
                      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
                      (∀ i, max (delayCoeff i) (delayBranch i) < A i / 2) ∧
                      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
                        (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) <
                          levelDelayLog h δ (A i / 2)) ∧
                      (∀ i, S i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
                      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i))) ∧
                      (∀ i a, A i - Real.sqrt (A i) ≤ a →
                        K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
                        H a < hShift i ∧ H a < εsrc (i + 1) ∧ H a < εcommon (i + 1) ∧
                        S i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
                        S i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
                        |deriv (deriv (smoothLevel (100 * δ) (δ / 32) A t (i + 1))) a| < τ i ∧
                        (a ≤ A i → S i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
                          (10 ^ 6 : ℝ)⁻¹)) ∧
                      let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
                      let Δ := smoothStageIncrement A t δ
                      let N := delayedLevelCount A hs
                      (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
                        levelReconstructionSum Drec (N a) ≤ 1) ∧
                      (∀ a, aₛ ≤ a →
                        let i := N a
                        let n := 365 + i
                        (cSrc ^ (-(n : ℝ)) + cSrc ^ (4 - (n : ℝ))) * Msrc i *
                          H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
                      (∀ i a, A i - Real.sqrt (A i) ≤ a →
                        (width i)⁻¹ ≤ cₚ⁻¹ * H a ^ (-εwidth)) ∧
                      (∀ a, aₛ ≤ a → H a < εsrc (N a) ∧ H a < εcommon (N a)) ∧
                      (∀ a, 0 < N a → K (N a - 1) ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
                        H a < εsrc (N a) ∧ H a < εcommon (N a)) ∧
                      aMomentWitness < aₛ ∧
                      (∀ i, delayWitness i ≤ A i - Real.sqrt (A i)) ∧
                      (∀ i, delayFixedPoint i ≤ A i - Real.sqrt (A i)) ∧
                      Monotone (fun i ↦ A i - Real.sqrt (A i)) ∧
                      (∀ i a, levelEstimateStart A i ≤ a →
                        H a < min (hShift i) (εWitness (i + 1))) ∧
                      (∀ a, 0 < (levels a).card → H a < εWitness (levels a).card) ∧
                      (∀ a, aₛ ≤ a → H a < εWitness (levels a).card) ∧
                      (let shift := fun j s ↦ -b + deriv (smoothLevel (100 * δ) (δ / 32) A t j) s
                       (∀ s, shift 0 s = -b + 100 * δ) ∧
                       ∀ i, ContDiff ℝ 1 (shift (i + 1)) ∧
                         (∀ s, shift (i + 1) s ∈ Icc (-b + 100 * δ)
                           (-b + 100 * δ + (i + 1 : ℕ) * (δ / 32))) ∧
                         ∀ s ≥ A i - Real.sqrt (A i), |deriv (shift (i + 1)) s| < τ i) ∧
                      (∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0)) ∧
                      (∀ s, aₛ ≤ s → ∀ i ∈ levels s,
                        2 * a / εwidth ≤ K i ∧ 0 ≤ Δ i s ∧ Δ i s ≤ (δ / 32) * s ∧
                        Δ i s ≤ Real.log (H s)⁻¹ / 32 ∧ K i ≤ levelDelayLog h δ s ^ (1 / 16 : ℝ)) ∧

                      ∃ (aCommon : ℝ) (haCommon₀ : 0 ≤ aCommon)
                        (hLate : Real.log h / δ < aCommon) (hstart : t₀ ≤ aCommon),
                        (aₛ ≤ aCommon ∧ aCoeff ≤ aCommon ∧ aMoment ≤ aCommon ∧ Ttemporal ≤ aCommon) ∧
                        let hB := (graph.joinGeometry_metric_smooth hη).1
                        let hd := (graph.joinGeometry_metric_smooth hη).2
                        let hc := contDiff_backwardHalfDivergenceShift hB (-b)
                        let Ω := ball (0 : Space) graph.joinCoefficientRadius
                        (∀ a ≥ aCommon, ((p + 1 : ℕ) : ℝ) * H a ^ 2 ≤ 1 ∧
                          1 ≤ Real.log (H a)⁻¹) ∧
                        (∀ a ≥ aCommon, H a ≤ εcoef (levels a).card ∧ H a ≤ εbranch (levels a).card) ∧
                        (∀ a ≥ aCommon,
                            (∀ j, ((u₁ j).toFourier (temporalT1Derivatives j).length).MomentBounds
                              ν[a] H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
                            (∀ j, ((ud j).toFourier (temporalT1Derivatives j).length).MomentBounds
                              ν[a] H levels (temporalT1Derivatives j).length (C_b / 4) Dt Mt 1) ∧
                            (∀ j, ((u₂ j).toFourier (temporalT2Derivatives j).length).MomentBounds
                              ν[a] H levels (temporalT2Derivatives j).length (C_b / 4) Dt Mt 1) ∧
                            ((TemporalPhysicalCoefficient.ofCutoff χ hχ hχc hscale).toFourier 0).MomentBounds
                              ν[a] H levels 0 (C_b / 4) Dt Mt 1) ∧
                        (∀ a ≥ aCommon, ∀ s ∈ Ioi a, ∀ j,
                          H s ^ (-(((levels s).card : ℝ) / 32)) *
                            (∫ z in {z : Space | c₀ * (H s ^ 4)⁻¹ ≤ ‖z‖},
                              japaneseBracket z ^ k * ‖c j (s, z)‖ ∂volumeSpace) ≤ H s ^ R₀) ∧
                        (∀ a (ha : aCommon ≤ a),
                          ∃ src : RegularGraphSourceData p h δ C_b a levels K Δ
                              (inner.rebase (hstart.trans ha)),
                            src.residual = residual ∧ src.coeff = coeff ∧
                            src.R = graphSourceFourier residual ∧
                            src.c = (fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)) ∧
                            src.CR = CR ∧ src.Cc = Cc) ∧
                        ∀ a (ha : aCommon ≤ a),
                          show Prop from by
                            exact (
                              let f := smoothLevelLimit (100 * δ) (δ / 32) A t
                              let plus := sourcePlusWeight (sourceActiveLevels _ hs) K
                                (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s) H C_b
                              let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b
                              let weight := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C_b)
                              let U := backwardWaveWeight h δ (100 * δ) A t
                              let T := fun (j : ℕ) (u : ST → ℂ) (x : ST) ↦
                                (U 0 x.1 * (d4 (H x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹ ^ j)) • u x
                              let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b)
                                hs ht hh (le_of_lt hh₁) hδ (haCommon₀.trans ha)
                              let Vpot := fun z : ST ↦ W z + H z.1 ^ (-2 : ℤ) * V₀ z.1
                              let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
                              ∀ (S : E[a] →L[ℝ] E[a]), ‖S‖ ≤ 1 →
                              (∀ F, S (J[a] F) = J[a] (S F)) →
                              (∀ F, J[a] F = -F → S F = 0) →
                              let wF := fun (F : E[a]) z ↦ (minus z)⁻¹ • S F z
                              (∀ F (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
                                let l := fun z ↦ wF F z * conj (weightedLevelTestFourier (adjoint p) z)
                                let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
                                  conj (weightedLevelTestFourier (p : ST → ℝ) z)
                                Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
                                (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
                              let w := fun F ↦ jointSpatialSlice (wF F)
                              let q := fun F x ↦ temporalPDECutoff 0 g.χ₁ (w F x)
                              let localized := fun F ↦ (temporalPhysicalCutoffCoefficient g.χ₁).applyCutoff (wF F)
                              let decode := sourceDecode H f plus
                              let Ltest := backwardWaveEncodedRealLinear (h := h) (δ := δ) (a := a) (A := A) (t := t) (γ := 100 * δ) b hB hd hh hδ ht
                                (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
                              let Ztest := backwardWaveEncodedField (h := h) (δ := δ) (a := a) (A := A) (t := t) (γ := 100 * δ) hh hδ ht
                                (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
                              let DtTest := backwardWaveEncodedTimeDerivative (h := h) (δ := δ) (a := a) (A := A) (t := t) (γ := 100 * δ) hh hδ ht
                                (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
                              ∃ (u : E[a] → ℝ → Lp ℂ 2 volumeSpace) (V comm E₁ : E[a] → ST → ℂ)
                                (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a]))
                                (J P R : L[a] →L[ℝ] L[a]),
                                closure (range (fun w : backwardWaveTestSpace ↦ (Ltest w, (Ztest w, DtTest w)))) =
                                  (fun y ↦ G y).graph ∧
                                (∀ u : L[a], Q u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource g.ρ h δ (decode u))) ∧
                                let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
                                let Epot := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χout x : ℂ))
                                  (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W (s, x) : ℂ)) (z u)
                                (∀ F, Measurable (V F) ∧
                                  (∀ᵐ x ∂ν[a], q F x =ᵐ[volumeSpace] fun ξ ↦ localized F (x, ξ)) ∧
                                  (∀ᵐ x ∂ν[a], u F x =ᵐ[volumeSpace] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V F (x, ξ)) ∧
                                  (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
                                    (∫ x, deriv φ x • backwardBesselLower 2 (q F x)) = -(∫ x, φ x • u F x)) ∧
                                  MemLp (weight 0 (localized F)) 2 (sourceTailMeasure a) ∧ MemLp (weight 1 (V F)) 2 (sourceTailMeasure a) ∧
                                  lpNorm (weight 0 (localized F)) 2 (sourceTailMeasure a) + lpNorm (weight 1 (V F)) 2 (sourceTailMeasure a) ≤ Ctemporal * ‖F‖) ∧
                                (∀ F : E[a], Nonempty (TemporalBranchRepresentative a (localized F) (V F))) ∧
                                (∀ (F : E[a]) (φ : ℝ → ℝ),
                                  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
                                  (∫ x, deriv φ x • backwardBesselLower 2 (jointSpatialSlice (localized F) x)) =
                                    -(∫ x, φ x • jointSpatialSlice (temporalHnegTwoProfile (V F)) x)) ∧
                                (∀ F : E[a], J[a] F = F →
                                  let src := jointSpatialSlice (sourceHnegOneProfile (fun z ↦
                                    weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z))
                                  ∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
                                    tsupport p ⊆ Ioi a ×ˢ Ω →
                                    (∫ x in Ioi a, backwardBesselReconstruct 0 (w F x)
                                      (backwardTestWave_schwartzSlice hB hc hd hp hpc x)) =
                                    ∫ x in Ioi a, physicalHnegOneSlice (src x) (weightedPhysicalTestSlice p hp hpc x) -
                                      backwardBesselReconstruct (-2)
                                        (backwardBesselCoefficient (-2)
                                          ((0 : ℂ) + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) (Vprofile x)
                                          (backwardBesselLower 2 (w F x))) (weightedPhysicalTestSlice p hp hpc x)) ∧
                                  (∀ u, Measurable (comm u) ∧ comm u =ᵐ[sourceTailMeasure a]
                                    joinGraphLowError g.ψ g.ρ h δ (-b) B d (curry W) 0 0 dInf 0 (localized (enc u)) (V (enc u))) ∧
                                  (∀ u, Measurable (E₁ u) ∧ comm u =ᵐ[sourceTailMeasure a] E₁ u) ∧
                                  (∀ u, MemLp (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a) ∧
                                    lpNorm (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a) ≤
                                      (Cweighted * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
                                        sourceX0 (sourceTailMeasure a) H plus (decode u)) ∧
                                  (∀ u n, scalarTailDecay H japaneseBracket n a volume (comm u)) ∧
                                  (∀ u, decode (J u) =ᵐ[μ[a]] E₁ (graphJoinSourceEquiv a u)) ∧
                                  (∀ u, decode (P u) =ᵐ[μ[a]] Epot u) ∧
                                  ‖J‖ ≤ 4 * (Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) ∧
                                  ‖P‖ ≤ 2 * (Cpot * H a ^ 2) ∧ ‖J + P‖ < 1 / 2 ∧
                                  (∀ F, R F = F - (J + P) (R F)) ∧
                                  HasSum (fun n : ℕ ↦ (-(J + P)) ^ n) R ∧
                                  (∀ F u, u = F - (J + P) u → u = R F) ∧
                                  (∀ F, sourceXNorm μ[a] H f plus (R F) ≤ 2 * sourceXNorm μ[a] H f plus F) ∧
                                  (∀ F : E[a],
                                    let u := R ((graphJoinSourceEquiv a).symm F)
                                    let Z := T 0 (z u)
                                    let DZ := T 1 (backwardDecode U 1 (G (Q u)).2)
                                    MemLp Z 2 (sourceTailMeasure a) ∧ MemLp DZ 2 (sourceTailMeasure a) ∧
                                      lpNorm Z 2 (sourceTailMeasure a) + lpNorm DZ 2 (sourceTailMeasure a) ≤
                                        (2 * Creg) * sourceXNorm μ[a] H f plus ((graphJoinSourceEquiv a).symm F)) ∧
                                  ‖R‖ ≤ 2 ∧
                                  (∀ F : L[a], joint_hermitian_ae μ[a] F →
                                    joint_hermitian_ae μ[a] (R F) ∧ joint_hermitian_ae μ[a] (decode (R F))) ∧
                                  (∀ (F : E[a]) (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
                                    let F' := graphJoinSourceEquiv a (R ((graphJoinSourceEquiv a).symm F))
                                    let l := fun x ↦ wF (enc F') x * conj (weightedLevelTestFourier (adjoint p) x)
                                    let r := fun x ↦ decode F' x * conj (weightedLevelTestFourier (p : ST → ℝ) x)
                                    Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
                                    (∫ x, (l x).re ∂sourceTailMeasure a) = ∫ x, (r x).re ∂sourceTailMeasure a) ∧
                                  (∀ F : E[a],
                                    let u := R ((graphJoinSourceEquiv a).symm F)
                                    decode u =ᵐ[μ[a]] decode ((graphJoinSourceEquiv a).symm F) -
                                      (joinGraphLowError g.ψ g.ρ h δ (-b) B d (curry W) 0 0 dInf 0
                                        (localized (enc (graphJoinSourceEquiv a u))) (V (enc (graphJoinSourceEquiv a u))) +
                                        Epot u)) ∧
                                  ∀ F : E[a],
                                    let u := R ((graphJoinSourceEquiv a).symm F)
                                    decode (graphJoinSourceEquiv a u) =ᵐ[sourceTailMeasure a]
                                      fun x ↦ decode F x - E₁ (graphJoinSourceEquiv a u) x -
                                        complexConvolution (𝓕 (joinWavePhysicalCoefficient H χout V₀ W x.1) : Space → ℂ)
                                          (fun ξ ↦ z u (x.1, ξ)) x.2) := by
  obtain ⟨M₀, hM₀, p₀, hp₀, hscheduler⟩ :=
    exists_oscillator_graphJoin_reconstruction_schedule (E := Angles) (G := G) (Y := W)
  refine ⟨M₀, hM₀, p₀, hp₀, ?_⟩
  intro volumeSpace p ho hpmin rate eG eW L₁ L₂ δ a₀ r R ε w M h₁ h₂ hδ hr hrR hε hw
    base hb hbase periods ps baseAt hbper hbranch hinv
  have hp : 1 < p := (by decide : 1 < 3).trans_le (hp₀.trans hpmin)
  obtain ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast,
    corr, wave, hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper, hWper, hGjet, hGbd, hUjet, hUbd,
    hG103, hG103bd, hU200, hU200bd, hPwave, _, _, _, t₀, h₀, bGraph, μ,
    ha₀, ht₀, hh₀, hbGraph, _, hμ, _, hball, _, _, hmass, hanchor, hcancel, hrealize⟩ :=
    exists_common_graph_trial_join_inputs hp ho rate eG eW h₁ h₂ hδ hr hrR hε hw
      base hb hbase hbper hbranch hinv
  let Bext := trialBallCoefficientExtension eG 2060 R base
  let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
  let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
  let L := graphTrialBallGraphChart eG
  let Q := graphTrialBallWaveChart eW
  let Pwave := P ∘ graphTrialBallFastAngle eW
  have hBC : ContDiff ℝ (1101 : ℕ) Bext := by
    simpa only [trialGraphCoefficient, ite_true] using hGjet 0 (Finset.mem_insert_self _ _)
  have hBB (k : ℕ) (hk : k ≤ 1101) : ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ k Bext x‖ ≤ C := by
    simpa only [trialGraphCoefficient, ite_true] using hGbd 0 (Finset.mem_insert_self _ _) k hk
  have hF (i : ℕ) (hi : i ∈ Finset.Icc 2 199) :
      ContDiff ℝ (1101 : ℕ) (Fext i) ∧ ∀ k ≤ 1101, ∃ C : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k (Fext i) x‖ ≤ C := by
    have hi₀ : i ≠ 0 := by
      have := (Finset.mem_Icc.mp hi).1
      omega
    have hi' : i ∈ insert 0 (Finset.Icc 2 199) := Finset.mem_insert_of_mem hi
    simpa only [trialGraphCoefficient, ite_eq_right hi₀] using And.intro (hGjet i hi') (hGbd i hi')
  obtain ⟨bResidual, hbResidual, hbResidual₁, hresidual⟩ :=
    exists_graph_trial_ball_join_residual_jets hp rate δ eG eW base corr wave hPC hleast.1.2 hP hv
      (zero_lt_one.trans hr) hrR.le (le_refl r) hε hw hbase hbeq hBC hBB hF
      (fun i hi ↦ ⟨hUjet i hi, hUbd i hi⟩)
      (fun η a θ z hz ↦ ⟨(hcancel η a θ z hz).1, (hcancel η a θ z hz).2.2⟩)
  let bScale := min bGraph bResidual
  have hbScale : 0 < bScale := lt_min hbGraph hbResidual
  have hgraphScale {H : ℝ} (hH : H ∈ Ioc (0 : ℝ) bScale) : H ∈ Ioc (0 : ℝ) bGraph :=
    ⟨hH.1, hH.2.trans (min_le_left _ _)⟩
  have hjetScale {H : ℝ} (hH : H ∈ Ioc (0 : ℝ) bScale) : H ∈ Ioc (0 : ℝ) bResidual :=
    ⟨hH.1, hH.2.trans (min_le_right _ _)⟩
  let Ψ := graphTrialIndependentSmoothedGraph L Bext Fext
  let profile := graphTrialSmoothedProfile Q Pwave Uext
  let residual (h a H : ℝ) (η : Angles) (θ : ℝ) (x : Space) :=
    graphTrialIndependentResidual p rate h δ Ψ profile ((η, H, θ), (a, x))
  have hclockFree {h : ℝ} (hh : 0 < h) (a : ℝ) (ha : 0 ≤ a) (H : ℝ)
      (hH : H ∈ Ioc (0 : ℝ) bScale) (η : Angles) (θ : ℝ) :
      EqOn (residual h a H η θ) (residual 1 a H η θ) (ball 0 r) := by
    intro x hx
    have hm := hanchor η a θ x hx H (hgraphScale hH)
    have hmassPos := (hmass η a x (hball x hx) H (hgraphScale hH)).2.mono
      fun _ hq ↦ hμ.trans_le hq.1
    have he (k : ℝ) (hk : 0 < k) := graphTrialIndependentSmoothedResidual_eq_centered
      (p := p) (δ := δ) (θ := θ) rate hk hH.1 ha η x L Q hBC.continuous
      (fun i hi ↦ (hF i hi).1.continuous) hPwave (fun i hi ↦ (hUjet i hi).continuous)
      ((half_pos hw).trans_le hm.1.1) ((sq_pos_of_pos (half_pos hε)).trans_le hm.2) hmassPos
    exact (he h hh).trans (he 1 zero_lt_one).symm
  obtain ⟨B, J, hB, hJ, hEsmooth, hEsmall, hEjets⟩ := hresidual 1 zero_lt_one
  have hfreeFDeriv {h : ℝ} (hh : 0 < h) (a : ℝ) (ha : 0 ≤ a) (H : ℝ)
      (hH : H ∈ Ioc (0 : ℝ) bScale) (η : Angles) (θ : ℝ) (j : ℕ) (x : Space)
      (hx : x ∈ ball (0 : Space) r) :
      iteratedFDeriv ℝ j (residual h a H η θ) x =
        iteratedFDeriv ℝ j (residual 1 a H η θ) x := by
    have he : residual h a H η θ =ᶠ[𝓝 x] residual 1 a H η θ :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hx) (hclockFree hh a ha H hH η θ)
    exact (he.iteratedFDeriv ℝ j).eq_of_nhds
  obtain ⟨hηlo, hηhi, hVs, hVper, ha, hstrip, n, widths, Rband, cₚ, Cₚ,
    hbands, hgap, hmixed, hannular, hselect⟩ := hscheduler ho hpmin hP hv hP₀ hv₀ hleast
  refine ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast, corr, wave, hf₁, hu₀, hu₁,
    ?_⟩
  refine ⟨hbeq, hfeq, hueq, hGper, hWper, hcancel, t₀, h₀, bScale, ha₀, ht₀, hh₀, hbScale,
    (min_le_right _ _).trans hbResidual₁, hηlo, hηhi, hVs, hVper, ha, hstrip,
    n, widths, Rband, cₚ, Cₚ, hbands, hgap, hmixed, hannular, ?_⟩
  intro Drec₀ η εwidth hCap hη hεwidth hhCap
  obtain ⟨h, hh, hh₁, hh_lt, hscale, hzero, hH, hschedule⟩ :=
    hselect Drec₀ hδ (lt_min hh₀ hhCap) hεwidth hbScale
  obtain ⟨_, _, graph, hrad, hgapGraph, hmin, hmax, hPmatch, hPgraph, hperiod,
    hphase, hprofile, hangle, hProfileSmooth, _⟩ := hrealize h ⟨hh, hh_lt.trans_le (min_le_left _ _)⟩
  have hsmooth (a : ℝ) (ha : t₀ < a) (H : ℝ) (hH : H ∈ Ioc (0 : ℝ) bScale)
      (η : Angles) (θ : ℝ) :
      ContDiffOn ℝ ∞ (residual h a H η θ) (ball 0 graph.r) := by
    rw [hrad]
    exact (hEsmooth a (ht₀.trans ha.le) H (hjetScale hH) η θ).congr
      (hclockFree hh a (ht₀.trans ha.le) H hH η θ)
  have hsmall (a : ℝ) (ha : t₀ < a) (H : ℝ) (hH : H ∈ Ioc (0 : ℝ) bScale)
      (η : Angles) (θ : ℝ) (j : ℕ) (hj : j ≤ 100) (x : Space)
      (hx : x ∈ ball (0 : Space) graph.r) :
      ‖iteratedFDeriv ℝ j (residual h a H η θ) x‖ ≤ B j * H ^ (201 : ℕ) := by
    rw [hrad] at hx
    rw [hfreeFDeriv hh a (ht₀.trans ha.le) H hH η θ j x hx]
    exact hEsmall a (ht₀.trans ha.le) H (hjetScale hH) η θ j hj x hx
  have hjets (a : ℝ) (ha : t₀ < a) (H : ℝ) (hH : H ∈ Ioc (0 : ℝ) bScale)
      (η : Angles) (θ : ℝ) (j : ℕ) (x : Space) (hx : x ∈ ball (0 : Space) graph.r) :
      ‖iteratedFDeriv ℝ j (residual h a H η θ) x‖ ≤ J j * H ^ (-(j : ℝ) / 2) := by
    rw [hrad] at hx
    rw [hfreeFDeriv hh a (ht₀.trans ha.le) H hH η θ j x hx]
    exact hEjets a (ht₀.trans ha.le) H (hjetScale hH) η θ j x hx
  have hphysical := physical_source_jets hp rate hh hδ graph hscale L Q hG103 hG103bd hU200
    hU200bd hPgraph hangle hB hJ hphase hprofile hProfileSmooth hsmooth hsmall hjets
  refine ⟨h, hh, hh₁, hh_lt.trans_le (min_le_left _ _),
    hh_lt.trans_le (min_le_right _ _), hscale, hzero, hH, graph, hrad, hgapGraph, hmin, hmax,
    hPmatch, hperiod, hphase, hprofile, hphysical.1, hphysical.2, ?_⟩
  exact hschedule graph hη hPgraph hPmatch rate L hphase hG103 hG103bd Q
    hangle hprofile hU200 hU200bd hProfileSmooth hB hJ hsmooth hsmall hjets

end NLW
