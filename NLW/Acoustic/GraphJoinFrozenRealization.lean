module

public import NLW.Acoustic.GraphTrialJoinInputs
public import NLW.Acoustic.GraphTrialJoinResidualJets
public import NLW.Acoustic.GraphJoinFirstCutoff
public import NLW.Scalar.LevelGapFrozenPositivity

import NLW.Acoustic.GraphTrialJointRealization
import NLW.Acoustic.GraphTrialEvaluatedJets
import NLW.Acoustic.GraphTrialUncutBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Normalized graph trials with frozen scalar cutoffs -/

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

variable {G W : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The normalized recursion fixes the phase and profile before the initial scale.
Every sufficiently small positive scale gives the exact physical source and
spatial jet estimates of every order on the trial ball. -/
theorem exists_normalized_graph_trial_family {p : ℕ} (hp : 1 < p) (ho : Odd p) :
    ∀ (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : W ≃L[ℝ] Wave)
    {L₁ L₂ δ a₀ r R ε w M : ℝ},
    0 < L₁ → 0 < L₂ → ∀ (_hδ : 0 < δ),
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
      ∃ (_hP : ∀ θ, HasDerivAt P (v θ) θ),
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
        ∀ h ∈ Ioo (0 : ℝ) h₀, ∃ graph : RegularGraphTrial h δ t₀,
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
          ∃ C D : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ (∀ j, 0 ≤ D j) ∧
            (∀ a > t₀, ∀ j ≤ 100, ∀ x ∈ ball (0 : Space) graph.r,
              ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ C j * H a ^ (199 : ℕ)) ∧
            ∀ a > t₀, ∀ j : ℕ, ∀ x ∈ ball (0 : Space) graph.r,
              ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ D j * H a ^ (-2 - (j : ℝ) / 2) := by
  intro rate eG eW L₁ L₂ δ a₀ r R ε w M h₁ h₂ hδ hr hrR hε hw
    base hb hbase periods ps baseAt hbper hbranch hinv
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
  let hTrial := min h₀ (bScale * Real.exp (δ * t₀))
  have hhTrial : 0 < hTrial := lt_min hh₀ (mul_pos hbScale (Real.exp_pos _))
  refine ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast, corr, wave, hf₁, hu₀, hu₁,
    hbeq, hfeq, hueq, hGper, hWper, hcancel, t₀, hTrial, bScale, ha₀, ht₀, hhTrial, hbScale,
    (min_le_right _ _).trans hbResidual₁, ?_⟩
  intro h hh
  obtain ⟨_, _, graph, hrad, hgapGraph, hmin, hmax, hPmatch, hPgraph, hperiod,
    hphase, hprofile, hangle, hProfileSmooth, _⟩ :=
    hrealize h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hscale : sourceScheduleScale h δ t₀ ≤ min 1 bScale := by
    have hb₁ := (min_le_right bGraph bResidual).trans hbResidual₁
    rw [min_eq_right hb₁, sourceScheduleScale, show -δ * t₀ = -(δ * t₀) by ring, Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (hh.2.le.trans (min_le_right _ _))
  have hsmooth (a : ℝ) (ha : t₀ < a) (H : ℝ) (hH : H ∈ Ioc (0 : ℝ) bScale)
      (η : Angles) (θ : ℝ) :
      ContDiffOn ℝ ∞ (residual h a H η θ) (ball 0 graph.r) := by
    rw [hrad]
    exact (hEsmooth a (ht₀.trans ha.le) H (hjetScale hH) η θ).congr
      (hclockFree hh.1 a (ht₀.trans ha.le) H hH η θ)
  have hsmall (a : ℝ) (ha : t₀ < a) (H : ℝ) (hH : H ∈ Ioc (0 : ℝ) bScale)
      (η : Angles) (θ : ℝ) (j : ℕ) (hj : j ≤ 100) (x : Space)
      (hx : x ∈ ball (0 : Space) graph.r) :
      ‖iteratedFDeriv ℝ j (residual h a H η θ) x‖ ≤ B j * H ^ (201 : ℕ) := by
    rw [hrad] at hx
    rw [hfreeFDeriv hh.1 a (ht₀.trans ha.le) H hH η θ j x hx]
    exact hEsmall a (ht₀.trans ha.le) H (hjetScale hH) η θ j hj x hx
  have hjets (a : ℝ) (ha : t₀ < a) (H : ℝ) (hH : H ∈ Ioc (0 : ℝ) bScale)
      (η : Angles) (θ : ℝ) (j : ℕ) (x : Space) (hx : x ∈ ball (0 : Space) graph.r) :
      ‖iteratedFDeriv ℝ j (residual h a H η θ) x‖ ≤ J j * H ^ (-(j : ℝ) / 2) := by
    rw [hrad] at hx
    rw [hfreeFDeriv hh.1 a (ht₀.trans ha.le) H hH η θ j x hx]
    exact hEjets a (ht₀.trans ha.le) H (hjetScale hH) η θ j x hx
  have hphysical := physical_source_jets hp rate hh.1 hδ graph hscale L Q hG103 hG103bd hU200
    hU200bd hPgraph hangle hB hJ hphase hprofile hProfileSmooth hsmooth hsmall hjets
  exact ⟨graph, hrad, hgapGraph, hmin, hmax, hPmatch, hperiod, hphase, hprofile, hphysical⟩

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "κ" => (2 * Real.pi)

/-- Normalize the trial, freeze the Hill forms, and choose one sequence of
physical cutoffs before selecting the initial scale. The selected scale controls
both the physical source and the stage-zero reconstruction budget. The late
delays and source estimate use exactly the same cycle-frequency transitions. -/
theorem exists_normalized_graphJoin_frozen_realization :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
    ∀ {p : ℕ}, Odd p → p₀ ≤ p →
      ∀ (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : W ≃L[ℝ] Wave)
      {L₁ L₂ δ a₀ r R ε w M : ℝ},
      0 < L₁ → 0 < L₂ → ∀ (_hδ : 0 < δ),
      ∀ (hr : 1 < r), r < R → 0 < ε → 0 < w →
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
        ∃ (_hP : ∀ θ, HasDerivAt P (v θ) θ),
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
        let Vhill := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
        let strip := stripWidth (pulseExponent p) / Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        ContDiff ℝ ∞ Vhill ∧ Function.Periodic Vhill Real.pi ∧ 0 < strip ∧
        ∃ (n wGap reducedWidth : ℕ → ℝ) (F : ℕ → ℝ → Mat) (cGap CGap α : ℝ),
          0 < cGap ∧ 0 < CGap ∧ 0 < α ∧ α ≤ 1 ∧
          StrictMono n ∧ Tendsto n atTop atTop ∧
          (∀ j, 2 / 3 ≤ n (j + 1) - n j ∧ n (j + 1) / n j ≤ M₀) ∧
          (∀ j, 0 < wGap j ∧ 4 * wGap j < n j ∧ reducedWidth j = α * wGap j ∧
            cGap * Real.exp (-2 * strip * n j) ≤ reducedWidth j ∧ reducedWidth j ≤ CGap / n j ∧
            ContDiff ℝ ∞ (F j) ∧ Function.Periodic (F j) Real.pi ∧
            (∀ θ, (F j θ).IsSymm) ∧
            ∀ k, |k - n j| ≤ 2 * reducedWidth j → ∀ θ,
              (annularEnergyMatrix (F j ∘ Prod.snd) (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) ∧
        ∀ (η εwidth : ℝ), 0 < η → 0 < εwidth →
        let rCoeff := r - (r - 1) / 8
        let rKernel := (r - 1) / 160
        let hrCoeff : 0 < rCoeff := by
          dsimp only [rCoeff]
          linarith only [hr]
        let hrCoeffR : rCoeff < r := by
          dsimp only [rCoeff]
          linarith only [hr]
        let ψ := fun h (q : ST) ↦ Ψ ((q.1 • rate, acousticScale h δ q.1), q)
        let Φ := fun h ↦ profile ∘ graphTrialClock rate h δ
        let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
        let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
        let W₀ := fun h ↦ graphGlobalPotential t₀ η hrCoeff hrCoeffR p (ψ h) (Φ h)
          (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
        let Vphys := fun h (z : ST) ↦ (sourceScheduleScale h δ z.1)⁻¹ ^ 2 *
          Vhill (1 / (δ * sourceScheduleScale h δ z.1)) + W₀ h z
        let Ω := Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) (1 + (r - 1) / 4)
        let S := tsupport (graphSourceCutoff hrCoeff hrCoeffR)
        ∀ {c D Mmetric hBasic Cbasic : ℝ},
          0 < c → 1 ≤ Mmetric → 1 ≤ Mmetric * Real.sqrt c → |δ| ≤ D →
          0 < hBasic → 0 < Cbasic →
          (∀ h, 0 < h → h < hBasic → ∀ u : weightedLevelCompactTests Ω,
            adjointBracketNorm (levelCoordinateTest u) +
              adjointTruncatedTimeNorm (sourceScheduleScale h δ) (levelCoordinateTest u) ≤
              Cbasic * scalarL2Norm (fun q ↦
                (physicalLevelOperator (B h) (d h) (Vphys h) (graphTrialDensityRate p δ + 100 * δ)
                  u (levelPhysicalCoordinates q) : ℂ))) →
          (∀ h, 0 < h → h < h₀ →
            (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, d h i j z * ξ i * ξ j) ∧
            (∀ z (ξ : Space), ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2) ∧
            (∀ a i j x, |d h i j (a, x)| ≤ D) ∧
            (∀ a i j x, |deriv (fun s ↦ d h i j (s, x)) a| ≤ D)) →
          ∃ (Cb : ℝ) (σ : ℕ → ℕ) (restricted : ℕ → ℝ),
            let K := fun i ↦ n (σ i) / κ
            let width := fun i ↦ reducedWidth (σ i) / κ
            let D₀ := max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))
            10 ≤ Cb ∧ StrictMono σ ∧ StrictMono K ∧ Tendsto K atTop atTop ∧
            100 * Cb < K 0 ∧ (∀ i, 1 ≤ K i ∧ 0 < width i) ∧
            (∀ i, 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1)) ∧
            (∀ i j, i < j → Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) ∧
            (∀ i k, k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
              κ * k ∈ Icc (n (σ i) - reducedWidth (σ i) / 2) (n (σ i) + reducedWidth (σ i) / 2)) ∧
            (∀ j, 0 ≤ restricted j) ∧
            (∀ i,
              let χ := levelGapRadialCutoff (n (σ i)) (reducedWidth (σ i))
              (∀ k ∉ Icc (n (σ i) - reducedWidth (σ i)) (n (σ i) + reducedWidth (σ i)), χ k = 0) ∧
              (∀ s ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i), χ (κ * s) = 1) ∧
              (∀ k, χ k ≠ 0 → ∀ θ,
                (annularEnergyMatrix (F (σ i) ∘ Prod.snd)
                  (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) ∧
              ∀ j, ContDiff ℝ ∞ (levelGapProfiles Vhill (F (σ i)) χ j)) ∧
            ∃ h, 0 < h ∧ h < h₀ ∧ h < hBasic ∧ h ≤ Real.exp (-1) ∧
              sourceScheduleScale h δ t₀ ≤ min 1 bScale ∧
              (∀ s > t₀, sourceScheduleScale h δ s ≤ 1) ∧ (4 * D₀) ^ 4 ≤ Real.log (1 / h) ∧
              (∀ u : weightedLevelCompactTests Ω,
                adjointBracketNorm (levelCoordinateTest u) +
                  adjointTruncatedTimeNorm (sourceScheduleScale h δ) (levelCoordinateTest u) ≤
                  Cbasic * scalarL2Norm (fun q ↦
                    (physicalLevelOperator (B h) (d h) (Vphys h) (graphTrialDensityRate p δ + 100 * δ)
                      u (levelPhysicalCoordinates q) : ℂ))) ∧
              (∀ a > t₀, ∀ x ξ : Space, ∀ i,
                let H := sourceScheduleScale h δ a
                let k := Real.sqrt (levelMetricSq (levelScheduleMetric (d h) a x) (H • ξ))
                k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
                H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10)) ∧
              (∃ graph : RegularGraphTrial h δ t₀,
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
                  ∃ C D : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ (∀ j, 0 ≤ D j) ∧
                    (∀ a > t₀, ∀ j ≤ 100, ∀ x ∈ ball (0 : Space) graph.r,
                      ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ C j * H a ^ (199 : ℕ)) ∧
                    ∀ a > t₀, ∀ j : ℕ, ∀ x ∈ ball (0 : Space) graph.r,
                      ‖iteratedFDeriv ℝ j (fun y ↦ source (a, y)) x‖ ≤ D j * H a ^ (-2 - (j : ℝ) / 2)) ∧
              ∀ (Djet Clarge cost hShift delay₁ delay₂ τ Mcoef εcoef : ℕ → ℝ)
                (aRequested : ℝ),
                (∀ i, 1 ≤ Djet i) → (∀ i, 1 ≤ cost i) → (∀ i, 0 < hShift i) →
                (∀ i, 0 < τ i) → (∀ i, 0 < εcoef i) →
                let H := sourceScheduleScale h δ
                let γ := 100 * δ
                let Drec := fun j ↦ levelTestReconstructionConstant
                  (levelTestCoercivityConstant Cbasic Clarge γ δ j) (restricted j + 1)
                Drec 0 ≤ D₀ ∧
                (levelReconstructionSum Drec 0) ^ 2 ≤ levelDelayLog h δ 0 ∧
                ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
                  (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
                  (max aRequested (max t₀ 0) ≤ aₛ ∧ (∀ i, 0 < t i) ∧
                    (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
                    (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
                    (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
                    (∀ i, delay₁ i < A i / 2 ∧ delay₂ i < A i / 2) ∧
                    (∀ i, max (max (n (σ i) ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
                      (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * cost i))) <
                        levelDelayLog h δ (A i / 2)) ∧
                    (∀ i, cost i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)) ∧
                  (∀ i a, A i - Real.sqrt (A i) ≤ a →
                    K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
                    n (σ i) ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
                    (width i)⁻¹ ≤ (κ * cGap⁻¹) * H a ^ (-εwidth) ∧
                    H a < hShift i ∧ H a < εcoef (i + 1) ∧
                    cost i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
                    cost i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
                    |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
                    (a ≤ A i → cost i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
                      (10 ^ 6 : ℝ)⁻¹)) ∧
                  let N := delayedLevelCount A hs
                  (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
                    levelReconstructionSum Drec (N a) ≤ 1) ∧
                  (∀ a, aₛ ≤ a →
                    let m := 365 + N a
                    (c ^ (-(m : ℝ)) + c ^ (4 - (m : ℝ))) * Mcoef (N a) *
                      H a ^ ((m : ℝ) / 2 - 2 - (N a : ℝ) / 32 - 180) ≤ 1) ∧
                  (∀ a, aₛ ≤ a → H a < εcoef (N a)) ∧
                  (∀ a, 0 < N a → H a < εcoef (N a)) ∧
                  ∀ {a₀ R : ℝ} {x₀ xExterior : Space}, aₛ ≤ a₀ →
                    xExterior ∉ S →
                    (∀ a ≥ a₀, let jet := fun x (k : Fin 3) ↦
                      iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric (d h) s x) a
                      ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 11), ∀ x,
                        ‖iteratedFDeriv ℝ k jet x‖ ≤
                          Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k) →
                    ∀ (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ),
                      let u := physicalLevelOperator (B h) (d h) (Vphys h) (graphTrialDensityRate p δ) v
                      let Y := fun z ↦ (weightedLevelFrequencyWeight hs t K γ h δ Cb z)⁻¹ •
                        weightedLevelTestFourier u z
                      let f := weightedLevelTestFourier (physicalLevelWeightedTest
                        (smoothLevel γ (δ / 32) A t j)
                        (physicalLevelCutoffDifference rKernel H (d h) (levelTransitionLo K width)
                          (levelTransitionHi K width) A j u))
                      let q := physicalLevelTestPairs H A
                        (levelPhysicalCutoffKernels rKernel H (d h) (levelTransitionLo K width)
                          (levelTransitionHi K width)) u
                      (∀ z : ST, (Real.exp (-(smoothLevel γ (δ / 32) A t j z.1)) •
                        (q j z.1 z.2 - q (j + 1) z.1 z.2)).fst = japaneseBracket z.2 • f z) ∧
                      MemLp Y 2 (sourceTailMeasure a₀) ∧ MemLp f 2 (sourceTailMeasure a₀) ∧
                        lpNorm f 2 (sourceTailMeasure a₀) ≤
                          (restricted j + 1) * lpNorm Y 2 (sourceTailMeasure a₀) := by
  obtain ⟨M₀, hM₀, p₀, hp₀, hfrozen⟩ := exists_oscillator_levelGapFrozenForms
  refine ⟨M₀, hM₀, p₀, hp₀, ?_⟩
  intro p ho hpmin rate eG eW L₁ L₂ δ a₀ r R ε w M h₁ h₂ hδ hr hrR hε hw
    base hb hbase periods ps baseAt hbper hbranch hinv
  have hp : 1 < p := (by decide : 1 < 3).trans_le (hp₀.trans hpmin)
  obtain ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast, corr, wave,
    hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper, hWper, hcancel,
    t₀, hTrial, bScale, ha₀, ht₀, hhTrial, hbScale, hbScale₁, hfamily⟩ :=
    exists_normalized_graph_trial_family hp ho rate eG eW h₁ h₂ hδ hr hrR hε hw
      base hb hbase hbper hbranch hinv
  obtain ⟨hVs, hVp, hstrip, n, wGap, reducedWidth, F, cGap, CGap, α,
    hcGap, hCGap, hα, hα₁, hn, htop, hspacing, hF⟩ :=
    hfrozen ho hpmin hP hv hP₀ hv₀ hleast
  refine ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast, corr, wave,
    hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper, hWper, hcancel,
    t₀, hTrial, bScale, ha₀, ht₀, hhTrial, hbScale, hbScale₁,
    hVs, hVp, hstrip, n, wGap, reducedWidth, F, cGap, CGap, α,
    hcGap, hCGap, hα, hα₁, hn, htop, hspacing, hF, ?_⟩
  intro η εwidth hη hεwidth rCoeff rKernel hrCoeff hrCoeffR ψ Φ B d W₀ Vphys Ω S
    c D Mmetric hBasic Cbasic hc hM hcM hδD hhBasic hCbasic hbasic hmetric
  have hrKernel : 0 < rKernel := div_pos (sub_pos.mpr hr) (by norm_num)
  obtain ⟨_, hS, _, _, _⟩ := graph_source_cutoff_spec hrCoeff hrCoeffR
  obtain ⟨Cb, σ, restricted, hCb, hσ, hK, hKtop, hFirst, hWidth, hGap, hSep, hangular,
    hRestricted, h, hh, hTrial', hBasic', hhexp, hscale₀, hscale, hlog,
    hcoer, hannulus, hlate⟩ :=
    exists_graphJoin_firstCutoff_schedule (Nat.le_of_lt hp) htop hcGap hεwidth
      (fun i ↦ (hF i).2.2.2.1) hS hrKernel hc hM hcM hδ hδD hbScale hhTrial hhBasic
      hCbasic hbasic hmetric
  obtain ⟨graph, hrad, hgapGraph, hmin, hmax, hPmatch, hperiod, hphase, hprofile, hsource⟩ :=
    hfamily h ⟨hh, hTrial'⟩
  refine ⟨Cb, σ, restricted, hCb, hσ, hK, hKtop, hFirst, hWidth, hGap, hSep, hangular,
    hRestricted, ?_, h, hh, hTrial', hBasic', hhexp, hscale₀, hscale, hlog,
    hcoer, hannulus, ⟨graph, hrad, hgapGraph, hmin, hmax, hPmatch, hperiod, hphase, hprofile,
      hsource⟩, ?_⟩
  · intro i χ
    obtain ⟨_, _, _, hwidth, _, hFs, hFp, _, hpos⟩ := hF (σ i)
    have hri := (mul_pos hcGap (Real.exp_pos _)).trans_le hwidth
    exact levelGapFrozenProfiles_spec (n := n ∘ σ) (r := reducedWidth ∘ σ) hri hVs hFs hVp hFp hpos
  have hψeq : graph.ψ = ψ h := hphase
  have hΦeq : graph.V = Φ h := hprofile
  have hψs : ContDiffOn ℝ ∞ (ψ h) (Ioi t₀ ×ˢ ball (0 : Space) r) := by
    rw [← hψeq, ← hrad]
    exact graph.phase_smooth
  have hΦs : ContDiffOn ℝ ∞ (Φ h) (Ioi t₀ ×ˢ ball (0 : Space) r) := by
    rw [← hΦeq, ← hrad]
    exact graph.trial_smooth
  have hdp (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      0 < physicalGraphRadicand (ψ h) z := by
    rw [← hψeq]
    apply (sq_pos_of_pos graph.gap_pos).trans_le
    apply sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le
    exact graph.spacelike_gap z (by rwa [hrad])
  have hSlope (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      0 < phaseGraphSlope 1 (ψ h) z := by
    rw [← hψeq]
    exact graph.slope_pos (by rwa [hrad])
  obtain ⟨hBs, hds⟩ := contDiff_graph_global_metric hη hrCoeff hrCoeffR hψs hSlope hdp
  let H := sourceScheduleScale h δ
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHne (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hclock : ContDiff ℝ ∞ (fun a ↦ 1 / (δ * H a)) :=
    contDiff_const.div (contDiff_const.mul hHs) (fun a ↦ mul_ne_zero hδ.ne' (hHne a))
  have hWs : ContDiff ℝ ∞ (W₀ h) :=
    contDiff_graph_global_potential hη hrCoeff hrCoeffR p hψs hΦs hHs.contDiffOn
      (hPC.comp hclock).contDiffOn (fun a _ ↦ hHne a) hSlope hdp
  have hVphys : ContDiff ℝ ∞ (Vphys h) :=
    ((((hHs.inv hHne).pow 2).mul (hVs.comp hclock)).comp contDiff_fst).add hWs
  have htime (x : Space) : ContDiff ℝ 2 (fun a ↦ levelScheduleMetric (d h) a x) := by
    let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
        (Matrix.ofLinearEquiv ℝ).toLinearMap
    let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
    change ContDiff ℝ 2 (L ∘ fun a ↦ fun i j ↦ d h i j (a, x))
    exact L.contDiff.comp (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      ((hds i j).of_le (by simp)).comp (contDiff_id.prodMk contDiff_const))
  intro Djet Clarge cost hShift delay₁ delay₂ τ Mcoef εcoef aRequested
    hDjet hcost hShift₀ hτ hεcoef Hlate γ Drec
  obtain ⟨hDrec, aₛ, t, A, hs, hstarts, hstage, hrecon, hcoeff, hsmall, hactive, hbound⟩ :=
    hlate Djet Clarge cost hShift delay₁ delay₂ τ Mcoef εcoef aRequested
      hDjet hcost hShift₀ hτ hεcoef
  have hDrec₀ : 0 ≤ Drec 0 := zero_le_one.trans (le_max_left _ _)
  have hzero : (levelReconstructionSum Drec 0) ^ 2 ≤ levelDelayLog h δ 0 := by
    apply (levelReconstructionSum_zero_sq_le hDrec₀ hDrec).trans
    rw [levelReconstructionSum_zero_sq, levelReconstructionWeight, levelDelayLog_eq hh,
      mul_zero, zero_add, inv_div, ← one_div h]
    convert hlog using 2 <;> norm_num
    ring
  refine ⟨hDrec, hzero, aₛ, t, A, hs, hstarts, hstage, hrecon, hcoeff, hsmall, hactive, ?_⟩
  intro aTail Rtest x₀ xExterior haTail hExterior hjet
  have hext (a : ℝ) (x : Space) (hx : x ∉ S) (i j : Fin 3) :
      d h i j (a, x) = d h i j (a, xExterior) :=
    ((graph_global_coefficients_eq_exterior (η := η) hrCoeff hrCoeffR p (ψ h) (Φ h)
      H (fun s ↦ P (1 / (δ * H s))) (z := (a, x)) hx).2.1 i j).trans
      ((graph_global_coefficients_eq_exterior (η := η) hrCoeff hrCoeffR p (ψ h) (Φ h)
        H (fun s ↦ P (1 / (δ * H s))) (z := (a, xExterior)) hExterior).2.1 i j).symm
  have hBcoords : ContDiff ℝ ∞ (fun z i ↦ B h i z) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff.comp hBs
  exact hbound haTail (contDiff_pi.mp hBcoords) hds hVphys hext htime hjet

end NLW
