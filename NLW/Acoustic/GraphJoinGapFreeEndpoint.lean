module

public import NLW.Acoustic.GraphJoinDampingFamily
public import NLW.Scalar.LevelGapEndpointBound
import NLW.Acoustic.GraphJoinRebasedInverse
import NLW.Acoustic.GraphTrialFrozenBase
import NLW.Acoustic.GraphTrialJoinInputs
import NLW.Acoustic.GraphTrialJoinResidualJets
import NLW.Acoustic.GraphTrialEvaluatedJets
import NLW.Acoustic.GraphTrialAllMetricJets
import NLW.Acoustic.GraphTrialUncutBounds
import NLW.Acoustic.GraphSelectionTail
import NLW.Scalar.CoefficientEstimate
import NLW.Scalar.RegularSourcePhysical
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinSuppliedEndpoint
import all NLW.Acoustic.GraphTrialGeometricPotential
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelGapEndpointClause
import all NLW.Scalar.LevelGapClauseReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The elliptic endpoint without the Section 9.2 input

The enlarged-plateau elliptic endpoint
`exists_forward_blowup_of_periodic_graph_base_plateau_elliptic` selects its subsequence `σ` of Hill
gaps through `exists_graph_join_first_cutoff_with_restricted_source`, which already yields `100 * Cb
< K 0` and the consecutive separation `10⁵ p Cb⁴ K i < K (i + 1)`. We restate the endpoint so that
the gap clause is only demanded for such sparse selections
(`exists_forward_blowup_of_periodic_graph_base_plateau_elliptic_sparse`). Under exactly these
margins the gap clause is proved in
`graph_join_plateau_gap_clause_of_endpoint_scheduled_annular_elliptic` (Section 9.2, Lemma 9.4), so
the family theorem of `NLW.Acoustic.GraphJoinDampingFamily` holds without any Section 9.2
hypothesis: `exists_finite_time_blowup_of_limit_measures_family_gap_free`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- The elliptic enlarged-plateau endpoint (Sections 8.11 and 9.2), as
`exists_forward_blowup_of_periodic_graph_base_plateau_elliptic`, except that the gap clause is only
required for selections `σ` with `100 * Cb < K 0` and `10⁵ p Cb⁴ K i < K (i + 1)`; the selection of
the endpoint has these margins. -/
theorem exists_forward_blowup_of_periodic_graph_base_plateau_elliptic_sparse
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] :
    ∃ p₀ : ℕ, 7 ≤ p₀ ∧
    ∀ {p : ℕ}, Odd p → p₀ ≤ p →
      ∀ (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
      {L₁ L₂ δ a₀ r R ε w M : ℝ},
      0 < L₁ → 0 < L₂ → 0 < δ →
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
      ∀ (η εwidth : ℝ), 0 < η → 0 < εwidth →
      ∀ {q : ℝ} (hq : 0 < q) (hqr : q < r), r - (r - 1) / 8 ≤ q →
      (∀ (P v : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
        (t₀ hTrial bTrial μ : ℝ),
        GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
          t₀ hTrial bTrial μ →
      let Bext := trialBallCoefficientExtension eG 2060 R base
      let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
      let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
      let L := graphTrialBallGraphChart eG
      let Q := graphTrialBallWaveChart eW
      let Pwave := P ∘ graphTrialBallFastAngle eW
      let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
        ((q.1 • rate, acousticScale h δ q.1), q)
      let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
      let Vhill := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
      let strip := stripWidth (pulseExponent p) / Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      let Rcoeff := r - (r - 1) / 8
      let rKernel := (r - 1) / 160
      let outer := 1 + 9 * (r - 1) / 10
      let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
      let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
      let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
        (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      let b := graphTrialDensityRate p δ
      ∀ (n wGap : ℕ → ℝ) (S : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cGap Mmetric : ℝ),
        1 ≤ Mmetric →
        (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ z (ξ : Space),
          ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2) →
        (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ z (ξ : Space),
          ‖ξ‖ ^ 2 ≤ Mmetric ^ 2 * ∑ i, ∑ j, d h i j z * ξ i * ξ j) →
        Tendsto n atTop atTop → 0 < cGap → 0 < strip →
        (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) →
        (∀ i, ContDiff ℝ ∞ (S i) ∧ Function.Periodic (S i) Real.pi ∧
          (∀ θ, (S i θ).IsSymm) ∧
          ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
            (annularEnergyMatrix (S i ∘ Prod.snd) (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) →
      ∃ (hBasic C : ℝ) (ρ Cshift : ℕ → ℝ), 0 < hBasic ∧ 0 ≤ C ∧
        (∀ i, 0 < ρ i) ∧ (∀ i, 0 < Cshift i) ∧
        (∀ h ∈ Ioo (0 : ℝ) hTrial, h < hBasic → ∀ a ≥ t₀ + 2 * η,
          ∀ u : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) (Rcoeff + rKernel)),
            adjointBracketNorm (levelCoordinateTest u) ≤
              C * scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
                (graphJoinPhysicalPotential h δ (W h) Vhill) (b + 100 * δ) u))) ∧
        (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ i s,
          s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)) →
          ∀ u : weightedLevelCompactTests
            ((Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ i}),
            adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ Cshift i *
              (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
                (graphJoinPhysicalPotential h δ (W h) Vhill) s u)) +
                adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) ∧
        (∀ (Cb : ℝ) (σ : ℕ → ℕ), 100 * Mmetric ≤ Cb → StrictMono σ →
          let K := fun i ↦ n (σ i) / (2 * Real.pi)
          let width := fun i ↦ wGap (σ i) / (2 * Real.pi)
          (∀ i, 1 ≤ K i ∧ 2 < K i / Cb) →
          (∀ i j, i < j → Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) →
          100 * Cb < K 0 →
          (∀ i, 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1)) →
          (∀ i,
            let χ := levelGapRadialCutoff (n (σ i)) (wGap (σ i))
            (∀ k ∉ Icc (n (σ i) - wGap (σ i)) (n (σ i) + wGap (σ i)), χ k = 0) ∧
            (∀ k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i),
              χ ((2 * Real.pi) * k) = 1) ∧
            (∀ k, χ k ≠ 0 → ∀ θ,
              (annularEnergyMatrix (S (σ i) ∘ Prod.snd)
                (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) ∧
            ∀ j, ContDiff ℝ ∞ (levelGapProfiles Vhill (S (σ i)) χ j)) →
          ∀ (h : ℝ), h ∈ Ioo (0 : ℝ) hTrial → h ≤ Real.exp (-1) →
          (∀ a > t₀, ∀ (x ξ : Space) (i : ℕ),
            let H := sourceScheduleScale h δ a
            let k := Real.sqrt (levelMetricSq (levelScheduleMetric (d h) a x) (H • ξ))
            k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
            H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10)) →
          GraphJoinPlateauGapClause (B h) (d h) (graphJoinPhysicalPotential h δ (W h) Vhill)
            h δ b t₀ η Rcoeff rKernel Cb cGap εwidth (n ∘ σ) K width)) →
      ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
        ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
        0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
        (¬ ∃ (T' : ℝ) (v : ℝ → Space → ℝ),
          T < T' ∧ IsForwardSolution p u₀ u₁ T' v ∧
          ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
        (∀ L η : ℝ, 0 < η →
          ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|) := by
  obtain ⟨_, _, pGap, _, hGaps⟩ := exists_oscillator_levelGapFrozenForms
  refine ⟨max 7 pGap, le_max_left _ _, ?_⟩
  intro p ho hpmin rate eG eW L₁ L₂ δ aBase r R ε w M h₁ h₂ hδ hr hrR hε hw
    base hb hbase periods ps baseAt hbper hbranch hinv
  have hp : 1 < p := (by decide : 1 < 7).trans_le ((le_max_left _ _).trans hpmin)
  obtain ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast,
    corr, wave, hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper, hWper, hGjet, hGbd, hUjet, hUbd,
    hG103, hG103bd, hU200, hU200bd, hPwave, hPwaveBd, hAngleRaw, hProfilePos,
    t₀, hTrial, bTrial, μ, haBase, ht₀, hhTrial, hbTrial,
    hbTrial₁, hμ, hsOpen, hballIn, hbS, hPoly, hSmoothed, hAnchored, hcancel, hrealize⟩ :=
    exists_common_graph_trial_join_inputs hp ho rate eG eW h₁ h₂ hδ hr hrR hε hw
      base hb hbase hbper hbranch hinv
  have hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ aBase r R ε w M P v corr wave
      t₀ hTrial bTrial μ :=
    ⟨hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast, hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper,
      hWper, hGjet, hGbd, hUjet, hUbd, hG103, hG103bd, hU200, hU200bd, hPwave, hPwaveBd,
      hAngleRaw, hProfilePos, haBase, ht₀, hhTrial, hbTrial, hbTrial₁, hμ, hsOpen, hballIn, hbS,
      hPoly, hSmoothed, hAnchored, hcancel, hrealize⟩
  let Bext := trialBallCoefficientExtension eG 2060 R base
  let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
  let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
  let L := graphTrialBallGraphChart eG
  let Q := graphTrialBallWaveChart eW
  let Pwave := P ∘ graphTrialBallFastAngle eW
  let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
    ((q.1 • rate, acousticScale h δ q.1), q)
  let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
  have hBC : ContDiff ℝ (1101 : ℕ) Bext := by
    simpa only [trialGraphCoefficient, ite_true] using hGjet 0 (Finset.mem_insert_self _ _)
  have hBB (k : ℕ) (hk : k ≤ 1101) : ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ k Bext x‖ ≤ C := by
    simpa only [trialGraphCoefficient, ite_true] using hGbd 0 (Finset.mem_insert_self _ _) k hk
  have hFext (i : ℕ) (hi : i ∈ Finset.Icc 2 199) :
      ContDiff ℝ (1101 : ℕ) (Fext i) ∧ ∀ k ≤ 1101, ∃ C : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k (Fext i) x‖ ≤ C := by
    have hi₀ : i ≠ 0 := by
      have := (Finset.mem_Icc.mp hi).1
      omega
    have hi' : i ∈ insert 0 (Finset.Icc 2 199) := Finset.mem_insert_of_mem hi
    simpa only [trialGraphCoefficient, ite_eq_right hi₀] using And.intro (hGjet i hi') (hGbd i hi')
  obtain ⟨bResidual, hbResidual, _, hResidual⟩ :=
    exists_graph_trial_ball_join_residual_jets hp rate δ eG eW base corr wave hPC hleast.1.2 hP hv
      (zero_lt_one.trans hr) hrR.le (le_refl r) hε hw hbase hbeq hBC hBB hFext
      (fun i hi ↦ ⟨hUjet i hi, hUbd i hi⟩)
      (fun z a φ q hq ↦ ⟨(hcancel z a φ q hq).1, (hcancel z a φ q hq).2.2⟩)
  let bScale := min bTrial bResidual
  have hbScale : 0 < bScale := lt_min hbTrial hbResidual
  obtain ⟨hVs, hVper, hstrip, n, _, wGap, S, cGap, _, _, hcGap, _, _, _, _, hn, _, hgapForms⟩ :=
    hGaps ho ((le_max_right _ _).trans hpmin) hP hv hP₀ hv₀ hleast

  intro η εwidth hη hεwidth q hq hqr hqR hPhysical
  let Rcoeff := r - (r - 1) / 8
  let rKernel := (r - 1) / 160
  let outer := 1 + 9 * (r - 1) / 10
  let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
  let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
  let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
    (sourceScheduleScale h δ) (fun a ↦ P (1 / (δ * sourceScheduleScale h δ a)))
  let Vhill := fun a ↦ (p : ℝ) * P a ^ (p - 1)
  let b := graphTrialDensityRate p δ
  have hscale (k : ℝ) (hk : k ∈ Ioo (0 : ℝ) hTrial) := (hrealize k hk).2.1
  have hgraphs (k : ℝ) (hk : k ∈ Ioo (0 : ℝ) hTrial) :
      ∃ graph : RegularGraphTrial k δ t₀, graph.r = r ∧ w / 2 ≤ graph.wMin ∧
        ε / 2 ≤ graph.ε ∧ graph.ψ = ψ k ∧ graph.V = Φ k ∧ graph.P = P := by
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, hPmatch, _, _, hphase, hprofile, _⟩ := hrealize k hk
    exact ⟨graph, hrad, hmin.ge, hgap.ge, hphase, hprofile, hPmatch⟩
  have hAngle (q : (Angles × ℝ) × ST) : Pwave (Q q) = P q.1.2 :=
    congrArg P (graphTrialBallFastAngle_waveChart eW q)
  obtain ⟨c, D, Mmetric, Dβ, hc, hM, hcM, hδD, hDβ, hmetric⟩ :=
    exists_graph_join_uniform_ramp_constants rate L hη hq hqr (half_pos hw) (half_pos hε)
      b hscale hG103 hG103bd (fun k hk ↦ by
        obtain ⟨g, hr, hw, he, hp, _, _⟩ := hgraphs k hk
        exact ⟨g, hr, hw, he, hp⟩)
  obtain ⟨J, _, hJ⟩ :=
    exists_graph_join_uniform_frozen_profiles rate L Q hδ hη hq hqr (half_pos hw)
      (half_pos hε) p hPC hleast.1.2 hAngle hscale hG103 hG103bd hU200 hU200bd (fun k hk ↦ by
        obtain ⟨g, hr, hw, he, hp, hv, _⟩ := hgraphs k hk
        exact ⟨g, hr, hw, he, hp, hv⟩)
  obtain ⟨hBracket, C, ρ, Cshift, hhBracket, hC, hρ, hCshift, hBracketReal, hShiftReal, hGap⟩ :=
    hPhysical P v corr wave t₀ hTrial bTrial μ hData
      n wGap S cGap Mmetric hM (fun k hk ↦ (hmetric k hk).2.1)
      (fun k hk z ξ ↦ le_sq_mul_of_le_mul_sqrt hc hcM (sq_nonneg _) ((hmetric k hk).1 z ξ))
      hn hcGap hstrip (fun i ↦ (hgapForms i).2.2.2.1)
      (fun i ↦ (hgapForms i).2.2.2.2.2)

  obtain ⟨hBasic, Cbasic, hhBasic, hCbasic, hBasicReal⟩ :=
    exists_graph_join_realized_basic_of_bracket rate L Q hη hq hqr
      (half_pos hw) (half_pos hε) hhTrial ht₀ hδ hscale hG103 hG103bd hU200 hU200bd
      hp ho hP hv hP₀.ne' hAngle (ρ := Rcoeff + rKernel) (c := b + 100 * δ)
      (fun k hk ↦ by
        obtain ⟨g, hr, hw, he, hp, hv, _⟩ := hgraphs k hk
        exact ⟨g, hr, hw, he, hp, hv⟩) hhBracket hC hBracketReal
  let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) Vhill
  let Ω : Fin 2 → ℝ := 0
  let Ωε : ℝ := 1
  let θ : Fin 2 → AddCircle (2 * Real.pi) := 0
  let U := graphJoinTestBall outer
  have hball (q : CT) (hq : (levelPhysicalCoordinates q).2 ∈ ball (0 : Space) outer) : q.2 ∈ U := hq
  obtain ⟨Cb, σ, hrKernel, hCb10, hCbM, hσ, hKmono, _, hK₀, hKdata, hcenter,
    hKgap, hKsep, _, hannular, restricted, hrestricted, hrestrict,
    h, hh, hhTrial', hhBasic', hhsmall, hscale₀, hlogZero, hH⟩ :=
    exists_graph_join_first_cutoff_with_restricted_source (Cbasic := Cbasic) (M := Mmetric)
      (t₀ := t₀) (bScale := bScale) hp.le hn hcGap hεwidth
      (fun i ↦ (hgapForms i).2.2.2.1) hr hc hδ hδD hbScale hhTrial hhBasic
  let K := fun i ↦ n (σ i) / (2 * Real.pi)
  let width := fun i ↦ wGap (σ i) / (2 * Real.pi)
  have hCb : 1 ≤ Cb := (by norm_num : (1 : ℝ) ≤ 10).trans hCb10
  have hK (i : ℕ) : 1 ≤ K i := (hKdata i).1
  have hwidth (i : ℕ) : 0 < width i := (hKdata i).2.1
  have hsep (i : ℕ) : 2 < K i / Cb := (hKdata i).2.2
  have hKdouble (i : ℕ) : 2 * K i ≤ K (i + 1) := by
    refine le_trans ?_ (hKsep i (i + 1) (Nat.lt_succ_self i)).1
    apply mul_le_mul_of_nonneg_right _ ((hK i).trans' zero_le_one)
    exact (by norm_num : (2 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hCb10 _)
  have hh₁ : h ≤ 1 := hhsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hhT : h ∈ Ioo (0 : ℝ) hTrial := ⟨hh, hhTrial'⟩
  obtain ⟨_, _, graph, hrad, hgapGraph, hmin, _, hPmatch, hPgraph, _,
    hphase, hprofile, hangle, hProfileSmooth, _⟩ := hrealize h hhT
  let H := sourceScheduleScale h δ
  obtain ⟨_, hFixed, hGrowing⟩ :=
    graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH L hG103 hG103bd
  rw [← hphase] at hFixed hGrowing
  obtain ⟨MP, hPbound⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hPgraph.continuous).exists_norm_le
  have hPabs (φ : ℝ) : |graph.P φ| ≤ MP := hPbound _ (mem_range_self φ)
  have hΦeq : graph.V = Φ h := hprofile
  have hTrialJets := graph_trial_evaluated_profile_jets (R := graph.r) (wave := Uext)
    rate hh hH Q hangle
    ((abs_nonneg _).trans (hPabs 0)) hPabs hU200 hU200bd
  have hVlow : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 (Φ h) := hTrialJets.1
  have hVall : GraphSpatialJets t₀ graph.r (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ (Φ h) :=
    hTrialJets.2.2.1
  rw [← hΦeq] at hVlow hVall
  have hlow : GraphTrialSpatialJets graph graph.r (fun _ ↦ 1) 100 :=
    ⟨hFixed.1.spatial, hFixed.2.1, hFixed.2.2, hVlow⟩
  have hall : GraphTrialSpatialJets graph graph.r (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ :=
    ⟨hGrowing.1.spatial, hGrowing.2.1, hGrowing.2.2, hVall⟩
  obtain ⟨Ar, Dr, hAr, hDr, hEsmooth, hEsmall, hEjets⟩ := hResidual h hh
  let g := graph.joinGeometry
  let inner := graph.joinInnerSourceTrial
  have hinner : inner.r < graph.r :=
    g.r₀_lt_r₁.trans (g.r₁_lt_R.trans graph.joinCoefficientRadius_lt)
  have hlowInner : GraphTrialSpatialJets inner graph.r (fun _ ↦ 1) 100 :=
    ⟨hlow.phase, hlow.spatial_gradient, hlow.slope, hlow.trial⟩
  have hallInner : GraphTrialSpatialJets inner graph.r (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ :=
    ⟨hall.phase, hall.spatial_gradient, hall.slope, hall.trial⟩
  have hresScale {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) bScale) : s ∈ Ioc (0 : ℝ) bResidual :=
    ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  obtain ⟨Br, Lr, Jr, Ur, hBr, hLr, hJr, hUr, _, hsmall, hlowC, hRjets, hCjets, _⟩ :=
    exists_graph_trial_uncut_bounds hp rate hh hδ inner hinner hscale₀
      (graphTrialIndependentSmoothedGraph L Bext Fext) (graphTrialSmoothedProfile Q Pwave Uext)
      hphase hprofile graph.phase_smooth hProfileSmooth graph.spacelike_gap graph.slope_bounds
      hlowInner hallInner hAr hDr
      (fun a ha s hs ζ φ ↦ hrad ▸ hEsmooth a (ht₀.trans ha.le) s (hresScale hs) ζ φ)
      (fun a ha s hs ζ φ j hj x hx ↦ hEsmall a (ht₀.trans ha.le) s (hresScale hs) ζ φ j hj x
        (hrad ▸ hx))
      (fun a ha s hs ζ φ j x hx ↦ hEjets a (ht₀.trans ha.le) s (hresScale hs) ζ φ j x (hrad ▸ hx))
  obtain ⟨εsrc, CR, Cc, hεsrc, hSource⟩ :=
    graph.exists_join_inner_source_of_scale_bounds hp hh hCb zero_lt_one hH
      (hBr 0) hLr hJr hUr hsmall hlowC hRjets hCjets
  obtain ⟨εend, delayEnd, aMoment, hεend, _, haMoment, hEndpoint⟩ :=
    graph.exists_forward_blowup_of_tested_inverse hη (fun _ ↦ t₀ + 2 * η) hh hh₁ hδ hCb
      hp hPgraph hH rate L hphase hG103 hG103bd Q hangle hprofile hU200 hU200bd
  obtain ⟨Djet, hDjet, hMetricJets⟩ :=
    exists_graph_trial_all_metric_jets rate L hδ.le hη hq hqr (half_pos hw) (half_pos hε)
      (fun k hk ↦ (hrealize k hk).2.1)
      (fun i hi ↦ (hG103 i hi).of_le (by decide))
      (fun i hi j hj ↦ hG103bd i hi j (hj.trans (by decide)))
  obtain ⟨hTime, hJets⟩ := hMetricJets h hhT graph hrad hmin.ge hgapGraph.ge hphase

  obtain ⟨hEnergy, hBmatch, hdmatch, hVmatch, hWmatch⟩ := hJ h hhT Ω Ωε θ
  let aLate := t₀ + 2 * η
  have haLate : 0 ≤ aLate := add_nonneg ht₀ (mul_nonneg (by norm_num) hη.le)
  let εshift i := min (carrierScale h δ aLate) (ρ i)
  let Clarge i := 2 * Cshift i
  have hshift i : 0 < εshift i := lt_min (mul_pos hh (Real.exp_pos _)) (hρ i)
  have hlarge i : 0 < Clarge i := mul_pos zero_lt_two (hCshift i)

  obtain ⟨hell, hupp, hg₀, hg₁, hRamp⟩ := hmetric h hhT
  obtain ⟨GapCost, gapDelay, εgap, gapStart, hGapCost, hεgap, hGapBound⟩ :=
    hGap Cb σ hCbM hσ (fun i ↦ ⟨hK i, hsep i⟩) hKsep hK₀ hKgap
      (fun i ↦ by
        obtain ⟨_, _, _, hlo, _, hSmooth, hPer, _, hPos⟩ := hgapForms (σ i)
        exact levelGapFrozenProfiles_spec (n := n ∘ σ) (r := wGap ∘ σ)
          ((mul_pos hcGap (Real.exp_pos _)).trans_le hlo) hVs hSmooth hVper hPer hPos)
      h hhT hhsmall (fun a ha x ξ i hk ↦
        hannular ⟨(mul_pos hh (Real.exp_pos _)).le, hH a ha⟩ (hell (a, x))
          (fun j k ↦ hg₀ a j k x) hk)
  let Ssp := tsupport (graphSourceCutoff hq hqr)
  have hSsp : IsCompact Ssp := (graph_source_cutoff_spec hq hqr).2.1
  let xExterior : Space := (r + 1) • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hxExterior : xExterior ∉ Ssp := by
    intro hx
    have hb := (graph_source_cutoff_spec hq hqr).2.2.1 hx
    rw [mem_ball, dist_zero_right, norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one,
      mul_one, Real.norm_eq_abs, abs_of_pos (by linarith only [hr] : 0 < r + 1)] at hb
    linarith only [hb]
  have hmargin : Rcoeff + rKernel < outer := by
    dsimp only [Rcoeff, rKernel, outer]
    linarith only [hr]
  have hBphys (i : Fin 3) :
      (F h).B δ Ω Ωε h θ i ∘ levelPhysicalCoordinates.symm = B h i := by
    funext z
    exact (hBmatch (levelPhysicalCoordinates.symm z) i).trans
      (congrArg (B h i) (levelPhysicalCoordinates.apply_symm_apply z))
  have hdphys (i j : Fin 3) :
      (F h).b δ Ω Ωε h θ i j ∘ levelPhysicalCoordinates.symm = d h i j := by
    funext z
    exact (hdmatch (levelPhysicalCoordinates.symm z) i j).trans
      (congrArg (d h i j) (levelPhysicalCoordinates.apply_symm_apply z))
  have hds : (fun i j ↦ (F h).b δ Ω Ωε h θ i j ∘ levelPhysicalCoordinates.symm) = d h :=
    funext fun i ↦ funext (hdphys i)
  have hψeq : graph.ψ = ψ h := hphase
  have hψs : ContDiffOn ℝ ∞ (ψ h) (Ioi t₀ ×ˢ ball (0 : Space) r) := by
    rw [← hψeq, ← hrad]
    exact graph.phase_smooth
  have hΦs : ContDiffOn ℝ ∞ (Φ h) (Ioi t₀ ×ˢ ball (0 : Space) r) := by
    rw [← hΦeq, ← hrad]
    exact graph.trial_smooth
  have hSlope (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      0 < phaseGraphSlope 1 (ψ h) z := by
    rw [← hψeq]
    exact graph.slope_pos (by rwa [hrad])
  have hRadicand (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      0 < physicalGraphRadicand (ψ h) z := by
    rw [← hψeq]
    exact (sq_pos_of_pos graph.gap_pos).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le
        (graph.spacelike_gap z (by rwa [hrad])))
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHne (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hclock : ContDiff ℝ ∞ (fun a ↦ 1 / (δ * H a)) :=
    contDiff_const.div (contDiff_const.mul hHs) (fun a ↦ mul_ne_zero hδ.ne' (hHne a))
  have hWs : ContDiff ℝ ∞ (W h) :=
    contDiff_graph_global_potential hη hq hqr p hψs hΦs hHs.contDiffOn
      (hPC.comp hclock).contDiffOn (fun a _ ↦ hHne a) hSlope hRadicand
  have hBs (i : Fin 3) : ContDiff ℝ ∞ (B h i) := by
    rw [← hBphys i]
    exact (hEnergy.smooth_drift h hh θ i).comp levelPhysicalCoordinates.symm.contDiff
  have hDsm (i j : Fin 3) : ContDiff ℝ ∞ (d h i j) := by
    rw [← hdphys i j]
    exact (hEnergy.smooth_metric h hh θ i j).comp levelPhysicalCoordinates.symm.contDiff
  have hVeq : (fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        (F h).V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        (F h).W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)) = graphJoinPhysicalPotential h δ (W h) Vhill := by
    funext z
    rw [hVmatch, hWmatch, levelPhysicalCoordinates.apply_symm_apply]
    rfl
  have hVphys : ContDiff ℝ ∞ (graphJoinPhysicalPotential h δ (W h) Vhill) :=
    ((((hHs.inv hHne).pow 2).mul (hVs.comp hclock)).comp contDiff_fst).add hWs
  have hV := hVeq.symm ▸ hVphys
  have hfrozen (i : ℕ) (k : ℝ) (hk : 0 < k) (φ : Fin 2 → AddCircle (2 * Real.pi))
      (s : ℝ) (hs : s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)))
      (v : CT → ℂ) (hv : IsAdjointTest U v) (hsmall : ∀ x ∈ tsupport v, carrierScale k δ x.1 < εshift i) :
      adjointLargeNorm (carrierScale k δ) v ≤ Clarge i *
        (scalarL2Norm ((F h).operator δ Ω Ωε k φ s v) + adjointLowNorm (carrierScale k δ) v) :=
    graph_join_frozen_large_of_real hh hδ haLate (hCshift i).le hBs hDsm hVphys.continuous
      (hShiftReal h hhT i s hs) Ω Ωε hk φ hv hsmall
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hSchedule⟩ :=
    (F h).exists_graph_join_closed_tested_inverse_of_restricted_source
      (b := b) (Ssp := Ssp) (xExterior := xExterior) (R := Rcoeff) (outer := outer)
      hδ hEnergy hCbasic hSsp hc hM hcM hCbM hrKernel hmargin hball hK hKmono.monotone hwidth
      hsep (le_trans (le_abs_self δ) hδD) hDβ hrestricted hrestrict
      Djet εshift Clarge GapCost hDjet hshift hlarge hGapCost hfrozen
  let delayGap (i : ℕ) := (n (σ i) ^ 16 - Real.log h⁻¹) / δ
  let Msrc (i : ℕ) := max (CR (365 + i)) (∑ l ∈ Finset.Icc 2 p, |Cc l (365 + i)|)
  obtain ⟨aₛ, t, A, hs, haₛ, ht, hA, _, _, hStageGap, hhalf, hdelay, hlog,
    _, hstage, _, _, _, htail, hInverse⟩ :=
    hSchedule θ hh hhsmall hlogZero delayEnd (fun i ↦ max (delayGap i) (gapDelay i))
      Msrc εend (fun i ↦ min (εsrc i) (εgap i)) (max aMoment gapStart)
      (fun i ↦ (hεend i).1) (fun i ↦ lt_min (hεsrc i).1 (hεgap i))
  have haRequested : max aMoment gapStart ≤ aₛ := (le_max_left _ _).trans haₛ
  have haM : aMoment ≤ aₛ := (le_max_left _ _).trans haRequested
  have haCoeff : max (t₀ + 2 * η) 0 ≤ aₛ := haMoment.trans haM
  have haGap : max (max (t₀ + 2 * η) 0) gapStart ≤ aₛ :=
    max_le haCoeff ((le_max_right _ _).trans haRequested)
  have ha₀ : 0 ≤ aₛ := (le_max_right _ _).trans haCoeff
  have hstart : t₀ ≤ aₛ := (show t₀ ≤ t₀ + 2 * η by linarith only [hη]).trans
    ((le_max_left _ _).trans haCoeff)
  have hdelayK (i : ℕ) : (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i) := by
    apply ((div_le_iff₀ hδ).mpr ?_).trans (hhalf i)
    have hk := ((le_max_left (K i ^ 16) _).trans (le_max_left _ _)).trans (hlog i).le
    rw [levelDelayLog_eq hh] at hk
    linarith only [hk]
  have hwidthLate (i : ℕ) (a : ℝ) (ha : A i - Real.sqrt (A i) ≤ a) :
      (width i)⁻¹ ≤ (2 * Real.pi * cGap⁻¹) * H a ^ (-εwidth) :=
    graph_join_inv_cycle_width_le_of_angular_delay hh hδ hcGap hεwidth.le
      (hgapForms (σ i)).2.2.2.1 (hcenter i)
      ((le_max_left _ _).trans (hdelay i).2.le) (hhalf i) ha
  have hlogH (a : ℝ) (ha : aₛ ≤ a) : 1 ≤ Real.log (H a)⁻¹ := by
    have hlogh := Real.log_le_log hh hhsmall
    rw [Real.log_exp] at hlogh
    change 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹
    rw [log_inv_sourceScheduleScale hh, Real.log_inv]
    linarith only [hlogh, mul_nonneg hδ.le (ha₀.trans ha)]
  have hext (a : ℝ) (x : Space) (hx : x ∉ Ssp) (i j : Fin 3) :
      d h i j (a, x) = d h i j (a, xExterior) :=
    ((graph_global_coefficients_eq_exterior (η := η) hq hqr p (ψ h) (Φ h)
      H (fun s ↦ P (1 / (δ * H s))) (z := (a, x)) hx).2.1 i j).trans
      ((graph_global_coefficients_eq_exterior (η := η) hq hqr p (ψ h) (Φ h)
        H (fun s ↦ P (1 / (δ * H s))) (z := (a, xExterior)) hxExterior).2.1 i j).symm
  have hRadius : graph.joinCoefficientRadius = Rcoeff := by
    unfold RegularGraphTrial.joinCoefficientRadius
    rw [hrad]
  have hdGraph : graphGlobalMatrix t₀ η hq hqr graph.ψ = d h := by
    rw [hψeq]
  have hTime₂ (x : Space) : ContDiff ℝ 2 (fun a ↦ levelScheduleMetric (d h) a x) := by
    rw [← hdGraph]
    exact (hTime x).of_le (by simp)
  have hBasicTest :
      ∀ v : weightedLevelCompactTests (Ioi aₛ ×ˢ closedBall (0 : Space) (Rcoeff + rKernel)),
        adjointBracketNorm (levelCoordinateTest v) +
          adjointTruncatedTimeNorm (carrierScale h δ) (levelCoordinateTest v) ≤
          Cbasic * scalarL2Norm ((F h).operator δ Ω Ωε h θ (b + 100 * δ) (levelCoordinateTest v)) := by
    intro v
    rw [graph_join_realized_operator_match hh hδ.ne' (B h) (d h) (W h) Vhill Ω Ωε θ,
      graph_join_realized_coordinate_operator hBs hDsm v.property.1]
    exact hBasicReal h hhT hhBasic' aₛ ((le_max_left _ _).trans haCoeff) v
  obtain ⟨S₀, hS₀, hJ₀, hpair₀⟩ := hInverse (a₀ := aₛ) le_rfl hBasicTest hV
      (by simpa only [hdphys] using hell) (by simpa only [hdphys] using hupp)
      (by simpa only [hdphys] using hext) (by simpa only [hds] using hTime₂)
      (by simpa only [hdphys] using hg₀) (by simpa only [hdphys] using hg₁)
      (by
        simp only [hBphys, hdphys]
        exact fun a ha ↦ hRamp a (((le_max_left _ _).trans haCoeff).trans_lt ha))
      (by
        rw [hds, ← hdGraph]
        exact fun a ha ↦ hJets (delayedLevelCount A hs a) a ha)
      (by
        simpa only [hBphys, hdphys, hVeq] using
          (hGapBound A t hs ht hA hStageGap
            (fun i ↦ (le_max_left _ _).trans (hdelay i).2.le)
            (fun i ↦ (le_max_right _ _).trans (hdelay i).2.le) hwidthLate aₛ haGap
            (fun a ha ↦ (htail a ha).2.le.trans (min_le_right _ _))
            (fun i a ha ↦ (hstage i a ha).2.2.2.1.le.trans (min_le_right _ _))))
  have hqr' : q < graph.r := by rw [hrad]; exact hqr
  have hjq : graph.joinCoefficientRadius ≤ q := hRadius.trans_le hqR
  have hBq (z : ST) (i : Fin 3) : graphGlobalDrift t₀ η hq hqr' graph.ψ z i = B h i z := by
    rw [hψeq]
    exact graph_join_realized_congr_radii
      (fun hr hR ↦ graphGlobalDrift t₀ η hr hR (ψ h) z i) hq hqr' hq hqr rfl hrad
  have hdq : graphGlobalMatrix t₀ η hq hqr' graph.ψ = d h := by
    rw [hψeq]
    exact graph_join_realized_congr_radii
      (fun hr hR ↦ graphGlobalMatrix t₀ η hr hR (ψ h)) hq hqr' hq hqr rfl hrad
  have hWq : graphGlobalPotential t₀ η hq hqr' p graph.ψ graph.V (sourceScheduleScale h δ)
      (fun s ↦ graph.P (1 / (δ * sourceScheduleScale h δ s))) = W h := by
    rw [hψeq, hΦeq, hPmatch]
    exact graph_join_realized_congr_radii
      (fun hr hR ↦ graphGlobalPotential t₀ η hr hR p (ψ h) (Φ h) (sourceScheduleScale h δ)
        (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))) hq hqr' hq hqr rfl hrad
  have hInv := graph.join_plateau_eventually_tested_inverse p hη hh hδ.ne' hPgraph hq hqr' hjq
    ((le_max_left _ _).trans haCoeff) hRadius.le
    (B := fun i ↦ (F h).B δ Ω Ωε h θ i ∘ levelPhysicalCoordinates.symm)
    (g := fun i j ↦ (F h).b δ Ω Ωε h θ i j ∘ levelPhysicalCoordinates.symm)
    (V := fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        (F h).V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        (F h).W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z))
    (fun i ↦ (hEnergy.smooth_drift h hh θ i).comp levelPhysicalCoordinates.symm.contDiff)
    (fun i j ↦ (hEnergy.smooth_metric h hh θ i j).comp levelPhysicalCoordinates.symm.contDiff)
    (fun i z ↦ (congrFun (hBphys i) z).trans (hBq z i).symm)
    (fun i j z ↦ (congrFun (hdphys i j) z).trans (by rw [hdq]))
    (fun z ↦ (congrFun hVeq z).trans (by rw [hWq, hPmatch]))
    (weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹)
    (weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb) S₀ hS₀ hJ₀ hpair₀
  refine hEndpoint A t K ht (fun i ↦ zero_le_four.trans (hA i).le) hs hStageGap
    (fun i ↦ (hdelay i).1.le.trans (hhalf i)) hdelayK hK hKdouble hKgap
    (fun i a ha ↦ (hstage i a ha).2.2.1.le) aₛ hstart ha₀ hlogH ?_ hInv
  intro a ha
  obtain ⟨src, _, _⟩ := hSource _ K (smoothStageIncrement A t δ) a (hstart.trans ha)
    (fun s hs' ↦ (htail s (ha.trans hs'.le)).2.le.trans (min_le_left _ _))
    (fun s hs' i _ ↦ ⟨hK i, (smoothStageIncrement_bounds (ht i) (zero_le_four.trans (hA i).le)
      hh hh₁ hδ.le (ha₀.trans (ha.trans hs'.le))).2.2⟩)
  exact ⟨src⟩

section Punctured

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- The elliptic physical estimates `GraphJoinEllipticPlateauEstimatesAt`, with
the gap clause demanded only for sparse selections: `100 * Cb < K 0` and
`10⁵ p Cb⁴ K i < K (i + 1)`. -/
@[expose] def GraphJoinEllipticSparsePlateauEstimatesAt (p : ℕ) (rate : Angles)
    (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave) (L₁ L₂ δ : ℝ) {r : ℝ} (hr : 1 < r)
    (R ε : ℝ) (base : Slow → ℝ) (η εwidth M : ℝ) : Prop :=
  ∀ (P v : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
    (t₀ hTrial bTrial μ : ℝ),
    GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P v corr wave
      t₀ hTrial bTrial μ →
  let Bext := trialBallCoefficientExtension eG 2060 R base
  let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
  let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
  let L := graphTrialBallGraphChart eG
  let Q := graphTrialBallWaveChart eW
  let Pwave := P ∘ graphTrialBallFastAngle eW
  let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
    ((q.1 • rate, acousticScale h δ q.1), q)
  let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
  let Vhill := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
  let strip := stripWidth (pulseExponent p) / Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
  let Rcoeff := r - (r - 1) / 8
  let rKernel := (r - 1) / 160
  let outer := 1 + 9 * (r - 1) / 10
  let q := 1 + 15 * (r - 1) / 16
  let hq : 0 < q := by dsimp only [q]; linarith only [hr]
  let hqr : q < r := by dsimp only [q]; linarith only [hr]
  let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
  let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
  let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
    (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
  let b := graphTrialDensityRate p δ
  ∀ (n wGap : ℕ → ℝ) (S : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cGap Mmetric : ℝ),
    1 ≤ Mmetric →
    (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ z (ξ : Space),
      ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2) →
    (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ z (ξ : Space),
      ‖ξ‖ ^ 2 ≤ Mmetric ^ 2 * ∑ i, ∑ j, d h i j z * ξ i * ξ j) →
    Tendsto n atTop atTop → 0 < cGap → 0 < strip →
    (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) →
    (∀ i, ContDiff ℝ ∞ (S i) ∧ Function.Periodic (S i) Real.pi ∧
      (∀ θ, (S i θ).IsSymm) ∧
      ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
        (annularEnergyMatrix (S i ∘ Prod.snd) (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) →
  ∃ (hBasic C : ℝ) (ρ Cshift : ℕ → ℝ), 0 < hBasic ∧ 0 ≤ C ∧
    (∀ i, 0 < ρ i) ∧ (∀ i, 0 < Cshift i) ∧
    (∀ h ∈ Ioo (0 : ℝ) hTrial, h < hBasic →
      ∀ u : weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) (Rcoeff + rKernel)),
        adjointBracketNorm (levelCoordinateTest u) ≤
          C * scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) Vhill) (b + 100 * δ) u))) ∧
    (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ i s,
      s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)) →
      ∀ u : weightedLevelCompactTests
        ((Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ i}),
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ Cshift i *
          (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
            (graphJoinPhysicalPotential h δ (W h) Vhill) s u)) +
            adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) ∧
    (∀ (Cb : ℝ) (σ : ℕ → ℕ), 100 * Mmetric ≤ Cb → StrictMono σ →
      let K := fun i ↦ n (σ i) / (2 * Real.pi)
      let width := fun i ↦ wGap (σ i) / (2 * Real.pi)
      (∀ i, 1 ≤ K i ∧ 2 < K i / Cb) →
      (∀ i j, i < j → Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) →
      100 * Cb < K 0 →
      (∀ i, 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1)) →
      (∀ i,
        let χ := levelGapRadialCutoff (n (σ i)) (wGap (σ i))
        (∀ k ∉ Icc (n (σ i) - wGap (σ i)) (n (σ i) + wGap (σ i)), χ k = 0) ∧
        (∀ k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i),
          χ ((2 * Real.pi) * k) = 1) ∧
        (∀ k, χ k ≠ 0 → ∀ θ,
          (annularEnergyMatrix (S (σ i) ∘ Prod.snd)
            (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) ∧
        ∀ j, ContDiff ℝ ∞ (levelGapProfiles Vhill (S (σ i)) χ j)) →
      ∀ (h : ℝ), h ∈ Ioo (0 : ℝ) hTrial → h ≤ Real.exp (-1) →
      (∀ a > t₀, ∀ (x ξ : Space) (i : ℕ),
        let H := sourceScheduleScale h δ a
        let k := Real.sqrt (levelMetricSq (levelScheduleMetric (d h) a x) (H • ξ))
        k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10)) →
      GraphJoinPlateauGapClause (B h) (d h) (graphJoinPhysicalPotential h δ (W h) Vhill)
        h δ b t₀ η Rcoeff rKernel Cb cGap εwidth (n ∘ σ) K width)

/-- The punctured elliptic endpoint
(`exists_forward_blowup_of_periodic_graph_base_elliptic_punctured`) with the
sparse estimates `GraphJoinEllipticSparsePlateauEstimatesAt`. -/
theorem exists_forward_blowup_of_periodic_graph_base_elliptic_sparse_punctured :
    ∃ p₀ : ℕ, 7 ≤ p₀ ∧
    ∀ {p : ℕ}, Odd p → p₀ ≤ p →
      ∀ (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
      {L₁ L₂ δ r R ε : ℝ}, 0 < L₁ → 0 < L₂ → 0 < δ →
      ∀ (hr : 1 < r), r < R → 0 < ε →
      ∀ (base : Slow → ℝ), ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) base →
      let periods : Set Angles := {(L₁, 0), (0, L₂)}
      let ps := (fun a : Angles ↦ (a, (0 : Space))) '' periods
      let baseAt := fun θ ↦ graphTrialBallSlowSlice rate θ base
      (∀ θ ∈ periods, Periodic base (θ, 0)) →
      (∀ θ y, y ∈ ball (0 : Space) R →
        (let u := gradient (fun x ↦ base (θ, x)) y
         ‖u‖ + ε ≤ 1 - ⟪u, y⟫) ∧ 1 / 2 ≤ phaseGraphSlope 1 (baseAt θ) (0, y)) →
      (∀ θ y, y ∈ ball (0 : Space) R → y ≠ 0 →
        graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ baseAt θ q.1) ((0, y), 0) = 0) →
      (∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
        TrialSlowJets ps (trialWaveBallOrder n) b B →
        ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ TrialSlowJets ps (trialPhaseBallOrder (n - 1)) u K ∧
          ∀ θ y, y ∈ closedBall (0 : Space) R →
            graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
              (((n - 1 : ℕ) : ℝ) * δ) (baseAt θ)
              (graphTrialBallSlowSlice rate θ u) (0, y) = b (θ, y)) →
      ∀ (η εwidth M : ℝ), 0 < η → 0 < εwidth →
      (∀ θ y, y ∈ closedBall (0 : Space) R → phaseGraphSlope 1 (baseAt θ) (0, y) ≤ M) →
      GraphJoinEllipticSparsePlateauEstimatesAt p rate eG eW L₁ L₂ δ hr R ε base η εwidth M →
      ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
        ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
        0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
        (¬ ∃ (T' : ℝ) (v : ℝ → Space → ℝ),
          T < T' ∧ IsForwardSolution p u₀ u₁ T' v ∧
          ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
        (∀ L η : ℝ, 0 < η →
          ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|) := by
  obtain ⟨p₀, hp₀, hend⟩ :=
    exists_forward_blowup_of_periodic_graph_base_plateau_elliptic_sparse (G := G) (Y := Y)
  refine ⟨p₀, hp₀, ?_⟩
  intro p ho hp rate eG eW L₁ L₂ δ r R ε h₁ h₂ hδ hr hrR hε base hb periods ps baseAt hper
    hmarg heq hinv η εwidth M hη hεwidth hM hPhysical
  have hR := zero_lt_one.trans (hr.trans hrR)
  have horder : (2 : ℕ) ≤ trialWaveBallOrder 2 + 3 := by omega
  have hb₂ : ContDiff ℝ 2 base := hb.of_le (Nat.cast_le.mpr horder)
  have hb₁ : ContDiff ℝ 1 base := hb₂.of_le one_le_two
  refine hend ho hp rate eG eW (a₀ := 0) (w := 1 / 2) (M := M) h₁ h₂ hδ hr hrR hε (by norm_num)
    base hb ?_ hper ?_ hinv η εwidth hη hεwidth (q := 1 + 15 * (r - 1) / 16)
    (by linarith only [hr]) (by linarith only [hr]) (by linarith only [hr]) ?_
  · intro θ z hz
    have hy := ball_subset_ball hrR.le hz.2
    rw [graph_join_centered_slope rate θ base (hb₁.differentiable one_ne_zero)]
    exact ⟨(hmarg θ z.2 hy).1, (hmarg θ z.2 hy).2, hM θ z.2 (ball_subset_closedBall hy)⟩
  · intro θ
    have hs : ContDiff ℝ 2 (baseAt θ) :=
      hb₂.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)
    refine graphTrialFrozen_closedBall hR hε (fun _ _ ↦ hs.contDiffAt)
      (fun y hy ↦ ?_) (fun y hy ↦ (hmarg θ y hy).2) (fun y hy hne ↦ heq θ y hy hne)
    simpa only [baseAt, graphTrialBallSlowSlice, zero_smul, zero_add] using (hmarg θ y hy).1
  · intro P v corr wave t₀ hTrial bTrial μ hd Bext Fext Uext L Q Pwave ψ Φ Vhill strip
      Rcoeff rKernel outer B d W b n wGap S cGap Mmetric hMmetric hmetric hlower
      hn hc hstrip hwGap hforms
    obtain ⟨hBasic, C, ρ, Cshift, hhBasic, hC, hρ, hCshift, hbr, hlarge, hgap⟩ :=
      hPhysical P v corr wave t₀ hTrial bTrial μ hd n wGap S cGap Mmetric
        hMmetric hmetric hlower hn hc hstrip hwGap hforms
    refine ⟨hBasic, C, ρ, Cshift, hhBasic, hC, hρ, hCshift, ?_, hlarge, hgap⟩
    intro h hh hsmall a ha u
    let u' : weightedLevelCompactTests
        (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) (Rcoeff + rKernel)) :=
      ⟨u, u.property.1, u.property.2.1, u.property.2.2.trans
        (prod_mono (fun _ hx ↦ ha.trans_lt hx) Subset.rfl)⟩
    exact hbr h hh hsmall u'

end Punctured

/-- The exponent threshold of the sparse elliptic punctured endpoint with
model spaces `ℝ⁵` and `ℝ⁶`. -/
@[expose] def gapFreeEllipticPlateauBlowupThreshold : ℕ :=
  Classical.choose (exists_forward_blowup_of_periodic_graph_base_elliptic_sparse_punctured
    (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))

theorem seven_le_gapFreeEllipticPlateauBlowupThreshold :
    7 ≤ gapFreeEllipticPlateauBlowupThreshold :=
  (Classical.choose_spec (exists_forward_blowup_of_periodic_graph_base_elliptic_sparse_punctured
    (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))).1

/-- Section 8.11 and Section 9.2, Lemma 9.4: for a member `base δ` with `δ` below the cap of the
family inverse, the vanishing limit measures give the sparse elliptic estimates. The basic and
large-shift estimates come from `exists_graph_join_plateau_endpoint_clauses_of_family_inverse`, the
gap clause from `graph_join_plateau_gap_clause_of_endpoint_scheduled_annular_elliptic`, whose
annular input holds under the sparse margins. -/
theorem graphJoinEllipticSparsePlateauEstimatesAt_of_limit_measures {p : ℕ} (ho : Odd p)
    (rate : Angles) {L₁ L₂ R ε η εwidth M δ r : ℝ} {base : ℝ → Slow → ℝ} (hr : 1 < r)
    (hrR : r ≤ R) (hε : 0 < ε) (hη : 0 < η)
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ}
    (hκcomp : 0 < κcomp) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hEllcomp : ∀ θ ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x))
    {δcap : ℝ} (hδ : δ ∈ Ioc 0 δcap)
    (hclose : ∀ {δ : ℝ}, δ ∈ Ioc 0 δcap →
      ∀ {a₀ R ε w M : ℝ}, r ≤ R → 0 < ε → 0 < w →
      (∀ (θ : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
        (let u := gradient (fun y ↦ base δ (θ, y)) z.2
         ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
        w ≤ phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ∧
        phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ≤ M) →
      ∀ {L₁ L₂ t₀ h₀ b μ η : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ},
      GraphJoinRealizedTrialData p rate conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv
        (base δ) L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ →
      0 < η → ∀ {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ},
      0 < κcomp → ContDiff ℝ ∞ Bcomp →
      (∀ θ ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x)) →
      let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph
        (graphTrialBallGraphChart conditionalBlowupSlowEquiv)
        (trialBallCoefficientExtension conditionalBlowupSlowEquiv 2060 R (base δ))
        (fun i ↦ trialBallCoefficientExtension conditionalBlowupSlowEquiv
          (trialPhaseBallOrder i) R (corr i))
        ((z.1 • rate, acousticScale h δ z.1), z)
      let Φ (h : ℝ) := graphTrialSmoothedProfile (graphTrialBallWaveChart conditionalBlowupWaveEquiv)
        (P ∘ graphTrialBallFastAngle conditionalBlowupWaveEquiv)
        (fun i ↦ trialBallCoefficientExtension conditionalBlowupWaveEquiv
          (trialWaveBallOrder i) R (wave i)) ∘ graphTrialClock rate h δ
      let q := 1 + 15 * (r - 1) / 16
      let hq : 0 < q := by dsimp only [q]; linarith only [hr]
      let hqr : q < r := by dsimp only [q]; linarith only [hr]
      let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
      let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
      let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
        (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
      let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
      let gm (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
      let a := t₀ + 2 * η
      let outer := 1 + 9 * (r - 1) / 10
      let houter : 0 < outer := by dsimp only [outer]; linarith only [hr]
      let c := graphTrialDensityRate p δ + 100 * δ
      let U := weightedLevelCompactTests
        (Ioi a ×ˢ closedBall (0 : Space) (r - (r - 1) / 8 + (r - 1) / 160))
      let residual (h : ℝ) (u : U) := scalarL2Norm (levelCoordinateTest
        (physicalLevelOperator (B h) (d h) (graphJoinPhysicalPotential h δ (W h) V) c u))
      (∀ (h : ℕ → ℝ) (u : ℕ → U),
        (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
          IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
        Tendsto h atTop (𝓝 0) → Tendsto (fun n ↦ residual (h n) (u n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0) →
        ∀ (σ : ℕ → ℕ) (ν : Fin 4 → Measure (weylPolynomialTestSet (outer + 1)
            (closedBall (0 : Space) 1))), StrictMono σ →
          (∀ j, IsFiniteMeasure (ν j)) →
          (∀ j {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q →
            Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
              (graphSourceCutoff houter (lt_add_one outer))
              (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) Q
              (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h (σ n)) δ)
              (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
              (weylLpPolarization (fun z : ST ↦ scalarBracketFrequency z.2 •
                scalarSpatialFourier (levelCoordinateTest (u (σ n))) z) 0 j)) atTop
              (𝓝 (∫ x : weylPolynomialTestSet (outer + 1) (closedBall (0 : Space) 1),
                Q x ∂ν j))) → ν 0 + ν 1 = 0) →
      (∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c (c + (i + 1 : ℕ) * (δ / 32)) a outer
        houter rate L₁ L₂ Bcomp F gm), S.μPlus = 0 ∧ S.μMinus = 0) →
      ∃ (hBasic C : ℝ) (ρ Cshift : ℕ → ℝ), 0 < hBasic ∧ 0 ≤ C ∧
        (∀ i, 0 < ρ i) ∧ (∀ i, 0 < Cshift i) ∧
        (∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ u : U,
          adjointBracketNorm (levelCoordinateTest u) ≤ C * residual h u) ∧
        (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ i s, s ∈ Icc c (c + (i + 1 : ℕ) * (δ / 32)) →
          ∀ u : weightedLevelCompactTests
            ((Ioi a ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ i}),
            adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ Cshift i *
              (scalarL2Norm (levelCoordinateTest (physicalLevelOperator (B h) (d h)
                (graphJoinPhysicalPotential h δ (W h) V) s u)) +
                adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))))
    (hbase : ∀ (θ : Angles) (z : ST), z ∈ Ioi (0 : ℝ) ×ˢ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base δ (θ, y)) z.2
       ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
      1 / 2 ≤ phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ∧
      phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ≤ M)
    (hvan : GraphJoinPlateauLimitMeasuresVanish p rate conditionalBlowupSlowEquiv
        conditionalBlowupWaveEquiv L₁ L₂ δ hr R ε (base δ) η Bcomp) :
    GraphJoinEllipticSparsePlateauEstimatesAt p rate conditionalBlowupSlowEquiv
      conditionalBlowupWaveEquiv L₁ L₂ δ hr R ε (base δ) η εwidth M := by
  intro P v corr wave t₀ hTrial bTrial μ hData Bext Fext Uext L Q Pwave ψ Φ Vhill strip
    Rcoeff rKernel outer q hq hqr B d W b n wGap S cGap Mmetric hMm hup hlow hn hcGap hstrip
    hwGap hforms
  have hv := hvan M P v corr wave t₀ hTrial bTrial μ hData
  obtain ⟨hBasic, C, ρ, Cshift, hB0, hC0, hρ, hCs, hbas, hlg⟩ :=
    hclose hδ hrR hε (by norm_num : (0 : ℝ) < 1 / 2) hbase hData hη hκcomp hBcomp
      hEllcomp hv.1 hv.2
  refine ⟨hBasic, C, ρ, Cshift, hB0, hC0, hρ, hCs, hbas, hlg, ?_⟩
  intro Cb σ hCb hσ K width hK hsep hK₀ hgap _ h hh hh₁ _
  have hcert (i : ℕ) := And.intro (hforms i).1 (And.intro (hforms i).2.1 (hforms i).2.2.2)
  obtain ⟨y₀, hy₀, hred⟩ := graph_join_plateau_gap_clause_of_endpoint_scheduled_annular_elliptic
    hData hδ.1 hη hr hε hh hh₁ hMm (hup h hh) (hlow h hh)
  obtain ⟨hclause, hannular⟩ := hred n wGap S cGap strip hcGap hwGap hcert Cb σ εwidth hCb
    (fun i ↦ (hK i).2) (fun i j hij ↦ (hsep i j hij).2)
  exact hclause (hannular ho hK₀ hgap)

/-- **Finite-time blowup from a damping family of bases, without the Section 9.2 input** (Theorem 3;
Theorem 5; Lemma 9.4; Section 9.4). As `exists_finite_time_blowup_of_plateau_limit_measures_family`,
but the signed annular bounds `GraphJoinPlateauAnnularBounds` are not assumed: the endpoint selects
sparse Hill gaps, for which the gap clause is proved. The hypotheses are the `C⁴⁸` family limit, the
right inverse for `base 0`, and, for small `δ`, the base inputs, shifted solves and vanishing limit
measures. -/
theorem exists_finite_time_blowup_of_limit_measures_family_gap_free {p : ℕ} (ho : Odd p)
    (hp : gapFreeEllipticPlateauBlowupThreshold ≤ p) (rate : Angles)
    {L₁ L₂ R ε η εwidth κcomp : ℝ} (base : ℝ → Slow → ℝ) (hR : 1 < R) (hη : 0 < η)
    (hεwidth : 0 < εwidth) {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hκcomp : 0 < κcomp) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hEllcomp : ∀ θ ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x))
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) (conditionalBlowupRadius R)
      (fun _ z ↦ base 0 (z.1 • rate, z.2)))
    (hsmall : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁,
      GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ) ∧
      GraphJoinShiftedSolves p rate L₁ L₂ δ R (base δ) ∧
      GraphJoinPlateauLimitMeasuresVanish p rate conditionalBlowupSlowEquiv
        conditionalBlowupWaveEquiv L₁ L₂ δ (one_lt_conditionalBlowupRadius hR) R ε (base δ)
        η Bcomp) :
    ∃ (p : ℕ) (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      Odd p ∧ 5 < p ∧
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M δ : ℝ, 0 < δ →
        ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  have hr := one_lt_conditionalBlowupRadius hR
  have hrR := conditionalBlowupRadius_lt hR
  have h7 : 7 ≤ p := seven_le_gapFreeEllipticPlateauBlowupThreshold.trans hp
  obtain ⟨δcap, hδcap, hclose⟩ := exists_graph_join_plateau_endpoint_clauses_of_family_inverse
    ho h7 rate conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv hr
    (graphCarrierTimeLineRightInverse_family_of_base_zero hlim hinv)
  obtain ⟨δ₁, hδ₁, hall⟩ := hsmall
  obtain ⟨δ, hδ, hδ₁'⟩ : ∃ δ, δ ∈ Ioc 0 δcap ∧ δ ∈ Ioc 0 δ₁ :=
    ⟨min δcap δ₁, ⟨lt_min hδcap hδ₁, min_le_left ..⟩, ⟨lt_min hδcap hδ₁, min_le_right ..⟩⟩
  obtain ⟨hA, hB, hvan⟩ := hall δ hδ₁'
  obtain ⟨h₁, h₂, hδ', _, hε, hb, hper, hmarg, heq⟩ := hA
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hb₁ : ContDiff ℝ 1 (base δ) :=
    hb.of_le (by exact_mod_cast (by omega : 1 ≤ trialWaveBallOrder 2 + 3))
  obtain ⟨M, hM⟩ := exists_graph_join_base_slope_upper rate hb₁ h₁ h₂ hR₀
    (hper (L₁, 0) (by simp)) (hper (0, L₂) (by simp))
  have hbase (θ : Angles) (z : ST) (hz : z ∈ Ioi (0 : ℝ) ×ˢ ball (0 : Space)
      (conditionalBlowupRadius R)) :
      (let u := gradient (fun y ↦ base δ (θ, y)) z.2
       ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
      1 / 2 ≤ phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ∧
      phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ≤ M := by
    have hy := ball_subset_ball hrR.le hz.2
    rw [graph_join_centered_slope rate θ (base δ) (hb₁.differentiable one_ne_zero)]
    exact ⟨(hmarg θ z.2 hy).1, (hmarg θ z.2 hy).2, hM θ z.2 (ball_subset_closedBall hy)⟩
  have hAt := graphJoinEllipticSparsePlateauEstimatesAt_of_limit_measures (εwidth := εwidth)
    ho rate hr hrR.le hε hη hκcomp hBcomp hEllcomp hδ hclose hbase hvan
  obtain ⟨u₀, u₁, T, u, hu₀, hc₀, hu₁, hc₁, hT, hsol, hmax, hblow⟩ :=
    (Classical.choose_spec (exists_forward_blowup_of_periodic_graph_base_elliptic_sparse_punctured
      (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))).2 ho hp rate
      conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv h₁ h₂ hδ' hr hrR hε (base δ) hb hper
      hmarg heq hB η εwidth M hη hεwidth hM hAt
  exact ⟨p, u₀, u₁, T, u, ho, by omega, hu₀, hc₀, hu₁, hc₁, hT, hsol, hmax, hblow⟩

end NLW
