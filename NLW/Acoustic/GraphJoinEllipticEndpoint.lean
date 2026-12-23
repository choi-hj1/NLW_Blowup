module

public import NLW.Acoustic.GraphJoinPlateauEndpoint
public import NLW.Acoustic.GraphJoinPlateauClosing
public import NLW.Scalar.LevelGapClauseReduction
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

/-! # The enlarged-plateau endpoint with an elliptic metric constant

`GraphJoinPlateauPhysicalEstimates` quantifies over every upper metric bound `Mmetric`, whereas the
Section 9.2 gap reduction needs `Cb ≥ 100 * Mgeo` for a constant `Mgeo` controlling the metric from
above and its ellipticity from below. The endpoint chooses `Mmetric` itself, from
`exists_graph_join_uniform_ramp_constants`; that constant satisfies `1 ≤ Mmetric * √c` for the
uniform ellipticity constant `c`, hence also `‖ξ‖² ≤ Mmetric² ∑ dᵢⱼ ξᵢ ξⱼ`. So the weaker predicate
`GraphJoinEllipticPlateauEstimates`, which only asks for elliptic `Mmetric`, suffices for the
endpoint.

We also provide an elliptic version of the gap clause reduction and the
forward-blowup endpoints built on it. The last theorem,
`exists_finite_time_blowup_of_elliptic_plateau_inputs`, is stated for one base and one `δ`; it
assumes the estimates at this `δ`. The closing step for the limit measures gives these estimates
only for `δ` below a cap. For one fixed base the base inputs hold for at most one `δ`, which need
not lie below the cap. So this step is combined with the endpoint only for a family `base δ`,
with the cap chosen before `δ`, in `NLW.Acoustic.GraphJoinDampingFamily`.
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
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)

/-- An upper constant `M` with `1 ≤ M * √c` over an ellipticity constant `c`
also controls the reciprocal ellipticity. -/
theorem le_sq_mul_of_le_mul_sqrt {c M x S : ℝ} (hc : 0 < c) (hcM : 1 ≤ M * Real.sqrt c)
    (hx : 0 ≤ x) (hS : c * x ≤ S) : x ≤ M ^ 2 * S := by
  have h1 : 1 ≤ M ^ 2 * c := by
    have h := one_le_pow₀ (n := 2) hcM
    rwa [mul_pow, Real.sq_sqrt hc.le] at h
  calc x = 1 * x := (one_mul x).symm
    _ ≤ (M ^ 2 * c) * x := mul_le_mul_of_nonneg_right h1 hx
    _ = M ^ 2 * (c * x) := by ring
    _ ≤ M ^ 2 * S := mul_le_mul_of_nonneg_left hS (sq_nonneg M)

/-- The finite maximal forward endpoint for the realized normalized trials with the coefficient
plateau `q` (Sections 8.11 and 9.2), as `exists_forward_blowup_of_periodic_graph_base_plateau`, but
the physical estimates are only required for metric constants `Mmetric` that also satisfy `‖ξ‖² ≤
Mmetric² ∑ dᵢⱼ ξᵢ ξⱼ`. -/
theorem exists_forward_blowup_of_periodic_graph_base_plateau_elliptic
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
          ∃ (GapCost gapDelay εgap : ℕ → ℝ) (gapStart : ℝ),
          (∀ i, 0 ≤ GapCost i) ∧ (∀ i, 0 < εgap i) ∧
          ∀ (A t : ℕ → ℝ) (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
            (∀ i, 0 < t i) → (∀ i, 4 < A i) →
            (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
            (∀ i, (n (σ i) ^ 16 - Real.log h⁻¹) / δ ≤ A i / 2) →
            (∀ i, gapDelay i ≤ A i / 2) →
            (∀ i a, A i - Real.sqrt (A i) ≤ a →
              (width i)⁻¹ ≤ (2 * Real.pi * cGap⁻¹) * sourceScheduleScale h δ a ^ (-εwidth)) →
            ∀ a₀ ≥ max (max (t₀ + 2 * η) 0) gapStart,
            let H := sourceScheduleScale h δ
            let g := d h
            let Bphys := B h
            let V := graphJoinPhysicalPotential h δ (W h) Vhill
            let N := delayedLevelCount A hs
            (∀ a ≥ a₀, H a ≤ εgap (N a)) →
            (∀ i a, A i - Real.sqrt (A i) ≤ a → H a ≤ εgap (i + 1)) →
            let kernels := levelPhysicalCutoffKernels rKernel H g (levelTransitionLo K width)
              (levelTransitionHi K width)
            let Popp := physicalLevelOperator Bphys g V b
            let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
            let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
            let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
            ∀ (w : weightedLevelCompactTests (Ioi a₀ ×ˢ closedBall (0 : Space) Rcoeff)) (j : ℕ),
              let q := physicalLevelTestPairs H A kernels w
              let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
                (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
              let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
              let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
                (Popp (Q i w) z - Q i (Popp w) z)
              let G := (if j = 0 then 0 else gap (j - 1)) - gap j
              lpNorm (weightedLevelTestFourier
                (physicalLevelWeightedTest (smoothLevel (100 * δ) (δ / 32) A t j) G))
                2 (sourceTailMeasure a₀) ^ 2 ≤
                ∫ a in {a | max j 1 ≤ N a}, GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
                  (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
                    lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂μ[a₀])) →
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
  obtain ⟨Cb, σ, hrKernel, hCb10, hCbM, hσ, hKmono, _, _, hKdata, hcenter,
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
    hGap Cb σ hCbM hσ (fun i ↦ ⟨hK i, hsep i⟩) hKsep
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

/-- The physical estimates of Sections 8.11 and 9.2 at the enlarged plateau `q = 1 + 15 * (r
- 1) / 16`, for realized trials with the slope bound `M`. Compared with
`GraphJoinPlateauPhysicalEstimates`, the metric constant `Mmetric` is also assumed to control the
ellipticity: `‖ξ‖² ≤ Mmetric² ∑ dᵢⱼ ξᵢ ξⱼ`. -/
@[expose] def GraphJoinEllipticPlateauEstimatesAt (p : ℕ) (rate : Angles)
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

/-- The weaker form of `GraphJoinPlateauPhysicalEstimates`: positive `η`,
`εwidth` and, for every slope bound `M`, the estimates
`GraphJoinEllipticPlateauEstimatesAt`, in which the metric constant is also
an ellipticity constant. -/
@[expose] def GraphJoinEllipticPlateauEstimates (p : ℕ) (rate : Angles)
    (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave) (L₁ L₂ δ : ℝ) {r : ℝ} (hr : 1 < r)
    (R ε : ℝ) (base : Slow → ℝ) (η εwidth : ℝ) : Prop :=
  0 < η ∧ 0 < εwidth ∧
  ∀ M : ℝ, GraphJoinEllipticPlateauEstimatesAt p rate eG eW L₁ L₂ δ hr R ε base η εwidth M

/-- The punctured endpoint with the enlarged plateau `q = 1 + 15 * (r - 1) / 16` (Sections 6.1 to
6.6), with a slope bound `M` of the base supplied and the elliptic physical estimates
`GraphJoinEllipticPlateauEstimatesAt` at that `M`. -/
theorem exists_forward_blowup_of_periodic_graph_base_elliptic_punctured :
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
      GraphJoinEllipticPlateauEstimatesAt p rate eG eW L₁ L₂ δ hr R ε base η εwidth M →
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
    exists_forward_blowup_of_periodic_graph_base_plateau_elliptic (G := G) (Y := Y)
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

/-- Section 9.2, Lemma 9.4, realized plateau reduction with a supplied elliptic metric constant
`Mg`: as `exists_graph_join_plateau_gap_clause_of_endpoint_annular`, but the margin is `100
* Mg ≤ C` for any `Mg ≥ 1` bounding the metric above and its reciprocal ellipticity, instead of an
internally chosen constant. -/
theorem exists_graph_join_plateau_gap_clause_of_endpoint_annular_elliptic
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 < δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial) (hh₁ : h ≤ Real.exp (-1))
    {Mg : ℝ} (hMg : 1 ≤ Mg) :
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hr₀ hr₀r ψ z i
    let g := graphGlobalMatrix t₀ η hr₀ hr₀r ψ
    let W := graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ
    let V₀ := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let V := graphJoinPhysicalPotential h δ W V₀
    let b := graphTrialDensityRate p δ
    (∀ (z : ST) (ξ : Space), ∑ i, ∑ j, g i j z * ξ i * ξ j ≤ Mg ^ 2 * ‖ξ‖ ^ 2) →
    (∀ (z : ST) (ξ : Space), ‖ξ‖ ^ 2 ≤ Mg ^ 2 * ∑ i, ∑ j, g i j z * ξ i * ξ j) →
    ∃ y₀ : Space, y₀ ∉ tsupport (graphSourceCutoff hr₀ hr₀r) ∧
    ∀ (rKernel Rcoeff C cGap εwidth : ℝ) (n K width : ℕ → ℝ)
      (Smat : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      0 < rKernel → 100 * Mg ≤ C → (∀ i, 2 < K i / C) →
      (∀ i, 0 < width i ∧ width i < K i) →
      (∀ i j, i < j → 2 * C ^ 2 * K i < K j) →
      (∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i m, 0 ≤ Dsign k i m) ∧
        LevelGapEndpointAnnularBound t₀ h δ rKernel C b B g V V₀ y₀ K width Smat Dsign Rcoeff) →
      GraphJoinPlateauGapClause B g V h δ b t₀ η Rcoeff rKernel C cGap εwidth n K width := by
  intro ψ B g W V₀ V b hup hlow
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ht₀, _⟩
    exact ht₀
  have hV₀ : ContDiff ℝ ∞ V₀ := contDiff_const.mul (hData.1.pow _)
  have hHr (a : ℝ) (ha : 0 ≤ a) : sourceScheduleScale h δ a ≤ Real.exp (-1) :=
    (mul_le_of_le_one_right hh.1.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ha))).trans hh₁
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hh' := hh₁.trans_lt hexp
  let H := sourceScheduleScale h δ
  have hHtail (a : ℝ) (ha : t₀ < a) : H a ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hh.1 (Real.exp_pos _), (hHr a (ht₀.trans ha.le)).trans hexp.le⟩
  obtain ⟨_, _, J₀, M₂, J, _, _, hJ₀, hM₂, hJ, hBs, hgs, _,
      hB, hg, hBj, hBt, hgj, htime, hjets⟩ :=
    exists_graph_join_plateau_gap_metric_jets hData hδ.le hη hr₀ hr₀r hw hε hh 0
  have hMg₀ : 0 < Mg := zero_lt_one.trans_le hMg
  let c := (Mg ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (pow_pos hMg₀ 2)
  have hcM : 1 ≤ Mg * Real.sqrt c := by
    rw [Real.sqrt_inv, Real.sqrt_sq hMg₀.le, mul_inv_cancel₀ hMg₀.ne']
  have hell (a : ℝ) (x ξ : Space) :
      c * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j) ∧
        (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j) ≤ Mg ^ 2 * ‖ξ‖ ^ 2 :=
    ⟨(inv_mul_le_iff₀ (pow_pos hMg₀ 2)).mpr (hlow (a, x) ξ), hup (a, x) ξ⟩
  let S := tsupport (graphSourceCutoff hr₀ hr₀r)
  have hS := (graph_source_cutoff_spec hr₀ hr₀r).2.1.isCompact
  obtain ⟨y₀, hy₀norm⟩ := exists_norm_eq Space (hr₀.trans hr₀r).le
  have hy₀ : y₀ ∉ S := by
    intro hy
    have hlt := mem_ball_zero_iff.mp ((graph_source_cutoff_spec hr₀ hr₀r).2.2.1 hy)
    exact (lt_irrefl r) (hy₀norm ▸ hlt)
  let g₀ (i j : Fin 3) : ℝ := if i = j then 1 else 0
  have hExterior (a : ℝ) (x : Space) (hx : x ∉ S) := graph_global_coefficients_eq_exterior
    (t₀ := t₀) (η := η) hr₀ hr₀r p ψ (graphJoinRealizedPotentialProfile rate eW R P wave h δ)
    H (P ∘ acousticFastPhase h δ) (z := (a, x)) hx
  have hBo i a x hx : B i (a, x) = 0 := congrArg (fun z : Space ↦ z i) (hExterior a x hx).1
  have hgo a x hx : ∀ i j, g i j (a, x) = g₀ i j := (hExterior a x hx).2.1
  have hWo a x hx : W (a, x) = 0 := (hExterior a x hx).2.2
  have hWl : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 100 W :=
    realized_potential_low_jets hData hδ hη hr₀ hr₀r hw hε hh
  obtain ⟨JW, hJW, hpot⟩ := exists_graph_join_realized_potential_spatial_jet_budgets hData
    hδ.le hη hr₀ hr₀r hw hε
  obtain ⟨hW, _, hWb⟩ := hpot h hh
  have hρ a ha : 1 ≤ H a ^ (-(1 / 2) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hHtail a ha).1 (hHtail a ha).2 (by norm_num)
  have hWh : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ W := by
    refine ⟨fun a _ ↦ hW.comp (contDiff_const.prodMk contDiff_id), JW, hJW, fun k _ a ha x ↦ ?_⟩
    have hb := hWb k a x (ht₀.trans ha.le)
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ a ha) (Nat.sub_le _ _)) (hJW k))
  let M₀ := max M₂ (max (JW 0) ‖b‖)
  let J₀' := max J₀ M₀
  have hM₀ : 1 ≤ M₀ := hM₂.trans (le_max_left _ _)
  have hWs (z : ST) : ‖W z‖ ≤ M₀ := by
    have hb (a : ℝ) (ha : 0 ≤ a) : ‖W (a, z.2)‖ ≤ JW 0 := by
      simpa only [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one] using hWb 0 a z.2 ha
    apply le_trans _ ((le_max_left (JW 0) ‖b‖).trans (le_max_right _ _))
    by_cases hz : 0 ≤ z.1
    · exact hb z.1 hz
    · have htime (a : ℝ) (ha : a ≤ 0) : graphCoefficientTime t₀ η a = t₀ + η := by
        unfold graphCoefficientTime
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by linarith only [ht₀, hη, ha]) hη.le), mul_zero, add_zero]
      have he : W z = W (0, z.2) := by
        dsimp only [W, graphJoinRealizedTrialPotential, graphGlobalPotential, graphCoefficientTimeExtend]
        rw [htime z.1 (le_of_not_ge hz), htime 0 le_rfl]
      exact he ▸ hb 0 le_rfl
  obtain ⟨hBl', hgl', hBh', hgh'⟩ := level_gap_endpoint_realized_joint_budgets hData
    hδ.le hη hr₀ hr₀r hw hε hh
  have hBl j (hj : j ≤ 1) i : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (B i)) := by
    apply level_gap_endpoint_time_jet_budgets (reserve := 2) (hB i) (fun _ _ ↦ le_rfl) (by omega)
    intro k hk
    obtain ⟨D, hD, hb⟩ := hBl' i (k + j)
    refine ⟨D, hD, fun a ha x ↦ ?_⟩
    rw [one_pow, mul_one]
    exact hb (a, x) (by have hk' : k ≤ 99 := WithTop.coe_le_coe.mp hk; omega)
  have hgl (j : Fin 3) i k : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)) := by
    have hj : (j : ℕ) ≤ 2 := by omega
    apply level_gap_endpoint_time_jet_budgets (hg i k) (fun _ _ ↦ le_rfl) hj
    intro l hl
    obtain ⟨D, hD, hb⟩ := hgl' i k (l + j)
    refine ⟨D, hD, fun a ha x ↦ ?_⟩
    rw [one_pow, mul_one]
    exact hb (a, x) (by have hl' : l ≤ 99 := WithTop.coe_le_coe.mp hl; omega)
  have hBh j (hj : j ≤ 1) i : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphAdjointTimeJet j (B i)) := by
    apply level_gap_endpoint_time_jet_budgets (reserve := 2) (hB i) hρ (by omega)
    intro k _
    obtain ⟨D, hD, hb⟩ := hBh' i (k + j)
    refine ⟨D, hD, fun a ha x ↦ ?_⟩
    have hd := hb a (ht₀.trans ha.le) x
    simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hd
  have hgh (j : Fin 3) i k : GraphAdjointGlobalJets t₀ (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphAdjointTimeJet j (g i k)) := by
    apply level_gap_endpoint_time_jet_budgets (reserve := 2) (hg i k) hρ (by omega)
    intro l _
    obtain ⟨D, hD, hb⟩ := hgh' i k (l + j)
    refine ⟨D, hD, fun a ha x ↦ ?_⟩
    have hd := hb a (ht₀.trans ha.le) x
    simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hd
  obtain ⟨Ld, Lf, Ud, Uf, hLd, hLf, hUd, hcoef⟩ := exists_level_gap_endpoint_coefficient_moments
    (b := b) hS g₀ hHtail hBo hgo hWo hB hg
    (fun i k ↦ by obtain ⟨D, hD, hd⟩ := hBh' i k; exact ⟨D, hD, fun a ha ↦ hd a (ht₀.trans ha.le)⟩)
    (fun i j k ↦ by obtain ⟨D, hD, hd⟩ := hgh' i j k; exact ⟨D, hD, fun a ha ↦ hd a (ht₀.trans ha.le)⟩)
    (hWl.of_le (by decide)) (by simpa only [show (-1 / 2 : ℝ) = -(1 / 2) by ring] using hWh)
    (fun j hj i ↦ (hBl j hj i).of_le (by decide))
    (fun i j ↦ by
      simpa only [graphAdjointTimeJet, Fin.val_zero, ite_true] using (hgl 0 i j).of_le
        (show (9 : WithTop ℕ) ≤ 99 by decide))
  refine ⟨y₀, hy₀, fun rKernel Rcoeff C cGap εwidth n K width Smat hrK hC hK hwide hsep hann ↦ ?_⟩
  have hKp i : 0 < K i := by
    have hC' : 0 < C := by linarith only [hC, hMg]
    exact (mul_pos two_pos hC').trans ((lt_div_iff₀ hC').mp (hK i))
  obtain ⟨he, hlo, hhi⟩ := level_gap_endpoint_principal_rows_of_time_jets (b := b) (K := K) (width := width)
    hS.isClosed hy₀ hh.1 hc hKp (fun i ↦ (hwide i).1) (fun a ha ↦ (hHtail a ha).2) hB hg
    hBo hgo hWo (fun a _ x ξ ↦ by rw [levelScheduleMetric_sq]; simpa only [mul_assoc] using (hell a x ξ).1)
    hBl hgl hWl hBh hgh hWh
  apply graphJoinPlateauGapClause_of_endpoint_annular_and_symbol_moments
    (aRef := t₀) (loss := 0) (J₀ := J₀') (M₀ := fun _ ↦ M₀) (J := J)
    hS hy₀ hh.1 hh' hδ hrK hc ht₀ le_rfl hMg hcM hC hK (fun i ↦ (hwide i).1) (fun i ↦ (hwide i).2)
    hsep hB hg hW hV₀ hBo hgo hWo hell hBj hBt hgj (hWl.of_le (by decide))
    (fun i ↦ by simpa only [graphAdjointTimeJet, ite_true] using hBh 0 (by decide) i)
    hHtail (fun x ↦ (htime x).of_le (by simp)) (fun _ ↦ hM₀)
    (fun i ↦ (hBs i).majorize (fun _ ↦ le_max_left _ _))
    (fun i j ↦ (hgs i j).majorize (fun _ ↦ le_max_left _ _)) hWs
    (fun _ ↦ (le_max_right (JW 0) ‖b‖).trans (le_max_right _ _))
    (hJ₀.trans (le_max_left _ _)) hJ hLd hLf Ud Uf hUd Smat
  · intro a ha
    exact ⟨hHr a (ht₀.trans ha.le), by simpa only [pow_zero, inv_one, mul_one] using le_max_right J₀ M₀⟩
  · intro a ha
    obtain ⟨hs, hlow, hhigh⟩ := hjets a (ht₀.trans ha.le)
    exact ⟨hs, fun k hk x ↦ (hlow k hk x).trans (mul_le_mul
      (pow_le_pow_left₀ (zero_le_one.trans hJ₀) (le_max_left J₀ M₀) k) (le_max_left J₀ M₀)
      (zero_le_one.trans hJ₀) (pow_nonneg (zero_le_one.trans (hJ₀.trans (le_max_left J₀ M₀))) _)), hhigh⟩
  · exact he
  · exact hlo
  · exact hhi
  · exact hcoef
  · exact hann

/-- Section 9.2, Lemma 9.4, for the enlarged endpoint plateau with a supplied elliptic metric
constant `Mg` (compare `graph_join_plateau_gap_clause_of_endpoint_annular`): after choosing the
exterior anchor, the signed annular bound with margin `100 * Mg ≤ Cb` implies the gap clause. -/
theorem graph_join_plateau_gap_clause_of_endpoint_annular_elliptic
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hε : 0 < ε)
    (hh : h ∈ Ioo (0 : ℝ) hTrial) (hh₁ : h ≤ Real.exp (-1)) {Mg : ℝ} (hMg : 1 ≤ Mg) :
    let q := 1 + 15 * (r - 1) / 16
    let hq : 0 < q := by dsimp only [q]; linarith only [hr]
    let hqr : q < r := by dsimp only [q]; linarith only [hr]
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hq hqr ψ z i
    let g := graphGlobalMatrix t₀ η hq hqr ψ
    let W := graphGlobalPotential t₀ η hq hqr p ψ
      (graphJoinRealizedPotentialProfile rate eW R P wave h δ) (sourceScheduleScale h δ)
      (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V₀ := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let V := graphJoinPhysicalPotential h δ W V₀
    let b := graphTrialDensityRate p δ
    let Rcoeff := r - (r - 1) / 8
    let rKernel := (r - 1) / 160
    (∀ (z : ST) (ξ : Space), ∑ i, ∑ j, g i j z * ξ i * ξ j ≤ Mg ^ 2 * ‖ξ‖ ^ 2) →
    (∀ (z : ST) (ξ : Space), ‖ξ‖ ^ 2 ≤ Mg ^ 2 * ∑ i, ∑ j, g i j z * ξ i * ξ j) →
    ∃ y₀ : Space, y₀ ∉ tsupport (graphSourceCutoff hq hqr) ∧
    ∀ (n wGap : ℕ → ℝ) (Smat : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (cGap strip : ℝ), 0 < cGap → (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) →
      (∀ i, ContDiff ℝ ∞ (Smat i) ∧ Function.Periodic (Smat i) Real.pi ∧
        ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
          (annularEnergyMatrix (Smat i ∘ Prod.snd) (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef) →
      ∀ (Cb : ℝ) (σ : ℕ → ℕ) (εwidth : ℝ), 100 * Mg ≤ Cb →
      let K := fun i ↦ n (σ i) / (2 * Real.pi)
      let width := fun i ↦ wGap (σ i) / (2 * Real.pi)
      (∀ i, 2 < K i / Cb) →
      (∀ i j, i < j → 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) →
      (∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i m, 0 ≤ Dsign k i m) ∧
        LevelGapEndpointAnnularBound t₀ h δ rKernel Cb b B g V V₀ y₀ K width (Smat ∘ σ) Dsign Rcoeff) →
      GraphJoinPlateauGapClause B g V h δ b t₀ η Rcoeff rKernel Cb cGap εwidth (n ∘ σ) K width := by
  intro q hq hqr ψ B g W V₀ V b Rcoeff rKernel hup hlow
  have hfast : (P ∘ acousticFastPhase h δ) = fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)) :=
    funext fun s ↦ congrArg P (acoustic_fast_phase_eq_inv_scale hδ.ne' s)
  have he : graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hq hqr p rate eG eW
      R base corr P wave h δ = W := by
    unfold graphJoinRealizedTrialPotential
    rw [hfast]
  obtain ⟨y₀, hy₀, hred⟩ := exists_graph_join_plateau_gap_clause_of_endpoint_annular_elliptic
    hData hδ hη hq hqr (by norm_num) hε hh hh₁ hMg hup hlow
  rw [he] at hred
  refine ⟨y₀, hy₀, ?_⟩
  intro n wGap Smat cGap strip hcGap hwidth hcert Cb σ εwidth hC K width hK hsep hann
  have hCp : 0 < Cb := by linarith only [hC, hMg]
  have hκ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hKp i : 0 < K i := (mul_pos two_pos hCp).trans ((lt_div_iff₀ hCp).mp (hK i))
  have hosc₀ := hData.2.2.1
  have hP := hData.2.2.2.2.1
  have hv := hData.2.2.2.2.2.1
  have hanti := hData.2.2.2.2.2.2.2.1
  have hwide i : 0 < width i ∧ width i < K i := by
    have hn : 0 < n (σ i) := by simpa only [zero_mul] using (lt_div_iff₀ hκ).mp (hKp i)
    have hw := (mul_pos hcGap (Real.exp_pos _)).trans_le (hwidth (σ i))
    have hlt := level_gap_endpoint_width_lt_center hosc₀ hP hv hanti hn
      (hcert (σ i)).1 (hcert (σ i)).2.1 (hcert (σ i)).2.2
    exact ⟨div_pos hw hκ, div_lt_div_of_pos_right (by linarith only [hlt, hw]) hκ⟩
  have hsep' (i j : ℕ) (hij : i < j) : 2 * Cb ^ 2 * K i < K j := by
    have hp : 2 < 4 * ((p : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) p]
    exact (show 2 * Cb ^ 2 * K i < 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i from
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp (sq_pos_of_pos hCp)) (hKp i)).trans_le
      (hsep i j hij)
  exact hred rKernel Rcoeff Cb cGap εwidth (n ∘ σ) K width (Smat ∘ σ)
    (by dsimp only [rKernel]; linarith only [hr]) hC hK hwide hsep' hann

/-- Section 8.11, Theorem 5, the two limit-measure inputs of
`graph_join_plateau_endpoint_clauses_of_limit_measures_eq_zero`, for every realized trial with slope
bound `M` at the enlarged plateau: the basic trace limits have vanishing first two components, and
the sign measures of every failure sequence vanish. `Bcomp` is the compactification matrix field. -/
@[expose] def GraphJoinPlateauLimitMeasuresVanish (p : ℕ) (rate : Angles)
    (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave) (L₁ L₂ δ : ℝ) {r : ℝ} (hr : 1 < r)
    (R ε : ℝ) (base : Slow → ℝ) (η : ℝ)
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) : Prop :=
  ∀ (M : ℝ) (P g : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ) (t₀ h₀ b μ : ℝ),
    GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P g corr wave
      t₀ h₀ b μ →
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (trialBallCoefficientExtension eG 2060 R base)
      (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ (h : ℝ) := graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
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
              Q x ∂ν j))) → ν 0 + ν 1 = 0) ∧
    (∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c (c + (i + 1 : ℕ) * (δ / 32)) a outer
      houter rate L₁ L₂ Bcomp F gm), S.μPlus = 0 ∧ S.μMinus = 0)

/-- Section 9.2, Lemma 9.4, the signed integrated annular bound `LevelGapEndpointAnnularBound` at
the enlarged plateau, for every realized trial with slope bound `M`, every scale `h ≤ e⁻¹`, every
elliptic metric constant `Mg`, every exterior anchor `y₀` and every certified Hill gap data with
margin `100 * Mg ≤ Cb`. -/
@[expose] def GraphJoinPlateauAnnularBounds (p : ℕ) (rate : Angles)
    (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave) (L₁ L₂ δ : ℝ) {r : ℝ} (hr : 1 < r)
    (R ε : ℝ) (base : Slow → ℝ) (η : ℝ) : Prop :=
  ∀ (M : ℝ) (P v : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
    (t₀ hTrial bTrial μ : ℝ),
    GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P v corr wave
      t₀ hTrial bTrial μ →
  ∀ h ∈ Ioo (0 : ℝ) hTrial, h ≤ Real.exp (-1) →
    let q := 1 + 15 * (r - 1) / 16
    let hq : 0 < q := by dsimp only [q]; linarith only [hr]
    let hqr : q < r := by dsimp only [q]; linarith only [hr]
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hq hqr ψ z i
    let g := graphGlobalMatrix t₀ η hq hqr ψ
    let W := graphGlobalPotential t₀ η hq hqr p ψ
      (graphJoinRealizedPotentialProfile rate eW R P wave h δ) (sourceScheduleScale h δ)
      (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V₀ := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let V := graphJoinPhysicalPotential h δ W V₀
    let b := graphTrialDensityRate p δ
    let strip := stripWidth (pulseExponent p) / Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    let Rcoeff := r - (r - 1) / 8
    let rKernel := (r - 1) / 160
    ∀ Mg : ℝ, 1 ≤ Mg →
    (∀ (z : ST) (ξ : Space), ∑ i, ∑ j, g i j z * ξ i * ξ j ≤ Mg ^ 2 * ‖ξ‖ ^ 2) →
    (∀ (z : ST) (ξ : Space), ‖ξ‖ ^ 2 ≤ Mg ^ 2 * ∑ i, ∑ j, g i j z * ξ i * ξ j) →
    ∀ y₀ : Space, y₀ ∉ tsupport (graphSourceCutoff hq hqr) →
    ∀ (n wGap : ℕ → ℝ) (Smat : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cGap : ℝ), 0 < cGap →
      (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) →
      (∀ i, ContDiff ℝ ∞ (Smat i) ∧ Function.Periodic (Smat i) Real.pi ∧
        ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
          (annularEnergyMatrix (Smat i ∘ Prod.snd) (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef) →
      ∀ (Cb : ℝ) (σ : ℕ → ℕ), 100 * Mg ≤ Cb → StrictMono σ →
      let K := fun i ↦ n (σ i) / (2 * Real.pi)
      let width := fun i ↦ wGap (σ i) / (2 * Real.pi)
      (∀ i, 2 < K i / Cb) →
      (∀ i j, i < j → 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) →
      ∃ Dsign : Fin 5 → ℕ → ℕ → ℝ, (∀ k i m, 0 ≤ Dsign k i m) ∧
        LevelGapEndpointAnnularBound t₀ h δ rKernel Cb b B g V V₀ y₀ K width (Smat ∘ σ)
          Dsign Rcoeff

end Punctured

/-- The exponent threshold furnished by the elliptic enlarged-plateau
punctured endpoint with model spaces `ℝ⁵` and `ℝ⁶`. -/
@[expose] def conditionalEllipticPlateauBlowupThreshold : ℕ :=
  Classical.choose (exists_forward_blowup_of_periodic_graph_base_elliptic_punctured
    (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))

theorem seven_le_conditionalEllipticPlateauBlowupThreshold :
    7 ≤ conditionalEllipticPlateauBlowupThreshold :=
  (Classical.choose_spec (exists_forward_blowup_of_periodic_graph_base_elliptic_punctured
    (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))).1

/-- **Finite-time blowup, conditional, elliptic enlarged plateau** (Section 9.4). For one odd
exponent `p ≥ conditionalEllipticPlateauBlowupThreshold`, the base inputs (A), the shifted solves
(B) and the elliptic physical estimates at the inner radius `conditionalBlowupRadius R` yield the
conclusion of `exists_finite_time_blowup`. -/
theorem exists_finite_time_blowup_of_elliptic_plateau_inputs {p : ℕ} (ho : Odd p)
    (hp : conditionalEllipticPlateauBlowupThreshold ≤ p) (rate : Angles) {L₁ L₂ δ R ε : ℝ}
    (base : Slow → ℝ) (η εwidth : ℝ)
    (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
    (hB : GraphJoinShiftedSolves p rate L₁ L₂ δ R base)
    (hC : GraphJoinEllipticPlateauEstimates p rate conditionalBlowupSlowEquiv
      conditionalBlowupWaveEquiv L₁ L₂ δ
      (one_lt_conditionalBlowupRadius hA.one_lt_radius) R ε base η εwidth) :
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
  obtain ⟨h₁, h₂, hδ, hR, hε, hb, hper, hmarg, heq⟩ := hA
  obtain ⟨hη, hεwidth, hPhys⟩ := hC
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hb₁ : ContDiff ℝ 1 base := hb.of_le (by exact_mod_cast (by omega : 1 ≤ trialWaveBallOrder 2 + 3))
  obtain ⟨M, hM⟩ := exists_graph_join_base_slope_upper rate hb₁ h₁ h₂ hR₀
    (hper (L₁, 0) (by simp)) (hper (0, L₂) (by simp))
  obtain ⟨u₀, u₁, T, u, hu₀, hc₀, hu₁, hc₁, hT, hsol, hmax, hblow⟩ :=
    (Classical.choose_spec (exists_forward_blowup_of_periodic_graph_base_elliptic_punctured
      (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))).2 ho hp rate
      conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv h₁ h₂ hδ
      (one_lt_conditionalBlowupRadius hR) (conditionalBlowupRadius_lt hR) hε base hb hper
      hmarg heq hB η εwidth M hη hεwidth hM (hPhys M)
  have h7 : 7 ≤ p := seven_le_conditionalEllipticPlateauBlowupThreshold.trans hp
  exact ⟨p, u₀, u₁, T, u, ho, by omega, hu₀, hc₀, hu₁, hc₁, hT, hsol, hmax, hblow⟩

end NLW
