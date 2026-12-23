module

public import NLW.Acoustic.GraphJoinRealizedEndpoint
import NLW.Acoustic.GraphTrialFrozenBase
import NLW.Acoustic.GraphTrialJoinInputs
import Mathlib.Tactic.Linarith

/-! # Supplied inputs for the realized graph join

The Cartesian frozen equation can be checked on the punctured open ball:
strict graph margins supply the positive branch and permit passage to the
center and the boundary. The normalized trial constructor, uniform metric
bounds and normalized oscillator gap theorem are used by the realized endpoint.
The shifted acoustic solve and the three physical estimates are hypotheses here.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

private theorem graph_join_centered_slope (rate θ : Angles) (base : Slow → ℝ)
    (hb : Differentiable ℝ base) (z : ST) :
    phaseGraphSlope 1 (fun q : ST ↦ base (θ + (q.1 - z.1) • rate, q.2)) z =
      phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ base) (0, z.2) := by
  let L : ST →L[ℝ] Slow := ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
    (ContinuousLinearMap.snd ℝ ℝ Space)
  have h₁ (q : ST) : HasFDerivAt (fun q : ST ↦ base (θ + (q.1 - z.1) • rate, q.2))
      ((fderiv ℝ base (θ + (q.1 - z.1) • rate, q.2)).comp L) q := by
    apply (hb _).hasFDerivAt.comp q
    convert L.hasFDerivAt.const_add (θ - z.1 • rate, (0 : Space)) using 1
    ext x <;> simp [L, sub_smul, add_comm] <;> ring
  have h₂ : HasFDerivAt (graphTrialBallSlowSlice rate θ base)
      ((fderiv ℝ base (θ, z.2)).comp L) (0, z.2) := by
    have hm : HasFDerivAt (fun q : ST ↦ (q.1 • rate + θ, q.2)) L (0, z.2) := by
      convert L.hasFDerivAt.const_add (θ, (0 : Space)) using 1
      ext x <;> simp [L, add_comm]
    apply HasFDerivAt.comp (0, z.2) _ hm
    simpa only [zero_smul, zero_add] using (hb (θ, z.2)).hasFDerivAt
  rw [phaseGraphSlope, phaseGraphSlope, (h₁ z).fderiv, h₂.fderiv, sub_self, zero_smul, add_zero]

private theorem exists_graph_join_base_slope_upper (rate : Angles) {base : Slow → ℝ}
    (hb : ContDiff ℝ 1 base) {L₁ L₂ R : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hR : 0 < R)
    (hper₁ : Periodic base ((L₁, 0), 0)) (hper₂ : Periodic base ((0, L₂), 0)) :
    ∃ M, ∀ θ y, y ∈ closedBall (0 : Space) R →
      phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ base) (0, y) ≤ M := by
  obtain ⟨D, _, hD⟩ := exists_torus_ball_jet_bound (m := 1) h₁ h₂ hR hb hper₁ hper₂
  have hu : UniqueDiffOn ℝ (trialBallDomain Angles (Y := Space) R) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : Space) R)
      ((nonempty_ball.mpr hR).mono ball_subset_interior_closedBall))
  refine ⟨1 + D * ‖(rate, (0 : Space))‖, fun θ y hy ↦ ?_⟩
  have hx : (θ, y) ∈ trialBallDomain Angles R := ⟨mem_univ _, hy⟩
  have hjet := hD 1 le_rfl (θ, y) hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (n := 1) hu hb.contDiffAt hx,
    norm_iteratedFDeriv_one] at hjet
  let L : ST →L[ℝ] Slow := ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
    (ContinuousLinearMap.snd ℝ ℝ Space)
  have hder : HasFDerivAt (graphTrialBallSlowSlice rate θ base)
      ((fderiv ℝ base (θ, y)).comp L) (0, y) := by
    have hm : HasFDerivAt (fun q : ST ↦ (q.1 • rate + θ, q.2)) L (0, y) := by
      convert L.hasFDerivAt.const_add (θ, (0 : Space)) using 1
      ext x <;> simp [L, add_comm]
    apply HasFDerivAt.comp (0, y) _ hm
    simpa only [zero_smul, zero_add] using (hb.differentiable one_ne_zero (θ, y)).hasFDerivAt
  rw [phaseGraphSlope, one_mul, hder.fderiv]
  apply add_le_add_right
  change fderiv ℝ base (θ, y) (L (1, 0)) ≤ _
  rw [show L (1, 0) = (rate, 0) by simp [L]]
  exact (le_abs_self _).trans (((fderiv ℝ base (θ, y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hjet (norm_nonneg _)))

/-- The finite recursion and smoothing in Section 6.6 supply the full realized trial relation,
conditional on the frozen base and the shifted solves. In particular none of the trial coefficients
or the trial scale cap needs to be chosen by the physical estimate. -/
theorem exists_graph_join_realized_trial_data
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    {L₁ L₂ δ a₀ r R ε w M : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hδ : 0 < δ)
    (hr : 1 < r) (hrR : r < R) (hε : 0 < ε) (hw : 0 < w)
    (base : Slow → ℝ) (hb : ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) base)
    (hbase : ∀ (θ : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (θ, y)) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (θ + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (θ + (q.1 - z.1) • rate, q.2)) z ≤ M) :
    let periods : Set Angles := {(L₁, 0), (0, L₂)}
    let ps := (fun a : Angles ↦ (a, (0 : Space))) '' periods
    let baseAt := fun θ ↦ graphTrialBallSlowSlice rate θ base
    (∀ θ ∈ periods, Periodic base (θ, 0)) →
    (∀ θ y, y ∈ closedBall (0 : Space) R →
      0 < graphTrialSlope δ (fun q : ST × ℝ ↦ baseAt θ q.1) ((0, y), 0) ∧
      0 < graphTrialMassSq δ (fun q : ST × ℝ ↦ baseAt θ q.1) ((0, y), 0) ∧
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ baseAt θ q.1) ((0, y), 0) = 0) →
    (∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets ps (trialWaveBallOrder n) b B →
      ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ TrialSlowJets ps (trialPhaseBallOrder (n - 1)) u K ∧
        ∀ θ y, y ∈ closedBall (0 : Space) R →
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
            (((n - 1 : ℕ) : ℝ) * δ) (baseAt θ) (graphTrialBallSlowSlice rate θ u) (0, y) = b (θ, y)) →
    ∃ (P v : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ) (t₀ hTrial bTrial μ : ℝ),
      GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
        t₀ hTrial bTrial μ := by
  intro periods ps baseAt hper hbranch hinv
  obtain ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti, hleast, corr, wave,
    hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper, hWper, hGjet, hGbd, hUjet, hUbd,
    hG103, hG103bd, hU200, hU200bd, hPwave, hPwaveBd, hAngleRaw, hProfilePos,
    t₀, hTrial, bTrial, μ, haBase, ht₀, hhTrial, hbTrial, hbTrial₁, hμ,
    hsOpen, hballIn, hbS, hPoly, hSmoothed, hAnchored, hcancel, hrealize⟩ :=
    exists_common_graph_trial_join_inputs hp ho rate eG eW h₁ h₂ hδ hr hrR hε hw
      base hb hbase hper hbranch hinv
  exact ⟨P, v, corr, wave, t₀, hTrial, bTrial, μ, hPC, hvC, hP₀, hv₀, hP, hv, heven, hanti,
    hleast, hf₁, hu₀, hu₁, hbeq, hfeq, hueq, hGper, hWper, hGjet, hGbd, hUjet, hUbd,
    hG103, hG103bd, hU200, hU200bd, hPwave, hPwaveBd, hAngleRaw, hProfilePos, haBase,
    ht₀, hhTrial, hbTrial, hbTrial₁, hμ, hsOpen, hballIn, hbS, hPoly, hSmoothed,
    hAnchored, hcancel, hrealize⟩

/-- For the actual smoothed trial, the metric upper bound and the normalized Hill data needed in the
realized endpoint are simultaneously available. The Hill widths here are the narrowed widths `w_j`
of Theorem 4, not the widths of the original instability intervals. -/
theorem exists_graph_join_realized_metric_and_gaps :
    ∃ pGap : ℕ, 3 ≤ pGap ∧
    ∀ {p : ℕ}, Odd p → pGap ≤ p →
    ∀ (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
      (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
      {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ},
      GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
        t₀ hTrial bTrial μ →
      0 < η → ∀ hr : 1 < r, 0 < w → 0 < ε →
      let L := graphTrialBallGraphChart eG
      let Bext := trialBallCoefficientExtension eG 2060 R base
      let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
      let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
        ((q.1 • rate, acousticScale h δ q.1), q)
      let Rcoeff := r - (r - 1) / 8
      let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
      let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
      let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
      let Vhill := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
      let strip := stripWidth (pulseExponent p) / Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      ∃ (n wGap : ℕ → ℝ) (S : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cGap Mmetric : ℝ),
        1 ≤ Mmetric ∧
        (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ z (ξ : Space),
          ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2) ∧
        Tendsto n atTop atTop ∧ 0 < cGap ∧ 0 < strip ∧
        (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) ∧
        ∀ i, ContDiff ℝ ∞ (S i) ∧ Function.Periodic (S i) Real.pi ∧
          (∀ θ, (S i θ).IsSymm) ∧
          ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
            (annularEnergyMatrix (S i ∘ Prod.snd) (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef := by
  obtain ⟨_, _, pGap, hpGap, hGaps⟩ := exists_oscillator_levelGapFrozenForms
  refine ⟨pGap, hpGap, ?_⟩
  intro p ho hp rate eG eW base L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η
    P v corr wave hData hη hr hw hε L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d Vhill strip
  rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨_, _, hstrip, n, _, wGap, S, cGap, _, _, hcGap, _, _, _, _, hn, _, hforms⟩ :=
    hGaps ho hp hP hv hP₀ hv₀ hleast
  obtain ⟨_, _, Mmetric, _, _, hMmetric, _, _, _, hmetric⟩ :=
    exists_graph_join_uniform_ramp_constants rate L hη hrCoeff hrCoeffR (half_pos hw) (half_pos hε)
      (graphTrialDensityRate p δ) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd (fun h hh ↦ by
        obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
        exact ⟨graph, hrad, hmin.ge, hgap.ge, hψ⟩)
  exact ⟨n, wGap, S, cGap, Mmetric, hMmetric, fun h hh ↦ (hmetric h hh).2.1,
    hn, hcGap, hstrip, fun i ↦ (hforms i).2.2.2.1, fun i ↦ (hforms i).2.2.2.2.2⟩

/-- In the setting of Sections 6.1 to 6.6, the punctured-ball frozen equation and geometric margins
suffice for the base inputs to the realized forward endpoint. No separate upper slope bound, lifted
slope or mass positivity, or equation at the center or boundary is required. The remaining estimates
are those of Sections 8.11 and 9.2. -/
theorem exists_forward_blowup_of_periodic_graph_base_punctured :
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
      ∀ (η εwidth : ℝ), 0 < η → 0 < εwidth →
      (∀ (M : ℝ) (P v : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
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
      let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
      let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
      let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
      let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
      let W := fun h ↦ graphGlobalPotential t₀ η hrCoeff hrCoeffR p (ψ h) (Φ h)
        (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      let b := graphTrialDensityRate p δ
      ∀ (n wGap : ℕ → ℝ) (S : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cGap Mmetric : ℝ),
        1 ≤ Mmetric →
        (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ z (ξ : Space),
          ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2) →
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
                    lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂(volume.restrict (Ioi a₀)))) →
      ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
        ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
        0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
        (¬ ∃ (T' : ℝ) (v : ℝ → Space → ℝ),
          T < T' ∧ IsForwardSolution p u₀ u₁ T' v ∧
          ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
        (∀ L η : ℝ, 0 < η →
          ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|) := by
  obtain ⟨p₀, hp₀, hend⟩ := exists_forward_blowup_of_periodic_graph_base_realized (G := G) (Y := Y)
  refine ⟨p₀, hp₀, ?_⟩
  intro p ho hp rate eG eW L₁ L₂ δ r R ε h₁ h₂ hδ hr hrR hε base hb periods ps baseAt hper
    hmarg heq hinv η εwidth hη hεwidth hPhysical
  have hR := zero_lt_one.trans (hr.trans hrR)
  have horder : (2 : ℕ) ≤ trialWaveBallOrder 2 + 3 := by omega
  have hb₂ : ContDiff ℝ 2 base := hb.of_le (Nat.cast_le.mpr horder)
  have hb₁ : ContDiff ℝ 1 base := hb₂.of_le one_le_two
  obtain ⟨M, hM⟩ := exists_graph_join_base_slope_upper rate hb₁ h₁ h₂ hR
    (hper (L₁, 0) (by simp [periods])) (hper (0, L₂) (by simp [periods]))
  refine hend ho hp rate eG eW (a₀ := 0) (w := 1 / 2) (M := M) h₁ h₂ hδ hr hrR hε (by norm_num) base hb
    ?_ hper ?_ hinv η εwidth hη hεwidth ?_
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
      Rcoeff rKernel outer hrCoeff hrCoeffR B d W b n wGap S cGap Mmetric hMmetric hmetric
      hn hc hstrip hwGap hforms
    obtain ⟨hBasic, C, ρ, Cshift, hhBasic, hC, hρ, hCshift, hbr, hlarge, hgap⟩ :=
      hPhysical M P v corr wave t₀ hTrial bTrial μ hd n wGap S cGap Mmetric
        hMmetric hmetric hn hc hstrip hwGap hforms
    refine ⟨hBasic, C, ρ, Cshift, hhBasic, hC, hρ, hCshift, ?_, hlarge, hgap⟩
    intro h hh hsmall a ha u
    let u' : weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ closedBall (0 : Space) (Rcoeff + rKernel)) :=
      ⟨u, u.property.1, u.property.2.1, u.property.2.2.trans
        (prod_mono (fun _ hx ↦ ha.trans_lt hx) Subset.rfl)⟩
    exact hbr h hh hsmall u'

end NLW
