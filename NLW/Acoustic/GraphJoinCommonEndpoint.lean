module

public import NLW.Acoustic.GraphJoinUnifiedReconstruction
public import NLW.Acoustic.GraphJoinSelectedEndpoint
public import NLW.Acoustic.GraphTrialJoinInputs
public import NLW.Scalar.LevelGapFrozenPositivity

import NLW.Acoustic.GraphTrialJoinResidualJets
import NLW.Acoustic.GraphTrialEvaluatedJets
import NLW.Acoustic.GraphTrialAllMetricJets
import NLW.Acoustic.GraphCutoffJets
import NLW.Acoustic.GraphTrialUncutBounds
import NLW.Acoustic.GraphSelectionTail
import all NLW.Scalar.LevelPhysicalTests
import NLW.Scalar.CoefficientEstimate
import NLW.Scalar.RegularSourcePhysical
import NLW.Scalar.ResidualSlices
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A common graph-join schedule for the forward endpoint

The physical cutoff frequencies and scale are chosen before the activation
times. The source and inverse then use the same activation times.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

private theorem low_slice_bound {q : Space → ℂ} {H c : ℝ} (hq : MemLp q 2 volume) :
    let S := coefficientLowSet japaneseBracket H c
    MemLp (S.indicator q) 2 volume ∧ lpNorm (S.indicator q) 2 volume ≤ lpNorm q 2 volume := by
  have hS : MeasurableSet (coefficientLowSet (japaneseBracket (E := Space)) H c) :=
    measurableSet_lt
      (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable) measurable_const
  refine ⟨hq.indicator hS.nullMeasurableSet, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hq.eLpNorm_ne_top (eLpNorm_indicator_le q hS.nullMeasurableSet)

/-- The fixed physical source cutoff supplies regular source data on each tail
whose active counts and frequency weights meet its scale bounds. -/
theorem RegularGraphTrial.exists_join_inner_source_of_scale_bounds
    {p : ℕ} (hp : 1 < p) {h δ t₀ C K₁ : ℝ} (hh : 0 < h)
    (hC : 1 ≤ C) (hK₁ : 0 < K₁) (graph : RegularGraphTrial h δ t₀)
    (hH₁ : ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    {B : ℝ} {L J : ℕ → ℝ} {U : ℕ → ℕ → ℝ}
    (hB : 0 ≤ B) (hL : ∀ j, 0 ≤ L j) (hJ : ∀ j, 0 ≤ J j) (hU : ∀ l j, 0 ≤ U l j)
    (hsmall : ∀ a > t₀, ∀ x ∈ ball (0 : Space) graph.r,
      ‖graphCorrectionTrialSource p graph.ψ h δ graph.V (a, x)‖ ≤
        B * sourceScheduleScale h δ a ^ (199 : ℕ))
    (hlowC : ∀ l ∈ Finset.Icc 2 p, ∀ a > t₀, ∀ j ≤ 2, ∀ x ∈ ball (0 : Space) graph.r,
      ‖iteratedFDeriv ℝ j (fun y ↦ graphPhysicalBinomial p graph.ψ graph.V l (a, y)) x‖ ≤ L j)
    (hRjets : ∀ j, ∀ a > t₀, ∀ x ∈ ball (0 : Space) graph.r,
      ‖iteratedFDeriv ℝ j (fun y ↦ graphCorrectionTrialSource p graph.ψ h δ graph.V (a, y)) x‖ ≤
        J j * sourceScheduleScale h δ a ^ (-2 - (j : ℝ) / 2))
    (hCjets : ∀ l ∈ Finset.Icc 2 p, ∀ j, ∀ a > t₀, ∀ x ∈ ball (0 : Space) graph.r,
      ‖iteratedFDeriv ℝ j (fun y ↦ graphPhysicalBinomial p graph.ψ graph.V l (a, y)) x‖ ≤
        U l j * sourceScheduleScale h δ a ^ (-2 - (j : ℝ) / 2)) :
    ∃ (εsrc CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ), (∀ i, εsrc i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ) (s : ℝ) (hs : t₀ ≤ s),
        (∀ a > s, sourceScheduleScale h δ a ≤ εsrc (levels a).card) →
        (∀ a > s, ∀ i ∈ levels a, K₁ ≤ K i ∧ Δ i a ≤ Real.log (sourceScheduleScale h δ a)⁻¹ / 32) →
        ∃ src : RegularGraphSourceData p h δ C s levels K Δ (graph.joinInnerSourceTrial.rebase hs),
          src.CR = CR ∧ src.Cc = Cc := by
  let H := sourceScheduleScale h δ
  let g := graph.joinGeometry
  let inner := graph.joinInnerSourceTrial
  have hr₁ : g.r₁ < graph.r := g.r₁_lt_R.trans graph.joinCoefficientRadius_lt
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have htail₀ : ∀ᵐ a ∂μ[t₀], a ∈ Ioi t₀ := ae_restrict_mem measurableSet_Ioi
  have hH : ∀ᵐ a ∂μ[t₀], 0 < H a ∧ H a ≤ 1 :=
    htail₀.mono fun a ha ↦ ⟨hHpos a, hH₁ a ha⟩
  have hsub : Ioi t₀ ×ˢ ball (0 : Space) g.r₁ ⊆ Ioi t₀ ×ˢ ball 0 graph.r :=
    prod_mono_right (ball_subset_ball hr₁.le)
  have hψ := graph.phase_smooth.mono hsub
  have hVs := graph.trial_smooth.mono hsub
  have hgap := fun z hz ↦ graph.spacelike_gap z (hsub hz)
  have hw (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) g.r₁) :
      0 < phaseGraphSlope 1 graph.ψ z := graph.slope_pos (hsub hz)
  let d := (graph.joinCoefficientRadius - 1) / 7
  let rχ := 1 + 3 * d / 2
  have hrχ : rχ = (g.r₀ + g.r₁) / 2 := by
    change 1 + 3 * d / 2 = (1 + d + (1 + 2 * d)) / 2
    ring
  have hinnerχ : g.r₀ < rχ := hrχ ▸ g.r₀_lt_mean_radius
  have hχouter : rχ < g.r₁ := hrχ ▸ g.mean_radius_lt_r₁
  have hχpos : 0 < rχ := (zero_lt_one.trans g.one_lt_r₀).trans hinnerχ
  let residual := graphSourceExtend t₀ (graphSourceCutoff hχpos hχouter)
    (graphCorrectionTrialSource p graph.ψ h δ graph.V)
  let coeff := fun l ↦ graphSourceExtend t₀ (graphSourceCutoff hχpos hχouter)
    (graphPhysicalBinomial p graph.ψ graph.V l)
  obtain ⟨hcompact, _, _, _, hRcompact, hCcompact, hRsmall, B₂, AR, AC,
      hB₂, hAR, hAC, hCzero, hCsecond, hRderiv, hCderiv⟩ :=
    graph_source_cutoff_physical_jets (δ := δ) hp hχpos hχouter hψ hVs hh
      graph.gap_pos hgap hw hH hB (fun j _ ↦ hL j) hJ (fun l _ ↦ hU l)
      (htail₀.mono fun a ha x hx ↦ hsmall a ha x (ball_subset_ball hr₁.le hx))
      (fun l hl ↦ htail₀.mono fun a ha j hj x hx ↦ hlowC l hl a ha j hj x (ball_subset_ball hr₁.le hx))
      (fun j ↦ htail₀.mono fun a ha x hx ↦ hRjets j a ha x (ball_subset_ball hr₁.le hx))
      (fun l hl j ↦ htail₀.mono fun a ha x hx ↦ hCjets l hl j a ha x (ball_subset_ball hr₁.le hx))
  let Rhat := graphSourceFourier residual
  let chat := fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)
  obtain ⟨BR, BC, Bsecond, CR, Cc, hBR, hBC, _, hCR, hCc, hR₂, hc₂,
      hcSecond, hRM, hcM⟩ :=
    exists_regular_source_fourier_bounds (s := Finset.Icc 2 p) (R := Rhat) (c := chat)
      hcompact hB (hL 0) hB₂ hAR hAC hH
      (Eventually.of_forall hRcompact) (fun l _ ↦ Eventually.of_forall (hCcompact l))
      hRsmall hCzero hCsecond hRderiv hCderiv EventuallyEq.rfl (fun _ _ ↦ EventuallyEq.rfl)
  obtain ⟨_, hRmeas, hRreal, _, hRball, hc⟩ :=
    graph_source_cutoff_fourier (δ := δ) hp hχpos hχouter
      hψ hVs hh graph.gap_pos hgap hw
  let Msource (i : ℕ) := max (CR (365 + i)) (∑ l ∈ Finset.Icc 2 p, |Cc l (365 + i)|)
  choose εsrc hεsrc hdelay using fun i ↦ exists_scale_for_coefficient_delay i (K₁ / C) (Msource i)
  refine ⟨εsrc, CR, Cc, hεsrc, ?_⟩
  intro levels K Δ s ht₀s hscaleTail hbounds
  have hμ : μ[s] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ht₀s)
  have htail : ∀ᵐ a ∂μ[s], a ∈ Ioi s := ae_restrict_mem measurableSet_Ioi
  let DR := (1 + (K₁ / C) ^ 4) * BR + 1
  let DC := (1 + (K₁ / C) ^ 4) * BC + 1
  let Dsrc := max (fourierSecondMomentConstant * Bsecond) DC
  have hDR : 0 ≤ DR := by dsimp only [DR]; positivity
  have hDC : 0 ≤ DC := by dsimp only [DC]; positivity
  have hfreq : Measurable (japaneseBracket (E := Space)) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hfreq₀ (ξ : Space) : 0 ≤ japaneseBracket ξ :=
    (norm_nonneg ξ).trans (norm_le_japaneseBracket ξ)
  have hboth (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ∀ᵐ a ∂μ[s],
        let u := coefficientSliceProfile (levels a) K (fun i ↦ Δ i a) (100 * δ * a) C (H a)
          japaneseBracket (fun ξ ↦ Rhat (a, ξ))
        let v := coefficientSliceProfile (levels a) K (fun i ↦ Δ i a) (100 * δ * a) C (H a)
          japaneseBracket (chat l a)
        (MemLp u 2 volume ∧ lpNorm u 2 volume ≤ DR * Real.exp (100 * δ * a) * H a ^ 180) ∧
          MemLp v 2 volume ∧ lpNorm v 2 volume ≤ DC * Real.exp (100 * δ * a) := by
    filter_upwards [htail, ae_mono hμ hR₂, ae_mono hμ (hc₂ l hl),
      ae_mono hμ (ae_all_iff.mpr hRM), ae_mono hμ (ae_all_iff.mpr (hcM l hl))] with
      a ha haR hac hmaR hmac
    let i := (levels a).card
    have hε : H a ≤ εsrc i := hscaleTail a ha
    have hd := hdelay i (H a) (hHpos a) hε
    have hdMajor {m : ℝ} (hm : m ≤ Msource i) :
        let n := 365 + i
        ((K₁ / C) ^ (-(n : ℝ)) + (K₁ / C) ^ (4 - (n : ℝ))) * m *
          H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
        (add_nonneg (Real.rpow_nonneg (div_nonneg hK₁.le (zero_le_one.trans hC)) _)
          (Real.rpow_nonneg (div_nonneg hK₁.le (zero_le_one.trans hC)) _)))
        (Real.rpow_nonneg (hHpos a).le _)).trans hd
    have hCcMajor : Cc l (365 + i) ≤ Msource i :=
      (le_abs_self _).trans ((Finset.single_le_sum
        (f := fun k ↦ |Cc k (365 + i)|) (fun k _ ↦ abs_nonneg _) hl).trans (le_max_right _ _))
    obtain ⟨hLowR, hNormR⟩ := low_slice_bound (H := H a) (c := K₁ / C) haR.1
    obtain ⟨hLowC, hNormC⟩ := low_slice_bound (H := H a) (c := K₁ / C) hac.1
    have hRa : AEStronglyMeasurable (fun ξ : Space ↦ Rhat (a, ξ)) volume :=
      (hRmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hca : AEStronglyMeasurable (chat l a) volume :=
      ((hc l).2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    obtain ⟨hu, hv, hnu, hnv⟩ := residual_and_coefficient_slice_bounds (i := i)
      (hHpos a) (hε.trans (hεsrc i).2) hC hK₁
      (fun j hj ↦ (hbounds a ha j hj).1) le_rfl (fun j hj ↦ (hbounds a ha j hj).2)
      hfreq hfreq₀ hRa hca hLowR hLowC (hNormR.trans haR.2) (hNormC.trans hac.2)
      (hmaR (365 + i)).1 (hmac (365 + i)).1 (hmaR (365 + i)).2 (hmac (365 + i)).2
      (hdMajor (le_max_left _ _)) (hdMajor hCcMajor)
    rw [mul_comm (Real.exp (100 * δ * a)) DR] at hnu
    rw [mul_comm (Real.exp (100 * δ * a)) DC] at hnv
    exact ⟨⟨hu, by simpa only [Real.rpow_ofNat] using hnu⟩, hv, hnv⟩
  let src : RegularGraphSourceData p h δ C s levels K Δ (inner.rebase ht₀s) :=
    { c := chat
      R := Rhat
      residual := residual
      coeff := coeff
      D := Dsrc
      DR := DR
      CR := CR
      Cc := Cc
      coeff_bound_nonneg := hDC.trans (le_max_right _ _)
      residual_bound_nonneg := hDR
      residual_moment_constants := hCR
      coeff_moment_constants := hCc
      measurable_residual := hRmeas
      measurable_coeff := fun l _ ↦ (hc l).2.1
      residual_slice := (hboth 2 (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩)).mono fun _ ha ↦ ha.1
      coeff_slice := by
        intro l hl
        have hmass := ae_integrable_coefficient_slice_of_fourier_second_moment
          (ae_mono hμ (hcSecond l hl))
        filter_upwards [hboth l hl, hmass] with a ha haL
        exact ⟨haL.1, ha.2.1, haL.2.trans (le_max_left _ _),
          ha.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))⟩
      real_residual := EventuallyEq.of_eq hRreal
      real_coeff := fun l _ ↦ EventuallyEq.of_eq (hc l).2.2.1
      residual_on_ball := htail.mono fun a ha x hx ↦
        hRball a (ht₀s.trans_lt ha) x (ball_subset_ball hinnerχ.le hx)
      coeff_on_ball := fun l _ ↦ htail.mono fun a ha x hx ↦
        (hc l).2.2.2.2 a (ht₀s.trans_lt ha) x (ball_subset_ball hinnerχ.le hx)
      residual_moment := fun j ↦ ae_mono hμ (hRM j)
      coeff_moment := fun l hl j ↦ ae_mono hμ (hcM l hl j) }
  exact ⟨src, rfl, rfl⟩


private theorem graph_global_coefficients_congr_radii {α : Type*}
    (f : ∀ {r R : ℝ}, 0 < r → r < R → α)
    {r R r' R' : ℝ} (hr : 0 < r) (hR : r < R)
    (hr' : 0 < r') (hR' : r' < R') (he : r = r') (hE : R = R') :
    f hr hR = f hr' hR' := by
  subst r'
  subst R'
  rfl

/-- The periodic acoustic base and its shifted solves determine one normalized
trial and one sequence of oscillator gaps. The basic and shifted coercivity
estimates and the squared gap estimate for the resulting coefficients suffice
for smooth compactly supported data with a finite blowup time. -/
theorem exists_forward_blowup_of_periodic_graph_base
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] :
    ∃ p₀ : ℕ, 7 ≤ p₀ ∧
    ∀ {p : ℕ}, Odd p → p₀ ≤ p →
      ∀ (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
      {L₁ L₂ δ a₀ r R ε w M : ℝ},
      0 < L₁ → 0 < L₂ → 0 < δ →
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
      ∃ (P : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ)
        (t₀ hTrial bScale : ℝ),
        0 < hTrial ∧ 0 < bScale ∧ ContDiff ℝ ∞ P ∧
        Function.Periodic P (2 * Real.pi) ∧ 0 < P 0 ∧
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
      ∃ (n wGap : ℕ → ℝ) (S : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cGap : ℝ),
        Tendsto n atTop atTop ∧ 0 < cGap ∧ 0 < strip ∧
        (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) ∧
        (∀ i, ContDiff ℝ ∞ (S i) ∧ Function.Periodic (S i) Real.pi ∧
          (∀ θ, (S i θ).IsSymm) ∧
          ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
            (annularEnergyMatrix (S i ∘ Prod.snd) (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) ∧
      ∀ (η εwidth : ℝ), 0 < η → 0 < εwidth →
      let Rcoeff := r - (r - 1) / 8
      let rKernel := (r - 1) / 160
      let outer := r - (r - 1) / 16
      let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
      let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
      let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
      let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
      let W := fun h ↦ graphGlobalPotential t₀ η hrCoeff hrCoeffR p (ψ h) (Φ h)
        (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      let b := graphTrialDensityRate p δ
      ∀ {c D Mmetric Dβ hBasic Cbasic : ℝ},
        0 < c → 1 ≤ Mmetric → 1 ≤ Mmetric * Real.sqrt c → |δ| ≤ D →
        0 ≤ Dβ → 0 < hBasic → 0 ≤ Cbasic →
      ∀ (F : ℝ → AdjointProfiles 3 (2 * Real.pi)) (Ω : Fin 2 → ℝ) (Ωε J : ℝ)
        (θ : Fin 2 → AddCircle (2 * Real.pi)) (U : Set (Fin 3 → ℝ)),
        (∀ h ∈ Ioo (0 : ℝ) hTrial, (F h).EnergyBounds δ Ω Ωε J) →
        (∀ q : CT, (levelPhysicalCoordinates q).2 ∈ ball (0 : Space) outer → q.2 ∈ U) →
        (∀ h ∈ Ioo (0 : ℝ) hTrial,
          (∀ q i, (F h).B δ Ω Ωε h θ i q = B h i (levelPhysicalCoordinates q)) ∧
          (∀ q i j, (F h).b δ Ω Ωε h θ i j q = d h i j (levelPhysicalCoordinates q)) ∧
          (∀ a, (F h).V₀ δ h a = Vhill (1 / (δ * sourceScheduleScale h δ a))) ∧
          (∀ q, (F h).W₀ δ Ω Ωε h θ q = W h (levelPhysicalCoordinates q))) →
        (∀ h ∈ Ioo (0 : ℝ) hTrial,
          (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, d h i j z * ξ i * ξ j) ∧
          (∀ z (ξ : Space), ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2) ∧
          (∀ a i j x, |d h i j (a, x)| ≤ D) ∧
          (∀ a i j x, |deriv (fun s ↦ d h i j (s, x)) a| ≤ D) ∧
          (∀ a > t₀ + 2 * η,
            (∀ m : Fin 3, ∀ i j x,
              |deriv (fun s : ℝ ↦ d h i j (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
            (∀ i x, |B h i (a, x)| ≤ Dβ) ∧
            (∀ x, |levelRampZerothCoefficient (B h) b (a, x)| ≤ Dβ))) →
        (∀ h ∈ Ioo (0 : ℝ) hTrial, h < hBasic → ∀ a ≥ t₀ + 2 * η,
          ∀ v : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) (Rcoeff + rKernel)),
            adjointBracketNorm (levelCoordinateTest v) +
              adjointTruncatedTimeNorm (carrierScale h δ) (levelCoordinateTest v) ≤
              Cbasic * scalarL2Norm ((F h).operator δ Ω Ωε h θ (b + 100 * δ) (levelCoordinateTest v))) →
        (∀ h ∈ Ioo (0 : ℝ) hTrial,
          ∃ εshift Clarge : ℕ → ℝ, (∀ i, 0 < εshift i) ∧ (∀ i, 0 < Clarge i) ∧
          ∀ i, ∀ k > 0, ∀ φ s,
            s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)) →
            ∀ v : CT → ℂ,
            IsAdjointTest U v → (∀ q ∈ tsupport v, carrierScale k δ q.1 < εshift i) →
            adjointLargeNorm (carrierScale k δ) v ≤
              Clarge i * (scalarL2Norm ((F h).operator δ Ω Ωε k φ s v) +
                adjointLowNorm (carrierScale k δ) v)) →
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
            let g := fun i l ↦ (F h).b δ Ω Ωε h θ i l ∘ levelPhysicalCoordinates.symm
            let Bphys := fun i ↦ (F h).B δ Ω Ωε h θ i ∘ levelPhysicalCoordinates.symm
            let V := fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
              (F h).V₀ δ h (levelPhysicalCoordinates.symm z).1 +
              (F h).W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)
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
                    lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂μ[a₀]) →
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
  obtain ⟨P, v, hPC, _, hP₀, hv₀, hP, hv, _, _, hleast,
    corr, wave, _, _, _, hbeq, _, _, _, _, hGjet, hGbd, hUjet, hUbd,
    hG103, hG103bd, hU200, hU200bd, _, _, _, _,
    t₀, hTrial, bTrial, _, _, ht₀, hhTrial, hbTrial,
    _, _, _, _, _, _, _, _, hcancel, hrealize⟩ :=
    exists_common_graph_trial_join_inputs hp ho rate eG eW h₁ h₂ hδ hr hrR hε hw
      base hb hbase hbper hbranch hinv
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
  refine ⟨P, corr, wave, t₀, hTrial, bScale, hhTrial, hbScale, hPC, hleast.1.2, hP₀,
    n, wGap, S, cGap, hn, hcGap, hstrip, (fun i ↦ (hgapForms i).2.2.2.1),
    (fun i ↦ (hgapForms i).2.2.2.2.2), ?_⟩
  intro η εwidth hη hεwidth Rcoeff rKernel outer hrCoeff hrCoeffR B d W b
    c D Mmetric Dβ hBasic Cbasic hc hM hcM hδD hDβ hhBasic hCbasic
    F Ω Ωε J θ U hEnergy hball hmatch hmetric hbasic hFrozen hGap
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
    exists_graph_trial_all_metric_jets rate L hδ.le hη hrCoeff hrCoeffR (half_pos hw) (half_pos hε)
      (fun k hk ↦ (hrealize k hk).2.1)
      (fun i hi ↦ (hG103 i hi).of_le (by decide))
      (fun i hi j hj ↦ hG103bd i hi j (hj.trans (by decide)))
  obtain ⟨hTime, hJets⟩ := hMetricJets h hhT graph hrad hmin.ge hgapGraph.ge hphase
  obtain ⟨εshift, Clarge, hshift, hlarge, hfrozen⟩ := hFrozen h hhT
  obtain ⟨hBmatch, hdmatch, hVmatch, hWmatch⟩ := hmatch h hhT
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
  let Ssp := tsupport (graphSourceCutoff hrCoeff hrCoeffR)
  have hSsp : IsCompact Ssp := (graph_source_cutoff_spec hrCoeff hrCoeffR).2.1
  let xExterior : Space := (r + 1) • EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hxExterior : xExterior ∉ Ssp := by
    intro hx
    have hb := (graph_source_cutoff_spec hrCoeff hrCoeffR).2.2.1 hx
    rw [mem_ball, dist_zero_right, norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one,
      mul_one, Real.norm_eq_abs, abs_of_pos (by linarith only [hr] : 0 < r + 1)] at hb
    linarith only [hb]
  have hmargin : Rcoeff + rKernel < outer := by
    dsimp only [Rcoeff, rKernel, outer]
    linarith only [hr]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hSchedule⟩ :=
    (F h).exists_graph_join_tested_inverse_of_restricted_source
      (b := b) (p := p) (Ssp := Ssp) (xExterior := xExterior) (R := Rcoeff) (outer := outer)
      hδ (hEnergy h hhT) hCbasic hSsp hc hM hcM hCbM hrKernel hmargin hball hK hKmono.monotone hwidth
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
    contDiff_graph_global_potential hη hrCoeff hrCoeffR p hψs hΦs hHs.contDiffOn
      (hPC.comp hclock).contDiffOn (fun a _ ↦ hHne a) hSlope hRadicand
  have hV : ContDiff ℝ ∞ (fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
      (F h).V₀ δ h (levelPhysicalCoordinates.symm z).1 +
      (F h).W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)) := by
    have hEq : (fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        (F h).V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        (F h).W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)) =
        fun z : ST ↦ (H z.1)⁻¹ ^ 2 * ((p : ℝ) * P (1 / (δ * H z.1)) ^ (p - 1)) + W h z := by
      funext z
      have hz : (levelPhysicalCoordinates.symm z).1 = z.1 := by
        change (levelPhysicalCoordinates (levelPhysicalCoordinates.symm z)).1 = z.1
        rw [levelPhysicalCoordinates.apply_symm_apply]
      rw [hVmatch, hWmatch, levelPhysicalCoordinates.apply_symm_apply, hz]
      rfl
    rw [hEq]
    exact ((((hHs.inv hHne).pow 2).mul (hVs.comp hclock)).comp contDiff_fst).add hWs
  have hext (a : ℝ) (x : Space) (hx : x ∉ Ssp) (i j : Fin 3) :
      d h i j (a, x) = d h i j (a, xExterior) :=
    ((graph_global_coefficients_eq_exterior (η := η) hrCoeff hrCoeffR p (ψ h) (Φ h)
      H (fun s ↦ P (1 / (δ * H s))) (z := (a, x)) hx).2.1 i j).trans
      ((graph_global_coefficients_eq_exterior (η := η) hrCoeff hrCoeffR p (ψ h) (Φ h)
        H (fun s ↦ P (1 / (δ * H s))) (z := (a, xExterior)) hxExterior).2.1 i j).symm
  have hRadius : graph.joinCoefficientRadius = Rcoeff := by
    unfold RegularGraphTrial.joinCoefficientRadius
    rw [hrad]
  let hgr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
  let hgR := graph.joinCoefficientRadius_lt
  have hGraphB (q : CT) (i : Fin 3) :
      (F h).B δ Ω Ωε h θ i q =
        graphGlobalDrift t₀ η hgr hgR graph.ψ (levelPhysicalCoordinates q) i := by
    rw [hBmatch, hψeq]
    exact graph_global_coefficients_congr_radii
      (fun hr hR ↦ graphGlobalDrift t₀ η hr hR (ψ h) (levelPhysicalCoordinates q) i)
      hrCoeff hrCoeffR hgr hgR hRadius.symm hrad.symm
  have hdGraph : graphGlobalMatrix t₀ η hrCoeff hrCoeffR graph.ψ = d h := by
    rw [hψeq]
  have hGraphd (q : CT) (i j : Fin 3) :
      (F h).b δ Ω Ωε h θ i j q =
        graphGlobalMatrix t₀ η hgr hgR graph.ψ i j (levelPhysicalCoordinates q) := by
    rw [hdmatch, ← hdGraph]
    exact graph_global_coefficients_congr_radii
      (fun hr hR ↦ graphGlobalMatrix t₀ η hr hR graph.ψ i j (levelPhysicalCoordinates q))
      hrCoeff hrCoeffR hgr hgR hRadius.symm hrad.symm
  have hGraphW (q : CT) :
      (F h).W₀ δ Ω Ωε h θ q = graphGlobalPotential t₀ η hgr hgR
        p graph.ψ graph.V H (fun s ↦ graph.P (1 / (δ * H s))) (levelPhysicalCoordinates q) := by
    rw [hWmatch, hψeq, hΦeq, hPmatch]
    exact graph_global_coefficients_congr_radii
      (fun hr hR ↦ graphGlobalPotential t₀ η hr hR p (ψ h) (Φ h) H
        (fun s ↦ P (1 / (δ * H s))) (levelPhysicalCoordinates q))
      hrCoeff hrCoeffR hgr hgR hRadius.symm hrad.symm
  have hTime₂ (x : Space) : ContDiff ℝ 2 (fun a ↦ levelScheduleMetric (d h) a x) := by
    rw [← hdGraph]
    exact (hTime x).of_le (by simp)
  have hInv := hInverse (a₀ := aₛ) le_rfl (hbasic h hhT hhBasic' aₛ
      ((le_max_left _ _).trans haCoeff)) hV
      (by simpa only [hdphys] using hell) (by simpa only [hdphys] using hupp)
      (by simpa only [hdphys] using hext) (by simpa only [hds] using hTime₂)
      (by simpa only [hdphys] using hg₀) (by simpa only [hdphys] using hg₁)
      (by
        simp only [hBphys, hdphys]
        exact fun a ha ↦ hRamp a (((le_max_left _ _).trans haCoeff).trans_lt ha))
      (by
        rw [hds, ← hdGraph]
        exact fun a ha ↦ hJets (delayedLevelCount A hs a) a ha)
      (hGapBound A t hs ht hA hStageGap
        (fun i ↦ (le_max_left _ _).trans (hdelay i).2.le)
        (fun i ↦ (le_max_right _ _).trans (hdelay i).2.le) hwidthLate aₛ haGap
        (fun a ha ↦ (htail a ha).2.le.trans (min_le_right _ _))
        (fun i a ha ↦ (hstage i a ha).2.2.2.1.le.trans (min_le_right _ _)))
      graph hη hGraphB hGraphd (fun a ↦ by rw [hVmatch, hPmatch]) hGraphW rfl hRadius.le
  refine hEndpoint A t K ht (fun i ↦ zero_le_four.trans (hA i).le) hs hStageGap
    (fun i ↦ (hdelay i).1.le.trans (hhalf i)) hdelayK hK hKdouble hKgap
    (fun i a ha ↦ (hstage i a ha).2.2.1.le) aₛ hstart ha₀ hlogH ?_ hInv
  intro a ha
  obtain ⟨src, _, _⟩ := hSource _ K (smoothStageIncrement A t δ) a (hstart.trans ha)
    (fun s hs' ↦ (htail s (ha.trans hs'.le)).2.le.trans (min_le_left _ _))
    (fun s hs' i _ ↦ ⟨hK i, (smoothStageIncrement_bounds (ht i) (zero_le_four.trans (hA i).le)
      hh hh₁ hδ.le (ha₀.trans (ha.trans hs'.le))).2.2⟩)
  exact ⟨src⟩

end NLW
