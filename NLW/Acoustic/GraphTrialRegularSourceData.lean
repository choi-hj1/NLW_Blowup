module

public import NLW.Acoustic.GraphTrialFromBall
public import NLW.Acoustic.GraphTrialActualSource
public import NLW.Acoustic.GraphShrinkBall

import NLW.Oscillator.AngleExistence

/-! # Scheduled source data for the reflected graph trial

The signed residual and binomial coefficients use the same reflected and
smoothed trial. Their Fourier representatives use the nonlinear cutoff from
the smaller-ball schedule.
-/

public section

namespace NLW

open ContinuousLinearMap Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Clock" E => (E × ℝ × ℝ) × ST

/-- All residual and binomial Fourier moment estimates hold on a common
almost-everywhere set of times on the source tail. -/
theorem RegularGraphSourceData.ae_fourier_moments
    {p : ℕ} {h δ C t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    {graph : RegularGraphTrial h δ t₀}
    (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph) :
    ∀ᵐ a ∂(volume.restrict (Ioi t₀) : Measure ℝ),
      (∀ j : ℕ, MemLp (fun ξ ↦ japaneseBracket ξ ^ j • src.R (a, ξ)) 2 volume ∧
        lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • src.R (a, ξ)) 2 volume ≤
          src.CR j * sourceScheduleScale h δ a ^ (-2 - (j : ℝ) / 2)) ∧
      (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ,
        MemLp (fun ξ ↦ japaneseBracket ξ ^ j • src.c l a ξ) 2 volume ∧
        lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • src.c l a ξ) 2 volume ≤
          src.Cc l j * sourceScheduleScale h δ a ^ (-2 - (j : ℝ) / 2)) := by
  refine (ae_all_iff.mpr src.residual_moment).and ?_
  have hcoeff : ∀ l : (Finset.Icc 2 p : Finset ℕ), ∀ᵐ a ∂(volume.restrict (Ioi t₀) : Measure ℝ),
      ∀ j : ℕ, MemLp (fun ξ ↦ japaneseBracket ξ ^ j • src.c l a ξ) 2 volume ∧
        lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • src.c l a ξ) 2 volume ≤
          src.Cc l j * sourceScheduleScale h δ a ^ (-2 - (j : ℝ) / 2) :=
    fun l ↦ ae_all_iff.mpr (src.coeff_moment l l.property)
  exact (ae_all_iff.mpr hcoeff).mono fun _ ha l hl ↦ ha ⟨l, hl⟩

section Ball

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- Schedule the exact residual and binomial representatives for a regular
trial with the reflected coefficient formulas of
`exists_normalized_regular_graph_trial_from_ball`. The centered frozen
acoustic equation, finite correction equations, and independent-clock margins
are explicit inputs. Reflection and the evaluated coefficient estimates give
the uncut bounds and the two spatial jet bounds for the normalized profile
error. Every scheduled tail uses the same trial on the smaller ball. -/
theorem exists_scheduled_regular_graph_source_data_of_trial_from_ball
    {p : ℕ} (hp : 1 < p) (rate : E)
    (eG : G ≃L[ℝ] (E × Space)) (eW : W ≃L[ℝ] ((E × ℝ) × Space))
    {h δ C t₀ R₁ b ε μ w m K₁ : ℝ} {centers : ℕ → ℝ}
    (hcenters : Tendsto centers atTop atTop)
    (hh : 0 < h) (hδ : 0 < δ) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (ht₀ : 0 ≤ t₀) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hε : 0 < ε) (hμ : 0 < μ) (hw : 0 < w) (hm : 0 < m)
    (graph : RegularGraphTrial h δ t₀) (g : GraphJoinCutoffGeometry graph.r)
    (hR₁ : graph.r < R₁) (hscale : sourceScheduleScale h δ t₀ ≤ min 1 b)
    (base : (E × Space) → ℝ) (corr : ℕ → (E × Space) → ℝ) (wave : ℕ → ((E × ℝ) × Space) → ℝ)
    (hbC : ContDiffOn ℝ (2060 : ℕ) base (trialBallDomain E R₁))
    (hbB : ∃ B ≥ 0, ∀ k ≤ 2060, ∀ x ∈ trialBallDomain E R₁,
      ‖iteratedFDerivWithin ℝ k base (trialBallDomain E R₁) x‖ ≤ B)
    (hfC : ∀ i ∈ Finset.Icc 2 199,
      ContDiffOn ℝ (trialPhaseBallOrder i) (corr i) (trialBallDomain E R₁))
    (hfB : ∀ i ∈ Finset.Icc 2 199, ∃ B ≥ 0, ∀ k ≤ trialPhaseBallOrder i,
      ∀ x ∈ trialBallDomain E R₁,
        ‖iteratedFDerivWithin ℝ k (corr i) (trialBallDomain E R₁) x‖ ≤ B)
    (hvC : ∀ i ∈ Finset.Icc 2 200,
      ContDiffOn ℝ (trialWaveBallOrder i) (wave i) (trialBallDomain (E × ℝ) R₁))
    (hvB : ∀ i ∈ Finset.Icc 2 200, ∃ B ≥ 0, ∀ k ≤ trialWaveBallOrder i,
      ∀ x ∈ trialBallDomain (E × ℝ) R₁,
        ‖iteratedFDerivWithin ℝ k (wave i) (trialBallDomain (E × ℝ) R₁) x‖ ≤ B)
    (hPC : ContDiff ℝ ∞ graph.P) (P' : ℝ → ℝ)
    (hP' : ∀ θ, HasDerivAt graph.P (P' θ) θ)
    (hOsc : ∀ θ, HasDerivAt P' (-(graph.P θ ^ p)) θ)
    {s : Set ST} (hs : IsOpen s) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ z ∈ s, ∀ H ∈ Icc 0 b, ‖(z, H)‖ ≤ M)
    (hball : ∀ x ∈ ball (0 : Space) graph.r, (0, x) ∈ s) :
    let R := graph.r
    let H := sourceScheduleScale h δ
    let χ := g.withScheduledSource.χ₀
    let residual := graphSourceExtend t₀ χ (graphCorrectionTrialSource p graph.ψ h δ graph.V)
    let coeff := fun l ↦ graphSourceExtend t₀ χ (graphPhysicalBinomial p graph.ψ graph.V l)
    let Bext := trialBallCoefficientExtension eG 2060 R₁ base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R₁ (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₁ (wave i)
    let Pext := graph.P ∘ fun x ↦ (eW x).1.2
    let L : E × ST →L[ℝ] G :=
      (eG.symm : (E × Space) →L[ℝ] G).comp
        ((fst ℝ E ST).prod ((snd ℝ ℝ Space).comp (snd ℝ E ST)))
    let Q : (E × ℝ) × ST →L[ℝ] W :=
      (eW.symm : ((E × ℝ) × Space) →L[ℝ] W).comp
        ((fst ℝ (E × ℝ) ST).prod ((snd ℝ ℝ Space).comp (snd ℝ (E × ℝ) ST)))
    let Ψ := graphTrialIndependentSmoothedGraph L Bext Fext
    graph.ψ = (fun z : ST ↦ trialSmoothedGraph Bext Fext (acousticScale h δ z.1)
      (eG.symm (z.1 • rate, z.2))) →
    graph.V = (fun z : ST ↦ trialSmoothedWave Pext Uext (acousticScale h δ z.1)
      (eW.symm ((z.1 • rate, 1 / (δ * acousticScale h δ z.1)), z.2))) →
    let Lg := L.comp (graphTrialSlowArgument rate)
    let Lv := graphTrialCenteredProfileArgument rate Q
    let Χ := trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient Bext Fext)
    let ψ (i : E × Ioi t₀ × ℝ) := trialGraphCoefficientOrbit Lg (L (i.1, (i.2.1, 0))) Χ
    let gs (i : E × Ioi t₀ × ℝ) :=
      trialGraphCoefficientOrbit Lg (L (i.1, (i.2.1, 0))) (trialSmoothedGraph Bext Fext)
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, ε ≤ graphTrialSlope δ (ψ i) (z, H)) →
    (∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, μ ≤ graphTrialMassSq δ (ψ i) (z, H)) →
    (∀ (η : E) (a : Ioi t₀) z, z ∈ s →
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
        (fun q : Point ↦ graphTrialCenteredBase Lg (L (η, (a, 0))) Bext q.1) (z, 0) = 0) →
    (∀ (η : E) (a : Ioi t₀) θ z, z ∈ s →
      let B := graphTrialCenteredBase Lg (L (η, (a, 0))) Bext
      let f := graphTrialCenteredGraphCoeffs Lg (L (η, (a, 0))) Fext
      let U := graphTrialCenteredWaveCoeffs Lv (Q ((η, 0), (a, 0))) graph.P Uext
      let T := graphTrialActualFormalData p δ B
      ∀ m, 2 ≤ m → m ≤ 200 →
        graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U m) +
          (T.angle (U 0) * T.shiftedAcoustic (m - 1) (f (m - 1)) +
            T.lowerResidualCoeff p f U m)) = 0) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b, ε ≤ graphTrialSlope δ (gs i) ((0, y), H)) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b,
      ∀ᶠ q : Point in 𝓝 ((0, y), H), μ ≤ graphTrialMassSq δ (gs i) q ∧
        μ ≤ graphTrialMassSq δ (ψ i) q) →
    let error := fun z : ST ↦ (graph.V z - graph.P (acousticFastPhase h δ z.1)) / H z.1 ^ 2
    GraphSpatialJets t₀ R (fun _ ↦ 1) 100 error ∧
    GraphSpatialJets t₀ R (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ error ∧
    ∃ (σ : ℕ → ℕ) (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ) (ε : ℕ → ℝ),
      StrictMono σ ∧ (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      let K := centers ∘ σ
      StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧ (∀ i, K₁ ≤ K i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
      ∀ (D E hShift b τ M εExtra : ℕ → ℝ) (γ c a₀ : ℝ),
        (∀ i, 1 ≤ E i) → 1 ≤ D 0 → (∀ i, 0 < hShift i) →
        (∀ i, 0 < τ i) → (∀ i, 0 < εExtra i) →
        (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 →
        ∃ (aₛ : ℝ) (t A : ℕ → ℝ),
          ∃ hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
          ∃ hstart : t₀ ≤ aₛ,
          max a₀ 0 ≤ aₛ ∧
          (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
          (∀ i, b i < A i / 2) ∧
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            H a < hShift i ∧ E i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
            E i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
            |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
            (a ≤ A i → E i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
              (10 ^ 6 : ℝ)⁻¹)) ∧
          let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
          let Δ := smoothStageIncrement A t δ
          (∀ a, 0 ≤ a →
            levelDelayLog h δ a ^ (-(1 / 2) : ℝ) * levelReconstructionSum D (levels a).card ≤ 1) ∧
          (∀ a, aₛ ≤ a →
            let i := (levels a).card
            let n : ℕ := 365 + i
            (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
              H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
          (∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0)) ∧
          (∀ (μ : Measure ℝ) s, aₛ ≤ s →
            (∀ᵐ a ∂μ.restrict (Ioi s), H a ≤ min (ε (levels a).card) (εExtra (levels a).card)) ∧
            ∀ᵐ a ∂μ.restrict (Ioi s), ∀ i ∈ levels a,
              K₁ ≤ K i ∧ 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a ∧
              Δ i a ≤ Real.log (H a)⁻¹ / 32 ∧ K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ)) ∧
          ∀ s (hs : aₛ ≤ s),
            ∃ src : RegularGraphSourceData p h δ C s levels K Δ
                ((graph.restrictBall g.one_lt_r₀
                  ((g.r₀_lt_r₁.trans g.r₁_lt_R).le)).restrictTail (hstart.trans hs)),
              src.residual = residual ∧ src.coeff = coeff ∧
              src.R = graphSourceFourier residual ∧
              src.c = (fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)) ∧
              src.CR = CR ∧ src.Cc = Cc := by
  intro R H χ residual coeff Bext Fext Uext Pext L Q Ψ hψ hV
    Lg Lv Χ ψ gs Ω hAnchorSlope hAnchorRad hPolySlope hPolyMass hFrozen hCorrect
    hSmoothSlope hSmoothMass error
  have hposR₁ : 0 < R₁ := (zero_lt_one.trans graph.radius_gt_one).trans hR₁
  obtain ⟨B, hB, hbJet⟩ := hbB
  obtain ⟨hBextC, hBextB, _⟩ :=
    trialBallCoefficientExtension_jets eG hposR₁ hB hbC hbJet
      (periods := ∅) (fun _ hi ↦ False.elim hi)
  have hFext (i : ℕ) (hi : i ∈ Finset.Icc 2 199) :
      ContDiff ℝ (1101 : ℕ) (Fext i) ∧ ∀ k ≤ 1101, ∃ D : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k (Fext i) x‖ ≤ D := by
    obtain ⟨B, hB, hfJet⟩ := hfB i hi
    obtain ⟨hc, hd, _⟩ := trialBallCoefficientExtension_jets eG hposR₁ hB (hfC i hi) hfJet
      (periods := ∅) (fun _ hj ↦ False.elim hj)
    have hi' : i ≤ 200 := (Finset.mem_Icc.mp hi).2.trans (by decide)
    have horder : 1101 ≤ trialPhaseBallOrder i :=
      (by decide : 1101 ≤ 2000).trans (trial_ball_order_budget hi').2.1
    exact ⟨hc.of_le (Nat.cast_le.mpr horder), fun k hk ↦ hd k (hk.trans horder)⟩
  have hUext (i : ℕ) (hi : i ∈ Finset.Icc 2 200) :
      ContDiff ℝ (1101 : ℕ) (Uext i) ∧ ∀ k ≤ 1101, ∃ D : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k (Uext i) x‖ ≤ D := by
    obtain ⟨B, hB, hvJet⟩ := hvB i hi
    obtain ⟨hc, hd, _⟩ := trialBallCoefficientExtension_jets eW hposR₁ hB (hvC i hi) hvJet
      (periods := ∅) (fun _ hj ↦ False.elim hj)
    have horder : 1101 ≤ trialWaveBallOrder i :=
      (by decide : 1101 ≤ 2060).trans (trial_ball_order_budget (Finset.mem_Icc.mp hi).2).1
    exact ⟨hc.of_le (Nat.cast_le.mpr horder), fun k hk ↦ hd k (hk.trans horder)⟩
  let angle : W →L[ℝ] ℝ :=
    (snd ℝ E ℝ).comp ((fst ℝ (E × ℝ) Space).comp (eW : W →L[ℝ] ((E × ℝ) × Space)))
  have hPextC : ContDiff ℝ ∞ Pext := hPC.comp angle.contDiff
  have hPextB (k : ℕ) : ∃ D : ℝ, ∀ x, ‖iteratedFDeriv ℝ k Pext x‖ ≤ D := by
    obtain ⟨B, _, hB⟩ :=
      exists_abs_iteratedDeriv_le_of_periodic hPC graph.period_pos.ne' graph.periodic k
    refine ⟨B * ‖angle‖ ^ k, fun x ↦ ?_⟩
    change ‖iteratedFDeriv ℝ k (graph.P ∘ angle) x‖ ≤ _
    rw [angle.iteratedFDeriv_comp_right hPC x (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB k le_rfl (angle x)) (pow_nonneg (norm_nonneg _) _)
  have hangle (q : (E × ℝ) × ST) : Pext (Q q) = graph.P q.1.2 := by
    change graph.P (eW (eW.symm (q.1, q.2.2))).1.2 = _
    rw [eW.apply_symm_apply]
  have hψeq : graph.ψ = fun z ↦ Ψ ((z.1 • rate, acousticScale h δ z.1), z) := hψ
  have hVeq : graph.V = graphTrialSmoothedProfile Q Pext Uext ∘ graphTrialClock rate h δ := by
    rw [hV]
    funext z
    change trialSmoothedWave Pext Uext (acousticScale h δ z.1)
        (eW.symm ((z.1 • rate, 1 / (δ * acousticScale h δ z.1)), z.2)) =
      trialSmoothedWave Pext Uext (acousticScale h δ z.1)
        (eW.symm ((z.1 • rate, acousticFastPhase h δ z.1), z.2))
    rw [acoustic_fast_phase_eq_inv_scale hδ.ne']
  have hinner : g.r₀ < graph.r := g.r₀_lt_r₁.trans g.r₁_lt_R
  let inner := graph.restrictBall g.one_lt_r₀ hinner.le
  obtain ⟨B, low, J, U, hB, hlow, hJ, hU, _, hsmall, hcoeff, hresJet, hcoeffJet, _⟩ :=
    exists_graph_trial_actual_source_uncut_bounds hp rate hh hδ ht₀ hb hb₁ hε hμ hw hm
      inner hinner hscale L Q Bext Fext Pext Uext
      (hBextC.of_le (by decide)) (fun k hk ↦ hBextB k (hk.trans (by decide)))
      (fun i hi ↦ (hFext i hi).1) (fun i hi ↦ (hFext i hi).2)
      hPextC hPextB (fun i hi ↦ (hUext i hi).1) (fun i hi ↦ (hUext i hi).2)
      hangle hψeq hVeq graph.spacelike_gap graph.slope_bounds hs hM hx hball P' hP' hOsc
      hAnchorSlope hAnchorRad hPolySlope hPolyMass hFrozen hCorrect hSmoothSlope hSmoothMass
  have hH (a : ℝ) (ha : t₀ < a) : H a ≤ 1 := by
    refine le_trans ?_ (hscale.trans (min_le_left _ _))
    change h * Real.exp (-δ * a) ≤ h * Real.exp (-δ * t₀)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.le (neg_nonpos.mpr hδ.le))) hh.le
  obtain ⟨B₀, hB₀, hPB₀⟩ :=
    exists_abs_iteratedDeriv_le_of_periodic hPC graph.period_pos.ne' graph.periodic 0
  have hP₀ (θ : ℝ) : |graph.P θ| ≤ B₀ := by
    simpa only [iteratedDeriv_zero] using hPB₀ 0 le_rfl θ
  obtain ⟨_, herrorLow, _, herrorAll⟩ :=
    graph_trial_evaluated_profile_jets (R := R) rate hh hH Q hangle hB₀.le hP₀
      (fun i hi ↦ (hUext i hi).1.of_le (by decide))
      (fun i hi k hk ↦ (hUext i hi).2 k (hk.trans (by decide)))
  have herror : error = fun z : ST ↦
      ((graphTrialSmoothedProfile Q Pext Uext ∘ graphTrialClock rate h δ) z -
        graph.P (acousticFastPhase h δ z.1)) / H z.1 ^ 2 :=
    congrArg (fun (V : ST → ℝ) z ↦
      (V z - graph.P (acousticFastPhase h δ z.1)) / H z.1 ^ 2) hVeq
  refine ⟨herror.symm ▸ herrorLow, herror.symm ▸ herrorAll, ?_⟩
  exact exists_scheduled_regular_graph_source_data_on_innerBall
      hcenters hp hh hδ hC hK₁ graph g (hB 0) (fun j _ ↦ hlow j) hJ
      (fun l _ j ↦ hU l j) hsmall hcoeff hresJet hcoeffJet

end Ball

end NLW
