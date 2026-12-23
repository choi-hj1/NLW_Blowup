module

public import NLW.Acoustic.GraphJoinFixedPointEndpoint

import NLW.Acoustic.GraphJoinSelectionWitnesses
import NLW.Acoustic.GraphJoinTranslatedSlices
import NLW.Acoustic.GraphJoinActualPotential
import NLW.Acoustic.GraphJoinMetricData
import NLW.Acoustic.GraphJoinTemporalCoefficientData
import NLW.Acoustic.GraphTrialEvaluatedJets
import NLW.Scalar.BackwardCoefficientRealization
import NLW.Acoustic.GraphSelectionTail
import NLW.Scalar.JoinWaveSymbols
import NLW.Scalar.SmoothSchedule

/-! # Forward blowup from a tested graph-join inverse

The activation schedule and the inner source continue to the selected tail.
Both cutoff identities use the same branch outputs as the translated slices.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "J[" a "]" => jointConjReflection (ν[a])

private theorem graphJoin_active_count_budget
    {h δ : ℝ} {A ε : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i)))
    (hbudget : ∀ i s, A i - Real.sqrt (A i) ≤ s →
      sourceScheduleScale h δ s ≤ ε (i + 1))
    (s : ℝ) (hpos : 0 < (sourceActiveLevels _ hs s).card) :
    sourceScheduleScale h δ s ≤ ε (sourceActiveLevels _ hs s).card := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hiActive : i ∈ sourceActiveLevels _ hs s := by
    rw [sourceActiveLevels_eq_range hs hmono s, Finset.mem_range, hi]
    exact Nat.lt_succ_self i
  rw [hi]
  exact hbudget i s (mem_sourceActiveLevels.mp hiActive)

/-- The signed coefficient and activation budgets suffice for the forward
endpoint when the low inverse is tested on every sufficiently late tail.
At the shared later start, the common source and the rebased selection
retain the original activation schedule and Fourier representatives. -/
theorem RegularGraphTrial.exists_forward_blowup_of_tested_inverse
    {p : ℕ} {h δ t₀ Cb : ℝ}
    {E G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η)
    (b₀ : ℕ → ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ Cb)
    (hp : 1 < p) (hP : ContDiff ℝ ∞ graph.P) (hH : ∀ s > t₀, sourceScheduleScale h δ s ≤ 1)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C)
    (Qwave : (E × ℝ) × ST →L[ℝ] Y) {Pwave : Y → ℝ} {wave : ℕ → Y → ℝ}
    (hangle : ∀ q, Pwave (Qwave q) = graph.P q.1.2)
    (hprofile : graph.V = graphTrialSmoothedProfile Qwave Pwave wave ∘ graphTrialClock rate h δ)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ C) :
    show Prop from by
      exact (
        let H := sourceScheduleScale h δ
        let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
        let hrR := graph.joinCoefficientRadius_lt
        let P₀ := fun s ↦ graph.P (1 / (δ * H s))
        let W := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H P₀
        let V₀ := fun s ↦ (p : ℝ) * P₀ s ^ (p - 1)
        let hB := (graph.joinGeometry_metric_smooth hη).1
        let hd := (graph.joinGeometry_metric_smooth hη).2
        let hc := contDiff_backwardHalfDivergenceShift hB (-graphTrialDensityRate p δ)
        let Ω := ball (0 : Space) graph.joinCoefficientRadius
        ∃ (ε delay : ℕ → ℝ) (aMoment : ℝ),
          (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ (∀ i, b₀ i ≤ delay i) ∧
          max (t₀ + 2 * η) 0 ≤ aMoment ∧
        ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hAn : ∀ i, 0 ≤ A i)
          (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
          (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
          (∀ i, 1 ≤ K i) →
          (∀ i, 2 * K i ≤ K (i + 1)) →
          (∀ i, 10 ^ 5 * (p : ℝ) * Cb ^ 4 * K i < K (i + 1)) →
          (∀ i s, A i - Real.sqrt (A i) ≤ s → H s ≤ ε (i + 1)) →
        let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
        let Δ := smoothStageIncrement A t δ
        let plus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
        let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
        ∀ (aCommon : ℝ) (hstart : t₀ ≤ aCommon), 0 ≤ aCommon →
          (∀ a ≥ aCommon, 1 ≤ Real.log (H a)⁻¹) →
          (∀ a (ha : aCommon ≤ a),
            Nonempty (RegularGraphSourceData p h δ Cb a levels K Δ
              (graph.joinInnerSourceTrial.rebase (hstart.trans ha)))) →
          (∀ᶠ a in atTop,
            let Vpot := fun q : ST ↦ W q + H q.1 ^ (-2 : ℤ) * V₀ q.1
            let adj := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
            ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧
              (∀ F, S (J[a] F) = J[a] (S F)) ∧
              ∀ F (test : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
                let l := fun z ↦ ((minus z)⁻¹ • S F z) * conj (weightedLevelTestFourier (adj test) z)
                let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
                  conj (weightedLevelTestFourier (test : ST → ℝ) z)
                Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
                  (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
        ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
          ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
          ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
          0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
          (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
            T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
            ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
          (∀ L η : ℝ, 0 < η →
            ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|)) := by
  intro result
  dsimp (config := { zeta := false }) only [result]
  intro H hr hrR P₀ W V₀ hB' hd' hc Ω
  let g := graph.joinGeometry
  let B := graphGlobalDrift t₀ η hr hrR graph.ψ
  let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
  obtain ⟨delayEnd, hDelayEnd, hEndpoint⟩ :=
    graph.exists_forward_blowup_of_signed_branches hη b₀ hh hh₁ hδ hCb hp hP hH
      rate L hphase hf hbd Qwave hangle hprofile hwave hwaveBd
  let aCoeff := t₀ + 2 * η
  let dInf : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = j then 1 else 0
  obtain ⟨_, hfixed, hgrowing⟩ :=
    graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH L hf hbd
  rw [← hphase] at hfixed hgrowing
  obtain ⟨MP, hPbound⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hP.continuous).exists_norm_le
  have hPabs (θ : ℝ) : |graph.P θ| ≤ MP := hPbound _ (mem_range_self θ)
  have hMP : 0 ≤ MP := (abs_nonneg _).trans (hPabs 0)
  have hfast (s : ℝ) : acousticFastPhase h δ s = 1 / (δ * H s) :=
    acoustic_fast_phase_eq_inv_scale hδ.ne' s
  have hprofileJets := graph_trial_evaluated_profile_jets (R := graph.r) rate hh hH
    Qwave hangle hMP hPabs hwave hwaveBd
  dsimp only at hprofileJets
  simp only [← hprofile, hfast] at hprofileJets
  obtain ⟨hVlow, herrLow, hVall, herrAll⟩ := hprofileJets
  let aBase := max aCoeff 0
  have haBase : aCoeff ≤ aBase := le_max_left _ _
  obtain ⟨hB, hd, hsym, hBbase, hdbase, hK, hBout, hdout, Mmetric, ell, _, _,
    hMmetric, hell, _, _, hmetric⟩ :=
    graph.exists_joinGeometry_metric_data hη hh hH rate L hphase hf hbd
  obtain ⟨hBj, hBtj, hdj, hβc, hgc, hβjet, hgjet, hgdjet, helliptic, _, _⟩ := hmetric haBase
  obtain ⟨_, hW, hWj, _, _, _, _, _⟩ :=
    graph.joinGeometry_actual_potential p hh hδ hη haBase hH hP
      hfixed.1 (by simpa only [neg_div] using hgrowing.1) hVlow herrLow
      (by simpa only [neg_div] using hVall) (by simpa only [neg_div] using herrAll)
  have hHpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hHs : ContDiff ℝ ∞ H := by
    change ContDiff ℝ ∞ (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hV₀s : ContDiff ℝ ∞ V₀ :=
    contDiff_const.mul ((hP.comp (contDiff_const.div (contDiff_const.mul hHs)
      (fun s ↦ (mul_pos hδ (hHpos s)).ne'))).pow _)
  have hHinv : ContDiff ℝ ∞ (fun s ↦ (H s ^ (2 : ℕ))⁻¹) :=
    (hHs.pow 2).inv (fun s ↦ pow_ne_zero _ (hHpos s).ne')
  have hFullV : ContDiff ℝ ∞ (fun z : ST ↦ W z + (H z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1) :=
    hW.add ((hHinv.mul hV₀s).comp contDiff_fst)
  let BV := (p : ℝ) * MP ^ (p - 1)
  have hBV : 0 ≤ BV := mul_nonneg (Nat.cast_nonneg p) (pow_nonneg hMP _)
  have hVbound (s : ℝ) : |V₀ s| ≤ BV := by
    dsimp only [V₀, P₀, BV]
    rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg p)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hPabs _) _) (Nat.cast_nonneg p)
  obtain ⟨AW, hAW, hAWbound⟩ := hWj.bound
  let BW := ∑ n ∈ Finset.range 9, AW n
  have hBW : 0 ≤ BW := Finset.sum_nonneg fun n _ ↦ hAW n
  have hWtail (s : ℝ) (hs : s ∈ Ioi aBase) :
      ContDiff ℝ 8 (fun x ↦ W (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W (s, y)) x‖ ≤ BW := by
    refine ⟨(hWj.smooth s hs).of_le (by simp), fun n hn x ↦ ?_⟩
    have hb := hAWbound s hs n x
    have hn' : n ≤ 20 + 0 := by omega
    simp only [joinCoefficientJetWeight, joinCoefficientJetLoss, ite_eq_left hn', Nat.cast_zero,
      neg_zero, zero_div, Real.rpow_zero, mul_one] at hb
    exact hb.trans (Finset.single_le_sum (fun i _ ↦ hAW i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hBFamily (i : Fin 3) :
      ∃ f : BackwardBesselCoefficientFamily,
        (∀ s x, backwardBesselPhysicalCoefficient (f.constant s) (f.profile s) x =
          (B (s, x) i : ℂ)) ∧
        (∀ s x, backwardBesselPhysicalCoefficient (f.constantDeriv s) (f.profileDeriv s) x =
          ((fderiv ℝ B (s, x) (1, 0)) i : ℂ)) := by
    let πi := EuclideanSpace.proj (𝕜 := ℝ) i
    obtain ⟨f, hf, hft⟩ := exists_backwardBesselCoefficientFamily_of_compact_remainder
      (C := fun q ↦ B q i) (c := fun _ ↦ 0) (πi.contDiff.comp hB) contDiff_const hK
      (fun s x hx ↦ by rw [show B (s, x) = 0 from hBout s x hx, PiLp.zero_apply])
    refine ⟨f, hf, fun s x ↦ ?_⟩
    have he := (πi.hasFDerivAt.comp (s, x)
      ((hB.differentiable (by simp) (s, x)).hasFDerivAt)).fderiv
    exact (hft s x).trans (congrArg (fun L : ST →L[ℝ] ℝ ↦ (L (1, 0) : ℂ)) he)
  choose vB hvB hvBt using hBFamily
  have hdFamily (i j : Fin 3) :
      ∃ f : BackwardBesselCoefficientFamily, ∀ s x,
        backwardBesselPhysicalCoefficient (f.constant s) (f.profile s) x = (d j i (s, x) : ℂ) := by
    obtain ⟨f, hf, _⟩ := exists_backwardBesselCoefficientFamily_of_compact_remainder
      (hd j i) (hdbase j i) hK (hdout j i)
    exact ⟨f, hf⟩
  choose vd hvd using hdFamily
  obtain ⟨_, _, _, QW, _, _, _, hPhysicalW, _, _, hConstW, _, _, _, _, _, _, _, hContW⟩ :=
    graph.exists_joinGeometry_temporal_slices p hη hh hδ hP
  have hBesselW (s : ℝ) (x : Space) :
      backwardBesselPhysicalCoefficient 0 (QW s).profile x = (W (s, x) : ℂ) := by
    have he := congrFun (hPhysicalW s) x
    rw [TemporalCoefficientSlice.physical, hConstW s] at he
    exact he
  obtain ⟨ε, aMoment, delaySel, _, _, hε, haMoment, _, _, _, hSelect⟩ :=
    graph.exists_joinGeometry_signed_selection_with_witnesses p b₀ hh hh₁ hδ hCb
      (le_max_right aCoeff 0) hK hB hd hW (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
      (fun _ _ ↦ measurable_const) measurable_const hBj hBtj hdj hWj 0 dInf hBbase hdbase
      hBout hdout hMmetric hell hβc hgc hβjet hgjet hgdjet hsym helliptic hBV hBW
      (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hVbound s) hWtail
      vB vd continuous_const hContW hV₀s.continuous hBV hVbound hFullV
      (fun s i x ↦ hvB i s x) (fun s i x ↦ hvBt i s x) (fun s i j x ↦ hvd j i s x) hBesselW
  refine ⟨ε, fun i ↦ max (delayEnd i) (delaySel i), aMoment, hε,
    fun i ↦ (hDelayEnd i).trans (le_max_left _ _), haMoment, ?_⟩
  intro A t K ht hAn hs hgaps hstage hdelayK hK₁ hKdouble hKgap hbudget
    levels Δ plus minus aCommon hstart haCommon hlogCommon hsrc hInv
  have hmono := monotone_smoothStageStart ht hgaps
  have hKn (i : ℕ) : 0 ≤ K i := zero_le_one.trans (hK₁ i)
  have hcap := graphJoin_threshold_cap_of_delay hh hδ hKn hdelayK
  obtain ⟨a₂, _, _, _, sel, _, S, V, R, Q, G, hBranches⟩ :=
    hSelect hs ht hAn hgaps (hK₁ 0) hKdouble hcap
      (fun s _ ↦ graphJoin_active_count_budget hs hmono hbudget s) hmono
      (fun i ↦ (le_max_right _ _).trans (hstage i)) hdelayK hInv
  let b := max aCommon a₂
  have hbCommon : aCommon ≤ b := le_max_left _ _
  have hbSel : a₂ ≤ b := le_max_right _ _
  obtain ⟨src⟩ := hsrc b hbCommon
  refine hEndpoint A t K ht hAn hs hmono (fun i ↦ (le_max_left _ _).trans (hstage i))
    hdelayK hKn hKgap (b := b) (branchStart := a₂) (hstart.trans hbCommon)
    (haCommon.trans hbCommon) src (sel.rebase hbSel) ?_
  intro a ha ha₀ hlog
  have hba : b ≤ a := (le_max_left _ _).trans ha
  obtain ⟨hGraph, hQ, hReal, _, _, hS, hPair, hData⟩ := hBranches a (hbSel.trans hba)
  refine ⟨R a, Q a, G a, S a, V a, hGraph, (fun F hF ↦ (hReal F hF).1), hS,
    (fun test F ↦ hPair F test), ?_⟩
  intro F
  obtain ⟨_, _, _, hw, hdw, _, _, _, hWeak, _, hwLp, hdwLp, _, _, _, _,
    hDecode, hDecay, hCut, hCut'⟩ := hData F
  have hSlices :=
    graphJoin_ae_integrable_translated_slices hs ht hh hδ ha₀ (zero_le_one.trans hCb)
      hcap hlog g.ψ g.ρ g.kernel_even g.kernel_real
      (joinWaveTailSymbolBounds_of_log g.ρ g.kernel_plateau hh hδ
        (hlogCommon a (hbCommon.trans hba))) hw hdw hwLp hdwLp
      (G a (Q a (R a ((graphJoinSourceEquiv a).symm F))))
  exact ⟨hdw, hWeak, hwLp, hdwLp, hQ, hDecode, hCut, hCut', hSlices,
    fun n _ ↦ hDecay n⟩

end NLW
