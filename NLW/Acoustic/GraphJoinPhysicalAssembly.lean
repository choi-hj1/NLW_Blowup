module

public import NLW.Acoustic.GraphJoinFromSelection
public import NLW.Acoustic.GraphJoinRestrictedEquation
public import NLW.Acoustic.GraphTrialEvaluatedJets

import NLW.Acoustic.GraphAxisSeries
import NLW.Acoustic.GraphJoinActualPotential
import NLW.Acoustic.GraphJoinMetricData
import NLW.Acoustic.GraphJoinTemporalCoefficientData
import NLW.Scalar.JoinWaveSymbols
import NLW.Scalar.SliceMeasurable

/-! # Physical assembly of the regular graph join -/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set FourierTransform
open scoped ComplexConjugate ContDiff SchwartzMap

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "μ[" a "]" => backwardSourceMeasure a

local notation "localized[" g "," U "]" =>
  TemporalFourierCoefficient.applyCutoff
    (temporalPhysicalCutoffCoefficient (GraphJoinCutoffGeometry.χ₁ g)) U

/-- The inverse-scale logarithm is nondecreasing in time for nonnegative decay rate. -/
theorem monotone_log_inv_sourceScheduleScale {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) :
    Monotone (fun a ↦ Real.log (sourceScheduleScale h δ a)⁻¹) := by
  intro a b hab
  simp only [log_inv_sourceScheduleScale hh]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hab hδ) _

private theorem graph_fixed_jets_of_joint_bounds {t₀ R : ℝ} {ρ : ℝ → ℝ}
    {N : WithTop ℕ} {k : ℕ} {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j : ℕ, (j : WithTop ℕ) ≤ N → ∀ m ≤ k, ∃ B ≥ (0 : ℝ), ∀ a > t₀,
      ∀ x ∈ ball (0 : Space) R, ‖iteratedFDeriv ℝ (j + m) f (a, x)‖ ≤ B * ρ a ^ j) :
    GraphFixedJets t₀ R ρ N k f := by
  induction k generalizing f with
  | zero =>
    classical
    choose B hB hbound using fun j hj ↦ hb j hj 0 le_rfl
    let L := ContinuousLinearMap.inr ℝ ℝ Space
    let D (j : ℕ) := if hj : (j : WithTop ℕ) ≤ N then B j hj * ‖L‖ ^ j else 0
    refine ⟨hf.contDiffOn, GraphSpatialJets.of_contDiffOn hf.contDiffOn
      ⟨D, fun j ↦ ?_, fun j hj a ha x hx ↦ ?_⟩⟩
    · dsimp only [D]
      split
      · exact mul_nonneg (hB _ _) (pow_nonneg (norm_nonneg L) _)
      · exact le_rfl
    · have he (y : Space) : (a, 0) + L y = (a, y) := by simp [L]
      have hcomp : (fun y : Space ↦ f (a, y)) = (fun y ↦ f ((a, 0) + y)) ∘ L :=
        funext fun y ↦ congrArg f (he y).symm
      have hderiv := L.iteratedFDeriv_comp_right (f := fun y : ST ↦ f ((a, 0) + y))
        (hf.comp (contDiff_const.add contDiff_id)) x (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      rw [hcomp, hderiv, iteratedFDeriv_comp_add_left, he]
      simp only [D, dite_eq_left hj, Nat.add_zero] at hbound ⊢
      refine ((iteratedFDeriv ℝ j f (a, x)).norm_compContinuousLinearMap_le
        (fun _ ↦ L)).trans ?_
      calc
        _ ≤ (B j hj * ρ a ^ j) * ‖L‖ ^ j := by
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            mul_le_mul_of_nonneg_right (hbound j hj a ha x hx) (pow_nonneg (norm_nonneg L) j)
        _ = _ := by ring
  | succ k ih =>
    refine ⟨ih hf (fun j hj m hm ↦ hb j hj m (hm.trans (Nat.le_succ k))), fun i ↦ ?_⟩
    let L := ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection i)
    change GraphFixedJets t₀ R ρ N k (L ∘ fderiv ℝ f)
    have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
    apply ih (L.contDiff.comp hd)
    intro j hj m hm
    obtain ⟨B, hB, hbound⟩ := hb j hj (m + 1) (Nat.succ_le_succ hm)
    refine ⟨‖L‖ * B, mul_nonneg (norm_nonneg L) hB, fun a ha x hx ↦ ?_⟩
    calc
      _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ (j + (m + 1)) f (a, x)‖ := by
        rw [← Nat.add_assoc j m 1, ← norm_iteratedFDeriv_fderiv]
        exact L.norm_iteratedFDeriv_comp_left hd.contDiffAt (by simp)
      _ ≤ ‖L‖ * (B * ρ a ^ j) := mul_le_mul_of_nonneg_left (hbound a ha x hx) (norm_nonneg L)
      _ = _ := by rw [mul_assoc]

/-- Fix the activation delays from the smoothed trial before choosing a schedule.
For every such schedule, the corrected branch data and the selection identities
on a sufficiently late tail give a regular graph join on the actual plateau.
The cutoff and all coefficient data come from the same trial. The resulting
join has the selected Fourier slices at spatial orders two and one. -/
theorem RegularGraphTrial.exists_join_on_joinPlateau_of_finite_branches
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
        let scale := sourceScheduleScale h δ
        let bδ := graphTrialDensityRate p δ
        let g := graph.joinGeometry
        let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
        let hrR := graph.joinCoefficientRadius_lt
        let B := graphGlobalDrift t₀ η hr hrR graph.ψ
        let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
        let W₀ := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V scale
          (fun s ↦ graph.P (1 / (δ * scale s)))
        let V₀ := fun s ↦ (p : ℝ) * graph.P (1 / (δ * scale s)) ^ (p - 1)
        let dbase : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦ if i = j then 1 else 0
        let hB := (graph.joinGeometry_metric_smooth hη).1
        let hd := (graph.joinGeometry_metric_smooth hη).2
        ∃ delay : ℕ → ℝ, (∀ i, b₀ i ≤ delay i) ∧
        ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (_hAn : ∀ i, 0 ≤ A i)
            (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
        (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
        ∃ T ≥ max 0 (t₀ + 2 * η), ∃ hTlog : 1 ≤ Real.log (scale T)⁻¹,
        ∀ {a : ℝ} (haT : T ≤ a) (ha : 0 ≤ a) (hlog : Real.log h / δ < a)
        (hA : Tendsto A atTop atTop),
        let hloga : 1 ≤ Real.log (scale a)⁻¹ :=
          hTlog.trans (monotone_log_inv_sourceScheduleScale hh hδ.le haT)
        let symbols := joinWaveTailSymbolBounds_of_log g.ρ g.kernel_plateau hh hδ hloga
        let cutoff := terminalGraphCutoff_of_joinWaveSymbols g.ψ hh symbols
        let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
        let Δ := smoothStageIncrement A t δ
        let plus := sourcePlusWeight levels K Δ (fun s ↦ 100 * δ * s) scale Cb
        let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
        let weighted := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Cb)
        let backWeight := backwardWaveWeight h δ (100 * δ) A t
        ∀ (sel : GraphRegularSelection h δ Cb t₀ levels K Δ)
        (Rcorr Qhigh : L[a] →L[ℝ] L[a]) (Ghigh : L[a] →L[ℝ] (L[a] × L[a]))
        (_hgraph : closure (range (fun z : backwardWaveTestSpace ↦
          (backwardWaveEncodedRealLinear (γ := 100 * δ) bδ hB hd hh hδ ht hA hlog z,
            (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA hlog z,
              backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA hlog z)))) =
          (fun y ↦ Ghigh y).graph)
        (_hRcorr : ∀ f : L[a], joint_hermitian_ae μ[a] f → joint_hermitian_ae μ[a] (Rcorr f))
        (S : E[a] →L[ℝ] E[a])
        (_hS : ∀ f : E[a], S (jointConjReflection ν[a] f) = jointConjReflection ν[a] (S f))
        (_hPair : ∀ (test : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius)) f,
          let adj := weightedLevelWaveAdjoint (Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius)
            (V := fun q : ST ↦ W₀ q + scale q.1 ^ (-2 : ℤ) * V₀ q.1) hB (contDiff_backwardHalfDivergenceShift hB (-bδ)) hd
          let l := fun q ↦ ((minus q)⁻¹ • S f q) * conj (weightedLevelTestFourier (adj test) q)
          let r := fun q ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus q • f q) *
            conj (weightedLevelTestFourier (test : ST → ℝ) q)
          Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
            (∫ q, (l q).re ∂sourceTailMeasure a) = ∫ q, (r q).re ∂sourceTailMeasure a)
        (F : E[a]) (_hF : joint_hermitian_ae (sourceTailMeasure a) F)
        (velocity : E[a] → ST → ℂ),
        let χ := fun x : Space ↦ (g.ψ x).re
        let u := Rcorr ((graphJoinSourceEquiv a).symm F)
        let F' := graphJoinSourceEquiv a u
        let z := backwardDecode backWeight 0 (Ghigh (Qhigh u)).1
        let dz := backwardDecode backWeight 1 (Ghigh (Qhigh u)).2
        let f' := weightedTemporalJoinSourceEncode (K := K) (C_b := Cb) hs ht hh hh₁ hδ ha F'
        let low := fun x ↦ (minus x)⁻¹ • S f' x
        let w := localized[g,low]
        let dw := velocity f'
        let q := jointSpatialSlice w
        let dq := jointSpatialSlice (temporalHnegTwoProfile dw)
        let comm := joinGraphLowError g.ψ g.ρ h δ (-bδ) B d (curry W₀) 0 0 dbase 0 w dw
        let pre := graphJoinUncutPair g.ρ h δ w dw z dz
        let v : ℝ → Space → ℂ := fun s ↦ 𝓕 (joinWavePhysicalCoefficient scale χ V₀ W₀ s)
        Measurable dw →
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ s, deriv φ s • backwardBesselLower 2 (q s)) = -(∫ s, φ s • dq s)) →
        MemLp (weighted 0 w) 2 (sourceTailMeasure a) →
        MemLp (weighted 1 dw) 2 (sourceTailMeasure a) →
        (∀ src : L[a], Qhigh src =ᵐ[backwardSourceMeasure a] backwardEncode backWeight 1
          (joinBackwardSource g.ρ h δ (sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus src))) →
        (let decodeBack := sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus
          let E := joinWavePotential scale (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
            (fun s x ↦ (W₀ (s, x) : ℂ)) z
          decodeBack u =ᵐ[backwardSourceMeasure a] decodeBack ((graphJoinSourceEquiv a).symm F) - (comm + E)) →
        (uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.1) →
        (uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.2) →
        ∃ join : RegularGraphJoin p h δ Cb t₀ levels K Δ graph.joinPlateauTrial sel
          (100 * δ) A t a F cutoff v,
          RegularGraphJoin.correctedSource join = F' ∧ RegularGraphJoin.w join = w ∧
          RegularGraphJoin.dw join = dw ∧ RegularGraphJoin.z join = z ∧
          RegularGraphJoin.dz join = dz ∧ RegularGraphJoin.comm join = comm ∧
          (∀ j : List (Fin 3), j.length ≤ 2 →
            (∀ᵐ s ∂ν[a], Integrable (spatialFourierWord j (sel.q a F s))) ∧
            MemLp (fun s ↦ ∫ ξ, ‖spatialFourierWord j (sel.q a F s) ξ‖) 2 ν[a]) ∧
          (∀ j : List (Fin 3), j.length ≤ 1 →
            (∀ᵐ s ∂ν[a], Integrable (spatialFourierWord j (sel.q' a F s))) ∧
            MemLp (fun s ↦ ∫ ξ, ‖spatialFourierWord j (sel.q' a F s) ξ‖) 2 ν[a])
      ) := by
  intro result
  dsimp (config := { zeta := false }) only [result]
  intro scale bδ g hr hrR B d W₀ V₀ dbase hB hd
  let a₀ := t₀ + 2 * η
  have ht₀a₀ : t₀ ≤ a₀ := le_add_of_nonneg_right (mul_nonneg (by norm_num) hη.le)
  have hscale (s : ℝ) (hs : s ∈ Ioi a₀) : scale s ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hh (Real.exp_pos _), hH s (ht₀a₀.trans_lt hs)⟩
  have hlowJets := graph_trial_evaluated_joint_bounds rate hh hH L 103 hf hbd
  have hgrowJets := graph_trial_evaluated_joint_bounds rate hh hH L 3
    (fun i hi ↦ (hf i hi).of_le (by decide)) (fun i hi n hn ↦ hbd i hi n (hn.trans (by decide)))
  dsimp only at hlowJets hgrowJets
  simp only [← hphase] at hlowJets hgrowJets
  have hfixed : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ := by
    apply graph_fixed_jets_of_joint_bounds hlowJets.1
    intro j hj m hm
    have hj' : j ≤ 100 := WithTop.coe_le_coe.mp hj
    obtain ⟨C, hC, hb⟩ := hlowJets.2 (j + m)
    refine ⟨C, hC, fun a ha x _ ↦ ?_⟩
    simpa only [show j + m - 103 = 0 by omega, pow_zero, mul_one, one_pow] using hb a ha x
  have hgrowing : GraphFixedJets t₀ graph.r (fun s ↦ scale s ^ (-(1 / 2) : ℝ)) ⊤ 3 graph.ψ := by
    apply graph_fixed_jets_of_joint_bounds hgrowJets.1
    intro j _ m hm
    obtain ⟨C, hC, hb⟩ := hgrowJets.2 (j + m)
    refine ⟨C, hC, fun a ha x _ ↦ (hb a ha x).trans ?_⟩
    have hpos : 0 < scale a := mul_pos hh (Real.exp_pos _)
    have hone : 1 ≤ scale a ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_zero (scale a)]
      exact Real.rpow_le_rpow_of_exponent_ge hpos (hH a ha) (by norm_num)
    simp only [neg_div]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by simpa only [neg_div] using hone) (by omega)) hC
  obtain ⟨M₀, hPbound⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hP.continuous).exists_norm_le
  have hPabs (θ : ℝ) : |graph.P θ| ≤ M₀ :=
    hPbound _ (mem_range_self θ)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hPabs 0)
  have hfast (s : ℝ) : acousticFastPhase h δ s = 1 / (δ * scale s) :=
    acoustic_fast_phase_eq_inv_scale hδ.ne' s
  have hprofileJets := graph_trial_evaluated_profile_jets (R := graph.r) rate hh hH
    Qwave hangle hM₀ hPabs hwave hwaveBd
  dsimp only at hprofileJets
  simp only [← hprofile, hfast, neg_div] at hprofileJets
  obtain ⟨hVlow, herrLow, hVall, herrAll⟩ := hprofileJets
  obtain ⟨_, _, hsym, hBbase, hdbase, hK, hBout, hdout, M, ell, Jβ, Jg, hM, hell,
    hJβ, hJg, hmetric⟩ := graph.exists_joinGeometry_metric_data hη hh hH rate L hphase hf hbd
  obtain ⟨hBj, hBtj, hdj, hβc, hgc, hβjet, hgjet, hgdjet, helliptic, hβgrow, hggrow⟩ :=
    hmetric (a₀ := a₀) le_rfl
  obtain ⟨_, hW₀, hWj, hV, hs₁, hs₂, hj, D₀, D₁, hD₀, hD₁, hcoeff⟩ :=
    graph.joinGeometry_actual_potential p hh hδ hη (a₀ := a₀) le_rfl hH hP
      hfixed hgrowing hVlow herrLow hVall herrAll
  have hdbaseM (i j : Fin 3) : Measurable (dbase i j) := measurable_const
  obtain ⟨P, Pt, D, Q, hP', hPt, hD, hQ, _⟩ :=
    graph.exists_joinGeometry_temporal_slices p hη hh hδ hP
  obtain ⟨hb₁, hb₂⟩ := continuous_join_temporal_exterior_tables (-bδ)
  obtain ⟨delay, T, hdelay, hT, hTa, hTlog, hjoin⟩ :=
    graph.joinPlateauTrial.exists_join_of_finite_branches g b₀ hh hh₁ hδ hCb
      graph.joinPlateauTrial_radius.le hp hB hd hW₀ hsym 0 0 dbase 0 hK hscale
      (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) hdbaseM measurable_const
      hBj hBtj hdj hWj graph.joinPlateauTrial_kernel_margin hs₁ hs₂ hV
      (fun _ ↦ 0) dbase hBbase hdbase hK hBout hdout hM hell hβc hgc hβjet hgjet hgdjet
      helliptic hJβ hJg hβgrow hggrow
  refine ⟨delay, hdelay, ?_⟩
  intro A t K ht hAn hs hmono hstage hKdelay
  refine ⟨T, max_le hT hTa, hTlog, ?_⟩
  intro a haT ha hlog hA hloga symbols cutoff levels Δ plus minus weighted backWeight sel Rcorr Qhigh Ghigh
    hgraph hRcorr S hS hPair F hF velocity χ u F' z dz f' low w dw q dq comm pre v
    hdwm htime hw hdw hQhigh hNeumann hsel hsel'
  have haa₀ := hTa.trans haT
  obtain ⟨hDrift, hMatrix, hWplateau, _⟩ := graph.joinPlateauTrial_potential_eqOn p hη haa₀
  have hjets (J : Set ℝ) (hJa : J ⊆ Ioi a) (_ : IsCompact J) (j : JoinTemporalCoefficient) :
      JoinCoefficientJetBounds (tsupport (graphSourceCutoff hr hrR)) J scale 0
        (j.coefficient (-bδ) B d (curry W₀)) (j.exteriorConstant (-bδ) 0 0 dbase 0) := by
    have hsub : J ⊆ Ioi a₀ := hJa.trans (Ioi_subset_Ioi haa₀)
    obtain ⟨C, hC, hbound⟩ := (hj j).bound
    exact ⟨fun s hs ↦ (hj j).smooth s (hsub hs), fun s hs ↦ (hj j).exterior s (hsub hs),
      ⟨C, hC, fun s hs ↦ hbound s (hsub hs)⟩⟩
  have hlowM : Measurable low :=
    (measurable_weightedLevelFrequencyWeight ht hs K (100 * δ) h δ Cb).inv.smul
      (Lp.stronglyMeasurable (S f')).measurable
  have hwm : Measurable w := by
    let cut := temporalPhysicalCutoffCoefficient g.χ₁
    have hconv := measurable_complexConvolution (f := curry cut.kernel) (g := curry low)
      cut.measurable_kernel hlowM
    change Measurable (fun x : ST ↦ complexConvolution
      (fun y ↦ (𝓕 g.χ₁ : 𝓢(Space, ℂ)) y) (fun y ↦ low (x.1, y)) x.2) at hconv
    have he : cut.applyCutoff low = fun x : ST ↦ complexConvolution
        (fun y ↦ (𝓕 g.χ₁ : 𝓢(Space, ℂ)) y) (fun y ↦ low (x.1, y)) x.2 := by
      funext x
      simp only [cut, TemporalFourierCoefficient.applyCutoff, temporalFourierProduct,
        temporalPhysicalCutoffCoefficient, one_mul, zero_mul, zero_add]
    change Measurable (cut.applyCutoff low)
    exact he.symm ▸ hconv
  have hw₂ := memLp_join_localized_field hs ht hδ.le ha hwm hw
  have hdw₁ := memLp_join_localized_velocity hs ht hh hδ.le ha hdwm hdw
  have hbr : Measurable (fun x : ST ↦ japaneseBracket x.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hdw₂ : MemLp (temporalHnegTwoProfile dw) 2 (sourceTailMeasure a) := by
    apply hdw₁.of_le ((hbr.pow_const (2 : ℕ)).inv.smul hdwm).aestronglyMeasurable
    refine ae_of_all _ fun x ↦ ?_
    have hb := japaneseBracket_pos x.2
    change ‖(japaneseBracket x.2 ^ (2 : ℕ))⁻¹ • dw x‖ ≤ ‖(japaneseBracket x.2)⁻¹ • dw x‖
    rw [norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hb.le _)),
      Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hb (le_self_pow₀ (one_le_japaneseBracket x.2) (by decide : 2 ≠ 0))) (norm_nonneg _)
  have hq := (memLp_jointSpatialSlice (ν := ν[a]) hw₂).2.1
  have hdq := (memLp_jointSpatialSlice (ν := ν[a]) hdw₂).2.1
  exact hjoin A t K ht hAn hs hmono hstage hKdelay haT (ht₀a₀.trans haa₀) ha hlog hA
    sel Rcorr Qhigh Ghigh hgraph hRcorr hD₀ hD₁ (hcoeff a haa₀) hDrift hMatrix hWplateau
    S hS hPair hjets (fun i ↦ (hb₁ i).continuousOn) (fun i ↦ (hb₂ i).continuousOn)
    P Pt D Q (fun s _ ↦ hP' s) (fun s _ ↦ hPt s) (fun s _ ↦ hD s) (fun s _ ↦ hQ s)
    F hF symbols velocity q dq hwm hdwm hq hdq htime hw hdw hQhigh hNeumann hsel hsel'

end NLW
