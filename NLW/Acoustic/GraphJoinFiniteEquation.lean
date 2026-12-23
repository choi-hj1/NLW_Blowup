module

public import NLW.Acoustic.GraphInverseTestedLow

import NLW.Acoustic.GraphFiniteSpatialJets
import NLW.Acoustic.GraphFiniteTranspose
import NLW.Acoustic.GraphJoinTimeRealization
import NLW.Scalar.JoinTestErrorBounds
import NLW.Scalar.JoinedErrorWeights
import NLW.Scalar.JoinWaveTestPair

/-! # Finite-order weak equation for the corrected graph branches -/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set FourierTransform
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "μ[" a "]" => backwardSourceMeasure a

variable {p : ℕ} {h δ t₀ a₀ R Cb : ℝ}

local notation "scale" => sourceScheduleScale h δ
local notation "bδ" => graphTrialDensityRate p δ
local notation "Ω[" a "," graph "]" => Set.prod (Ioi a) (ball (0 : Space) (@RegularGraphTrial.r h δ t₀ graph))
local notation "V₀[" graph "]" => (fun s ↦ (p : ℝ) * ((@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * scale s))) ^ (p - 1))
local notation "V[" graph "," W "]" => (fun q : ST ↦ W q + scale (Prod.fst q) ^ (-2 : ℤ) * V₀[graph] (Prod.fst q))
local notation "graph₁[" B "," d "," W "]" =>
  (fun i (q : ST) ↦ JoinTemporalCoefficient.coefficient (joinT1JetIndex i) (-bδ) B d W (Prod.fst q) (Prod.snd q))
local notation "graph₂[" B "," d "," W "]" =>
  (fun i (q : ST) ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.coefficient j (-bδ) B d W (Prod.fst q) (Prod.snd q)) i)
local notation "ext₁[" β "," βt "," dInf "," WInf "]" =>
  (fun i ↦ JoinTemporalCoefficient.exteriorConstant (joinT1JetIndex i) (-bδ) β βt dInf WInf)
local notation "ext₂[" β "," βt "," dInf "," WInf "]" =>
  (fun i s ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.exteriorConstant j (-bδ) β βt dInf WInf s) i)
local notation "localized[" g "," U "]" => TemporalFourierCoefficient.applyCutoff (temporalPhysicalCutoffCoefficient (GraphJoinCutoffGeometry.χ₁ g)) U
local notation "error[" g "," B "," d "," W "," β "," βt "," dInf "," WInf "," w "," dw "]" =>
  joinGraphLowError (GraphJoinCutoffGeometry.ψ g) (GraphJoinCutoffGeometry.ρ g) h δ (-bδ) B d (curry W) β βt dInf WInf w dw


private theorem memLp_sourceHnegOne_of_memLp {a : ℝ} {f : ST → ℂ}
    (hf : MemLp f 2 μ[a]) : MemLp (sourceHnegOneProfile f) 2 μ[a] := by
  have hm : Measurable (fun x : ST ↦ (japaneseBracket x.2)⁻¹) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).inv
  refine hf.of_le (hm.aestronglyMeasurable.smul hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  change ‖(japaneseBracket x.2)⁻¹ • f x‖ ≤ ‖f x‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos x.2).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_japaneseBracket x.2))

private theorem integrable_testPairing_of_sourceHnegOne {a : ℝ} {f φ : ST → ℂ}
    (hf : MemLp (sourceHnegOneProfile f) 2 μ[a]) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℂ (backwardWaveSpatialFourier φ x) (f x)) μ[a] := by
  have ht (s : ℝ) : sourceTimeWeight (fun _ : ℝ ↦ Real.exp (-1)) s = 1 := by
    simp [sourceTimeWeight, ← Real.exp_neg]
  apply joinWaveSelection_integrable_sourcePairing (H := fun _ ↦ Real.exp (-1))
    (W := fun _ ↦ 1) measurable_const measurable_const (c := 1) zero_lt_one
    (ae_of_all _ fun x ↦ by rw [ht, mul_one]) _ hφ hc
  refine hf.ae_eq (ae_of_all _ fun x ↦ ?_)
  change (japaneseBracket x.2)⁻¹ • f x =
    sourceX0Profile (fun _ ↦ Real.exp (-1)) (fun _ ↦ 1) f x
  simp only [sourceX0Profile, ht, one_mul, one_smul]

/-- After choosing the delays for the low error tests, the corrected branches
give the real weak graph equation for each Hermitian encoded source. The
selected displacement and velocity are used through spatial orders two and
one, respectively. -/
theorem RegularGraphTrial.exists_weak_graph_equation_of_finite_branches
    (graph : RegularGraphTrial h δ t₀) (g : GraphJoinCutoffGeometry R)
    (b₀ : ℕ → ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ Cb)
    (hr : graph.r ≤ g.r₁) (hp : 1 < p)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W₀ : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (β βt : Fin 3 → ℝ → ℝ) (dInf : Fin 3 → Fin 3 → ℝ → ℝ) (WInf : ℝ → ℝ)
    {K₀ : Set Space} (hK : IsCompact K₀) (hH : ∀ s ∈ Ioi a₀, scale s ∈ Ioc (0 : ℝ) 1)
    (hβ : ∀ i, Measurable (β i)) (hβt : ∀ i, Measurable (βt i))
    (hdInf : ∀ i j, Measurable (dInf i j)) (hWInf : Measurable WInf)
    (hBj : ∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) scale 2 (fun s x ↦ B (s, x) i) (β i))
    (hBtj : ∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) scale 1
      (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) (βt i))
    (hdj : ∀ i j, JoinCoefficientJetBounds K₀ (Ioi a₀) scale 1
      (fun s x ↦ d i j (s, x)) (dInf i j))
    (hWj : JoinCoefficientJetBounds K₀ (Ioi a₀) scale 0 (curry W₀) WInf)
    {R₂ : ℝ} (hR : g.r + graph.r < R₂)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[B,d,curry W₀] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[B,d,curry W₀] i q : ℂ)))
    (hV : ContDiff ℝ ∞ (fun s ↦ scale s ^ (-2 : ℤ) * V₀[graph] s)) :
    ∃ (delay : ℕ → ℝ) (T : ℝ), (∀ i, b₀ i ≤ delay i) ∧ 0 ≤ T ∧ a₀ ≤ T ∧
      1 ≤ Real.log (scale T)⁻¹ ∧
      ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (_hAn : ∀ i, 0 ≤ A i)
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
    Monotone (fun i ↦ A i - Real.sqrt (A i)) →
    (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
    (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
    ∀ {a : ℝ}, T ≤ a → ∀ (_ht₀ : t₀ ≤ a) (ha : 0 ≤ a) (hlog : Real.log h / δ < a)
    (hA : Tendsto A atTop atTop),
    let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
    let Δ := smoothStageIncrement A t δ
    let expo := sourceFullExponent levels Δ (fun s ↦ 100 * δ * s)
    let plus := sourcePlusWeight levels K Δ (fun s ↦ 100 * δ * s) scale Cb
    let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
    let weighted := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Cb)
    let decode := sourceDecode scale expo plus
    let backWeight := backwardWaveWeight h δ (100 * δ) A t
    ∀ (sel : GraphRegularSelection h δ Cb t₀ levels K Δ)
    (Rcorr Qhigh : L[a] →L[ℝ] L[a]) (Ghigh : L[a] →L[ℝ] (L[a] × L[a]))
    (_hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := 100 * δ) bδ hB hd hh hδ ht hA hlog z,
        (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA hlog z,
          backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA hlog z)))) =
      (fun y ↦ Ghigh y).graph)
    (_hRcorr : ∀ f : L[a], joint_hermitian_ae μ[a] f → joint_hermitian_ae μ[a] (Rcorr f))
    {D₀ D₁ : ℝ} (_hD₀ : 0 ≤ D₀) (_hD₁ : 0 ≤ D₁)
    (_hcoeff : JoinWavePotentialBounds (tsupport (fun x : Space ↦ (g.ψ x).re)) a D₀ D₁
      (fun x ↦ ((g.ψ x).re : ℂ)) (fun s _ ↦ (V₀[graph] s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (_hDrift : ∀ i, EqOn (fun x ↦ B x i) (graphTrialDrift graph.ψ i) Ω[a,graph])
    (_hMatrix : ∀ i j, EqOn (d i j) (graphTrialSpatialMatrix graph.ψ i j) Ω[a,graph])
    (_hWplateau : EqOn W₀ (graphTrialPotential p graph.ψ graph.V scale
      (fun s ↦ graph.P (1 / (δ * scale s)))) Ω[a,graph])
    (S : E[a] →L[ℝ] E[a])
    (_hS : ∀ f : E[a], S (jointConjReflection ν[a] f) = jointConjReflection ν[a] (S f))
    (_hPair : ∀ (test : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) R₂)) f,
      let adj := weightedLevelWaveAdjoint (Ioi a ×ˢ ball (0 : Space) R₂)
        (V := V[graph,W₀]) hB (contDiff_backwardHalfDivergenceShift hB (-bδ)) hd
      let l := fun q ↦ ((minus q)⁻¹ • S f q) * conj (weightedLevelTestFourier (adj test) q)
      let r := fun q ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus q • f q) *
        conj (weightedLevelTestFourier (test : ST → ℝ) q)
      Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
        (∫ q, (l q).re ∂sourceTailMeasure a) = ∫ q, (r q).re ∂sourceTailMeasure a)
    (_hjets : ∀ T ⊆ Ioi a, IsCompact T → ∀ j : JoinTemporalCoefficient,
      JoinCoefficientJetBounds K₀ T scale 0 (j.coefficient (-bδ) B d (curry W₀))
        (j.exteriorConstant (-bδ) β βt dInf WInf))
    (_hb₁ : ∀ i, ContinuousOn (ext₁[β,βt,dInf,WInf] i) (Ioi a))
    (_hb₂ : ∀ i, ContinuousOn (ext₂[β,βt,dInf,WInf] i) (Ioi a))
    (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice)
    (_hP : ∀ s ∈ Ioi a, ∀ i, (P i s).physical = fun x ↦ (B (s, x) i : ℂ))
    (_hPt : ∀ s ∈ Ioi a, ∀ i,
      (Pt i s).physical = fun x ↦ ((fderiv ℝ B (s, x) (1, 0)) i : ℂ))
    (_hD : ∀ s ∈ Ioi a, ∀ i j, (D i j s).physical = fun x ↦ (d j i (s, x) : ℂ))
    (_hQ : ∀ s ∈ Ioi a, (Q s).physical = fun x ↦ (W₀ (s, x) : ℂ))
    (F : E[a]) (_hF : joint_hermitian_ae (sourceTailMeasure a) F)
    (velocity : E[a] → ST → ℂ) (q dq : ℝ → L²),
    let χ := fun x : Space ↦ (g.ψ x).re
    let u := Rcorr ((graphJoinSourceEquiv a).symm F)
    let F' := graphJoinSourceEquiv a u
    let z := backwardDecode backWeight 0 (Ghigh (Qhigh u)).1
    let dz := backwardDecode backWeight 1 (Ghigh (Qhigh u)).2
    let f' := weightedTemporalJoinSourceEncode (K := K) (C_b := Cb) hs ht hh hh₁ hδ ha F'
    let w := localized[g,fun x ↦ (minus x)⁻¹ • S f' x]
    let dw := velocity f'
    let comm := error[g,B,d,W₀,β,βt,dInf,WInf,w,dw]
    let pre := graphJoinUncutPair g.ρ h δ w dw z dz
    Measurable w → Measurable dw →
    (∀ᵐ s ∂ν[a], q s =ᵐ[volume] fun ξ ↦ w (s, ξ)) →
    (∀ᵐ s ∂ν[a], dq s =ᵐ[volume] fun ξ ↦ temporalHnegTwoProfile dw (s, ξ)) →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ s, deriv φ s • backwardBesselLower 2 (q s)) = -(∫ s, φ s • dq s)) →
    MemLp (weighted 0 w) 2 (sourceTailMeasure a) →
    MemLp (weighted 1 dw) 2 (sourceTailMeasure a) →
    (∀ src : L[a], Qhigh src =ᵐ[backwardSourceMeasure a] backwardEncode backWeight 1
      (joinBackwardSource g.ρ h δ (sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus src))) →
    (let decodeBack := sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus
      let E := joinWavePotential scale (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀[graph] s : ℂ))
        (fun s x ↦ (W₀ (s, x) : ℂ)) z
      decodeBack u =ᵐ[backwardSourceMeasure a] decodeBack ((graphJoinSourceEquiv a).symm F) - (comm + E)) →
    (uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.1) →
    (uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.2) →
    ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω[a,graph] →
      (∫ x, realSpatialJet (sel.q' a F) [] x * spacetimeBasisPartial 0 φ x) =
        -∫ x, (graphLinearWaveSource p graph.ψ h δ graph.V (realSpatialJet (sel.q a F))
          (realSpatialJet (sel.q' a F)) x + (𝓕⁻ (fun ξ ↦ decode F (x.1, ξ)) x.2).re) * φ x := by
  obtain ⟨delay, T, hdelay, hT, hTa, hTlog, herr⟩ :=
    exists_graphJoin_test_error_bounds (p := p) g b₀ hh hh₁ hδ hCb hK hH
      hB hd hW₀ hβ hβt hdInf hWInf hBj hBtj hdj hWj
  refine ⟨delay, T, hdelay, hT, hTa, hTlog, ?_⟩
  intro A t K ht hAn hs hmono hstage hKdelay a haT ht₀ ha hlog hA
    levels Δ expo plus minus weighted decode backWeight sel Rcorr Qhigh Ghigh
    hgraph hRcorr D₀ D₁ hD₀ hD₁ hcoeff hDrift hMatrix hWplateau S hS hPair hjets hb₁ hb₂
    P Pt D Q hP hPt hD hQ F hF velocity q dq χ u F' z dz f' w dw comm pre hwm hdwm
    hq hdq htime hw hdw hQhigh hNeumann hsel hsel'
  have hlate : ∀ s ∈ Ioi a, 1 < Real.log (scale s)⁻¹ := by
    intro s hs'
    have hTs : T < s := haT.trans_lt hs'
    rw [log_inv_sourceScheduleScale hh] at hTlog ⊢
    exact hTlog.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left hTs hδ) _)
  have htimeMem : ∀ᵐ s ∂ν[a], s ∈ Ioi a := ae_restrict_mem measurableSet_Ioi
  have hlateAe := htimeMem.mono fun s hs' ↦ (hlate s hs').le
  have hΔ : ∀ᵐ s ∂ν[a], ∀ i ∈ levels s, 0 ≤ Δ i s :=
    htimeMem.mono fun _ hs' i _ ↦ (smoothStageIncrement_nonneg_le
      (ht i) (hAn i) hδ.le (ha.trans hs'.le)).1
  have hweightLower : ∀ᵐ x ∂μ[a], 1 ≤ sourceTimeWeight scale x.1 * plus x := by
    have hfst : QuasiMeasurePreserving Prod.fst μ[a] ν[a] := by
      rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]
      exact Measure.quasiMeasurePreserving_fst
    filter_upwards [hfst.ae htimeMem, hfst.ae hlateAe, hfst.ae hΔ] with x hx hL hΔx
    apply one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL (by norm_num))
    apply Real.one_le_exp
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (ha.trans hx.le))
      (Finset.sum_nonneg fun i hi ↦ hΔx i (mem_thresholdLevels.mp hi).1)
  have hback {f g : ST → ℂ} (he : f =ᵐ[sourceTailMeasure a] g) : f =ᵐ[μ[a]] g :=
    (backwardSourceMeasure_eq_sourceTailMeasure a).symm ▸ he
  have htransport : (F : ST → ℂ) =ᵐ[sourceTailMeasure a] ((graphJoinSourceEquiv a).symm F : L[a]) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      graphJoinSourceEquiv_apply_ae ((graphJoinSourceEquiv a).symm F)
  have hF' : joint_hermitian_ae (sourceTailMeasure a) F' := by
    have hmeasure (f : ST → ℂ) :
        joint_hermitian_ae μ[a] f ↔ joint_hermitian_ae (sourceTailMeasure a) f := by
      rw [backwardSourceMeasure_eq_sourceTailMeasure]
    have hu : joint_hermitian_ae μ[a] u :=
      hRcorr _ ((hmeasure _).2 (hF.congr htransport))
    exact ((hmeasure _).1 hu).congr (graphJoinSourceEquiv_apply_ae u).symm
  obtain ⟨hpreError, hpostError⟩ := herr A t K ht hAn hs hmono hstage hKdelay haT ha
    S Rcorr F velocity hdwm hw hdw (comm := comm) (EventuallyEq.rfl)
  have hlow := graph.wave_correction_low_pairing_of_weighted_inverse (Ct := Cb) hs g
    hh hh₁ hδ ha ht hAn hr hR β βt dInf WInf hB hd hW₀ hs₁ hs₂ hV S Rcorr F hS hF'
    hlate hweightLower hPair hK hjets hb₁ hb₂ P Pt D Q hP hPt hD hQ dw q dq hdwm
    hq hdq htime hw hdw hpreError hpostError
  obtain ⟨hq₂, hdq₂, hq₁, _, hqloc, hdqloc⟩ := sel.graphJoin_integrability ht₀ hh hh₁ hδ.le ha hΔ F
  obtain ⟨hfM, hf₂, hf₁⟩ := graphJoin_source_integrability (K := K) (C := Cb)
    hh hδ.le ha (measurable_smoothStageIncrement_active ht hs δ) hΔ hlateAe F
  obtain ⟨_, hf'₂, _⟩ := graphJoin_source_integrability (K := K) (C := Cb)
    hh hδ.le ha (measurable_smoothStageIncrement_active ht hs δ) hΔ hlateAe F'
  have hstrip : Ω[a,graph] ⊆ Ioi a ×ˢ (univ : Set Space) := prod_mono Subset.rfl (subset_univ _)
  obtain ⟨hspace, hdspace, _, _⟩ :=
    sel.graphJoin_finite_spatial_partials ht₀ hh hh₁ hδ.le ha hΔ F hstrip
  have htimeSel : HasWeakSpacetimePartialOn Ω[a,graph] 0
      (realSpatialJet (sel.q a F) []) (realSpatialJet (sel.q' a F) []) := by
    obtain ⟨Rep⟩ := exists_temporal_branch_representative_of_scheduled
      hs ht hh hδ.le ha hdwm hw hdw hq hdq htime
    exact graphJoin_hasWeakSpacetimePartial hs hAn hh hδ ht hA ha hlog bδ hB hd hsym hgraph (Qhigh u)
      hlate g.ρ g.ψ g.kernel_compact Rep.primitive_ae
      (fun r hr ↦ Rep.absolutelyContinuous a r le_rfl hr.le)
      Rep.hasDerivAt_ae (fun r _ ↦ Rep.derivative_memLp_on r) Rep.lower_velocity
      Rep.field_slice Rep.velocity_slice (hback hsel) (hback hsel') hq₂ hdq₂ hstrip
      (sel.measurable_q a ht₀ F) (sel.measurable_q' a ht₀ F) (hqloc.mono_set hstrip) (hdqloc.mono_set hstrip)
  have hχψ (x : Space) : g.ψ x = (χ x : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im, g.outer_real]
  have hχc : HasCompactSupport χ := g.outer_compact.comp_left Complex.zero_re
  have hχ : ContDiff ℝ ∞ χ := Complex.reCLM.contDiff.comp g.ψ.smooth'
  have hW (j : ℤ) : Measurable (backWeight j) := measurable_backwardWaveWeight ht hA j
  have hzM : Measurable z :=
    (measurable_backwardTotalWeight (loss := 0) fun i _ ↦ hW i.2).inv.smul
      (Lp.stronglyMeasurable (Ghigh (Qhigh u)).1).measurable
  have hz₄ := (backwardDecode_d4_memLp_and_lpNorm_le (fun j _ ↦ hW j.2)
    (ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := 100 * δ) (A := A) (t := t) hh hδ hlog)
    (Ghigh (Qhigh u))).1
  have hz₂ := joinWaveSelection_memLp_terminal_displacement hs hA ht hAn hδ.le
    (mul_nonneg (by norm_num) hδ.le) ha (fun s hs' ↦ (hlate s hs').le) hz₄
  have hcorrect := graphJoin_corrected_forcing_ae hs hh hδ ht hA hlog hχc hD₀ hD₁ hcoeff
    F u hzM hz₄ hNeumann
  have hy : Qhigh u =ᵐ[μ[a]] backwardEncode backWeight 1 (joinBackwardSource g.ρ h δ (decode F')) := by
    have hf : expo = smoothLevelLimit (100 * δ) (δ / 32) A t :=
      funext (sourceFullExponent_eq_smoothLevelLimit ht hs (100 * δ) δ)
    refine (hQhigh u).trans ?_
    filter_upwards [hback (graphJoinSourceEquiv_apply_ae u)] with x hx
    change backwardEncode backWeight 1
      (joinBackwardSource g.ρ h δ (sourceDecode scale (smoothLevelLimit (100 * δ) (δ / 32) A t) plus u)) x =
      backwardEncode backWeight 1 (joinBackwardSource g.ρ h δ (sourceDecode scale expo plus F')) x
    change (F' : ST → ℂ) x = u x at hx
    simp only [hf, backwardEncode, joinBackwardSource, sourceDecode, hx]
  let E := joinWavePotential scale (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀[graph] s : ℂ))
    (fun s x ↦ (W₀ (s, x) : ℂ)) z
  have hE : MemLp (sourceHnegOneProfile E) 2 μ[a] := by
    refine ((memLp_sourceHnegOne_of_memLp hf₂).sub
      (memLp_sourceHnegOne_of_memLp hf'₂) |>.sub hpostError).ae_eq ?_
    have hconv := joinWavePotential_eq_convolution_of_terminal hh hδ ht hA hlog hχc
      hD₀ hD₁ hcoeff hzM hz₄
    filter_upwards [hback hcorrect, hback hconv] with x hx he
    change E x = _ at he
    change decode F' x = decode F x - comm x -
      complexConvolution (𝓕 (joinWavePhysicalCoefficient scale χ V₀[graph] W₀ x.1))
        (fun ξ ↦ z (x.1, ξ)) x.2 at hx
    have he' : decode F x - decode F' x - comm x = E x := by rw [hx, he]; ring
    change ((japaneseBracket x.2)⁻¹ • decode F x -
      (japaneseBracket x.2)⁻¹ • decode F' x) - (japaneseBracket x.2)⁻¹ • comm x =
      (japaneseBracket x.2)⁻¹ • E x
    rw [← smul_sub, ← smul_sub, he']
  let low : ST → ℂ := fun x ↦ joinLowSymbol g.ρ h δ x * w x
  have hsymbol : Measurable (joinLowSymbol g.ρ h δ) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_joinSymbol h δ)).add
      (measurable_joinError g.ρ h δ)
  have hw₂ : MemLp low 2 μ[a] := by
    rw [backwardSourceMeasure_eq_sourceTailMeasure]
    have hwL := memLp_join_localized_field hs ht hδ.le ha hwm hw
    refine (hwL.norm.const_smul (∫ ξ, ‖(𝓕 g.ρ : 𝓢(Space, ℂ)) ξ‖)).mono'
      (hsymbol.mul hwm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [show low x = joinLowSymbol g.ρ h δ x * w x from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_localizedJoinSymbol_le_fourierL1 g.ρ h δ x.1 x.2)
      (norm_nonneg _)
  have hpreM : Measurable pre.1 := (hsymbol.mul hwm).add hzM
  have hpre₁ : MemLp (sourceHnegOneProfile pre.1) 2 μ[a] :=
    memLp_sourceHnegOne_of_memLp (hw₂.add hz₂)
  have hscaleM : Measurable scale := (show Continuous scale by unfold sourceScheduleScale; fun_prop).measurable
  have hplusM : Measurable plus := measurable_weightedLevelFrequencyWeight ht hs K _ _ _ _
  have hF'X : MemLp (sourceX0Profile scale plus (decode F')) 2 μ[a] := by
    rw [backwardSourceMeasure_eq_sourceTailMeasure]
    exact (sourceDecode_lp_rep hscaleM (measurable_weighted_join_exponent (δ := δ) hs ht) hplusM
      (ae_weighted_join_source_pos (t := t) (K := K) (C_b := Cb) hs hh hh₁ hδ ha) F').1.1
  obtain ⟨hloSrc, hhiSrc⟩ := joinWaveSelection_memLp_splitSource g.ρ hF'X
  intro φ hφ hc hφs
  let test : ST → ℂ := fun x ↦ (φ x : ℂ)
  let cutAdj : ST → ℂ := fun x ↦ g.ψ x.2 * joinWaveSelectionAdjoint B bδ d scale V₀[graph] W₀ test x
  obtain ⟨hφz, hφzc, hφzs⟩ := graph_real_test_regular hφ hc
  obtain ⟨⟨hpr, hprc⟩, ⟨hk, hkc⟩, ⟨hadj, hadjc⟩⟩ :=
    joinWaveSelection_test_regular hB bδ hd hV hW₀ hχ hφz hφzc
  have hcut : ContDiff ℝ ∞ cutAdj := (g.ψ.smooth'.comp contDiff_snd).mul hadj
  have hrealAdj : (fun x : ST ↦ (χ x.2 : ℂ) *
      joinWaveSelectionAdjoint B bδ d scale V₀[graph] W₀ test x) = cutAdj :=
    funext fun x ↦ congrArg (· * joinWaveSelectionAdjoint B bδ d scale V₀[graph] W₀ test x)
      (hχψ x.2).symm
  have hpreEq : pre.1 = low + z := rfl
  have hχφ : ∀ x ∈ tsupport test, χ x.2 = 1 := by
    intro x hx
    have hone := interior_subset (g.outer_plateau
      (ball_subset_closedBall (ball_subset_ball hr (hφs (hφzs hx)).2)))
    exact congrArg Complex.re hone
  have hpair : joinWaveSelectionPairing a cutAdj pre.1 = joinWaveSelectionPairing a test (decode F) := by
    have he := graphJoin_weak_pairing_of_correction hh hδ ht hA hlog bδ hB hd hsym hgraph g.ρ hy
      (F := decode F) (F' := decode F') (w := low) (comm := comm) hχc hD₀ hD₁ hcoeff hφz hφzc (hφzs.trans (hφs.trans hstrip)) hχφ hcorrect
      (ae_of_all _ (fun s ↦ ⟨(weightedPhysicalTestSlice _ hφz hφzc s).integrable,
        (weightedPhysicalTestSlice _ hpr hprc s).integrable,
        (weightedPhysicalTestSlice _ hk hkc s).integrable⟩)) ?_
      (by rw [hrealAdj]; exact joinWaveSelection_integrable_fieldPairing hcut hadjc.mul_left hw₂)
      (joinWaveSelection_integrable_fieldPairing hk hkc hz₂)
      (by rw [hrealAdj]; exact hlow φ hφ hc hφs)
    · rw [hpreEq]
      rw [hrealAdj] at he
      exact he
    · intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact joinWaveSelection_integrable_sourcePairing hscaleM hplusM zero_lt_one hweightLower hloSrc hφz hφzc
      · exact joinWaveSelection_integrable_sourcePairing hscaleM hplusM zero_lt_one hweightLower hhiSrc hφz hφzc
      · exact integrable_testPairing_of_sourceHnegOne hpostError hφz hφzc
      · exact integrable_testPairing_of_sourceHnegOne hE hφz hφzc
  have htranspose : cutAdj = fun x ↦ (graphLinearWaveTranspose p graph.ψ h δ graph.V φ x : ℂ) :=
    graph.cutAdj_eq_graphLinearWaveTranspose g ht₀ hr hp hh hB hd hDrift hMatrix hWplateau hφ hc hφs
  rw [htranspose] at hpair
  have hdom : Ω[a,graph] ⊆ Ioi t₀ ×ˢ ball (0 : Space) graph.r :=
    prod_mono (Ioi_subset_Ioi ht₀) Subset.rfl
  have hres := g.graphLinearWave_test_residual_finite hr hp (δ := δ) hh graph.gap_pos
    (graph.phase_smooth.mono hdom) (graph.trial_smooth.mono hdom)
    (fun x hx ↦ graph.spacelike_gap x (hdom hx))
    (fun x hx ↦ graph.min_slope_pos.trans_le (graph.slope_bounds x (hdom hx)).1)
    (f := curry (decode F)) hpreM hpre₁ (hback hsel) (sel.measurable_q a ht₀ F)
    (by rw [uncurry_curry]; exact hfM) hq₂ (by rw [uncurry_curry]; exact hf₂)
    hq₁ hf₁ htimeSel (fun i ↦ hspace i [] (by decide)) (fun i j ↦ hspace i [j] (show 1 < 2 by decide))
    hdspace hφ hc hφs
  rw [uncurry_curry, ← hpair, sub_self, Complex.zero_re] at hres
  exact eq_neg_of_add_eq_zero_left hres

end NLW
