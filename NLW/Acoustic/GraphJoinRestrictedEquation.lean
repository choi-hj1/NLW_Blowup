module

public import NLW.Acoustic.GraphJoinActualPlateau
public import NLW.Acoustic.GraphJoinFiniteEquation

/-! # Weak graph equation on the concrete join plateau -/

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

variable {p : ℕ} {h δ t₀ a₀ Cb : ℝ}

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


/-- Restrict the source inversion identities to the equation plateau. The residual,
binomial coefficients, Fourier representatives and their bounds are preserved. -/
@[expose] def RegularGraphSourceData.restrictToJoinPlateau
    {C : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    {graph : RegularGraphTrial h δ t₀}
    (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph) :
    RegularGraphSourceData p h δ C t₀ levels K Δ graph.joinPlateauTrial :=
  src.restrictBall (graph.joinGeometry.one_lt_r₀.trans graph.joinGeometry.r₀_lt_r₁)
    (graph.joinGeometry.r₁_lt_R.trans graph.joinCoefficientRadius_lt).le

/-- The restriction keeps both physical source extensions and their Fourier fields. -/
theorem RegularGraphSourceData.restrictToJoinPlateau_fields
    {C : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    {graph : RegularGraphTrial h δ t₀}
    (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph) :
    src.restrictToJoinPlateau.residual = src.residual ∧
      src.restrictToJoinPlateau.coeff = src.coeff ∧
      src.restrictToJoinPlateau.R = src.R ∧ src.restrictToJoinPlateau.c = src.c :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The kernel enlargement of the plateau fits inside the coefficient identification ball. -/
theorem RegularGraphTrial.joinPlateauTrial_kernel_margin (graph : RegularGraphTrial h δ t₀) :
    graph.joinGeometry.r + graph.joinPlateauTrial.r < graph.joinCoefficientRadius := by
  rw [graph.joinPlateauTrial_radius]
  exact graph.joinGeometry_radii.2.2.2.2.2.1

/-- The concrete drift and matrix are smooth on the full spacetime on which the
branch operators act. -/
theorem RegularGraphTrial.joinGeometry_metric_smooth
    (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η) :
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    ContDiff ℝ ∞ (graphGlobalDrift t₀ η hr hrR graph.ψ) ∧
      ∀ i j, ContDiff ℝ ∞ (graphGlobalMatrix t₀ η hr hrR graph.ψ i j) := by
  exact contDiff_graph_global_metric hη _ _ graph.phase_smooth
    (fun _ hz ↦ graph.slope_pos hz) (fun z hz ↦
      (pow_pos graph.gap_pos 2).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)))

/-- For the actual cutoff geometry and globally extended coefficients, the
corrected finite branches give the weak equation on the plateau cylinder.
Its compact tests use the physical transpose and its forcing is the decoded
original source. The selected displacement and velocity are the original
Fourier fields, evaluated on the restricted test domain. -/
theorem RegularGraphTrial.exists_weak_graph_equation_on_joinPlateau
    (graph : RegularGraphTrial h δ t₀) {η : ℝ} (hη : 0 < η)
    (b₀ : ℕ → ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ Cb)
    (hp : 1 < p) (hP : ContDiff ℝ ∞ graph.P)
    (β βt : Fin 3 → ℝ → ℝ) (dInf : Fin 3 → Fin 3 → ℝ → ℝ) (WInf : ℝ → ℝ)
    {K₀ : Set Space} (hK : IsCompact K₀) (hH : ∀ s ∈ Ioi a₀, scale s ∈ Ioc (0 : ℝ) 1)
    (hβ : ∀ i, Measurable (β i)) (hβt : ∀ i, Measurable (βt i))
    (hdInf : ∀ i j, Measurable (dInf i j)) (hWInf : Measurable WInf)
    {R₂ : ℝ} (hR : graph.joinGeometry.r + graph.joinPlateauTrial.r < R₂) :
    let g := graph.joinGeometry
    let hr := zero_lt_one.trans graph.one_lt_joinCoefficientRadius
    let hrR := graph.joinCoefficientRadius_lt
    let B := graphGlobalDrift t₀ η hr hrR graph.ψ
    let d := graphGlobalMatrix t₀ η hr hrR graph.ψ
    let W₀ := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V scale
      (fun s ↦ graph.P (1 / (δ * scale s)))
    let hB := (graph.joinGeometry_metric_smooth hη).1
    let hd := (graph.joinGeometry_metric_smooth hη).2
    (∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) scale 2 (fun s x ↦ B (s, x) i) (β i)) →
    (∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) scale 1
      (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) (βt i)) →
    (∀ i j, JoinCoefficientJetBounds K₀ (Ioi a₀) scale 1
      (fun s x ↦ d i j (s, x)) (dInf i j)) →
    JoinCoefficientJetBounds K₀ (Ioi a₀) scale 0 (curry W₀) WInf →
    (∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[B,d,curry W₀] i q : ℂ))) →
    (∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[B,d,curry W₀] i q : ℂ))) →
    ∃ (delay : ℕ → ℝ) (T : ℝ), (∀ i, b₀ i ≤ delay i) ∧ 0 ≤ T ∧ a₀ ≤ T ∧
      1 ≤ Real.log (scale T)⁻¹ ∧
      ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (_hAn : ∀ i, 0 ≤ A i)
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
    Monotone (fun i ↦ A i - Real.sqrt (A i)) →
    (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
    (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
    ∀ {a : ℝ}, T ≤ a → ∀ (ha : 0 ≤ a) (hlog : Real.log h / δ < a)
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
    ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω[a,graph.joinPlateauTrial] →
      (fun x ↦ g.ψ x.2 * joinWaveSelectionAdjoint B bδ d scale V₀[graph] W₀
        (fun y ↦ (φ y : ℂ)) x) = (fun x ↦ (graphLinearWaveTranspose p graph.ψ h δ graph.V φ x : ℂ)) ∧
      (∫ x, realSpatialJet (sel.q' a F) [] x * spacetimeBasisPartial 0 φ x) =
        -∫ x, (graphLinearWaveSource p graph.ψ h δ graph.V (realSpatialJet (sel.q a F))
          (realSpatialJet (sel.q' a F)) x + (𝓕⁻ (fun ξ ↦ decode F (x.1, ξ)) x.2).re) * φ x := by
  intro g hr hrR B d W₀ hB hd hBj hBtj hdj hWj hs₁ hs₂
  have hscale : ContDiff ℝ ∞ scale := by
    change ContDiff ℝ ∞ (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hscale_pos (s : ℝ) : 0 < scale s := mul_pos hh (Real.exp_pos _)
  have hlead : ContDiff ℝ ∞ (fun s ↦ graph.P (1 / (δ * scale s))) :=
    hP.comp (contDiff_const.div (contDiff_const.mul hscale)
      (fun s ↦ (mul_pos hδ (hscale_pos s)).ne'))
  have hrad (z : ST) (hz : z ∈ Ω[t₀,graph]) : 0 < physicalGraphRadicand graph.ψ z :=
    (pow_pos graph.gap_pos 2).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  have hW₀ : ContDiff ℝ ∞ W₀ :=
    contDiff_graph_global_potential hη hr hrR p graph.phase_smooth graph.trial_smooth
      hscale.contDiffOn hlead.contDiffOn (fun s _ ↦ (hscale_pos s).ne')
      (fun _ hz ↦ graph.slope_pos hz) hrad
  have hV : ContDiff ℝ ∞ (fun s ↦ scale s ^ (-2 : ℤ) * V₀[graph] s) := by
    simp only [zpow_neg, zpow_ofNat]
    exact ((hscale.pow 2).fun_inv (fun s ↦ pow_ne_zero 2 (hscale_pos s).ne')).mul
      (contDiff_const.mul (hlead.pow (p - 1)))
  have hsym (s : ℝ) (x : Space) (i j : Fin 3) : d i j (s, x) = d j i (s, x) :=
    graph_global_matrix_symm hr hrR graph.ψ i j (s, x)
  obtain ⟨delay, T, hdelay, hT, hTa, hTlog, heq⟩ :=
    graph.joinPlateauTrial.exists_weak_graph_equation_of_finite_branches g b₀ hh hh₁ hδ hCb
      graph.joinPlateauTrial_radius.le hp hB hd hW₀ hsym β βt dInf WInf hK hH
      hβ hβt hdInf hWInf hBj hBtj hdj hWj hR hs₁ hs₂ hV
  let T' := max T (t₀ + 2 * η)
  have hTT' : T ≤ T' := le_max_left _ _
  have hlog_mono : Monotone (fun s ↦ Real.log (scale s)⁻¹) := by
    intro s t hst
    simp only [log_inv_sourceScheduleScale hh]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hst hδ.le) _
  refine ⟨delay, T', hdelay, hT.trans hTT', hTa.trans hTT', hTlog.trans (hlog_mono hTT'), ?_⟩
  intro A t K ht hAn hs hmono hstage hKdelay a haT ha hlog hA
    levels Δ expo plus minus weighted decode backWeight sel Rcorr Qhigh Ghigh
    hgraph hRcorr D₀ D₁ hD₀ hD₁ hcoeff S hS hPair hjets hb₁ hb₂
    P Pt D Q hP' hPt hD hQ F hF velocity q dq χ u F' z dz f' w dw comm pre
    hwm hdwm hq hdq htime hw hdw hQhigh hNeumann hsel hsel' φ hφ hc hφs
  have hlate : t₀ + 2 * η ≤ a := (le_max_right T _).trans haT
  have ht₀ : t₀ ≤ a := (le_add_of_nonneg_right (mul_nonneg (by norm_num) hη.le)).trans hlate
  have hdom : Ω[a,graph.joinPlateauTrial] ⊆ Ioi a ×ˢ ball (0 : Space) graph.joinCoefficientRadius :=
    prod_mono_right (ball_subset_ball (graph.joinPlateauTrial_radius.le.trans g.r₁_lt_R.le))
  obtain ⟨hDrift, hMatrix, hWplateau⟩ := graph.joinGeometry_coefficients_eqOn p hη hlate
  refine ⟨graph.joinGeometry_cutAdj_eq_graphLinearWaveTranspose hp hh hη hlate hφ hc hφs, ?_⟩
  exact heq A t K ht hAn hs hmono hstage hKdelay (hTT'.trans haT) ht₀ ha hlog hA
    sel Rcorr Qhigh Ghigh hgraph hRcorr hD₀ hD₁ hcoeff
    (fun i ↦ (hDrift i).mono hdom) (fun i j ↦ (hMatrix i j).mono hdom)
    (hWplateau.mono hdom) S hS hPair hjets hb₁ hb₂ P Pt D Q hP' hPt hD hQ F hF
    velocity q dq hwm hdwm hq hdq htime hw hdw hQhigh hNeumann hsel hsel' φ hφ hc hφs

end NLW
