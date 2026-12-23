module

public import NLW.Acoustic.GraphJoinBranches
public import NLW.Acoustic.GraphLowPairing
public import NLW.Scalar.JoinLowInverseTests
public import NLW.Scalar.TemporalBranchRepresentative
public import NLW.Scalar.WeightedTemporalJoinError

import NLW.Acoustic.GraphJoinTimeRealization
import NLW.Scalar.JoinWaveTestPair

/-! # Low graph tests of the corrected source

The level inverse acts on the order-zero encoding of the decoded Neumann
coordinate. The localized temporal weak identity recovers the time
primitive used to test that same inverse on the graph ball.
-/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "μ[" a "]" => backwardSourceMeasure a

variable {p : ℕ} {h δ t₀ a R Cb Ct : ℝ} {A t K : ℕ → ℝ}
variable (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "H" => sourceScheduleScale h δ
local notation "bδ" => graphTrialDensityRate p δ
local notation "levels" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs
local notation "Δ" => smoothStageIncrement A t δ
local notation "expo" => sourceFullExponent levels Δ (fun s ↦ 100 * δ * s)
local notation "plus" => weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
local notation "minus" => weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
local notation "weighted" => sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Ct)
local notation "decode" => sourceDecode H expo plus
local notation "Ω[" graph "]" => Set.prod (Ioi a) (ball (0 : Space) (@RegularGraphTrial.r h δ t₀ graph))
local notation "V₀[" graph "]" => (fun s ↦ (p : ℝ) * ((@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * H s))) ^ (p - 1))
local notation "V[" graph "," W "]" => (fun q : ST ↦ W q + H (Prod.fst q) ^ (-2 : ℤ) * V₀[graph] (Prod.fst q))
local notation "graph₁[" B "," d "," W "]" =>
  (fun i (q : ST) ↦ JoinTemporalCoefficient.coefficient (joinT1JetIndex i) (-bδ) B d W (Prod.fst q) (Prod.snd q))
local notation "graph₂[" B "," d "," W "]" =>
  (fun i (q : ST) ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.coefficient j (-bδ) B d W (Prod.fst q) (Prod.snd q)) i)
local notation "ext₁[" β "," βt "," dInf "," WInf "]" =>
  (fun i ↦ JoinTemporalCoefficient.exteriorConstant (joinT1JetIndex i) (-bδ) β βt dInf WInf)
local notation "ext₂[" β "," βt "," dInf "," WInf "]" =>
  (fun i s ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.exteriorConstant j (-bδ) β βt dInf WInf s) i)
local notation "input[" ht "," hh "," hh₁ "," hδ "," ha "," F' "]" =>
  weightedTemporalJoinSourceEncode (K := K) (C_b := Cb) hs ht hh hh₁ hδ ha F'
local notation "inverse[" S "," f "]" => (fun q : ST ↦ (minus q)⁻¹ • S f q)
local notation "localized[" g "," U "]" => TemporalFourierCoefficient.applyCutoff (temporalPhysicalCutoffCoefficient (GraphJoinCutoffGeometry.χ₁ g)) U
local notation "error[" g "," B "," d "," W "," β "," βt "," dInf "," WInf "," w "," dw "]" =>
  joinGraphLowError (GraphJoinCutoffGeometry.ψ g) (GraphJoinCutoffGeometry.ρ g) h δ (-bδ) B d (curry W) β βt dInf WInf w dw

/-- Re-encoding the corrected source in the level inverse's order-zero
coordinate preserves its decoded Fourier profile almost everywhere. -/
theorem graphJoin_weighted_input_decode_ae
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hlate : ∀ s ∈ Ioi a, 1 < Real.log (H s)⁻¹) (F' : E[a]) :
    (fun q ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) plus q •
      input[ht,hh,hh₁,hδ,ha,F'] q) =ᵐ[sourceTailMeasure a] decode F' := by
  let hH : Measurable H := (show Continuous H by unfold sourceScheduleScale; fun_prop).measurable
  let hplus : Measurable plus := measurable_weightedLevelFrequencyWeight ht hs K _ _ _ _
  let hm := (sourceDecode_lp_rep hH (measurable_weighted_join_exponent (δ := δ) hs ht)
    hplus (ae_weighted_join_source_pos (t := t) (K := K) (C_b := Cb) hs hh hh₁ hδ ha) F').1.1
  have he : (input[ht,hh,hh₁,hδ,ha,F'] : ST → ℂ) =ᵐ[sourceTailMeasure a]
      sourceX0Profile H plus (decode F') := hm.coeFn_toLp
  filter_upwards [he, ae_time_gt_on_late_product volume volume a] with q hq hqa
  rw [hq, weightedFourierSourceReciprocal_eq_inv _ _
    (zero_lt_one.trans (hlate _ hqa)).le]
  change ((sourceTimeWeight H q.1 * plus q * (japaneseBracket q.2)⁻¹)⁻¹) •
    sourceX0Profile H plus (decode F') q = _
  simp only [sourceX0Profile, smul_smul, mul_assoc (sourceTimeWeight H q.1)]
  have htpos : 0 < sourceTimeWeight H q.1 :=
    Real.rpow_pos_of_pos (zero_lt_one.trans (hlate _ hqa)) _
  have hne : sourceTimeWeight H q.1 * (plus q * (japaneseBracket q.2)⁻¹) ≠ 0 :=
    mul_ne_zero htpos.ne' (mul_ne_zero (weightedLevelFrequencyWeight_pos hs t K _ _ _ _ q).ne'
      (inv_ne_zero (japaneseBracket_pos q.2).ne'))
  rw [inv_mul_cancel₀ hne, one_smul]

/-- The compact real-test pairing of the actual weighted inverse at the
Neumann-corrected coordinate supplies the graph's low-branch test. The
localized temporal identity determines the primitive and velocity on that
same tail. The coefficient in the inverse test is also the coefficient in the
low commutator and the cutoff adjoint. -/
theorem RegularGraphTrial.wave_correction_low_pairing_of_weighted_inverse
    (graph : RegularGraphTrial h δ t₀) (g : GraphJoinCutoffGeometry R)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hr : graph.r ≤ g.r₁) {R₂ : ℝ} (hR : g.r + graph.r < R₂)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W₀ : ST → ℝ}
    (β βt : Fin 3 → ℝ → ℝ) (dInf : Fin 3 → Fin 3 → ℝ → ℝ) (WInf : ℝ → ℝ)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[B,d,curry W₀] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[B,d,curry W₀] i q : ℂ)))
    (hV : ContDiff ℝ ∞ (fun s ↦ H s ^ (-2 : ℤ) * V₀[graph] s))
    (S : E[a] →L[ℝ] E[a]) (Rcorr : L[a] →L[ℝ] L[a]) (F : E[a])
    (hS : ∀ f : E[a], S (jointConjReflection ν[a] f) = jointConjReflection ν[a] (S f))
    (hF : joint_hermitian_ae (sourceTailMeasure a) (graphJoinSourceEquiv a (Rcorr ((graphJoinSourceEquiv a).symm F))))
    (hlate : ∀ s ∈ Ioi a, 1 < Real.log (H s)⁻¹)
    (hlo : ∀ᵐ q ∂μ[a], 1 ≤ sourceTimeWeight H q.1 * plus q)
    (hPair : ∀ (test : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) R₂)) f,
      let adj := weightedLevelWaveAdjoint (Ioi a ×ˢ ball (0 : Space) R₂)
        (V := V[graph,W₀]) hB (contDiff_backwardHalfDivergenceShift hB (-bδ)) hd
      let l := fun q ↦ inverse[S,f] q * conj (weightedLevelTestFourier (adj test) q)
      let r := fun q ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus q • f q) *
        conj (weightedLevelTestFourier (test : ST → ℝ) q)
      Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
        (∫ q, (l q).re ∂sourceTailMeasure a) = ∫ q, (r q).re ∂sourceTailMeasure a)
    {K₀ : Set Space} (hK₀ : IsCompact K₀)
    (hjets : ∀ T ⊆ Ioi a, IsCompact T → ∀ j : JoinTemporalCoefficient,
      JoinCoefficientJetBounds K₀ T H 0 (j.coefficient (-bδ) B d (curry W₀))
        (j.exteriorConstant (-bδ) β βt dInf WInf))
    (hb₁ : ∀ i, ContinuousOn (ext₁[β,βt,dInf,WInf] i) (Ioi a))
    (hb₂ : ∀ i, ContinuousOn (ext₂[β,βt,dInf,WInf] i) (Ioi a))
    (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice)
    (hP : ∀ s ∈ Ioi a, ∀ i, (P i s).physical = fun x ↦ (B (s, x) i : ℂ))
    (hPt : ∀ s ∈ Ioi a, ∀ i,
      (Pt i s).physical = fun x ↦ ((fderiv ℝ B (s, x) (1, 0)) i : ℂ))
    (hD : ∀ s ∈ Ioi a, ∀ i j, (D i j s).physical = fun x ↦ (d j i (s, x) : ℂ))
    (hQ : ∀ s ∈ Ioi a, (Q s).physical = fun x ↦ (W₀ (s, x) : ℂ))
    (dw : ST → ℂ) (q dq : ℝ → L²) (hdwm : Measurable dw) :
    let F' := graphJoinSourceEquiv a (Rcorr ((graphJoinSourceEquiv a).symm F))
    let U := inverse[S,input[ht,hh,hh₁,hδ,ha,F']]
    let w := localized[g,U]
    let comm := error[g,B,d,W₀,β,βt,dInf,WInf,w,dw]
    (∀ᵐ s ∂ν[a], q s =ᵐ[volume] fun ξ ↦ w (s, ξ)) →
    (∀ᵐ s ∂ν[a], dq s =ᵐ[volume] fun ξ ↦ temporalHnegTwoProfile dw (s, ξ)) →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ s, deriv φ s • backwardBesselLower 2 (q s)) = -(∫ s, φ s • dq s)) →
    MemLp (weighted 0 w) 2 (sourceTailMeasure a) →
    MemLp (weighted 1 dw) 2 (sourceTailMeasure a) →
    MemLp (sourceHnegOneProfile (joinLowPreCutoffError g.ρ h δ graph₁[B,d,curry W₀]
      graph₂[B,d,curry W₀] ext₁[β,βt,dInf,WInf] ext₂[β,βt,dInf,WInf] w dw)) 2 μ[a] →
    MemLp (sourceHnegOneProfile comm) 2 μ[a] →
    ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω[graph] →
      let test := fun x ↦ (φ x : ℂ)
      let cutAdj := fun x ↦ g.ψ x.2 * joinWaveSelectionAdjoint B bδ d H V₀[graph] W₀ test x
      joinWaveSelectionPairing a cutAdj (fun x ↦ joinLowSymbol g.ρ h δ x * w x) =
        joinWaveSelectionPairing a test (fun x ↦ localizedJoinSymbol g.ρ h δ x.1 x.2 * decode F' x) +
        joinWaveSelectionPairing a test comm := by
  intro F' U w comm hq hdq htime hw hdw hpre hpost φ hφ hφc hφs
  let f' := input[ht,hh,hh₁,hδ,ha,F']
  have he := graphJoin_weighted_input_decode_ae (Cb := Cb) (K := K) hs ht hh hh₁ hδ ha hlate F'
  have hH : Measurable H := (show Continuous H by unfold sourceScheduleScale; fun_prop).measurable
  have hplus : Measurable plus := measurable_weightedLevelFrequencyWeight ht hs K _ _ _ _
  have hpos := ae_weighted_join_source_pos (t := t) (K := K) (C_b := Cb) hs hh hh₁ hδ ha
  have hm := (sourceDecode_lp_rep hH (measurable_weighted_join_exponent (δ := δ) hs ht) hplus hpos F').1.1
  have hm' : MemLp (sourceX0Profile H plus (decode F')) 2 μ[a] := by
    rwa [backwardSourceMeasure_eq_sourceTailMeasure]
  have hU : MemLp U 2 (sourceTailMeasure a) :=
    (memLp_sourceMinusWeight_decode (K := K) (h := h) (C := Cb) ht hA hs
      (mul_nonneg (by norm_num) hδ.le) hδ.le ha (S f')).1
  have hFreal : joint_hermitian_ae (sourceTailMeasure a) (decode F') :=
    hF.sourceDecode (ae_of_all _ (weightedLevelFrequencyWeight_even hs t K _ _ _ _))
  have henc : joint_hermitian_ae (sourceTailMeasure a) f' := by
    have he' : (f' : ST → ℂ) =ᵐ[sourceTailMeasure a] sourceX0Profile H plus (decode F') :=
      hm.coeFn_toLp
    apply (joint_hermitian_ae_congr_iff he').2
    rw [show sourceX0Profile H plus (decode F') =
      (fun x : ST ↦ (sourceTimeWeight H x.1 * (plus x * (japaneseBracket x.2)⁻¹)) • decode F' x) by
        funext x
        exact smul_smul (sourceTimeWeight H x.1) (plus x * (japaneseBracket x.2)⁻¹) (decode F' x)]
    exact hFreal.smul_even (ae_of_all _ fun x ↦ by
      dsimp only
      rw [japaneseBracket_neg, weightedLevelFrequencyWeight_even])
  have hUreal : joint_hermitian_ae (sourceTailMeasure a) U :=
    (weightedFourier_decode_hermitian hS
      (measurable_weightedLevelFrequencyWeight ht hs K _ _ _ _).inv.aemeasurable
      (ae_of_all _ fun x ↦ congrArg Inv.inv (weightedLevelFrequencyWeight_even hs t K _ _ _ _ x))
      henc).2
  have hF₁ : MemLp (sourceHnegOneProfile (decode F')) 2 (sourceTailMeasure a) := by
    have htimeWeight : Measurable (fun q : ST ↦ sourceTimeWeight H q.1) :=
      (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
        (Real.measurable_log.comp (hH.comp measurable_fst).inv)
    have hF₁' := joinWaveSelection_memLp_of_regularWeight (htimeWeight.mul hplus) zero_lt_one hlo
      (v := sourceHnegOneProfile (decode F')) (hm'.ae_eq (ae_of_all _ fun x ↦ by
        simp only [sourceX0Profile, sourceHnegOneProfile, Pi.mul_apply, smul_smul, mul_assoc]))
    exact hF₁'.mono_measure (le_of_eq (backwardSourceMeasure_eq_sourceTailMeasure a).symm)
  have hPot : ContDiff ℝ ∞ V[graph,W₀] := hW₀.add (hV.comp contDiff_fst)
  have hWunc : ContDiff ℝ ∞ (uncurry (curry W₀)) := by simpa only [uncurry_curry] using hW₀
  have hVcomplex := Complex.ofRealCLM.contDiff.comp hV
  obtain ⟨T⟩ := exists_temporal_branch_representative_of_scheduled
    hs ht hh hδ.le ha hdwm hw hdw hq hdq htime
  have hprimitive : T.primitive =ᵐ[ν[a]] jointSpatialSlice (temporalHnegTwoProfile w) := by
    have hw₂ : MemLp (temporalHnegTwoProfile w) 2 (sourceTailMeasure a) := by
      have hweight : Continuous (fun x : ST ↦ (japaneseBracket x.2 ^ (2 : ℕ))⁻¹) :=
        ((lipschitzWith_japaneseBracket.continuous.comp continuous_snd).pow 2).inv₀
          (fun x ↦ pow_ne_zero _ (japaneseBracket_pos x.2).ne')
      refine T.field_profile_memLp.of_le
        (hweight.aestronglyMeasurable.smul T.field_profile_memLp.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      have hpow : 1 ≤ japaneseBracket x.2 ^ (2 : ℕ) := one_le_pow₀ (one_le_japaneseBracket _)
      rw [temporalHnegTwoProfile, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hpow))]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hpow)
    filter_upwards [T.primitive_ae, T.field_slice, (memLp_jointSpatialSlice hw₂).2.1]
      with s hp hf hg
    rw [hp]
    apply Lp.ext
    filter_upwards [backwardBesselLower_ae 2 (T.field s), hf, hg] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp only [temporalHnegTwoProfile, Nat.cast_ofNat, zpow_neg, zpow_ofNat]
  obtain ⟨u, _, hu, hu₁, hw₀, hdw₁, hv, hFourier, hqv, hGF, hvelocity, hweak⟩ :=
    exists_join_low_inverse_tests (b := bδ) (x₀ := (0 : Space)) (R₂ := R₂)
      hB hd hWunc (by simpa only [uncurry_curry, curry_apply] using hPot)
      hs₁ hs₂ hVcomplex g.χ₁ T.field_profile_memLp T.velocity_profile_memLp hprimitive
      T.derivative_slice (T.absolutelyContinuous a · le_rfl) T.hasDerivAt_ae hU hF₁ hUreal hFreal
      (fun test ↦ by
        obtain ⟨hl, hr, hp⟩ := hPair test f'
        have er := he.mono fun q hq ↦ congrArg
          (fun r : ℂ ↦ r * conj (weightedLevelTestFourier (test : ST → ℝ) q)) hq
        exact ⟨hl, hr.congr er, hp.trans (integral_congr_ae (er.mono fun _ hx ↦ congrArg Complex.re hx))⟩)
  exact graph.wave_correction_low_pairing g F' hh hr hR β βt dInf WInf hB hd hW₀
    hs₁ hs₂ hVcomplex hu hu₁ hw₀ hdw₁ hv hFourier hqv hvelocity hGF hH hplus
    zero_lt_one hlo hm' hweak hlate hK₀ hjets hb₁ hb₂ P Pt D Q hP hPt hD hQ hpre hpost hφ hφc hφs



local notation "backWeight" => backwardWaveWeight h δ (100 * δ) A t
local notation "joinTemporal" => sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Cb)

/-- Assemble the graph join with the real compact tests of the exact weighted
inverse at the corrected source. The same plateau potential determines the
inverse, the indexed commutator, and the physical graph residual. -/
def RegularGraphJoin.of_wave_correction_tested_low
    (graph : RegularGraphTrial h δ t₀)
    (sel : GraphRegularSelection h δ Cb t₀ levels K Δ) (F : E[a])
    (hh : 0 < h) (hδ : 0 < δ) (hh₁ : h ≤ 1) (hAn : ∀ i, 0 ≤ A i) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : 0 ≤ a) (hlog : Real.log h / δ < a) (hC : 0 ≤ Cb)
    (hcap : ∀ i s, A i - Real.sqrt (A i) ≤ s → K i ≤ Real.log (H s)⁻¹ ^ (1 / 16 : ℝ))
    (g : GraphJoinCutoffGeometry R) (hr : graph.r ≤ g.r₁) (ht₀ : t₀ ≤ a) (hp : 1 < p)
    (symbols : JoinWaveTailSymbolBounds g.ρ h δ a)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ)
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    {K₀ : Set Space} (hK : IsCompact K₀)
    (hB_out : ∀ s x, x ∉ K₀ → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K₀ → d i j (s, x) = dbase i j s)
    {aBase M ell : ℝ} (haBase : aBase ≤ a) (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ s ∈ Ioi aBase, ∀ i, ‖Bbase s i‖ ≤ M)
    (hgc : ∀ s ∈ Ioi aBase, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M)
    (hβjet : ∀ s ∈ Ioi aBase, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M)
    (hgjet : ∀ s ∈ Ioi aBase, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M)
    (hgdjet : ∀ s ∈ Ioi aBase, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M)
    (helliptic : ∀ s ∈ Ioi aBase, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))
    {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
    (hβgrow : ∀ s ∈ Ioi aBase, ∀ i n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ Jβ n * H s ^ (-(n : ℝ) / 2))
    (hggrow : ∀ s ∈ Ioi aBase, ∀ i j n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ Jg n * H s ^ (-(n : ℝ) / 2))
    (Rcorr Qhigh : L[a] →L[ℝ] L[a]) (Ghigh : L[a] →L[ℝ] (L[a] × L[a]))
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := 100 * δ) bδ hB hd hh hδ ht hA hlog z,
        (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA hlog z,
          backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA hlog z)))) =
      (fun y ↦ Ghigh y).graph)
    {W₀ : ST → ℝ} {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport (fun x : Space ↦ (g.ψ x).re)) a D₀ D₁
      (fun x ↦ ((g.ψ x).re : ℂ)) (fun s _ ↦ (V₀[graph] s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (hDrift : ∀ i, EqOn (fun x ↦ B x i) (graphTrialDrift graph.ψ i) Ω[graph])
    (hMatrix : ∀ i j, EqOn (d i j) (graphTrialSpatialMatrix graph.ψ i j) Ω[graph])
    (hWplateau : EqOn W₀ (graphTrialPotential p graph.ψ graph.V H
      (fun s ↦ graph.P (1 / (δ * H s)))) Ω[graph])
    {R₂ : ℝ} (hR : g.r + graph.r < R₂)
    (β βt : Fin 3 → ℝ → ℝ) (dInf : Fin 3 → Fin 3 → ℝ → ℝ) (WInf : ℝ → ℝ)
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[B,d,curry W₀] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[B,d,curry W₀] i q : ℂ)))
    (hV : ContDiff ℝ ∞ (fun s ↦ H s ^ (-2 : ℤ) * V₀[graph] s))
    (S : E[a] →L[ℝ] E[a])
    (hS : ∀ f : E[a], S (jointConjReflection ν[a] f) = jointConjReflection ν[a] (S f))
    (hF : joint_hermitian_ae (sourceTailMeasure a) (graphJoinSourceEquiv a (Rcorr ((graphJoinSourceEquiv a).symm F))))
    (hlate : ∀ s ∈ Ioi a, 1 < Real.log (H s)⁻¹)
    (hlo : ∀ᵐ q ∂μ[a], 1 ≤ sourceTimeWeight H q.1 * plus q)
    (hPair : ∀ (test : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) R₂)) f,
      let adj := weightedLevelWaveAdjoint (Ioi a ×ˢ ball (0 : Space) R₂)
        (V := V[graph,W₀]) hB (contDiff_backwardHalfDivergenceShift hB (-bδ)) hd
      let l := fun q ↦ inverse[S,f] q * conj (weightedLevelTestFourier (adj test) q)
      let r := fun q ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus q • f q) *
        conj (weightedLevelTestFourier (test : ST → ℝ) q)
      Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
        (∫ q, (l q).re ∂sourceTailMeasure a) = ∫ q, (r q).re ∂sourceTailMeasure a)
    (hjets : ∀ T ⊆ Ioi a, IsCompact T → ∀ j : JoinTemporalCoefficient,
      JoinCoefficientJetBounds K₀ T H 0 (j.coefficient (-bδ) B d (curry W₀))
        (j.exteriorConstant (-bδ) β βt dInf WInf))
    (hb₁ : ∀ i, ContinuousOn (ext₁[β,βt,dInf,WInf] i) (Ioi a))
    (hb₂ : ∀ i, ContinuousOn (ext₂[β,βt,dInf,WInf] i) (Ioi a))
    (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice)
    (hP : ∀ s ∈ Ioi a, ∀ i, (P i s).physical = fun x ↦ (B (s, x) i : ℂ))
    (hPt : ∀ s ∈ Ioi a, ∀ i,
      (Pt i s).physical = fun x ↦ ((fderiv ℝ B (s, x) (1, 0)) i : ℂ))
    (hD : ∀ s ∈ Ioi a, ∀ i j, (D i j s).physical = fun x ↦ (d j i (s, x) : ℂ))
    (hQ : ∀ s ∈ Ioi a, (Q s).physical = fun x ↦ (W₀ (s, x) : ℂ))
    (dw : ST → ℂ) (q dq : ℝ → L²) (hdwm : Measurable dw) :
    let χ := fun x : Space ↦ (g.ψ x).re
    let u := Rcorr ((graphJoinSourceEquiv a).symm F)
    let F' := graphJoinSourceEquiv a u
    let z := backwardDecode backWeight 0 (Ghigh (Qhigh u)).1
    let dz := backwardDecode backWeight 1 (Ghigh (Qhigh u)).2
    let w := localized[g,inverse[S,input[ht,hh,hh₁,hδ,ha,F']]]
    let comm := error[g,B,d,W₀,β,βt,dInf,WInf,w,dw]
    let pre := graphJoinUncutPair g.ρ h δ w dw z dz
    let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀[graph] s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) z
    (∀ᵐ s ∂ν[a], q s =ᵐ[volume] fun ξ ↦ w (s, ξ)) →
    (∀ᵐ s ∂ν[a], dq s =ᵐ[volume] fun ξ ↦ temporalHnegTwoProfile dw (s, ξ)) →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ s, deriv φ s • backwardBesselLower 2 (q s)) = -(∫ s, φ s • dq s)) →
    MemLp (joinTemporal 0 w) 2 (sourceTailMeasure a) →
    MemLp (joinTemporal 1 dw) 2 (sourceTailMeasure a) →
    MemLp (sourceHnegOneProfile (joinLowPreCutoffError g.ρ h δ graph₁[B,d,curry W₀]
      graph₂[B,d,curry W₀] ext₁[β,βt,dInf,WInf] ext₂[β,βt,dInf,WInf] w dw)) 2 μ[a] →
    MemLp (sourceHnegOneProfile comm) 2 μ[a] →
    (∀ src : L[a], Qhigh src =ᵐ[backwardSourceMeasure a] backwardEncode backWeight 1
      (joinBackwardSource g.ρ h δ (sourceDecode H (smoothLevelLimit (100 * δ) (δ / 32) A t) plus src))) →
    (let decodeBack := sourceDecode H (smoothLevelLimit (100 * δ) (δ / 32) A t) plus
      let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀[graph] s : ℂ))
        (fun s x ↦ (W₀ (s, x) : ℂ)) z
      decodeBack u =ᵐ[backwardSourceMeasure a] decodeBack ((graphJoinSourceEquiv a).symm F) - (comm + E)) →
    (∀ q ∈ ({(fun x ↦ joinLowSymbol g.ρ h δ x * w x), (fun x ↦ joinLowSymbol g.ρ h δ x * dw x),
        (fun x ↦ joinLowSymbolDt g.ρ h δ x * w x), z, dz} : Set (ST → ℂ)),
      ∀ᵐ x ∂sourceTailMeasure a, Integrable (fun η ↦ 𝓕 (g.ψ : Space → ℂ) η * q (x.1, x.2 - η))) →
    (uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.1) →
    (uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre.2) →
    Measurable w →
    (∀ n : ℕ, 4 ≤ n → scalarTailDecay H japaneseBracket n a volume comm) →
    Measurable pre.1 →
    MemLp (sourceHnegOneProfile pre.1) 2 μ[a] →
    MemLp (uncurry (sel.q a F)) 2 μ[a] →
    MemLp (decode F) 2 μ[a] →
    (∀ᵐ s ∂ν[a], Integrable (sel.q a F s)) →
    (∀ᵐ s ∂ν[a], Integrable (fun ξ ↦ decode F (s, ξ))) →
    MemLp (uncurry (sel.q' a F)) 2 μ[a] →
    (∀ (i : Fin 3) m, HasWeakSpacetimePartialOn Ω[graph] i.succ
      (realSpatialJet (sel.q a F) m) (realSpatialJet (sel.q a F) (i :: m))) →
    (∀ i : Fin 3, HasWeakSpacetimePartialOn Ω[graph] i.succ
      (realSpatialJet (sel.q' a F) []) (realSpatialJet (sel.q' a F) [i])) →
    MemLp (sourceX0Profile H plus comm) 2 μ[a] →
    MemLp (sourceX0Profile H plus E) 2 μ[a] →
    MemLp (fun x ↦ joinLowSymbol g.ρ h δ x * w x) 2 μ[a] →
    RegularGraphJoin p h δ Cb t₀ levels K Δ graph sel (100 * δ) A t a F
      (terminalGraphCutoff_of_joinWaveSymbols g.ψ hh symbols)
      (fun s ↦ 𝓕 (joinWavePhysicalCoefficient H χ V₀[graph] W₀ s)) := by
  intro χ u F' z dz w comm pre E hq hdq htime hw hdw hpre hpost hQhigh hNeumann hconv hsel hsel'
    hwm hcomm hpreM hpre₁ hsel₂ hf₂ hsel₁ hf₁ hsel'₂ hspaceSel hspaceSel' hcommX hEX hw₂
  have hχψ (x : Space) : g.ψ x = (χ x : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im, g.outer_real]
  have hχc : HasCompactSupport χ :=
    g.outer_compact.comp_left Complex.zero_re
  have hχ : ContDiff ℝ ∞ χ := Complex.reCLM.contDiff.comp g.ψ.smooth'
  have hχΩ (x : Space) (hx : x ∈ ball (0 : Space) graph.r) : χ x = 1 := by
    have hx' := interior_subset (g.outer_plateau (ball_subset_closedBall (ball_subset_ball hr hx)))
    exact congrArg Complex.re hx'
  have hH : Measurable H := (show Continuous H by unfold sourceScheduleScale; fun_prop).measurable
  have hW : Measurable plus := measurable_weightedLevelFrequencyWeight ht hs K _ _ _ _
  have hFm : Measurable (decode F) := by
    unfold sourceDecode
    exact (measurable_sourceTotalWeight hH (measurable_weighted_join_exponent (δ := δ) hs ht) hW).inv.smul
      (Lp.stronglyMeasurable F).measurable
  have hF' : MemLp (sourceX0Profile H plus (decode F')) 2 μ[a] := by
    rw [backwardSourceMeasure_eq_sourceTailMeasure]
    exact (sourceDecode_lp_rep hH (measurable_weighted_join_exponent (δ := δ) hs ht) hW
      (ae_weighted_join_source_pos (t := t) (K := K) (C_b := Cb) hs hh hh₁ hδ ha) F').1.1
  have hz₄ := (backwardDecode_d4_memLp_and_lpNorm_le
    (fun j _ ↦ measurable_backwardWaveWeight ht hA j.2)
    (ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := 100 * δ) (A := A) (t := t) hh hδ hlog)
    (Ghigh (Qhigh u))).1
  have hz₂ := joinWaveSelection_memLp_terminal_displacement hs hA ht hAn hδ.le
    (mul_nonneg (by norm_num) hδ.le) ha (fun s hs ↦ (hlate s hs).le) hz₄
  have hlow := graph.wave_correction_low_pairing_of_weighted_inverse (Ct := Cb) hs g
    hh hh₁ hδ ha ht hAn hr hR β βt dInf WInf hB hd hW₀ hs₁ hs₂ hV S Rcorr F hS hF
    hlate hlo hPair hK hjets hb₁ hb₂ P Pt D Q hP hPt hD hQ dw q dq hdwm
    hq hdq htime hw hdw hpre hpost
  have hqBack : uncurry (sel.q a F) =ᵐ[μ[a]] joinRegularCutoff g.ψ pre.1 :=
    (backwardSourceMeasure_eq_sourceTailMeasure a).symm ▸ hsel
  have hqBack' : uncurry (sel.q' a F) =ᵐ[μ[a]] joinRegularCutoff g.ψ pre.2 :=
    (backwardSourceMeasure_eq_sourceTailMeasure a).symm ▸ hsel'
  have htimeSel : HasWeakSpacetimePartialOn Ω[graph] 0
      (realSpatialJet (sel.q a F) []) (realSpatialJet (sel.q' a F) []) := by
    obtain ⟨T⟩ := exists_temporal_branch_representative_of_scheduled
      hs ht hh hδ.le ha hdwm hw hdw hq hdq htime
    exact graphJoin_hasWeakSpacetimePartial hs hAn hh hδ ht hA ha hlog bδ hB hd hsym hgraph (Qhigh u)
      hlate g.ρ g.ψ g.kernel_compact T.primitive_ae (fun r hr ↦ T.absolutelyContinuous a r le_rfl hr.le)
      T.hasDerivAt_ae (fun r _ ↦ T.derivative_memLp_on r) T.lower_velocity
      T.field_slice T.velocity_slice hqBack hqBack' hsel₂ hsel'₂
      (prod_mono Subset.rfl (subset_univ _))
      (sel.measurable_q a ht₀ F) (sel.measurable_q' a ht₀ F)
      (hspaceSel 0 []).1 (hspaceSel' 0).1
  refine RegularGraphJoin.of_wave_correction hs graph sel F hh hδ ht hA ha hlog hC hcap
    g.ψ g.ρ g.kernel_even g.kernel_real symbols bδ hB hd hsym Bbase dbase hBbase hdbase
    hK hB_out hd_out haBase hM hell hβc hgc hβjet hgjet hgdjet helliptic
    hJβ hJg hβgrow hggrow Rcorr Qhigh Ghigh hgraph hχc hχψ hχΩ hD₀ hD₁ hcoeff
    w dw comm hwm hdwm hw hdw hcomm
    (fun φ x ↦ (φ x : ℂ)) hQhigh hNeumann hconv hsel hsel' ?_ ?_
  · intro φ hφ hφc hφs
    obtain ⟨hφz, hφzc, hφzs⟩ := graph_real_test_regular hφ hφc
    obtain ⟨⟨hpr, hprc⟩, ⟨hk, hkc⟩, ⟨hadj, hadjc⟩⟩ :=
      joinWaveSelection_test_regular hB bδ hd hV hW₀ hχ hφz hφzc
    have hcut := (g.ψ.smooth'.comp contDiff_snd).mul hadj
    obtain ⟨hloSrc, hhiSrc⟩ := joinWaveSelection_memLp_splitSource g.ρ hF'
    refine ⟨hφz, hφzc, hφzs.trans hφs, ae_of_all _ (fun s ↦
      ⟨(weightedPhysicalTestSlice _ hφz hφzc s).integrable,
        (weightedPhysicalTestSlice _ hpr hprc s).integrable,
        (weightedPhysicalTestSlice _ hk hkc s).integrable⟩), ?_,
      joinWaveSelection_integrable_fieldPairing hcut hadjc.mul_left hw₂,
      joinWaveSelection_integrable_fieldPairing hk hkc hz₂, hlow φ hφ hφc hφs⟩
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact joinWaveSelection_integrable_sourcePairing hH hW zero_lt_one hlo hloSrc hφz hφzc
    · exact joinWaveSelection_integrable_sourcePairing hH hW zero_lt_one hlo hhiSrc hφz hφzc
    · exact joinWaveSelection_integrable_sourcePairing hH hW zero_lt_one hlo hcommX hφz hφzc
    · exact joinWaveSelection_integrable_sourcePairing hH hW zero_lt_one hlo hEX hφz hφzc
  · intro φ hφ hφc hφs
    exact graph.wave_correction_test_residual sel F g ht₀ hr hp hh hB hd hDrift hMatrix hWplateau
      hpreM hpre₁ hsel hFm hsel₂ hf₂ hsel₁ hf₁ htimeSel hspaceSel hspaceSel' hφ hφc hφs

end NLW
