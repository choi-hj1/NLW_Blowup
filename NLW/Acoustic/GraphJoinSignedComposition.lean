module

public import NLW.Acoustic.GraphJoinSignedWeakBalance
public import NLW.Scalar.PositiveWeakSliceTransfer

import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.WeylPairOrder
import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.GraphJoinSignedMetric
import all NLW.Scalar.AdjointLowRealization

/-! # Joint composition remainders of the physical signed graph rows -/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology FourierTransform InnerProductSpace NNReal ENNReal ComplexConjugate

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket

/-- The polynomial shift normalization has the eighth moment needed after
factoring the reciprocal. -/
theorem integrable_graph_join_signed_reciprocal_moment :
    Integrable (weylPairMoment (-2) (-2)) highSignedShiftMeasure := by
  unfold highSignedShiftMeasure
  refine (integrable_dirac eNorm_lt_top).add_measure ?_
  apply (integrable_withDensity_iff_integrable_smul measurable_signedShiftWeight).2
  have hi : Integrable (fun z : Space ↦ (2 : ℝ) ^ 8 * J z ^ (-4 : ℤ))
      radianShiftMeasure := by
    unfold radianShiftMeasure
    apply measurableEmbedding_radianShift.integrable_map_iff.mpr
    exact (integrable_comp_smul_iff volume _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)).2
      (integrable_japaneseBracket_neg_four.const_mul _)
  apply hi.congr
  refine .of_forall fun z ↦ ?_
  change (2 : ℝ)^8 * J z ^ (-4 : ℤ) = (J z ^ (12 : ℕ))⁻¹ * weylPairMoment (-2) (-2) z
  have hpow : (6 : ℝ) + |(-2 : ℝ) - -2| + |-2| = (8 : ℕ) := by norm_num
  rw [weylPairMoment, hpow, Real.rpow_natCast, mul_pow]
  have he : J z ^ (-4 : ℤ) = (J z ^ (12 : ℕ))⁻¹ * J z ^ (8 : ℕ) := by
    rw [← zpow_natCast (J z) 12, ← zpow_natCast (J z) 8,
      ← zpow_neg, ← zpow_add₀ (japaneseBracket_pos z).ne']
    rfl
  rw [he, mul_left_comm]

/-- The physical drift normalized for the common radian shift measure.
Each component Fourier coefficient is synthesized with the same
polynomial weight as the metric root. -/
@[expose] def graphJoinCommonDriftAmplitude (B : Fin 3 → CT → ℝ) (t : ℝ) (z x : Space) : ℂ :=
  ∑ i, highSignedShiftAmplitude 0 (fun y (_ : Space) ↦ (B i (scalarSliceMap t y) : ℂ)) z 0 *
    (x i : ℂ)

private def graphJoinTransportWeight (z : Space) : ℝ≥0 :=
  (adjointTransportShiftWeight z).toNNReal

private theorem measurable_graphJoinTransportWeight : Measurable graphJoinTransportWeight :=
  measurable_adjointTransportShiftWeight.real_toNNReal

private theorem adjointTransportShiftMeasure_eq_withDensity :
    adjointTransportShiftMeasure = ((volume : Measure Space) + Measure.dirac 0).withDensity
      (fun x ↦ graphJoinTransportWeight x) := by
  classical
  rw [adjointTransportShiftMeasure, withDensity_add_measure, add_comm
    (volume.withDensity (fun x ↦ (graphJoinTransportWeight x : ℝ≥0∞)))]
  congr 1
  · ext1 S hS
    rw [withDensity_apply _ hS]
    by_cases h : (0 : Space) ∈ S
    · rw [restrict_dirac' (a := (0 : Space)) hS, ite_eq_left h, lintegral_dirac _ _,
        Measure.dirac_apply' _ hS, indicator_of_mem h]
      have hweight : graphJoinTransportWeight 0 = 1 := by
        simp [graphJoinTransportWeight, adjointTransportShiftWeight, japaneseBracket]
      rw [hweight, ENNReal.coe_one]
      rfl
    · rw [restrict_dirac' (a := (0 : Space)) hS, ite_eq_right h, lintegral_zero_measure,
        Measure.dirac_apply' _ hS, indicator_of_notMem h]
/-- Changing the shift density preserves the physical Weyl drift action
exactly, even before applying a Fourier cutoff to its input. -/
theorem weylFourierOp_graph_join_common_drift
    (B : Fin 3 → CT → ℝ) (t : ℝ) (u : Space → ℂ) (x : Space) :
    let a := adjointTransportWeylAmplitude (adjointTransportShiftDensity (fun _ _ ↦ 0) B)
    let d := fun z ξ ↦ -Complex.I *
      a t (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm ξ)
    weylFourierOp highSignedShiftMeasure (graphJoinCommonDriftAmplitude B t) u x =
      weylFourierOp (Measure.map adjointAngularFrequency adjointTransportShiftMeasure) d u x := by
  intro a d
  let c := 2 * Real.pi
  have hc : c ≠ 0 := Real.two_pi_pos.ne'
  rw [weylFourierOp, weylFourierOp, graph_join_signed_measure_map,
    integral_withDensity_eq_integral_smul measurable_signedShiftWeight,
    measurableEmbedding_radianShift.integral_map,
    adjointAngularFrequency.measurableEmbedding.integral_map,
    adjointTransportShiftMeasure_eq_withDensity,
    integral_withDensity_eq_integral_smul measurable_graphJoinTransportWeight]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  let y := x - (1 / 2 : ℝ) • (c • z)
  have hy : adjointAngularFrequency.symm y = c⁻¹ • y := rfl
  change (signedShiftWeight (c • z) : ℝ≥0) •
    (graphJoinCommonDriftAmplitude B t (c • z) y * u (x - c • z)) =
    graphJoinTransportWeight z •
      (d (adjointAngularFrequency z) (x - (1 / 2 : ℝ) • adjointAngularFrequency z) *
        u (x - adjointAngularFrequency z))
  rw [adjointAngularFrequency_apply]
  rw [← smul_mul_assoc, ← smul_mul_assoc]
  congr 1
  unfold graphJoinCommonDriftAmplitude d a adjointTransportWeylAmplitude
  simp only [Finset.smul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsym : (-Complex.I) * adjointSpatialDerivativeSymbol i (c⁻¹ • y) = (y i : ℂ) := by
    unfold adjointSpatialDerivativeSymbol
    rw [PiLp.smul_apply, smul_eq_mul]
    push_cast
    have hco : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hcast : (c : ℂ) = 2 * (Real.pi : ℂ) := by simp [c]
    rw [← hcast]
    change -Complex.I * ((c : ℂ) * Complex.I * ((c : ℂ)⁻¹ * (y i : ℂ))) = _
    calc
      _ = (-Complex.I * Complex.I) * ((c : ℂ) * (c : ℂ)⁻¹) * (y i : ℂ) := by ring
      _ = _ := by rw [neg_mul, Complex.I_mul_I, neg_neg, mul_inv_cancel₀ hco, one_mul, one_mul]
  have hzEq : adjointAngularFrequency.symm (c • z) = z :=
    adjointAngularFrequency.symm_apply_apply z
  change signedShiftWeight (c • z) •
      (highSignedShiftAmplitude 0 (fun w _ ↦ (B i (scalarSliceMap t w) : ℂ)) (c • z) 0 * (y i : ℂ)) =
    graphJoinTransportWeight z • (-Complex.I *
      (adjointTransportShiftDensity (fun _ _ ↦ 0) B i t (adjointAngularFrequency.symm (c • z)) *
        adjointSpatialDerivativeSymbol i (adjointAngularFrequency.symm y)))
  rw [hzEq, hy, mul_left_comm (-Complex.I), hsym, ← smul_mul_assoc, ← smul_mul_assoc]
  congr 1
  have hdw : (graphJoinTransportWeight z : ℝ) = adjointTransportShiftWeight z :=
    Real.coe_toNNReal _ (adjointTransportShiftWeight_pos z).le
  change (J (c • z) ^ (12 : ℕ))⁻¹ •
    (J (c • z) ^ (12 : ℕ) • signedAtomShiftAmplitude 0
      (fun w _ ↦ (B i (scalarSliceMap t w) : ℂ)) (c • z) 0) =
    (graphJoinTransportWeight z : ℝ) • adjointTransportShiftDensity (fun _ _ ↦ 0) B i t z
  rw [hdw, inv_smul_smul₀ (pow_ne_zero _ (japaneseBracket_pos _).ne')]
  by_cases hz : z = 0
  · simp only [hz, smul_zero, signedAtomShiftAmplitude, ite_true, Pi.zero_apply,
      adjointTransportShiftDensity, Complex.ofReal_zero]
  · rw [signedAtomShiftAmplitude, ite_eq_right (smul_ne_zero hc hz), adjointTransportShiftDensity,
      ite_eq_right hz, smul_inv_smul₀ (adjointTransportShiftWeight_pos z).ne']
    unfold windowSpatialFourier scalarSpatialFourier
    rw [inv_smul_smul₀ hc]
    rfl

/-- Real Weyl symbols are Hermitian in the common shift convention. -/
theorem graph_join_real_symbol_hermitian
    (p : Space → ℝ) (a : Space → Space → ℝ) (z x : Space) :
    conj (highSignedShiftAmplitude (fun ξ ↦ (p ξ : ℂ)) (fun y ξ ↦ (a y ξ : ℂ)) (-z) x) =
      highSignedShiftAmplitude (fun ξ ↦ (p ξ : ℂ)) (fun y ξ ↦ (a y ξ : ℂ)) z x := by
  by_cases hz : z = 0
  · simp only [hz, neg_zero, highSignedShiftAmplitude, signedAtomShiftAmplitude, ite_true,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
  · simp only [highSignedShiftAmplitude, signedAtomShiftAmplitude, neg_eq_zero, ite_eq_right hz,
      japaneseBracket_neg, Complex.real_smul, map_mul, Complex.conj_ofReal, windowSpatialFourier, smul_neg]
    exact congrArg ((↑(J z ^ (12 : ℕ)) : ℂ) * ·)
      (fourier_real_conj_neg (fun y ↦ a y x) ((2 * Real.pi : ℝ)⁻¹ • z))

/-- The renormalized physical drift satisfies the Hermitian condition
needed to move it across the uncut Weyl pairing. -/
theorem graph_join_common_drift_hermitian
    (B : Fin 3 → CT → ℝ) (t : ℝ) (z x : Space) :
    conj (graphJoinCommonDriftAmplitude B t (-z) x) = graphJoinCommonDriftAmplitude B t z x := by
  unfold graphJoinCommonDriftAmplitude
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, Complex.conj_ofReal]
  exact congrArg (· * (x i : ℂ))
    (graph_join_real_symbol_hermitian 0 (fun y _ ↦ B i (scalarSliceMap t y)) z 0)

/-- The rebased drift used in the constructed graph profile is its global
physical drift translated by the same time as the metric. -/
theorem graph_join_signed_drift_evaluated
    {h δ s : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (B : Fin 3 → FT → ℝ) (d : Fin 3 → Fin 3 → FT → ℝ) (W : FT → ℝ) (V : ℝ → ℝ)
    (Ω : Fin 2 → ℝ) (ε : ℝ) (θ : Fin 2 → AddCircle (2 * Real.pi)) (z : CT) (i : Fin 3) :
    (graphJoinFrozenProfiles δ h B d W V).B δ Ω ε (carrierScale h δ s) θ i z =
      B i ((levelPhysicalCoordinates z).1 + s, (levelPhysicalCoordinates z).2) := by
  have hk : 0 < carrierScale h δ s := mul_pos hh (Real.exp_pos _)
  have hs : Real.log (h / carrierScale h δ s) / δ = s := by
    calc
      Real.log (h / carrierScale h δ s) / δ =
          (Real.log h - (Real.log h + -δ * s)) / δ := by
        rw [carrierScale, Real.log_div hh.ne' (mul_ne_zero hh.ne' (Real.exp_ne_zero _)),
          Real.log_mul hh.ne' (Real.exp_ne_zero _), Real.log_exp]
      _ = s := by field_simp; ring
  have he := (graph_join_frozen_profiles_translate (B := B) (d := d) (W := W) (V := V)
    Ω ε θ hh hk hδ.ne').1 z i
  change _ = B i ((levelPhysicalCoordinates z).1 + Real.log (h / carrierScale h δ s) / δ,
    (levelPhysicalCoordinates z).2 + 0) at he
  simpa only [hs, add_zero] using he

private theorem measurable_graph_join_covector_deriv_apply
    {I X : Type*} [MeasurableSpace I] [MeasurableSpace X]
    {q : I → Space → ℂ} {i : X → I} {x e : X → Space}
    (hq : Measurable (Function.uncurry q)) (hd : ∀ i, Differentiable ℝ (q i))
    (hi : Measurable i) (hx : Measurable x) (he : Measurable e) :
    Measurable (fun p ↦ fderiv ℝ (q (i p)) (x p) (e p)) := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let a (n : ℕ) (p : X) : ℂ := (t n)⁻¹ • (q (i p) (x p + t n • e p) - q (i p) (x p))
  refine measurable_of_tendsto_metrizable (f := a) (fun n ↦ ?_) ?_
  · exact (measurable_const (a := (t n)⁻¹)).smul
      ((hq.comp (hi.prodMk (hx.add (he.fun_const_smul (t n))))).sub (hq.comp (hi.prodMk hx)))
  · apply tendsto_pi_nhds.mpr
    intro p
    have hline : HasDerivAt (fun s : ℝ ↦ x p + s • e p) (e p) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (e p)).const_add (x p)
    have hd' : HasDerivAt (fun s : ℝ ↦ q (i p) (x p + s • e p))
        (fderiv ℝ (q (i p)) (x p) (e p)) 0 := by
      simpa only [Function.comp_def, zero_smul, add_zero] using
        ((hd (i p) (x p + (0 : ℝ) • e p)).hasFDerivAt.comp_hasDerivAt 0 hline)
    have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n ↦ show t n ≠ 0 by unfold t; positivity⟩
    have hlim := hd'.tendsto_slope.comp ht
    change Tendsto (fun n ↦ slope (fun s : ℝ ↦ q (i p) (x p + s • e p)) 0 (t n)) atTop _ at hlim
    simpa only [a, slope_def_module, sub_zero, zero_smul, add_zero] using hlim

/-- Joint measurability of both ordered Taylor remainders follows from
joint measurability and differentiation in the covector. -/
theorem measurable_graph_join_weyl_pair_remainder
    {T : Type*} [MeasurableSpace T] {q f : T → Space → Space → ℂ}
    (hq : Measurable (fun p : (T × Space) × Space ↦ q p.1.1 p.1.2 p.2))
    (hf : Measurable (fun p : (T × Space) × Space ↦ f p.1.1 p.1.2 p.2))
    (hqd : ∀ t z, Differentiable ℝ (q t z)) (hfd : ∀ t z, Differentiable ℝ (f t z)) :
    Measurable (fun p : T × (Space × Space) × Space ↦
      weylPairRemainderAmplitude (q p.1) (f p.1) p.2.1 p.2.2) := by
  let X := T × (Space × Space) × Space
  let iq := fun p : X ↦ (p.1, p.2.1.1)
  let jf := fun p : X ↦ (p.1, p.2.1.2)
  have hiq : Measurable iq := measurable_fst.prodMk measurable_snd.fst.fst
  have hjf : Measurable jf := measurable_fst.prodMk measurable_snd.fst.snd
  have hx : Measurable (fun p : X ↦ p.2.2) := measurable_snd.snd
  have hQ := hq.comp (hiq.prodMk hx)
  have hF := hf.comp (hjf.prodMk hx)
  have hQ' := measurable_graph_join_covector_deriv_apply hq (fun p ↦ hqd p.1 p.2)
    hiq hx measurable_snd.fst.snd
  have hF' := measurable_graph_join_covector_deriv_apply hf (fun p ↦ hfd p.1 p.2)
    hjf hx measurable_snd.fst.fst
  have hC₁ : Measurable (fun p : X ↦ p.2.2 + (1 / 2 : ℝ) • p.2.1.2) :=
    hx.add (measurable_snd.fst.snd.fun_const_smul _)
  have hC₂ : Measurable (fun p : X ↦ p.2.2 - (1 / 2 : ℝ) • p.2.1.1) :=
    hx.sub (measurable_snd.fst.fst.fun_const_smul _)
  have hC := (hq.comp (hiq.prodMk hC₁)).mul (hf.comp (hjf.prodMk hC₂))
  exact hC.sub ((hQ.mul hF).add ((measurable_const (a := (1 / 2 : ℝ))).smul
    ((hQ'.mul hF).sub (hQ.mul hF'))))

/-- The double-shift integral on a spacetime Fourier field is measurable
under the corresponding joint amplitude hypothesis. -/
theorem measurable_graph_join_weyl_pair_action
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {a : ℝ → Space × Space → Space → ℂ} {u : FT → ℂ}
    (ha : Measurable (fun p : ℝ × (Space × Space) × Space ↦ a p.1 p.2.1 p.2.2))
    (hu : Measurable u) :
    Measurable (fun p : FT ↦ weylPairIntegral μ ν (a p.1) (fun x ↦ u (p.1, x)) p.2) := by
  let X := FT × (Space × Space)
  have h₁ : Measurable (fun p : X ↦ (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • (p.2.1 + p.2.2))) := by
    fun_prop
  have h₂ : Measurable (fun p : X ↦ (p.1.1, p.1.2 - (p.2.1 + p.2.2))) := by fun_prop
  exact ((ha.comp h₁).mul (hu.comp h₂)).stronglyMeasurable.integral_prod_right'.measurable

/-- Fourier synthesis of a measurable compact perturbation is jointly
measurable in the time, shift and angular covector variables. -/
theorem measurable_graph_join_signed_shift_family
    {T : Type*} [MeasurableSpace T] {a : T → Space → Space → ℂ} {p : T → Space → ℂ}
    (ha : Measurable (fun w : T × Space × Space ↦ a w.1 w.2.1 w.2.2))
    (hp : Measurable (Function.uncurry p)) :
    Measurable (fun w : T × Space × Space ↦ highSignedShiftAmplitude (p w.1) (a w.1) w.2.1 w.2.2) := by
  classical
  let X := T × Space × Space
  let c : ℝ := (2 * Real.pi)⁻¹
  have hk : Continuous (fun w : Space × Space ↦
      Complex.exp (↑(-2 * Real.pi * ⟪w.1, w.2⟫_ℝ) * Complex.I)) := by fun_prop
  have h₁ : Measurable (fun w : X × Space ↦ (w.2, c • w.1.2.1)) :=
    measurable_snd.prodMk (measurable_fst.snd.fst.fun_const_smul _)
  have h₂ : Measurable (fun w : X × Space ↦ (w.1.1, w.2, w.1.2.2)) :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)
  have hF : Measurable (fun w : X ↦ windowSpatialFourier (a w.1) (c • w.2.1) w.2.2) := by
    unfold windowSpatialFourier
    simp_rw [Real.fourier_eq']
    exact ((hk.measurable.comp h₁).smul (ha.comp h₂)).stronglyMeasurable.integral_prod_right'.measurable
  have hD : Measurable (fun w : X ↦
      if w.2.1 = 0 then p w.1 w.2.2 else windowSpatialFourier (a w.1) (c • w.2.1) w.2.2) :=
    (hp.comp (measurable_fst.prodMk measurable_snd.snd)).ite
      (measurableSet_eq_fun (measurable_snd.fst : Measurable (fun w : X ↦ w.2.1))
        (measurable_const (a := (0 : Space)))) hF
  have hJ : Measurable (fun w : X ↦ (J w.2.1) ^ (12 : ℕ)) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd.fst).pow_const _
  exact hJ.smul hD

private theorem graph_join_linear_drift_bounds (β : Fin 3 → Space → ℂ)
    (hdm : Measurable (fun p : Space × Space ↦ ∑ i, β i p.1 * (p.2 i : ℂ))) {M : ℝ} (hM : 0 ≤ M)
    (hβ : ∀ i z, ‖β i z‖ ≤ M) :
    let d := fun (z x : Space) ↦ ∑ i, β i z * (x i : ℂ)
    ∃ W : WeylAmplitudeBounds d 1, W.C₀ = 3 * M ∧ W.C₁ = 3 * M ∧ W.C₂ = 0 := by
  intro d
  let L (i : Fin 3) : Space →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i)
  have hL (i : Fin 3) : ‖L i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(x i : ℂ)‖ ≤ 1 * ‖x‖
    rw [Complex.norm_real, one_mul]
    exact PiLp.norm_apply_le x i
  let U (z : Space) : Space →L[ℝ] ℂ := ∑ i, β i z • L i
  have hU (z : Space) : ‖U z‖ ≤ 3 * M := by
    unfold U
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, M := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact (mul_le_mul (hβ i z) (hL i) (norm_nonneg _) hM).trans_eq (mul_one _)
      _ = 3 * M := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hE (z : Space) : d z = U z := by
    funext x
    simp only [d, U, FunLike.coe_sum, Finset.sum_apply]
    rfl
  have hder (z x : Space) : fderiv ℝ (d z) x = U z := by
    rw [hE]
    exact (U z).hasFDerivAt.fderiv
  refine ⟨⟨hdm, fun z ↦ (hE z).symm ▸ (U z).contDiff, 3 * M, 3 * M, 0,
    ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro z x
    rw [hE, Real.rpow_one]
    exact ((U z).le_opNorm x).trans
      (mul_le_mul (hU z) (norm_le_japaneseBracket _) (norm_nonneg _) (mul_nonneg (by norm_num) hM))
  · intro z x
    rw [hder, sub_self, Real.rpow_zero, mul_one]
    exact hU z
  · intro z x
    rw [show fderiv ℝ (d z) = Function.const Space (U z) from funext (hder z), fderiv_const]
    simp only [Pi.zero_apply, zero_mul]
    exact le_of_eq (ContinuousLinearMap.opNorm_zero (σ₁₂ := RingHom.id ℝ))

private theorem exists_graph_join_drift_coefficient_bound
    {K : Set Space} (hK : IsCompact K)
    (B : ℕ → Fin 3 → CT → ℝ)
    (hBs : ∀ n i t, ContDiff ℝ 12 (fun y : Space ↦ B n i (scalarSliceMap t y)))
    (hBc : ∀ n i t, tsupport (fun y : Space ↦ B n i (scalarSliceMap t y)) ⊆ K)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ n i t j, j ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ j (fun x : Space ↦ B n i (scalarSliceMap t x)) y‖ ≤ C) :
    ∃ A ≥ (0 : ℝ), ∀ n i t (z x : Space),
      ‖highSignedShiftAmplitude 0 (fun y (_ : Space) ↦ (B n i (scalarSliceMap t y) : ℂ)) z x‖ ≤ A * C := by
  obtain ⟨A, hA, hFourier⟩ := exists_norm_highSignedShiftAmplitude_le_of_spatial_jets hK
  refine ⟨A, hA, fun n i t z x ↦ ?_⟩
  let a := fun (y : Space) (_ : Space) ↦ (B n i (scalarSliceMap t y) : ℂ)
  have hi : ∀ ξ : Space, ContDiff ℝ 12 (fun y ↦ a y ξ) ∧
      tsupport (fun y ↦ a y ξ) ⊆ K ∧
      ∀ j ≤ 12, ∀ y, ‖iteratedFDeriv ℝ j (fun x ↦ a x ξ) y‖ ≤ C * J ξ ^ (0 : ℕ) := by
    intro ξ
    refine ⟨Complex.ofRealCLM.contDiff.comp (hBs n i t), ?_, ?_⟩
    · refine (closure_mono fun y hy ↦ ?_).trans (hBc n i t)
      exact fun hz ↦ hy (Complex.ofReal_eq_zero.mpr hz)
    · intro j hj y
      rw [show (fun x ↦ a x ξ) = Complex.ofRealLI ∘
          (fun x ↦ B n i (scalarSliceMap t x)) from rfl,
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hBs n i t).contDiffAt (by exact_mod_cast hj),
        pow_zero, mul_one]
      exact hB n i t j hj y
  simpa only [pow_zero, mul_one] using hFourier (f := a) (e := 0) (C := C) 0 hC hi
    (fun ξ ↦ by simpa only [Pi.zero_apply, norm_zero, pow_zero, mul_one] using hC) z x

private theorem measurable_graph_join_common_drift_family (B : ℕ → Fin 3 → CT → ℝ)
    (hBm : ∀ n i, Measurable (fun p : FT ↦ B n i (scalarSliceMap p.1 p.2))) :
    ∀ n, Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude (B n) p.1 p.2.1 p.2.2) := by
  let a := fun n i t (y : Space) (_ : Space) ↦ (B n i (scalarSliceMap t y) : ℂ)
  let e := fun n i t z x ↦ highSignedShiftAmplitude 0 (a n i t) z x
  have hem (n : ℕ) (i : Fin 3) : Measurable (fun p : ℝ × Space × Space ↦ e n i p.1 p.2.1 p.2.2) :=
    measurable_graph_join_signed_shift_family (a := a n i) (p := fun _ _ ↦ 0)
      (Complex.continuous_ofReal.measurable.comp ((hBm n i).comp (measurable_fst.prodMk measurable_snd.fst)))
      measurable_const
  intro n
  apply Finset.measurable_sum
  intro i _
  have hproj : Measurable (fun p : ℝ × Space × Space ↦ (p.2.2 i : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.measurable).comp measurable_snd.snd)
  have h₀ : Measurable (fun p : ℝ × Space × Space ↦ (p.1, p.2.1, (0 : Space))) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_const)
  exact ((hem n i).comp h₀).mul hproj

private theorem graph_join_common_drift_bound_slice (B : Fin 3 → CT → ℝ) (t : ℝ)
    (hm : Measurable (fun p : Space × Space ↦ graphJoinCommonDriftAmplitude B t p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M)
    (hβ : ∀ i z, ‖highSignedShiftAmplitude 0
      (fun y (_ : Space) ↦ (B i (scalarSliceMap t y) : ℂ)) z 0‖ ≤ M) :
    ∃ W : WeylAmplitudeBounds (graphJoinCommonDriftAmplitude B t) 1,
      W.C₀ = 3 * M ∧ W.C₁ = 3 * M ∧ W.C₂ = 0 := by
  let β := fun (i : Fin 3) (z : Space) ↦ highSignedShiftAmplitude 0
    (fun y (_ : Space) ↦ (B i (scalarSliceMap t y) : ℂ)) z 0
  exact graph_join_linear_drift_bounds β hm hM hβ

private theorem measurable_graph_join_drift_slice_of_joint (B : Fin 3 → CT → ℝ)
    (hm : Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude B p.1 p.2.1 p.2.2))
    (t : ℝ) :
    Measurable (fun p : Space × Space ↦ graphJoinCommonDriftAmplitude B t p.1 p.2) := by
  have ht : Measurable (fun p : Space × Space ↦ (t, p.1, p.2)) := measurable_const.prodMk measurable_id
  change Measurable ((fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude B p.1 p.2.1 p.2.2) ∘
    (fun p : Space × Space ↦ (t, p.1, p.2)))
  exact hm.comp ht

/-- Twelve spatial derivatives of the compact physical drift absorb the
full radian shift normalization. In particular they absorb the four
additional powers compared with the original transport density. -/
theorem exists_graph_join_common_drift_amplitude_bounds
    {K : Set Space} (hK : IsCompact K)
    (B : ℕ → Fin 3 → CT → ℝ)
    (hBm : ∀ n i, Measurable (fun p : FT ↦ B n i (scalarSliceMap p.1 p.2)))
    (hBs : ∀ n i t, ContDiff ℝ 12 (fun y : Space ↦ B n i (scalarSliceMap t y)))
    (hBc : ∀ n i t, tsupport (fun y : Space ↦ B n i (scalarSliceMap t y)) ⊆ K)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ n i t j, j ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ j (fun x : Space ↦ B n i (scalarSliceMap t x)) y‖ ≤ C) :
    (∀ n, Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude (B n) p.1 p.2.1 p.2.2)) ∧
    ∃ D ≥ (0 : ℝ), ∀ n t,
      ∃ W : WeylAmplitudeBounds (graphJoinCommonDriftAmplitude (B n) t) 1,
      W.C₀ = D ∧ W.C₁ = D ∧ W.C₂ = 0 := by
  have hdm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦
      graphJoinCommonDriftAmplitude (B n) p.1 p.2.1 p.2.2) :=
    measurable_graph_join_common_drift_family B hBm
  refine ⟨hdm, ?_⟩
  obtain ⟨A, hA, he⟩ := exists_graph_join_drift_coefficient_bound hK B hBs hBc hC hB
  have hM : (0 : ℝ) ≤ A * C := mul_nonneg hA hC
  refine ⟨3 * (A * C), mul_nonneg (by norm_num) hM, fun n t ↦ ?_⟩
  exact graph_join_common_drift_bound_slice (B n) t
    (measurable_graph_join_drift_slice_of_joint (B n) (hdm n) t) hM (fun i z ↦ he n i t z 0)

/-- The realized trial's physical drift, translated by each original
rebasing time, has uniform order-one amplitude under the common radian
measure. Its available 102 spatial jets supply the twelve needed above. -/
theorem exists_graph_join_realized_common_drift_amplitude_bounds
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η r₀ : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ}
    {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave t₀ h₀ b μ)
    (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hw : 0 < w) (hε : 0 < ε)
    (h s : ℕ → ℝ) (hh : ∀ n, h n ∈ Ioo (0 : ℝ) h₀) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : FT) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let B (n : ℕ) (i : Fin 3) (z : CT) :=
      graphGlobalDrift t₀ η hr₀ hr₀r (ψ (h n))
        ((levelPhysicalCoordinates z).1 + s n, (levelPhysicalCoordinates z).2) i
    (∀ n, Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude (B n) p.1 p.2.1 p.2.2)) ∧
    ∃ D ≥ (0 : ℝ), ∀ n t,
      ∃ W : WeylAmplitudeBounds (graphJoinCommonDriftAmplitude (B n) t) 1,
      W.C₀ = D ∧ W.C₁ = D ∧ W.C₂ = 0 := by
  intro L Bext Fext ψ B
  rcases hData with ⟨hPC, _, _, _, _, _, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, hU200, hU200bd, _, _, hangle, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hrealize⟩
  let hscale (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) h₀) := (hrealize a ha).2.1
  obtain ⟨_, _, D, hD, hmet⟩ := exists_graph_trial_uniform_metric_bounds rate L
    hη hr₀ hr₀r (half_pos hw) (half_pos hε) hscale hG103 hG103bd
  let K := tsupport (graphSourceCutoff hr₀ hr₀r)
  have hK : IsCompact K := (graph_source_cutoff_spec hr₀ hr₀r).2.1
  let U (n : ℕ) := graphGlobalDrift t₀ η hr₀ hr₀r (ψ (h n))
  have hU (n : ℕ) : ContDiff ℝ ∞ (U n) ∧
      ∀ j ≤ 102, ∀ a x, ‖iteratedFDeriv ℝ j (fun y ↦ U n (a, y)) x‖ ≤ D := by
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _, _⟩ := hrealize (h n) (hh n)
    obtain ⟨hs, _, _, _, _, _, hjet, _⟩ :=
      hmet (h n) (hh n) graph hrad hmin.ge hgap.ge hψ
    rw [show graph.ψ = ψ (h n) from hψ] at hs hjet
    exact ⟨hs, hjet⟩
  let E (i : Fin 3) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have hE (i : Fin 3) : ‖E i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact PiLp.norm_apply_le x i
  have he (n i t y) : B n i (scalarSliceMap t y) = E i (U n (t + s n, y)) := rfl
  have hUs (n : ℕ) (t : ℝ) : ContDiff ℝ ∞ (fun y : Space ↦ U n (t + s n, y)) :=
    (hU n).1.comp (contDiff_const.prodMk contDiff_id)
  refine exists_graph_join_common_drift_amplitude_bounds hK B ?_ ?_ ?_
    (zero_le_one.trans hD) ?_
  · intro n i
    simp_rw [he]
    exact ((E i).continuous.comp ((hU n).1.continuous.comp (by fun_prop))).measurable
  · intro n i t
    simp_rw [he]
    exact ((E i).contDiff.comp (hUs n t)).of_le (by simp)
  · intro n i t
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    have hz := (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hr₀ hr₀r
      p (ψ (h n)) (fun _ ↦ 0) (sourceScheduleScale (h n) δ) (fun _ ↦ 0)
      (z := (t + s n, y)) hn).1
    exact hy (show B n i (scalarSliceMap t y) = 0 by rw [he, show U n (t + s n, y) = 0 from hz, map_zero])
  · intro n i t j hj y
    simp_rw [he]
    exact ((E i).norm_iteratedFDeriv_comp_left (hUs n t).contDiffAt (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hE i)).trans ((hU n).2 j (by omega) (t + s n) y))

/-- The angular root and its reciprocal have measurable joint
representatives for measurable physical metric entries. -/
theorem measurable_graph_join_metric_signed_amplitude_family
    {T : Type*} [MeasurableSpace T] (b : T → Fin 3 → Fin 3 → Space → ℝ)
    (hb : ∀ i j, Measurable (fun p : T × Space ↦ b p.1 i j p.2)) (inv : Bool) :
    Measurable (fun w : T × Space × Space ↦ graphJoinMetricSignedAmplitude (b w.1) inv w.2.1 w.2.2) := by
  let c : ℝ := (2 * Real.pi)⁻¹
  let m : ℝ → ℂ := fun x ↦ if inv then (x : ℂ)⁻¹ else x
  have hm : Measurable m := by
    cases inv
    · exact Complex.continuous_ofReal.measurable
    · exact Complex.continuous_ofReal.measurable.inv
  have he : Measurable (fun ξ : Space ↦ graphMetricExteriorRoot (c • ξ)) := by
    unfold graphMetricExteriorRoot
    fun_prop
  let X := T × Space × Space
  have hentry (i j : Fin 3) : Measurable (fun w : X ↦ b w.1 i j w.2.1) :=
    (hb i j).comp (measurable_fst.prodMk measurable_snd.fst)
  have hcoord (i : Fin 3) : Measurable (fun w : X ↦ (c • w.2.2 : Space) i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.measurable.comp
      (measurable_snd.snd.fun_const_smul c)
  have hr : Measurable (fun w : X ↦ graphMetricRoot (b w.1) w.2.1 (c • w.2.2)) := by
    unfold graphMetricRoot graphMetricQuadratic
    exact (measurable_const.add ((Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ (hentry i j).mul ((hcoord i).mul (hcoord j))).const_mul _)).sqrt
  exact measurable_graph_join_signed_shift_family (p := fun _ ξ ↦ m (graphMetricExteriorRoot (c • ξ)))
    (a := fun t y ξ ↦ m (graphMetricRoot (b t) y (c • ξ)) - m (graphMetricExteriorRoot (c • ξ)))
    ((hm.comp hr).sub ((hm.comp he).comp measurable_snd.snd))
    ((hm.comp he).comp measurable_snd)

/-- The scaled reciprocal Taylor term is uniformly bounded on the original
high displacement, with the actual angular root and reciprocal. Its norm
costs just the unweighted physical displacement. -/
theorem exists_graph_join_uniform_reciprocal_remainder
    (b : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    (hb : ∀ n i j, Measurable (fun p : FT ↦ b n p.1 i j p.2))
    (hamp : ∀ inv : Bool, ∃ D ≥ (0 : ℝ), ∀ n t,
      ∃ B : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b n t) inv) (if inv then -1 else 1),
        B.C₀ = D ∧ B.C₁ = D ∧ B.C₂ = D)
    {H V : ℕ → ℝ → ℝ} (hH : ∀ n, Measurable (H n)) (hH₀ : ∀ n t, 0 < H n t)
    (hVm : ∀ n, Measurable (V n)) {C : ℝ} (hC : 0 ≤ C) (hV : ∀ n t, |V n t| ≤ C)
    {u : ℕ → FT → ℂ} (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 MFT) :
    let X := fun n (p : FT) ↦
      carrierP (fun a ↦ Real.smoothTransition (a - 1)) (H n p.1) p.2 • u n p
    let r := fun n t ↦ graphJoinMetricSignedAmplitude (b n t) true
    let q := fun n t ↦ graphJoinMetricSignedAmplitude (b n t) false
    let R := fun n (p : FT) ↦ (V n p.1 : ℂ) • ((H n p.1 ^ 2)⁻¹ •
      weylPairIntegral highSignedShiftMeasure highSignedShiftMeasure
        (weylPairRemainderAmplitude (r n p.1) (q n p.1)) (fun x ↦ X n (p.1, x)) p.2)
    ∃ D ≥ (0 : ℝ), ∀ n, Measurable (R n) ∧ MemLp (R n) 2 MFT ∧ lpNorm (R n) 2 MFT ≤ D * lpNorm (u n) 2 MFT := by
  intro X r q R
  obtain ⟨P, hP, hpb⟩ := hamp true
  obtain ⟨Q, hQ, hqb⟩ := hamp false
  choose bp hp₀ hp₁ hp₂ using hpb
  choose bq hq₀ hq₁ hq₂ using hqb
  let hp (n t) : WeylAmplitudeBounds (r n t) (-1) := bp n t
  let hq (n t) : WeylAmplitudeBounds (q n t) 1 := bq n t
  let A := ∫ z, weylPairMoment (-2) (-2) z ∂highSignedShiftMeasure
  let D := C * (((P * Q + P * Q) / 8 + P * Q / 4) * (A * A))
  have hA : 0 ≤ A := integral_nonneg (weylPairMoment_nonneg _ _)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hRm (n : ℕ) : Measurable (fun p : ℝ × Space × Space ↦ r n p.1 p.2.1 p.2.2) :=
    measurable_graph_join_metric_signed_amplitude_family (b n) (hb n) true
  have hQm (n : ℕ) : Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2) :=
    measurable_graph_join_metric_signed_amplitude_family (b n) (hb n) false
  have hX (n : ℕ) : Measurable (X n) ∧ MemLp (X n) 2 MFT ∧ lpNorm (X n) 2 MFT ≤ lpNorm (u n) 2 MFT := by
    let χ := fun a : ℝ ↦ Real.smoothTransition (a - 1)
    have hχ : Measurable χ := Real.smoothTransition.continuous.measurable.comp (measurable_id.sub_const _)
    have hJ : Measurable (fun p : FT ↦ J p.2) :=
      (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
    have hc := hχ.comp (((hH n).comp measurable_fst).mul hJ)
    have hm : Measurable (X n) := hc.smul (hum n)
    have hbound (p : FT) : ‖X n p‖ ≤ ‖u n p‖ := by
      change ‖χ (H n p.1 * J p.2) • u n p‖ ≤ ‖u n p‖
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    exact ⟨hm, (hu n).mono hm.aestronglyMeasurable (.of_forall hbound),
      (lpNorm_mono_real (hu n).norm hbound).trans_eq (lpNorm_norm (hu n).aestronglyMeasurable 2)⟩
  have hmeas (n : ℕ) : Measurable (R n) := by
    have hqr := measurable_graph_join_weyl_pair_remainder
      ((hRm n).comp (show Measurable (fun p : (ℝ × Space) × Space ↦ (p.1.1, p.1.2, p.2)) from by fun_prop))
      ((hQm n).comp (show Measurable (fun p : (ℝ × Space) × Space ↦ (p.1.1, p.1.2, p.2)) from by fun_prop))
      (fun t z ↦ ((hp n t).contDiff z).differentiable (by norm_num))
      (fun t z ↦ ((hq n t).contDiff z).differentiable (by norm_num))
    have hm := measurable_graph_join_weyl_pair_action (μ := highSignedShiftMeasure)
      (ν := highSignedShiftMeasure) (a := fun t ↦ weylPairRemainderAmplitude (r n t) (q n t))
      hqr (hX n).1
    exact (Complex.continuous_ofReal.measurable.comp ((hVm n).comp measurable_fst)).smul
      ((((hH n).comp measurable_fst).pow_const 2).inv.smul hm)
  have hs (n : ℕ) : ∀ t x, H n t * J x < 1 → X n (t, x) = 0 := by
    intro t x hx
    change Real.smoothTransition (H n t * J x - 1) • u n (t, x) = 0
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le), zero_smul]
  refine ⟨D, hD, fun n ↦ ⟨hmeas n, ?_⟩⟩
  have hbound (t : ℝ) :
      ‖(V n t : ℂ)‖ * (positiveReciprocalErrorConstant highSignedShiftMeasure highSignedShiftMeasure
          (hp n t) (hq n t) / (1 : ℝ) ^ 2) ≤ D := by
    change ‖(V n t : ℂ)‖ * (positiveReciprocalErrorConstant highSignedShiftMeasure highSignedShiftMeasure
          (bp n t) (bq n t) / (1 : ℝ) ^ 2) ≤ D
    simp only [positiveReciprocalErrorConstant, hp₀, hp₁, hp₂, hq₀, hq₁, hq₂,
      one_pow, div_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hV n t) (by change 0 ≤ _ * (A * A); positivity)
  have h := memLp_positive_reciprocal_remainder_joint (τ := (volume : Measure ℝ))
    (a := 1) (hp n) (hq n) zero_lt_one hD (.of_forall (hH₀ n))
    integrable_graph_join_signed_reciprocal_moment integrable_graph_join_signed_reciprocal_moment
    (.of_forall hbound) (hX n).1 (hX n).2.1 (.of_forall (hs n)) (hmeas n)
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hX n).2.2 hD)⟩

/-- The physical reciprocal remainder of the original normalized sequence
converges strongly to zero. The inverse square of the *physical* carrier
is included, as is the evaluated rapid potential. -/
theorem tendsto_graph_join_realized_reciprocal_remainder
    (b : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    (hb : ∀ n i j, Measurable (fun p : FT ↦ b n p.1 i j p.2))
    (hamp : ∀ inv : Bool, ∃ D ≥ (0 : ℝ), ∀ n t,
      ∃ B : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b n t) inv) (if inv then -1 else 1),
        B.C₀ = D ∧ B.C₁ = D ∧ B.C₂ = D)
    (F : ℕ → AdjointProfiles 3 (2 * Real.pi)) {δ K : ℝ}
    (hF : ∀ n, (F n).EnergyBounds δ 0 1 K) {k : ℕ → ℝ} (hk : ∀ n, 0 < k n)
    (v : ℕ → CT → ℂ) (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hvc : ∀ n, HasCompactSupport (v n))
    (hv₀ : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0)) :
    let H := fun n ↦ carrierScale (k n) δ
    let V := fun n ↦ (F n).V₀ δ (k n)
    let X := fun n (p : FT) ↦
      carrierP (fun a ↦ Real.smoothTransition (a - 1)) (H n p.1) p.2 • physicalCarrierAngularProfile (v n) p
    let r := fun n t ↦ graphJoinMetricSignedAmplitude (b n t) true
    let q := fun n t ↦ graphJoinMetricSignedAmplitude (b n t) false
    let R := fun n (p : FT) ↦ (V n p.1 : ℂ) • ((H n p.1 ^ 2)⁻¹ •
      weylPairIntegral highSignedShiftMeasure highSignedShiftMeasure
        (weylPairRemainderAmplitude (r n p.1) (q n p.1)) (fun x ↦ X n (p.1, x)) p.2)
    (∀ n, Measurable (R n) ∧ MemLp (R n) 2 MFT) ∧
      Tendsto (fun n ↦ lpNorm (R n) 2 MFT) atTop (𝓝 0) := by
  intro H V X r q R
  let u := fun n ↦ physicalCarrierAngularProfile (v n)
  have hH (n : ℕ) : Measurable (H n) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hH₀ (n : ℕ) (t : ℝ) : 0 < H n t := mul_pos (hk n) (Real.exp_pos _)
  have hVm (n : ℕ) : Measurable (V n) := by
    change Measurable (fun t ↦ (F n).rapidPotential (1 / (δ * H n t)))
    exact (hF n).continuous_rapid.measurable.comp (measurable_const.div ((hH n).const_mul _))
  have hV (n : ℕ) (t : ℝ) : |V n t| ≤ K := (hF n).rapid_bound _
  have hum (n : ℕ) : Measurable (u n) :=
    ((measurable_scalarSpatialFourier (hv n).continuous).comp adjointAngularCoordinates.symm.measurable).const_smul _
  have hν : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  have hU (n : ℕ) : MemLp (u n) 2 MFT ∧ lpNorm (u n) 2 MFT = scalarL2Norm (v n) := by
    have e := physicalCarrierAngularProfile_weight (v n) (fun _ _ ↦ 1)
    simp only [one_smul, hν] at e
    refine ⟨e.1.mpr (hν ▸ memLp_scalarSpatialFourier_test (hv n) (hvc n)), e.2.trans ?_⟩
    rw [← hν]
    exact carrier_plancherel_lpNorm (hv n) (hvc n)
  obtain ⟨D, _, hR⟩ := exists_graph_join_uniform_reciprocal_remainder b hb hamp hH hH₀
    hVm (hF 0).nonneg hV hum (fun n ↦ (hU n).1)
  refine ⟨fun n ↦ ⟨(hR n).1, (hR n).2.1⟩, ?_⟩
  exact tendsto_lpNorm_metric_remainder_zero (.of_forall fun n ↦ (hR n).2.2)
    (hv₀.congr fun n ↦ (hU n).2.symm)

private theorem measurable_graph_join_metric_factor_amplitude
    {r q : ℝ → Space → Space → ℂ}
    (hr : Measurable (fun p : ℝ × Space × Space ↦ r p.1 p.2.1 p.2.2))
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × (Space × Space) × Space ↦
      metricFactorErrorAmplitude (r p.1) (q p.1) p.2.1 p.2.2) := by
  let X := ℝ × (Space × Space) × Space
  have hR₁ : Measurable (fun p : X ↦ (p.1, p.2.1.1, p.2.2 + (1 / 2 : ℝ) • p.2.1.2)) := by fun_prop
  have hQ₁ : Measurable (fun p : X ↦ (p.1, p.2.1.2, p.2.2 - (1 / 2 : ℝ) • p.2.1.1)) := by fun_prop
  have hR₀ : Measurable (fun p : X ↦ (p.1, p.2.1.1, p.2.2)) := by fun_prop
  have hQ₀ : Measurable (fun p : X ↦ (p.1, p.2.1.2, p.2.2)) := by fun_prop
  exact ((hr.comp hR₁).mul (hq.comp hQ₁)).sub ((hr.comp hR₀).mul (hq.comp hQ₀))

/-- The two quadratic commutator errors and the metric-rate product error
are uniformly bounded on joint L². This estimate applies to the actual
Fourier fields before the upper cutoff is introduced. -/
theorem memLp_graph_join_metric_factor_remainder
    {μ ρ ν : Measure Space} [SFinite μ] [SFinite ρ] [SFinite ν]
    {d r q : ℝ → Space → Space → ℂ} {u : FT → ℂ}
    (hdm : Measurable (fun p : ℝ × Space × Space ↦ d p.1 p.2.1 p.2.2))
    (hrm : Measurable (fun p : ℝ × Space × Space ↦ r p.1 p.2.1 p.2.2))
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hd : ∀ t, WeylAmplitudeBounds (d t) 1)
    (hr : ∀ t, WeylAmplitudeBounds (r t) 0)
    (hq : ∀ t, WeylAmplitudeBounds (q t) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ)
    (hρ : Integrable (weylPairMoment 0 0) ρ)
    (hν : Integrable (weylPairMoment 0 0) ν)
    {D R Q : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hdb : ∀ t, (hd t).C₀ ≤ D ∧ (hd t).C₁ ≤ D ∧ (hd t).C₂ ≤ D)
    (hrb : ∀ t, (hr t).C₀ ≤ R ∧ (hr t).C₁ ≤ R)
    (hqb : ∀ t, (hq t).C₀ ≤ Q ∧ (hq t).C₁ ≤ Q ∧ (hq t).C₂ ≤ Q)
    (hum : Measurable u) (hu : MemLp u 2 MFT) :
    let E := fun p : FT ↦ metricDriftFactorRemainder μ ρ ν (d p.1) (r p.1) (q p.1)
      (fun x ↦ u (p.1, x)) p.2
    let L (σ : Measure Space) := ∫ z, weylPairMoment 0 0 z ∂σ
    Measurable E ∧ MemLp E 2 MFT ∧
      lpNorm E 2 MFT ≤ (D * Q * (L μ * L ν) + 2 * R * Q * (L ρ * L ν)) * lpNorm u 2 MFT := by
  intro E L
  let A := fun p : FT ↦ weylPairIntegral μ ν (weylPairRemainderAmplitude (d p.1) (q p.1))
    (fun x ↦ u (p.1, x)) p.2
  let B := fun p : FT ↦ weylPairIntegral ν μ (weylPairRemainderAmplitude (q p.1) (d p.1))
    (fun x ↦ u (p.1, x)) p.2
  let C := fun p : FT ↦ weylPairIntegral ρ ν (metricFactorErrorAmplitude (r p.1) (q p.1))
    (fun x ↦ u (p.1, x)) p.2
  let s := fun p : (ℝ × Space) × Space ↦ (p.1.1, p.1.2, p.2)
  have hs : Measurable s := by fun_prop
  have hAm : Measurable A :=
    measurable_graph_join_weyl_pair_action (a := fun t ↦ weylPairRemainderAmplitude (d t) (q t))
      (measurable_graph_join_weyl_pair_remainder (hdm.comp hs) (hqm.comp hs)
        (fun t z ↦ ((hd t).contDiff z).differentiable (by norm_num))
        (fun t z ↦ ((hq t).contDiff z).differentiable (by norm_num))) hum
  have hBm : Measurable B :=
    measurable_graph_join_weyl_pair_action (a := fun t ↦ weylPairRemainderAmplitude (q t) (d t))
      (measurable_graph_join_weyl_pair_remainder (hqm.comp hs) (hdm.comp hs)
        (fun t z ↦ ((hq t).contDiff z).differentiable (by norm_num))
        (fun t z ↦ ((hd t).contDiff z).differentiable (by norm_num))) hum
  have hCm : Measurable C :=
    measurable_graph_join_weyl_pair_action (a := fun t ↦ metricFactorErrorAmplitude (r t) (q t))
      (measurable_graph_join_metric_factor_amplitude hrm hqm) hum
  have he : E = Complex.I • (A - B) - C := rfl
  have hEm : Measurable E := he.symm ▸ ((hAm.sub hBm).const_smul Complex.I).sub hCm
  have hL (σ : Measure Space) : 0 ≤ L σ := integral_nonneg (weylPairMoment_nonneg _ _)
  have hK : 0 ≤ D * Q * (L μ * L ν) + 2 * R * Q * (L ρ * L ν) :=
    add_nonneg (mul_nonneg (mul_nonneg hD hQ) (mul_nonneg (hL μ) (hL ν)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR) hQ) (mul_nonneg (hL ρ) (hL ν)))
  refine ⟨hEm, memLp_metric_remainder_of_slice_bound hK hu hEm ?_⟩
  filter_upwards [(memLp_slice_two_and_lpNorm_eq_of_prod hum hu).1] with t ht
  let v := fun x : Space ↦ u (t, x)
  have hvm : Measurable v := hum.comp measurable_prodMk_left
  have h₁ : (1 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have hM (σ : Measure Space) (h : Integrable (weylPairMoment 0 0) σ) :
      Integrable (weylPairMoment 0 (1 + 1 - 2)) σ := by norm_num; exact h
  have hV : MemLp (fun x : Space ↦ J x ^ (0 : ℝ) • v x) 2 volume := by
    simpa only [Real.rpow_zero, one_smul] using ht
  have hAp := memLp_weyl_pair_remainder 0 (hd t) (hq t) h₁ h₁ (hM μ hμ) (hM ν hν) hvm hV
  have hBp := memLp_weyl_pair_remainder 0 (hq t) (hd t) h₁ h₁ (hM ν hν) (hM μ hμ) hvm hV
  have hCp := memLp_metric_factor_error (hr t) (hq t) hρ hν hvm ht
  have hcod (a : Space → Space → ℂ) (j : ℝ) (ha : WeylAmplitudeBounds a j) :
      0 ≤ ha.C₀ ∧ 0 ≤ ha.C₁ ∧ 0 ≤ ha.C₂ := by
    exact ⟨nonneg_of_le_bracket (ha.norm_le 0 0) (norm_nonneg _),
      nonneg_of_le_bracket (ha.norm_fderiv_le 0 0) (norm_nonneg _),
      nonneg_of_le_bracket (ha.norm_second_fderiv_le 0 0)
        (norm_nonneg (fderiv ℝ (fderiv ℝ (a 0)) 0))⟩
  obtain ⟨hd₀, hd₁, hd₂⟩ := hcod _ _ (hd t)
  obtain ⟨hq₀, hq₁, hq₂⟩ := hcod _ _ (hq t)
  obtain ⟨hr₀, hr₁, _⟩ := hcod _ _ (hr t)
  have hA₂ : MemLp (fun x ↦ A (t, x)) 2 volume := by
    norm_num [A] at hAp
    exact hAp.2.1
  have hB₂ : MemLp (fun x ↦ B (t, x)) 2 volume := by
    norm_num [B] at hBp
    exact hBp.2.1
  have hC₂ : MemLp (fun x ↦ C (t, x)) 2 volume := hCp.1
  have hA₀ : lpNorm (fun x ↦ A (t, x)) 2 volume ≤ (D * Q / 2 * (L μ * L ν)) * lpNorm v 2 volume := by
    have h := hAp.2.2
    norm_num [A] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (hL μ) (hL ν))) lpNorm_nonneg)
    have hx := mul_le_mul (hdb t).2.2 (hqb t).1 hq₀ hD
    have hy := mul_le_mul (hdb t).1 (hqb t).2.2 hq₂ hD
    have hz := mul_le_mul (hdb t).2.1 (hqb t).2.1 hq₁ hD
    linarith only [hx, hy, hz]
  have hB₀ : lpNorm (fun x ↦ B (t, x)) 2 volume ≤ (D * Q / 2 * (L μ * L ν)) * lpNorm v 2 volume := by
    have h := hBp.2.2
    norm_num [B] at h
    rw [mul_comm (L μ) (L ν)]
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (hL ν) (hL μ))) lpNorm_nonneg)
    have hx := mul_le_mul (hqb t).2.2 (hdb t).1 hd₀ hQ
    have hy := mul_le_mul (hqb t).1 (hdb t).2.2 hd₂ hQ
    have hz := mul_le_mul (hqb t).2.1 (hdb t).2.1 hd₁ hQ
    linarith only [hx, hy, hz, mul_comm D Q]
  have hC₀ : lpNorm (fun x ↦ C (t, x)) 2 volume ≤ (2 * R * Q * (L ρ * L ν)) * lpNorm v 2 volume := by
    refine hCp.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (hL ρ) (hL ν))) lpNorm_nonneg)
    have hx := mul_le_mul (hrb t).2 (hqb t).1 hq₀ hR
    have hy := mul_le_mul (hrb t).1 (hqb t).2.1 hq₁ hR
    linarith only [hx, hy]
  change MemLp (Complex.I • ((fun x ↦ A (t, x)) - (fun x ↦ B (t, x))) -
      (fun x ↦ C (t, x))) 2 volume ∧
    lpNorm (Complex.I • ((fun x ↦ A (t, x)) - (fun x ↦ B (t, x))) - (fun x ↦ C (t, x))) 2 volume ≤ _
  refine ⟨((hA₂.sub hB₂).const_smul _).sub hC₂, ?_⟩
  refine (lpNorm_sub_le ((hA₂.sub hB₂).const_smul Complex.I) (by norm_num)).trans ?_
  rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul]
  exact (add_le_add ((lpNorm_sub_le hA₂ (by norm_num)).trans (add_le_add hA₀ hB₀)) hC₀).trans_eq (by ring)

/-- Both orderings of an inverse-gap test against an order-one physical
generator lose one covector order after their principal term is removed.
Uniform Weyl bounds and frequency escape therefore suffice for their
contribution to the mixed current to vanish. -/
theorem tendsto_graph_join_signed_ordered_composition_error
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : ℕ → ℝ → Space → Space → ℂ} {u v : ℕ → FT → ℂ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 1)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hfm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ f n p.1 p.2.1 p.2.2))
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hqb : ∀ n t, (hq n t).C₀ ≤ P ∧ (hq n t).C₁ ≤ P ∧ (hq n t).C₂ ≤ P)
    (hfb : ∀ n t, (hf n t).C₀ ≤ Q ∧ (hf n t).C₁ ≤ Q ∧ (hf n t).C₂ ≤ Q)
    (hμ : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) ν)
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : free_of_bounded_frequencies MFT u)
    (hv : ∀ n, MemLp (v n) 2 MFT) {M : ℝ} (hM : ∀ n, lpNorm (v n) 2 MFT ≤ M)
    (reverse : Bool) :
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t ↦ highCrossCompositionError reverse (q n t) (f n t)) (u n) (v n) p
      ∂((μ.prod ν).prod MFT)) atTop (𝓝 0) := by
  have hF₀ (n : ℕ) (t : ℝ) : 0 ≤ (hf n t).C₀ :=
    nonneg_of_le_bracket ((hf n t).norm_le 0 0) (norm_nonneg _)
  have hF₁ (n : ℕ) (t : ℝ) : 0 ≤ (hf n t).C₁ :=
    nonneg_of_le_bracket ((hf n t).norm_fderiv_le 0 0) (norm_nonneg _)
  have hF₂ (n : ℕ) (t : ℝ) : 0 ≤ (hf n t).C₂ :=
    nonneg_of_le_bracket ((hf n t).norm_second_fderiv_le 0 0)
      (norm_nonneg (fderiv ℝ (fderiv ℝ (f n t 0)) 0))
  have h₁ (n : ℕ) (t : ℝ) : (hq n t).C₁ * (hf n t).C₀ ≤ P * Q :=
    mul_le_mul (hqb n t).2.1 (hfb n t).1 (hF₀ n t) hP
  have h₀ (n : ℕ) (t : ℝ) : (hq n t).C₀ * (hf n t).C₁ ≤ P * Q :=
    mul_le_mul (hqb n t).1 (hfb n t).2.1 (hF₁ n t) hP
  have h₂ (n : ℕ) (t : ℝ) :
      ((hq n t).C₂ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₂) / 8 +
        (hq n t).C₁ * (hf n t).C₁ / 4 ≤ P * Q := by
    have h₁ := mul_le_mul (hqb n t).2.2 (hfb n t).1 (hF₀ n t) hP
    have h₂ := mul_le_mul (hqb n t).1 (hfb n t).2.2 (hF₂ n t) hP
    have h₃ := mul_le_mul (hqb n t).2.1 (hfb n t).2.1 (hF₁ n t) hP
    linarith only [h₁, h₂, h₃, mul_nonneg hP hQ]
  exact tendsto_integral_high_physical_ordered_error hq hf (mul_nonneg hP hQ) h₁ h₀ h₂ hμ hν
    reverse (fun n ↦ high_cross_comp_error_measurable reverse (hqm n) (hfm n)) hum hvm true hu hv hM

/-- The inverse-gap observable has uniform order minus one when its
normalized probe has order-zero jets. The inverse is the same metric root
that defines the signed fields. -/
theorem exists_graph_join_metric_log_gap_amplitude_bounds
    {I : Type*} {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (b : I → Fin 3 → Fin 3 → Space → ℝ)
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hj : ∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ B)
    (hell : ∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j y * (ξ i * ξ j))
    (Q : I → Space → Space → ℝ) (hQ : ∀ a, ContDiff ℝ ∞ (Function.uncurry (Q a)))
    (hQ₀ : ∀ a y ξ, y ∉ K → Q a y ξ = 0) {C : ℝ} (hC : 0 ≤ C)
    (hQj : ∀ a n, n ≤ 14 → ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ Q a x.1 (J ξ • x.2))
        (y, (J ξ)⁻¹ • ξ)‖ ≤ C) :
    let lam := fun a (x : Space × Space) ↦ graphMetricRoot (b a) x.1 ((2 * Real.pi : ℝ)⁻¹ • x.2)
    let q := fun a ↦ graphJoinLogGapAmplitude (fun y ξ ↦ (Q a y ξ : ℂ)) (lam a)
    ∃ D ≥ (0 : ℝ), ∀ a, ∃ H : WeylAmplitudeBounds (q a) (-1),
      H.C₀ = D ∧ H.C₁ = D ∧ H.C₂ = D := by
  intro lam q
  obtain ⟨hls, hl₀, _, _, M, hM, _, hInv⟩ :=
    exists_graph_join_metric_angular_normalized_jets b hB hκ hb hj hell
  let f := fun a y ξ ↦ (1 / 2 : ℝ) * (Q a y ξ * (lam a (y, ξ))⁻¹)
  let p : I → Space → ℝ := fun _ _ ↦ 0
  have hf (a : I) : ContDiff ℝ ∞ (Function.uncurry (f a)) :=
    contDiff_const.mul ((hQ a).mul ((hls a).inv fun x ↦ (hl₀ a x.1 x.2).ne'))
  have hfs : ∀ a y, y ∉ K → f a y = p a := by
    intro a y hy
    funext ξ
    simp only [f, p, hQ₀ a y ξ hy, zero_mul, mul_zero]
  let L : ℝ := C * M * (2 : ℝ) ^ (14 : ℕ)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hfJ (a : I) (n : ℕ) (hn : n ≤ 14) (y ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ f a x.1 (J ξ • x.2))
        (y, (J ξ)⁻¹ • ξ)‖ ≤ L * J ξ ^ (-1 : ℝ) := by
    let w : Space × Space := (y, (J ξ)⁻¹ • ξ)
    let F := fun x : Space × Space ↦ Q a x.1 (J ξ • x.2)
    let G := fun x : Space × Space ↦ (lam a (x.1, J ξ • x.2))⁻¹
    have hg : ContDiff ℝ ∞ (fun x : Space × Space ↦ (x.1, J ξ • x.2)) :=
      contDiff_fst.prodMk ((contDiff_const (c := J ξ)).fun_smul contDiff_snd)
    have hF : ContDiff ℝ ∞ F := (hQ a).comp hg
    have hG : ContDiff ℝ ∞ G := ((hls a).inv (fun x ↦ (hl₀ a x.1 x.2).ne')).comp hg
    have hprod : ‖iteratedFDeriv ℝ n (fun x ↦ F x * G x) w‖ ≤ L * (J ξ)⁻¹ := by
      refine (norm_iteratedFDeriv_mul_le hF hG w (by simp)).trans ?_
      calc
        _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (C * M * (J ξ)⁻¹) := by
          apply Finset.sum_le_sum
          intro j hj
          have hn' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h₁ := hQj a j (hn'.trans hn) y ξ
          have h₂ := hInv a (n - j) ((Nat.sub_le _ _).trans hn) y ξ
          change ‖iteratedFDeriv ℝ j F w‖ ≤ C at h₁
          change ‖iteratedFDeriv ℝ (n - j) G w‖ ≤ M * (J ξ)⁻¹ at h₂
          have h := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (n.choose j))) h₂
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg (n.choose j)) hC)
          simpa only [mul_assoc] using h
        _ = C * M * (2 : ℝ) ^ n * (J ξ)⁻¹ := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          ring
        _ ≤ L * (J ξ)⁻¹ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (mul_nonneg hC hM))
            (inv_nonneg.mpr (japaneseBracket_pos ξ).le)
    change ‖iteratedFDeriv ℝ n (fun x ↦ (1 / 2 : ℝ) • (F x * G x)) w‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hF.mul hG).of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_neg_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hprod
  obtain ⟨D, hD, hR⟩ := exists_graph_join_signed_real_amplitude_from_jets (j := -1) hK f p hL hf hfs hy₀ hfJ
  refine ⟨D, hD, fun a ↦ ?_⟩
  have hEq : highSignedShiftAmplitude (fun ξ ↦ (p a ξ : ℂ)) (fun y ξ ↦ (f a y ξ : ℂ) - (p a ξ : ℂ)) = q a := by
    have he : (fun y ξ ↦ (f a y ξ : ℂ) - (p a ξ : ℂ)) =
        fun y ξ ↦ (Q a y ξ : ℂ) / (2 * (lam a (y, ξ) : ℂ)) := by
      funext y ξ
      push_cast [f, p]
      field_simp [Complex.ofReal_ne_zero.mpr (hl₀ a y ξ).ne']
      simp
    rw [he]
    rfl
  exact hEq ▸ hR a

end NLW
