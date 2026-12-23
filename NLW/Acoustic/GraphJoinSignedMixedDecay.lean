module

public import NLW.Acoustic.GraphJoinSignedMixedRows
public import NLW.Scalar.FiniteAnnulusBalance

import all NLW.Scalar.FiniteAnnulusBalance
import all NLW.Angular.MultiplierCommutator
import all NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.HighPhysicalWeakRows
import all NLW.Scalar.PositiveMetricProduct
import all NLW.Scalar.LowCarrierTransition
import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.GraphJoinSignedMixedRows

/-! # The velocity row and the mixed graph current -/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology NNReal ENNReal FourierTransform ComplexConjugate SchwartzMap

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "S" => 𝓢(Space, ℂ)
local notation "U" => unitaryAngularFourier

/-- The density of the continuous part of the common shift measure,
expressed against ordinary radian Lebesgue measure. -/
@[expose] def graphJoinRadianLebesgueWeight (z : Space) : ℝ :=
  angularFourierJacobian * (J z ^ (12 : ℕ))⁻¹

theorem graph_join_signedShift_measure_eq_radianLebesgue :
    highSignedShiftMeasure = Measure.dirac 0 +
      volume.withDensity (fun z ↦ ENNReal.ofReal (graphJoinRadianLebesgueWeight z)) := by
  have hJ : 0 ≤ angularFourierJacobian := by unfold angularFourierJacobian; positivity
  have hR : radianShiftMeasure = ENNReal.ofReal angularFourierJacobian • (volume : Measure Space) := by
    exact map_angularFrequency_volume
  unfold highSignedShiftMeasure
  have hM : Measurable (fun z ↦ (signedShiftWeight z : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_signedShiftWeight
  rw [hR, withDensity_smul_measure, ← withDensity_smul _ hM]
  congr 2
  funext z
  change ENNReal.ofReal angularFourierJacobian * (signedShiftWeight z : ℝ≥0∞) = _
  unfold graphJoinRadianLebesgueWeight
  rw [ENNReal.ofReal_mul hJ]
  congr 1
  unfold signedShiftWeight
  exact (ENNReal.ofReal_coe_nnreal).symm

theorem integrable_graphJoinRadianLebesgueWeight :
    Integrable graphJoinRadianLebesgueWeight (volume : Measure Space) := by
  have h := integrable_japaneseBracket_neg_four
  refine (h.const_mul angularFourierJacobian).mono' ?_ (.of_forall fun z ↦ ?_)
  · exact ((((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const 12).inv).const_mul
      angularFourierJacobian).aestronglyMeasurable
  · have hJ : 0 ≤ angularFourierJacobian := by unfold angularFourierJacobian; positivity
    rw [graphJoinRadianLebesgueWeight, Real.norm_of_nonneg (mul_nonneg hJ (inv_nonneg.mpr (pow_nonneg
      (japaneseBracket_pos z).le _))), zpow_neg]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (japaneseBracket_pos z) _)
      (pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide : 4 ≤ 12))) hJ

/-- Compact physical metric entries and the compact part of their square
root use the same Schwartz and angular Fourier normalization. -/
theorem exists_graph_join_velocity_metric_schwartz_data
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j)) :
    let b₀ (i j : Fin 3) : ℂ := ↑(if i = j then (1 : ℝ) else 0)
    let L (ξ : Space) : ℂ := ↑(graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ))
    let q := graphJoinMetricSignedAmplitude b false
    ∃ (b₁ : Fin 3 → Fin 3 → S) (a : Space → S),
      (∀ i j y, b₀ i j + b₁ i j y = (b i j y : ℂ)) ∧
      (∀ ξ, q 0 ξ = L ξ) ∧
      (∀ z ≠ 0, ∀ ξ, graphJoinRadianLebesgueWeight z • q z ξ =
        (Real.sqrt angularFourierJacobian : ℂ) * U (a ξ) z) ∧
      (∀ ξ, L ξ ^ 2 = 1 + ∑ i : Fin 3, ∑ j : Fin 3, b₀ i j * (ξ i : ℂ) * (ξ j : ℂ)) ∧
      (∀ ξ y : Space, (L ξ + a ξ y) ^ 2 = L ξ ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3, ((ξ i : ℂ) * (ξ j : ℂ)) * b₁ i j y) := by
  intro b₀ L q
  let c := (2 * Real.pi : ℝ)⁻¹
  have hc : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  let l (y ξ : Space) : ℝ := graphMetricRoot b y (c • ξ)
  let e (ξ : Space) : ℝ := graphMetricExteriorRoot (c • ξ)
  let b₁' (i j : Fin 3) (y : Space) : ℂ := (b i j y : ℂ) - b₀ i j
  let a' (ξ y : Space) : ℂ := (l y ξ : ℂ) - L ξ
  have hb₁ (i j : Fin 3) : ContDiff ℝ ∞ (b₁' i j) :=
    (Complex.ofRealCLM.contDiff.comp (hb i j)).sub contDiff_const
  have hb₁K (i j : Fin 3) : HasCompactSupport (b₁' i j) := hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun {y} hy ↦ by
      by_contra h
      exact hy (by simp only [b₁', b₀, hext i j y h, sub_self])) hK.isClosed)
  have hflat (y ξ : Space) (hy : y ∉ K) : l y ξ = e ξ := by
    simp [l, e, graphMetricRoot, graphMetricQuadratic, graphMetricExteriorRoot, hext _ _ y hy, ite_mul, pow_two]
  have ha (ξ : Space) : ContDiff ℝ ∞ (a' ξ) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_graphMetricRoot b hb
      (graph_join_metric_quadratic_nonneg b hκ hell)).comp (contDiff_id.prodMk contDiff_const))).sub contDiff_const
  have haK (ξ : Space) : HasCompactSupport (a' ξ) := hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun {y} hy ↦ by
      by_contra hn
      exact hy (show (l y ξ : ℂ) - (e ξ : ℂ) = 0 by rw [hflat y ξ hn, sub_self])) hK.isClosed)
  let b₁ (i j : Fin 3) := (hb₁K i j).toSchwartzMap (hb₁ i j)
  let a (ξ : Space) := (haK ξ).toSchwartzMap (ha ξ)
  have hquad (y ξ : Space) : (l y ξ) ^ 2 = 1 + ∑ i, ∑ j, b i j y * (ξ i * ξ j) := by
    unfold l
    rw [graphMetricRoot, Real.sq_sqrt
      (add_nonneg zero_le_one (graph_join_metric_quadratic_nonneg b hκ hell y (c • ξ)))]
    congr 1
    rw [graphMetricQuadratic, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [PiLp.smul_apply, smul_eq_mul, c]
    field_simp [hc]
  have hq₀ (ξ : Space) : e ξ ^ 2 = 1 + ∑ i : Fin 3, (ξ i) ^ 2 := by
    unfold e graphMetricExteriorRoot
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.smul_apply, smul_eq_mul, c]
    field_simp [hc]
  have hdiag (i j : Fin 3) : b₀ i j = if i = j then (1 : ℂ) else 0 := by
    by_cases h : i = j <;> simp [b₀, h]
  refine ⟨b₁, a, fun i j y ↦ ?_, fun ξ ↦ ?_, fun z hz ξ ↦ ?_, fun ξ ↦ ?_, fun ξ y ↦ ?_⟩
  · change b₀ i j + b₁' i j y = _
    unfold b₁'
    ring
  · simp only [q, graphJoinMetricSignedAmplitude, highSignedShiftAmplitude, signedAtomShiftAmplitude,
      show J (0 : Space) = 1 by simp [japaneseBracket], one_pow, ite_true, one_smul, L, Bool.false_eq_true, ite_false]
  · have hJ : 0 ≤ angularFourierJacobian := by unfold angularFourierJacobian; positivity
    have he' : unitaryAngularFourier (a ξ) z =
        (Real.sqrt angularFourierJacobian : ℂ) * windowSpatialFourier (fun y η ↦ a' η y) (c • z) ξ := by
      rw [unitaryAngularFourier_apply]
      rfl
    rw [he', ← mul_assoc, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hJ]
    simp only [q, graphJoinMetricSignedAmplitude, highSignedShiftAmplitude, signedAtomShiftAmplitude,
      ite_eq_right hz, graphJoinRadianLebesgueWeight, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow]
    change _ = (angularFourierJacobian : ℂ) * windowSpatialFourier (fun y η ↦ a' η y) (c • z) ξ
    field_simp [Complex.ofReal_ne_zero.mpr (japaneseBracket_pos z).ne']
    simp only [a', l, L, c, Bool.false_eq_true, ite_false, one_div]
  · have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (hq₀ ξ)
    push_cast at h
    rw [show L ξ = (e ξ : ℂ) from rfl, h]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [hdiag, ite_mul, pow_two]
  · change (L ξ + a' ξ y) ^ 2 = L ξ ^ 2 + ∑ i, ∑ j, ((ξ i : ℂ) * (ξ j : ℂ)) * b₁' i j y
    rw [show L ξ + a' ξ y = (l y ξ : ℂ) by unfold a'; ring]
    have hl := congrArg (fun x : ℝ ↦ (x : ℂ)) (hquad y ξ)
    have he := congrArg (fun x : ℝ ↦ (x : ℂ)) (hq₀ ξ)
    push_cast at hl he
    rw [show L ξ = (e ξ : ℂ) from rfl, hl, he]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, (ξ i : ℂ) * (ξ j : ℂ) * b₀ i j) =
        ∑ i : Fin 3, (ξ i : ℂ) ^ 2 := by simp [hdiag, mul_ite, pow_two]
    simp only [b₁', mul_sub, Finset.sum_sub_distrib, hsum]
    have hswap : (∑ i, ∑ j, (ξ i : ℂ) * (ξ j : ℂ) * (b i j y : ℂ)) =
        ∑ i, ∑ j, (b i j y : ℂ) * ((ξ i : ℂ) * (ξ j : ℂ)) := by
      simp only [mul_comm (_ * _) (↑(b _ _ _) : ℂ)]
    rw [hswap]
    ring

private theorem graph_join_metric_divergence_slice
    (b : Fin 3 → Fin 3 → CT → ℝ) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (a : ℝ)
    (b₀ : Fin 3 → Fin 3 → ℂ) (b₁ : Fin 3 → Fin 3 → S)
    (hsym : ∀ i j, b₁ j i = b₁ i j)
    (hmatch : ∀ i j y, b₀ i j + b₁ i j y = (b i j (scalarSliceMap a y) : ℂ))
    (w : S) (hw : ∀ y, w y = u (scalarSliceMap a y)) (y : Space) :
    positiveMetricDivergence b₀ b₁ w y = scalarDivergenceOperator b u (scalarSliceMap a y) := by
  let e (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have he (i : Fin 3) (v : S) (x : Space) :
      metricCoordDeriv i v x = fderiv ℝ v x (e i) := by
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv (e i) v x
  have hsp (i : Fin 3) (x : Space) :
      metricCoordDeriv i w x = scalarSpatialDeriv i u (scalarSliceMap a x) := by
    rw [he, show (w : Space → ℂ) = u ∘ scalarSliceMap a from funext hw]
    exact slice_direction (hu.differentiable (by simp)) a x i
  let F (i j : Fin 3) := fun z : CT ↦ (b i j z : ℂ) * scalarSpatialDeriv j u z
  have hF (i j : Fin 3) : ContDiff ℝ ∞ (F i j) :=
    (Complex.ofRealCLM.contDiff.comp (hb i j)).mul
      ((hu.fderiv_right (by simp)).clm_apply contDiff_const)
  have hterm (i j : Fin 3) :
      -(b₀ i j) * metricCoordDeriv i (metricCoordDeriv j w) y -
        metricCoordDeriv i (schwartzMul (b₁ i j) (metricCoordDeriv j w)) y =
      -(fderiv ℝ (F i j) (scalarSliceMap a y) (scalarSpatialDirection i)) := by
    have hfun : F i j ∘ scalarSliceMap a =
        (fun x ↦ b₀ i j * metricCoordDeriv j w x) +
          (schwartzMul (b₁ i j) (metricCoordDeriv j w) : Space → ℂ) := by
      funext x
      change (b i j (scalarSliceMap a x) : ℂ) * scalarSpatialDeriv j u (scalarSliceMap a x) =
        b₀ i j * metricCoordDeriv j w x + schwartzMul (b₁ i j) (metricCoordDeriv j w) x
      rw [schwartzMul_apply, ← hsp, ← hmatch]
      ring
    have hd := slice_direction ((hF i j).differentiable (by simp)) a y i
    change fderiv ℝ (F i j ∘ scalarSliceMap a) y (e i) =
      fderiv ℝ (F i j) (scalarSliceMap a y) (scalarSpatialDirection i) at hd
    rw [hfun, fderiv_add
      (((metricCoordDeriv j w).differentiable.const_mul _).differentiableAt)
      (schwartzMul (b₁ i j) (metricCoordDeriv j w)).differentiable.differentiableAt,
      show (fun x ↦ b₀ i j * metricCoordDeriv j w x) = b₀ i j • (metricCoordDeriv j w : Space → ℂ) from rfl,
      fderiv_const_smul_field] at hd
    change b₀ i j * fderiv ℝ (metricCoordDeriv j w : Space → ℂ) y (e i) +
      fderiv ℝ (schwartzMul (b₁ i j) (metricCoordDeriv j w) : Space → ℂ) y (e i) = _ at hd
    rw [he, he, ← hd]
    ring
  rw [positiveMetricDivergence_eq_sum_of_symmetric b₀ b₁ w hsym]
  unfold scalarDivergenceOperator
  simp only [sum_apply, sub_apply, smul_apply, smul_eq_mul, Pi.neg_apply,
    Finset.sum_apply]
  simp_rw [hterm]
  conv_rhs => rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_neg_distrib]
  congr 1
  change _ = fderiv ℝ (∑ j, F i j) (scalarSliceMap a y) (scalarSpatialDirection i)
  rw [show (∑ j, F i j) = fun z ↦ ∑ j, F i j z from funext fun z ↦ Finset.sum_apply z _ _,
    fderiv_fun_sum (fun j _ ↦ ((hF i j).differentiable (by simp)).differentiableAt)]
  exact (sum_apply _ _ _).symm

private theorem graph_join_signedShift_weight_six :
    Integrable (fun z : Space ↦ (2 * J z) ^ (6 : ℕ)) highSignedShiftMeasure :=
  integrable_graph_join_signed_shiftSize_pow_six

/-- The exact physical metric square on a high displacement, in the same
weighted shift measure as the mixed signed fields. -/
theorem exists_graph_join_velocity_metric_square_slice
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j))
    (u : S) (hq : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude b false) 1) :
    let ν := highSignedShiftMeasure
    let q := graphJoinMetricSignedAmplitude b false
    let b₀ (i j : Fin 3) : ℂ := ↑(if i = j then (1 : ℝ) else 0)
    ∃ b₁ : Fin 3 → Fin 3 → S,
      (∀ i j y, b₀ i j + b₁ i j y = (b i j y : ℂ)) ∧
      ∀ x, U (positiveMetricDivergence b₀ b₁ u) x -
          weylFourierOp ν q (weylFourierOp ν q (U u)) x =
        positiveMetricFourierCorrection b₁ (U u) x -
          weylPairIntegral ν ν (weylSquareRemainderAmplitude q) (U u) x := by
  intro ν q b₀
  obtain ⟨b₁, a, hmatch, h₀, hρq, hconstant, hsquare⟩ :=
    exists_graph_join_velocity_metric_schwartz_data b hK hb hext hκ hell
  have hρ₀ (z : Space) : 0 ≤ graphJoinRadianLebesgueWeight z := by
    unfold graphJoinRadianLebesgueWeight angularFourierJacobian
    positivity [japaneseBracket_pos z]
  have hρm : Measurable graphJoinRadianLebesgueWeight :=
    ((((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const 12).inv).const_mul _)
  refine ⟨b₁, hmatch, fun x ↦ ?_⟩
  have he := fourier_positiveMetric_sub_weyl_square b₀ b₁ a
    (fun ξ ↦ (graphMetricExteriorRoot ((2 * Real.pi : ℝ)⁻¹ • ξ) : ℂ)) u x hq hρm hρ₀
    integrable_graphJoinRadianLebesgueWeight
    (graph_join_signedShift_measure_eq_radianLebesgue ▸ graph_join_signedShift_weight_six) h₀ hρq hconstant hsquare
  simpa only [← graph_join_signedShift_measure_eq_radianLebesgue, positiveMetricFourierCorrection_eq_slice] using he

private theorem graph_join_memLp_dirac_prod_slice
    {u : FT → ℂ} (hu : Measurable u) (t : ℝ) (ht : MemLp (fun x ↦ u (t, x)) 2 volume) :
    MemLp u 2 ((Measure.dirac t).prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
  rw [Measure.dirac_prod]
  have h := ht.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  exact (integrable_map_measure (hu.norm.pow_const 2).aestronglyMeasurable
    measurable_prodMk_left.aemeasurable).mpr h

/-- The normalized rapid reciprocal transfer on each slice, with no
upper-frequency truncation of the displacement. -/
theorem ae_graph_join_velocity_rapid_slice
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ t i j, ContDiff ℝ ∞ (b t i j))
    (hbm : ∀ i j, Measurable (fun w : FT ↦ b w.1 i j w.2))
    (hext : ∀ t i j y, y ∉ K → b t i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ t y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b t i j y * (ξ i * ξ j))
    (hp : ∀ t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b t) true) (-1))
    (hq : ∀ t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b t) false) 1)
    {u : FT → ℂ} (hum : Measurable u)
    (t : ℝ) (hu : MemLp (fun x ↦ u (t, x)) 2 volume) (H V : ℝ → ℝ) :
    let ν := highSignedShiftMeasure
    let p := graphJoinMetricSignedAmplitude (b t) true
    let q := graphJoinMetricSignedAmplitude (b t) false
    let X := weylFourierOp ν q (fun x ↦ u (t, x))
    (fun x : Space ↦ 2 * weylFourierOp ν (graphJoinRapidReciprocalAmplitude (b t) (H t) (V t)) X x -
      ((V t / H t ^ 2 : ℝ) : ℂ) * u (t, x)) =ᵐ[volume]
    fun x ↦ (V t : ℂ) • ((H t ^ 2)⁻¹ •
      weylPairIntegral ν ν (weylPairRemainderAmplitude p q) (fun y ↦ u (t, y)) x) := by
  intro ν p q X
  have h := ae_graph_join_rapid_reciprocal_transfer (τ := Measure.dirac t) b hK hb hbm hext hκ hell
    hp hq hum (graph_join_memLp_dirac_prod_slice hum t hu) H V
  rw [Measure.dirac_prod] at h
  exact (measurableEmbedding_prodMk_left t).ae_map_iff.mp h

private theorem graph_join_velocity_potential_split
    (H V : ℝ → ℝ) (W : CT → ℝ) (c : ℝ)
    (_hH : Continuous H) (_hV : Continuous V) (hW : Continuous W)
    {u : CT → ℂ} (hu : Continuous u) (huc : HasCompactSupport u)
    (t : ℝ) (x : Space) :
    let p := fun z : CT ↦ V z.1 / H z.1 ^ 2 + W z
    physicalCarrierAngularProfile (fun z ↦ (p z + c ^ 2) • u z) (t, x) =
      ((V t / H t ^ 2 : ℝ) : ℂ) * physicalCarrierAngularProfile u (t, x) +
        physicalCarrierAngularProfile (fun z ↦ (W z + c ^ 2) • u z) (t, x) := by
  intro p
  let a (t : ℝ) := V t / H t ^ 2
  let w (z : CT) := (W z + c ^ 2) • u z
  have hs : (fun z ↦ (p z + c ^ 2) • u z) = (fun z ↦ a z.1 • u z) + w := by
    funext z
    simp only [p, a, w, Pi.add_apply, ← add_smul, add_assoc]
  have hwa : Continuous w := (hW.add continuous_const).smul hu
  have hwc : HasCompactSupport w := by
    change HasCompactSupport ((fun z : CT ↦ W z + c ^ 2) • u)
    exact huc.smul_left
  have ht (r : ℝ) (y : Space) : scalarSpatialFourier (fun z : CT ↦ a z.1 • u z) (r, y) =
      a r • scalarSpatialFourier u (r, y) := by
    exact congrFun (spatial_fourier_time_smul a u) (r, y)
  have hsum : scalarSpatialFourier ((fun z : CT ↦ a z.1 • u z) + w) (t, (2 * Real.pi : ℝ)⁻¹ • x) =
      scalarSpatialFourier (fun z : CT ↦ a z.1 • u z) (t, (2 * Real.pi : ℝ)⁻¹ • x) +
        scalarSpatialFourier w (t, (2 * Real.pi : ℝ)⁻¹ • x) := by
    unfold scalarSpatialFourier
    change 𝓕 ((fun y : Space ↦ a t • u (scalarSliceMap t y)) + w ∘ scalarSliceMap t)
        ((2 * Real.pi : ℝ)⁻¹ • x) = _
    exact congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (((hu.comp (contDiff_scalarSliceMap t).continuous).const_smul (a t)).integrable_of_hasCompactSupport
        ((hasCompactSupport_scalarSlice u huc t).smul_left))
      ((hwa.comp (contDiff_scalarSliceMap t).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_scalarSlice w hwc t))) _
  rw [hs]
  simp only [physicalCarrierAngularProfile, adjointAngularProfile, Pi.smul_apply, Function.comp_apply]
  change _ = (a t : ℂ) * _ + _
  change Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) • scalarSpatialFourier
    ((fun z : CT ↦ a z.1 • u z) + w) (t, (2 * Real.pi : ℝ)⁻¹ • x) = _
  have hE : adjointAngularCoordinates.symm (t, x) = (t, (2 * Real.pi : ℝ)⁻¹ • x) := rfl
  rw [hE, hsum, ht, smul_add, smul_comm _ (a t), Complex.real_smul]

/-- The evaluated uncut velocity equation with the common shift density.
The residual is the original shifted physical operator, before cutoff. -/
theorem graph_join_velocity_uncut_common_row
    (B : Fin 3 → CT → ℝ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hBK : ∀ i t, HasCompactSupport (B i ∘ scalarSliceMap t))
    (b : Fin 3 → Fin 3 → CT → ℝ) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (V : CT → ℝ) (hV : Continuous V) (c t : ℝ) (x : Space)
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    let ν := highSignedShiftMeasure
    let d := graphJoinCommonDriftAmplitude B
    let v := scalarTransport B u
    let w t x := physicalCarrierAngularProfile v (t, x)
    physicalCarrierAngularProfile (scalarShiftedOperator B b V c u) (t, x) =
      weylFourierDrift ν d w t x + (2 * c) • w t x +
        physicalCarrierAngularProfile (scalarDivergenceOperator b u) (t, x) +
        physicalCarrierAngularProfile (fun z ↦ (V z + c ^ 2) • u z) (t, x) := by
  intro ν d v w
  have h := high_physical_angular_adjoint_residual
    (b₀ := fun _ _ ↦ 0) (b₁ := B) (fun _ ↦ contDiff_const) hB hBK hb hV hu huc c t x
  unfold weylFourierDrift
  rw [show weylFourierOp ν (d t) (w t) x = _ from weylFourierOp_graph_join_common_drift B t (w t) x]
  simpa only [weylFourierDrift, zero_add, w, v] using h

private theorem graph_join_integrable_velocity_slice
    {d : Space → Space → ℂ} (hd : WeylAmplitudeBounds d 1) (v : S)
    {H : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ₀ : ∀ t, |χ t| ≤ 1) (x : Space) :
    let ν := highSignedShiftMeasure
    Integrable (fun z ↦ d z (x - (1 / 2 : ℝ) • z) * v (x - z)) ν ∧
      Integrable (fun z ↦ d z (x - (1 / 2 : ℝ) • z) *
        ((carrierP χ H (x - z) : ℂ) * v (x - z))) ν := by
  intro ν
  have hC := nonneg_of_le_bracket (hd.norm_le 0 0) (norm_nonneg _)
  let C := SchwartzMap.seminorm ℝ 0 0 v
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (v.norm_le_seminorm ℝ 0)
  have hν : Integrable (fun z : Space ↦ (hd.C₀ * J x * C) * (2 * J z)) ν :=
    graph_join_integrable_const_shift_bracket _ (by positivity [japaneseBracket_pos x])
  have hd₀ : Measurable (fun z : Space ↦ d z (x - (1 / 2 : ℝ) • z)) :=
    hd.measurable.comp (measurable_id.prodMk (measurable_const.sub (measurable_id.fun_const_smul _)))
  have hv := v.continuous.measurable.comp ((measurable_const (a := x)).sub measurable_id)
  have hP : Continuous (fun z : Space ↦ (carrierP χ H (x - z) : ℂ)) :=
    Complex.continuous_ofReal.comp (hχ.comp ((lipschitzWith_japaneseBracket (E := Space)).continuous.const_mul H
      |>.comp (continuous_const.sub continuous_id)))
  have hdB (z : Space) : ‖d z (x - (1 / 2 : ℝ) • z)‖ ≤ hd.C₀ * ((2 * J z) * J x) := by
    have hq : ‖d z (x - (1 / 2 : ℝ) • z)‖ ≤ hd.C₀ * J (x - (1 / 2 : ℝ) • z) := by
      simpa only [Real.rpow_one] using hd.norm_le z (x - (1 / 2 : ℝ) • z)
    refine hq.trans ?_
    apply mul_le_mul_of_nonneg_left _ hC
    rw [sub_eq_add_neg, ← neg_smul]
    exact graph_join_shift_bracket_one x z (by norm_num)
  have hbase (z : Space) (W : ℂ) (hW : ‖W‖ ≤ C) :
      ‖d z (x - (1 / 2 : ℝ) • z) * W‖ ≤ (hd.C₀ * J x * C) * (2 * J z) := by
    rw [norm_mul]
    have hz : 0 ≤ hd.C₀ * ((2 * J z) * J x) := mul_nonneg hC (mul_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) (japaneseBracket_pos x).le)
    calc
      _ ≤ (hd.C₀ * ((2 * J z) * J x)) * C := mul_le_mul (hdB z) hW (norm_nonneg W) hz
      _ = _ := by ring
  refine ⟨hν.mono' (hd₀.mul hv).aestronglyMeasurable
    (.of_forall fun z ↦ hbase z _ (v.norm_le_seminorm ℝ _)),
    hν.mono' (hd₀.mul (hP.measurable.mul hv)).aestronglyMeasurable (.of_forall fun z ↦ hbase z _ ?_)⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₀ _)).trans (v.norm_le_seminorm ℝ _)

private theorem unitaryAngularFourier_surjective : Function.Surjective U := by
  intro f
  let e := (LinearEquiv.smulOfNeZero ℝ Space (2 * Real.pi)⁻¹
    (inv_ne_zero Real.two_pi_pos.ne')).toContinuousLinearEquiv
  let c := Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)
  have hc : c ≠ 0 := (Real.sqrt_pos.2 (by positivity [Real.two_pi_pos])).ne'
  let g := c⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f
  refine ⟨𝓕⁻ g, ?_⟩
  unfold unitaryAngularFourier
  change c • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 (𝓕⁻ g : S)) = f
  rw [FourierTransform.fourier_fourierInv_eq]
  ext z
  simp only [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    g, e.symm_apply_apply, smul_inv_smul₀ hc]

/-- The exact second signed input row on the physical compact test,
including the metric-cutoff commutator and both zero-order square errors. -/
theorem exists_ae_graph_join_velocity_evaluated_row
    (B : Fin 3 → CT → ℝ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hBK : ∀ i t, HasCompactSupport (B i ∘ scalarSliceMap t))
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (fun w : FT ↦ b w.1 i j w.2))
    (hext : ∀ t i j y, y ∉ K → b t i j y = if i = j then 1 else 0)
    (hsym : ∀ t i j y, b t j i y = b t i j y)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ t y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b t i j y * (ξ i * ξ j))
    (hp : ∀ t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b t) true) (-1))
    (hq : ∀ t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b t) false) 1)
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (V : ℝ → ℝ) (W : CT → ℝ) (hV : Continuous V) (hW : Continuous W)
    {k : ℝ} (hk : 0 < k) (δ c a : ℝ)
    (hd : WeylAmplitudeBounds (graphJoinCommonDriftAmplitude B a) 1) :
    let ν := highSignedShiftMeasure
    let χ := fun s ↦ Real.smoothTransition (s - 1)
    let H := carrierScale k δ
    let d := graphJoinCommonDriftAmplitude B
    let q t := graphJoinMetricSignedAmplitude (b t) false
    let p t := graphJoinMetricSignedAmplitude (b t) true
    let B₀ (i j : Fin 3) : ℂ := ↑(if i = j then (1 : ℝ) else 0)
    let m (i j : Fin 3) (z : CT) := b (levelPhysicalCoordinates z).1 i j (levelPhysicalCoordinates z).2
    let Vfull (z : CT) := V z.1 / H z.1 ^ 2 + W z
    let w (t : ℝ) (x : Space) := physicalCarrierAngularProfile u (t, x)
    let v (t : ℝ) (x : Space) := physicalCarrierAngularProfile (scalarTransport B u) (t, x)
    let U₁ (t : ℝ) (x : Space) := carrierP χ (H t) x • w t x
    let X (t : ℝ) := weylFourierOp ν (q t) (U₁ t)
    let Y (t : ℝ) (x : Space) := carrierP χ (H t) x • v t x
    let F (x : Space) := carrierP χ (H a) x •
      physicalCarrierAngularProfile (scalarShiftedOperator B m Vfull c u) (a, x)
    let G (x : Space) := carrierP χ (H a) x •
      physicalCarrierAngularProfile (fun z ↦ (W z + c ^ 2) • u z) (a, x)
    ∃ b₁ : Fin 3 → Fin 3 → S, (∀ i j y, B₀ i j + b₁ i j y = (b a i j y : ℂ)) ∧
      ∀ᵐ x ∂(volume : Measure Space), HasDerivAt (fun t ↦ Y t x)
        (-weylFourierOp ν (q a) (X a) x -
          2 * weylFourierOp ν (graphJoinRapidReciprocalAmplitude (b a) (H a) (V a)) (X a) x -
          Complex.I * weylFourierOp ν (d a) (Y a) x - (2 * (c : ℂ)) * Y a x +
          (weylPairIntegral ν ν (weylSquareRemainderAmplitude (q a)) (U₁ a) x -
            positiveMetricFourierCorrection b₁ (U₁ a) x) +
          (V a : ℂ) • ((H a ^ 2)⁻¹ •
            weylPairIntegral ν ν (weylPairRemainderAmplitude (p a) (q a)) (U₁ a) x) +
          F x - G x + positiveCutoffDrift ν (H a) δ χ (d a) (v a) x +
          ∑ i, ∑ j, lowCarrierCommutator volume (H a) χ
            (lowCarrierMetricAmplitude (b₁ i j) i j) (w a) x) a := by
  intro ν χ H d q p B₀ m Vfull w v U₁ X Y F G
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχb (s : ℝ) : χ s ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₀ (s : ℝ) (hs : s ≤ 1) : χ s = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  have hχ₁ (s : ℝ) (hs : 2 ≤ s) : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hs])
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hH : Continuous H := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hH₀ (t : ℝ) : 0 < H t := mul_pos hk (Real.exp_pos _)
  have hVp : Continuous Vfull :=
    ((hV.comp continuous_fst).div ((hH.comp continuous_fst).pow 2)
      (fun z ↦ pow_ne_zero _ (hH₀ z.1).ne')).add hW
  have hm (i j : Fin 3) : ContDiff ℝ ∞ (m i j) := (hb i j).comp levelPhysicalCoordinates.contDiff
  let us : S := (hasCompactSupport_scalarSlice u huc a).toSchwartzMap (hu.comp (contDiff_scalarSliceMap a))
  have hus (y : Space) : us y = u (scalarSliceMap a y) := rfl
  have hU (x : Space) : U us x = w a x := high_physical_compact_angular_profile hu huc a x
  obtain ⟨f, hf⟩ := exists_schwartz_positive_displacement_of_compact_test hu huc hχ hχb hχ₀ hχ₁ (H a) a
  obtain ⟨u₁, hu₁⟩ := unitaryAngularFourier_surjective f
  have hU₁ (x : Space) : U u₁ x = U₁ a x := by
    rw [hu₁, hf x, high_physical_compact_angular_profile hu huc a x]
    exact Complex.real_smul.symm
  have hX : X a = weylFourierOp ν (q a) (U u₁) := by unfold X; rw [funext hU₁]
  obtain ⟨b₁, hmatch, hsq⟩ := exists_graph_join_velocity_metric_square_slice (b a) hK
    (fun i j ↦ (hb i j).comp (contDiff_const.prodMk contDiff_id)) (hext a) hκ (hell a) u₁ (hq a)
  have hs (i j : Fin 3) : b₁ j i = b₁ i j := by
    ext y
    apply add_left_cancel (a := B₀ i j)
    rw [hmatch i j y, show B₀ i j = B₀ j i by simp [B₀, eq_comm], hmatch j i y, hsym a i j]
  have hDiv (x : Space) : U (positiveMetricDivergence B₀ b₁ us) x =
      physicalCarrierAngularProfile (scalarDivergenceOperator m u) (a, x) := by
    have h := graph_join_metric_divergence_slice m hm hu a B₀ b₁ hs
      (fun i j y ↦ hmatch i j y) us hus
    have ht := isTest_divergence hm (show IsTest u from ⟨hu, huc⟩)
    rw [← high_physical_compact_angular_profile ht.1 ht.2 a x]
    exact congrArg (fun g : S ↦ U g x) (by ext y; exact h y)
  have hU₁m : Measurable (fun p : FT ↦ U₁ p.1 p.2) := by
    have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : FT → Space))
    have hc := hχ.continuous.measurable.comp ((hH.measurable.comp measurable_fst).mul hJ)
    have hw := ((measurable_scalarSpatialFourier hu.continuous).comp adjointAngularCoordinates.symm.measurable).const_smul
      (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))
    exact hc.smul hw
  have hU₁₂ : MemLp (U₁ a) 2 volume := by rw [← funext hU₁]; exact (U u₁).memLp 2 (by norm_num) volume
  have hrapid := ae_graph_join_velocity_rapid_slice b hK
    (fun t i j ↦ (hb i j).comp (contDiff_const.prodMk contDiff_id))
    (fun i j ↦ (hb i j).continuous.measurable) hext hκ hell hp hq hU₁m a hU₁₂ H V
  have hv : IsTest (scalarTransport B u) := isTest_transport hB ⟨hu, huc⟩
  let Vₐ := compactPhysicalAngularFourierSlice hv.1 hv.2 a
  have hVₐ (x : Space) : Vₐ x = v a x := high_physical_compact_angular_profile hv.1 hv.2 a x
  refine ⟨b₁, hmatch, ?_⟩
  filter_upwards [hrapid] with x hx
  have hDv : DifferentiableAt ℝ (fun t ↦ v t x) a := by
    have h := hasDerivAt_compactPhysicalAngularFourierSlice hv.1 hv.2 a x
    exact (h.congr_of_eventuallyEq (.of_forall fun t ↦ (high_physical_compact_angular_profile hv.1 hv.2 t x).symm)).differentiableAt
  have hInt := graph_join_integrable_velocity_slice (H := H a) hd Vₐ hχ.continuous
    (fun s ↦ by rw [abs_of_nonneg (hχb s).1]; exact (hχb s).2) x
  have hInt₀ : Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) * v a (x - z)) ν := by
    simpa only [hVₐ] using hInt.1
  have hInt₁ : Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ (H a) (x - z) : ℂ) * v a (x - z))) ν := by
    simpa only [hVₐ] using hInt.2
  have hcut := positiveFrequencyState_velocity_drift (μ := ν) (ν := ν) (h := k) (δ := δ) (a := a)
    hχd d q w v x hDv hInt₀ hInt₁
  change weylFourierDrift ν d (fun t ↦ Y t) a x =
    (carrierP χ (H a) x : ℂ) * weylFourierDrift ν d v a x +
      positiveCutoffDrift ν (H a) δ χ (d a) (v a) x at hcut
  have hP := graph_join_velocity_potential_split H V W c hH hV hW hu.continuous huc a x
  have hr := graph_join_velocity_uncut_common_row B hB hBK m hm Vfull hVp c a x hu huc
  change physicalCarrierAngularProfile (scalarShiftedOperator B m Vfull c u) (a, x) =
    weylFourierDrift ν d v a x + (2 * c) • v a x +
      physicalCarrierAngularProfile (scalarDivergenceOperator m u) (a, x) + _ at hr
  rw [hP, ← hDiv] at hr
  have hM := fourier_positiveMetricDivergence_carrierP_sub B₀ b₁ (H a) χ us u₁
    (fun x ↦ by rw [hU₁, hU]; exact Complex.real_smul) x
  rw [show (U us : Space → ℂ) = w a from funext hU] at hM
  have hsq' := hsq x
  rw [← hX, funext hU₁] at hsq'
  have hdY := hasDerivAt_high_physical_projected_velocity hB hu huc hχd k δ a x
  have hdy : DifferentiableAt ℝ (fun t ↦ Y t x) a := hdY.differentiableAt
  apply hdy.hasDerivAt.congr_deriv
  have hdt : deriv (fun t ↦ Y t x) a = weylFourierDrift ν d Y a x -
      Complex.I * weylFourierOp ν (d a) (Y a) x := by rw [weylFourierDrift, add_sub_cancel_right]
  rw [hdt, hcut]
  change _ at hx
  simp only [F, G, Y, U₁, Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_inv, Complex.ofReal_pow] at hcut hM hr hx ⊢
  linear_combination -(carrierP χ (H a) x : ℂ) * hr - hM - hsq' + hx

/-- The metric square error is small on the actual moving high input
because its unweighted Fourier mass tends to zero. -/
theorem tendsto_graph_join_velocity_metric_square_error
    {q : ℕ → ℝ → Space → Space → ℂ}
    (b : ℕ → ℝ → Fin 3 → Fin 3 → S)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 1)
    {u : ℕ → FT → ℂ} (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 MFT)
    (hu₀ : Tendsto (fun n ↦ lpNorm (u n) 2 MFT) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ n, ∀ᵐ t ∂(volume : Measure ℝ), positiveMetricErrorConstant
      highSignedShiftMeasure (b n t) (hq n t) ≤ C) :
    let ν := highSignedShiftMeasure
    let R (n : ℕ) (z : FT) :=
      weylPairIntegral ν ν (weylSquareRemainderAmplitude (q n z.1)) (fun y ↦ u n (z.1, y)) z.2 -
        positiveMetricFourierCorrection (b n z.1) (fun y ↦ u n (z.1, y)) z.2
    (∀ n, Measurable (R n)) →
    (∀ n, MemLp (R n) 2 MFT) ∧ Tendsto (fun n ↦ lpNorm (R n) 2 MFT) atTop (𝓝 0) := by
  intro ν R hRm
  have hR (n : ℕ) : MemLp (R n) 2 MFT ∧ lpNorm (R n) 2 MFT ≤ C * lpNorm (u n) 2 MFT := by
    apply memLp_metric_remainder_of_slice_bound hC (hu n) (hRm n)
    filter_upwards [(memLp_slice_two_and_lpNorm_eq_of_prod (hum n) (hu n)).1, hM n] with t ht hC'
    have h := memLp_positive_metric_remainder_of_measurable (b n t) (hq n t)
      graph_join_signedShift_weight_six ((hum n).comp measurable_prodMk_left) ht
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hC' lpNorm_nonneg)⟩
  exact ⟨fun n ↦ (hR n).1, tendsto_lpNorm_metric_remainder_zero
    (.of_forall fun n ↦ (hR n).2) hu₀⟩

/-- The metric cutoff commutator needs only a bounded bracket norm of the
uncut physical test. This holds when the scale is at most one on its time support. -/
theorem memLp_graph_join_velocity_metric_cutoff
    {σ : Measure Space} [SFinite σ]
    {H χ : ℝ → ℝ} {L : ℝ≥0} {D b : ℝ}
    (hH₀ : ∀ t, 0 ≤ H t) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hχ : LipschitzWith L χ) (hplateau : ∀ t, b ≤ t → χ t = 1)
    {q : ℝ → Space → Space → ℂ}
    (hq : ∀ t, Measurable (Function.uncurry (q t)))
    (hqB : ∀ t z ξ, ‖q t z ξ‖ ≤ D * J ξ ^ (2 : ℕ))
    (hσ₅ : Integrable (fun z : Space ↦ J z ^ (5 : ℕ)) σ)
    {u : FT → ℂ} (hum : Measurable u)
    (hu : MemLp (fun p : FT ↦ J p.2 • u p) 2 MFT)
    (hH : ∀ᵐ t ∂(volume : Measure ℝ), H t ≤ 1 ∨ ∀ x, u (t, x) = 0) :
    let E (p : FT) := lowCarrierCommutator σ (H p.1) χ (q p.1) (fun y ↦ u (p.1, y)) p.2
    let C := D * 2 ^ (2 : ℕ) * ((L : ℝ) * (2 + b) * Real.sqrt 2) *
      (∫ z, J z ^ (4 : ℕ) ∂σ)
    Measurable E →
    MemLp E 2 MFT ∧ lpNorm E 2 MFT ≤ C * lpNorm (fun p : FT ↦ J p.2 • u p) 2 MFT := by
  intro E C hEm
  have hI : (0 : ℝ) ≤ ∫ z : Space, J z ^ (4 : ℕ) ∂σ :=
    integral_nonneg fun z ↦ pow_nonneg (japaneseBracket_pos z).le _
  have hC : 0 ≤ C := by unfold C; positivity
  have hUm : Measurable (fun p : FT ↦ J p.2 • u p) :=
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd).smul hum
  have hs := (memLp_slice_two_and_lpNorm_eq_of_prod hUm hu).1
  apply memLp_metric_remainder_of_slice_bound hC hu hEm
  filter_upwards [hs, hH] with t ht htime
  rcases htime with h₁ | hzero
  · let v (x : Space) := u (t, x)
    have he := (memLp_lowCarrierCommutator_metric (σ := σ) (q := q t) (v := v)
      (H := H t) (χ := fun x ↦ 1 - χ x) (hH₀ t) h₁ hb hD (low_lipschitz_complement hχ)
      (fun x hx ↦ by rw [hplateau x hx, sub_self]) (hq t) (hum.comp measurable_prodMk_left)
      (hqB t) hσ₅ ht).1
    have hn : (fun x ↦ E (t, x)) =
        -(lowCarrierCommutator σ (H t) (fun x ↦ 1 - χ x) (q t) v) := by
      funext x
      exact lowCarrierCommutator_eq_neg_complement σ (H t) χ (q t) v x
    rw [hn, lpNorm_neg]
    exact ⟨he.1.neg, he.2⟩
  · have hz : (fun x ↦ E (t, x)) = 0 := by
      funext x
      simp only [E, lowCarrierCommutator, highCutoffCommutatorKernel, hzero, mul_zero, integral_zero, Pi.zero_apply]
    rw [hz, lpNorm_zero]
    exact ⟨MemLp.zero, mul_nonneg hC lpNorm_nonneg⟩

/-- Twelve spatial jets of the physical metric perturbations give uniform
radian Fourier decay. Two of those powers are used by the metric divergence
correction. -/
theorem exists_graph_join_velocity_metric_fourier_decay
    {I : Type*} (b : I → Fin 3 → Fin 3 → Space → ℝ)
    (b₁ : I → Fin 3 → Fin 3 → S) {K : Set Space} (hK : IsCompact K)
    (hmatch : ∀ a i j y, b₁ a i j y = ((b a i j y - (if i = j then 1 else 0) : ℝ) : ℂ))
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hext : ∀ a i j y, y ∉ K → b a i j y = if i = j then 1 else 0)
    {D : ℝ} (hD : 0 ≤ D)
    (hjb : ∀ a i j n, n ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ a i j, ∀ᵐ z ∂(volume : Measure Space),
      ‖U (b₁ a i j) z‖ ≤ C * (J z ^ (12 : ℕ))⁻¹ := by
  obtain ⟨A, hA, hFourier⟩ := exists_norm_highSignedShiftAmplitude_le_of_spatial_jets hK
  let c := Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨c * (A * (D + 1)), by positivity, fun a i j ↦ ?_⟩
  let f (y _ : Space) := (b₁ a i j) y
  have hF (ξ : Space) : ContDiff ℝ 12 (fun y ↦ f y ξ) ∧
      tsupport (fun y ↦ f y ξ) ⊆ K ∧ ∀ n ≤ 12, ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ f x ξ) y‖ ≤ (D + 1) * J ξ ^ (0 : ℕ) := by
    refine ⟨(b₁ a i j).smooth _, ?_, ?_⟩
    · exact closure_minimal (fun {y} hy ↦ by
        by_contra hn
        exact hy (show f y ξ = 0 by simp only [f, hmatch, hext a i j y hn, sub_self, Complex.ofReal_zero]))
        hK.isClosed
    · intro n hn y
      have h := hjb a i j n hn y
      let p : ℝ := if i = j then 1 else 0
      have hψ : (fun x ↦ f x ξ) = Complex.ofRealLI ∘ (fun x ↦ b a i j x - p) := funext (hmatch a i j)
      have hx : ContDiff ℝ ∞ (fun x ↦ b a i j x - p) := (hb a i j).sub contDiff_const
      rw [hψ, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hx.contDiffAt (by simp), pow_zero, mul_one]
      by_cases hn₀ : n = 0
      · rw [hn₀, norm_iteratedFDeriv_zero] at h ⊢
        apply (norm_sub_le _ _).trans (add_le_add h ?_)
        unfold p
        split <;> norm_num
      · have hconst : ContDiffAt ℝ n (fun _ : Space ↦ p) y := contDiffAt_const
        change ‖iteratedFDeriv ℝ n (b a i j - fun _ ↦ p) y‖ ≤ _
        rw [iteratedFDeriv_sub_apply ((hb a i j).contDiffAt.of_le (by simp)) hconst,
          iteratedFDeriv_const_of_ne hn₀, Pi.zero_apply, sub_zero]
        exact h.trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [(volume : Measure Space).ae_ne (0 : Space)] with z hz
  have h := hFourier (f := f) (e := 0) (C := D + 1) 0 (by positivity) hF
    (fun ξ ↦ by simp only [Pi.zero_apply, norm_zero, pow_zero, mul_one]; positivity) z 0
  rw [unitaryAngularFourier_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  have he : ‖angularFourier (b₁ a i j) z‖ ≤ A * (D + 1) * (J z ^ (12 : ℕ))⁻¹ := by
    have hpos := pow_pos (japaneseBracket_pos z) 12
    rw [highSignedShiftAmplitude, signedAtomShiftAmplitude, ite_eq_right hz, norm_smul,
      Real.norm_of_nonneg hpos.le, pow_zero, mul_one] at h
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact h
  exact (mul_le_mul_of_nonneg_left he hc).trans_eq (by ring)

private theorem graph_join_inv_bracket_pow_integrable {n : ℕ} (hn : 4 ≤ n) :
    Integrable (fun z : Space ↦ (J z ^ n)⁻¹) (volume : Measure Space) := by
  refine integrable_japaneseBracket_neg_four.mono'
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const n).inv.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _)), zpow_neg]
  exact inv_anti₀ (pow_pos (japaneseBracket_pos z) _) (pow_le_pow_right₀ (one_le_japaneseBracket z) hn)

private theorem graph_join_velocity_metric_fourier_bound_everywhere
    (b : S) {C : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure Space), ‖U b z‖ ≤ C * (J z ^ (12 : ℕ))⁻¹)
    (z : Space) : ‖U b z‖ ≤ C * (J z ^ (12 : ℕ))⁻¹ := by
  let O := {z : Space | C * (J z ^ (12 : ℕ))⁻¹ < ‖U b z‖}
  have hO : IsOpen O := isOpen_lt
    (continuous_const.mul (((lipschitzWith_japaneseBracket (E := Space)).continuous.pow 12).inv₀
      (fun z ↦ pow_ne_zero _ (japaneseBracket_pos z).ne'))) (U b).continuous.norm
  have hz : (volume : Measure Space) O = 0 := by
    simpa only [ae_iff, not_le] using h
  have he := hO.eq_empty_of_measure_zero hz
  have hh : z ∉ O := he ▸ Set.notMem_empty z
  exact not_lt.mp hh

private theorem measurable_graph_join_lowCarrierMetricAmplitude
    (β : FT → ℂ) (i j : Fin 3) (hb : Measurable β) (c : ℂ) :
    Measurable (fun w : ℝ × Space × Space ↦ c *
      (((w.2.2 i : ℂ) * (w.2.2 j : ℂ)) - (1 / 4 : ℂ) * (w.2.1 i : ℂ) * (w.2.1 j : ℂ)) *
      β (w.1, w.2.1)) := by
  let P := ℝ × Space × Space
  have hcom (r : Fin 3) : Measurable (fun z : Space ↦ (z r : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) r).continuous.measurable
  have hξ (k : Fin 3) : Measurable (fun w : P ↦ (w.2.2 k : ℂ)) :=
    (hcom k).comp measurable_snd.snd
  have hz (k : Fin 3) : Measurable (fun w : P ↦ (w.2.1 k : ℂ)) :=
    (hcom k).comp measurable_snd.fst
  have hi : Measurable (fun w : P ↦ β (w.1, w.2.1)) :=
    hb.comp (measurable_fst.prodMk measurable_snd.fst)
  have hm₁ : Measurable (fun w : P ↦ (w.2.2 i : ℂ) * (w.2.2 j : ℂ)) := (hξ i).mul (hξ j)
  have hm₂ : Measurable (fun w : P ↦ (1 / 4 : ℂ) * (w.2.1 i : ℂ) * (w.2.1 j : ℂ)) :=
    ((hz i).const_mul (1 / 4 : ℂ)).mul (hz j)
  exact ((hm₁.sub hm₂).const_mul c).mul hi

private theorem measurable_graph_join_lowCarrierCommutator
    {H χ : ℝ → ℝ} (hHm : Measurable H) (hχ : Measurable χ)
    {q : ℝ → Space → Space → ℂ}
    (hqm : Measurable (fun w : ℝ × Space × Space ↦ q w.1 w.2.1 w.2.2))
    {u : FT → ℂ} (hum : Measurable u) :
    Measurable (fun p : FT ↦ lowCarrierCommutator volume (H p.1) χ (q p.1)
      (fun y ↦ u (p.1, y)) p.2) := by
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  let Z := FT × Space
  have ht : Measurable (fun p : Z ↦ H p.1.1) := hHm.comp measurable_fst.fst
  have hx : Measurable (fun p : Z ↦ p.1.2 - p.2) := measurable_fst.snd.sub measurable_snd
  have hη : Measurable (fun p : Z ↦ (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • p.2)) := by fun_prop
  have hχx := hχ.comp (ht.mul (hJ.comp hx))
  have hχy := hχ.comp (ht.mul (hJ.comp measurable_fst.snd))
  change Measurable (fun p : FT ↦ ∫ z, highCutoffCommutatorKernel (H p.1) χ (fun _ ↦ 1)
    (q p.1) (fun y ↦ u (p.1, y)) p.2 z)
  simp only [highCutoffCommutatorKernel, carrierP, Complex.ofReal_one, one_mul]
  exact (((hqm.comp hη).mul (hχx.sub hχy).complex_ofReal).mul
    (hum.comp (measurable_fst.fst.prodMk hx))).stronglyMeasurable.integral_prod_right'.measurable

private theorem norm_graph_join_weighted_metric_amplitude
    (b : S) (i j : Fin 3) {D : ℝ} (_hD : 0 ≤ D) (z ξ : Space)
    (hbD : ‖U b z‖ ≤ D * (J z ^ (12 : ℕ))⁻¹) :
    let A := 2 * Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) * D
    ‖lowCarrierMetricAmplitude b i j z ξ‖ ≤ (A * (J z ^ (10 : ℕ))⁻¹) * J ξ ^ (2 : ℕ) := by
  intro A
  have hJ₂ : 1 + (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ 2 * J z ^ (2 : ℕ) := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg ‖z‖]
  refine (norm_lowCarrierMetricAmplitude_le b i j z ξ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hJ₂ (Real.sqrt_nonneg _)) hbD (norm_nonneg _)
    (by positivity [japaneseBracket_pos z])).trans_eq ?_
  unfold A
  field_simp [(japaneseBracket_pos z).ne']

/-- The physical metric cutoff commutator for one entry has a uniform
spacetime bound from its actual Fourier decay and the uncut bracket norm. -/
theorem memLp_graph_join_velocity_physical_metric_cutoff
    (b : ℝ → S) (i j : Fin 3)
    {H χ : ℝ → ℝ} {L : ℝ≥0} {D B : ℝ}
    (hHm : Measurable H) (hH₀ : ∀ t, 0 ≤ H t) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hχ : LipschitzWith L χ) (hplateau : ∀ t, B ≤ t → χ t = 1)
    (hb : Measurable (fun w : FT ↦ U (b w.1) w.2))
    (hbD : ∀ t, ∀ᵐ z ∂(volume : Measure Space), ‖U (b t) z‖ ≤ D * (J z ^ (12 : ℕ))⁻¹)
    {u : FT → ℂ} (hum : Measurable u)
    (hu : MemLp (fun p : FT ↦ J p.2 • u p) 2 MFT)
    (hH : ∀ᵐ t ∂(volume : Measure ℝ), H t ≤ 1 ∨ ∀ x, u (t, x) = 0) :
    let C := (L : ℝ) * (2 + B) * Real.sqrt 2
    let A := 2 * Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) * D
    let E (p : FT) := lowCarrierCommutator volume (H p.1) χ (lowCarrierMetricAmplitude (b p.1) i j)
      (fun y ↦ u (p.1, y)) p.2
    Measurable E ∧ MemLp E 2 MFT ∧ lpNorm E 2 MFT ≤
      (∫ z : Space, (4 * C * A) * (J z ^ (6 : ℕ))⁻¹) *
        lpNorm (fun p : FT ↦ J p.2 • u p) 2 MFT := by
  intro C A E
  let Jm (p : FT) := J p.2
  let ψ (t : ℝ) := 1 - χ t
  let q (t : ℝ) := lowCarrierMetricAmplitude (b t) i j
  have hψ := low_lipschitz_complement hχ
  have hC : 0 ≤ C := by unfold C; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) :=
    measurable_graph_join_lowCarrierMetricAmplitude (fun w ↦ U (b w.1) w.2) i j hb _
  have hEm : Measurable E := measurable_graph_join_lowCarrierCommutator (q := q) hHm hχ.continuous.measurable hqm hum
  have hqB (t : ℝ) (z ξ : Space) : ‖q t z ξ‖ ≤ (A * (J z ^ (10 : ℕ))⁻¹) * J ξ ^ (2 : ℕ) :=
    norm_graph_join_weighted_metric_amplitude (b t) i j hD z ξ
      (graph_join_velocity_metric_fourier_bound_everywhere (b t) (hbD t) z)
  let weight (z : Space) := (4 * C * A) * (J z ^ (6 : ℕ))⁻¹
  have hwm : Measurable weight := ((hJ.pow_const 6).inv).const_mul _
  have hwi : Integrable weight volume := (graph_join_inv_bracket_pow_integrable (by decide : 4 ≤ 6)).const_mul _
  have hw₀ (z : Space) : 0 ≤ weight z := by unfold weight; positivity [japaneseBracket_pos z]
  have hUm : Measurable (fun p : FT ↦ Jm p • u p) := (hJ.comp measurable_snd).smul hum
  refine ⟨hEm, memLp_metric_remainder_of_slice_bound
    (integral_nonneg hw₀) hu hEm ?_⟩
  filter_upwards [(memLp_slice_two_and_lpNorm_eq_of_prod hUm hu).1, hH] with t ht htime
  rcases htime with hsmall | hzero
  · let v (x : Space) := u (t, x)
    let F (x z : Space) := highCutoffCommutatorKernel (H t) ψ (fun _ ↦ 1) (q t) v x z
    let g (x : Space) := J x • v x
    have hqmt : Measurable (Function.uncurry (q t)) := hqm.comp (measurable_const.prodMk measurable_id)
    have hvm : Measurable v := hum.comp measurable_prodMk_left
    have hFm : Measurable (Function.uncurry F) := measurable_lowCarrierKernel hψ.continuous.measurable hqmt hvm
    have hdom (x z : Space) : ‖F x z‖ ≤ weight z * ‖g (x - z)‖ := by
      have hbound := lowCarrier_weighted_kernel_le (n := 1) (m := 2)
        (A := A * (J z ^ (10 : ℕ))⁻¹) (q := fun _ ↦ q t z) (v := v)
        (w := fun _ ↦ 1) (e := fun _ ↦ 1) (by positivity [japaneseBracket_pos z])
        (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (fun _ ↦ hqB t z)
        (fun y r ↦ by simpa only [one_mul, mul_one, C] using
          (low_carrier_increment_weighted_le (hH₀ t) hsmall hB hψ
            (fun s h ↦ by rw [hplateau s h, sub_self]) y r).1) x z
      simp only [one_smul, pow_one, mul_one] at hbound
      refine hbound.trans_eq ?_
      unfold weight
      field_simp [(japaneseBracket_pos (E := Space) z).ne']
      ring
    obtain ⟨_, hF, hFn⟩ := memLp_integral_of_norm_le_parametric_shift (s := id)
      measurable_id hFm hwm hwi hw₀ (hJ.smul hvm) ht hdom
    have he : (fun x ↦ E (t, x)) = -(fun x ↦ ∫ z, F x z) := by
      funext x
      exact lowCarrierCommutator_eq_neg_complement volume (H t) χ (q t) v x
    rw [he, lpNorm_neg]
    exact ⟨hF.neg, hFn⟩
  · have hz : (fun x ↦ E (t, x)) = 0 := by
      funext x
      simp only [E, lowCarrierCommutator, highCutoffCommutatorKernel, hzero, mul_zero, integral_zero, Pi.zero_apply]
    rw [hz, lpNorm_zero]
    exact ⟨MemLp.zero, mul_nonneg (integral_nonneg hw₀) lpNorm_nonneg⟩

/-- The raw reciprocal generator acting on the metric displacement is in the
order-minus-one velocity space. The moving cutoff absorbs both inverse
powers of the scale on the original carrier. -/
theorem memLp_graph_join_weak_rapid_velocity
    {H V : ℝ → ℝ} (hHm : Measurable H) (hVm : Measurable V) (hH : ∀ t, 0 < H t)
    {C : ℝ} (hCV : ∀ t, |V t| ≤ C)
    {U₁ Frapid R : FT → ℂ}
    (hUm : Measurable U₁) (hU₂ : MemLp (fun z : FT ↦ J z.2 • U₁ z) 2 MFT)
    (hU₀ : ∀ z : FT, H z.1 * J z.2 ≤ 1 → U₁ z = 0)
    (hR : MemLp R 2 MFT)
    (he : (fun z : FT ↦ Frapid z - ((V z.1 / H z.1 ^ 2 : ℝ) : ℂ) * U₁ z) =ᵐ[MFT] R) :
    MemLp (fun z : FT ↦ (J z.2)⁻¹ • Frapid z) 2 MFT := by
  let u (z : FT) : ℂ := ((J z.2)⁻¹ * (V z.1 / H z.1 ^ 2) : ℝ) • U₁ z
  have hJm : Measurable (fun z : FT ↦ J z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hum : Measurable u :=
    (hJm.inv.mul ((hVm.div (hHm.pow_const 2)).comp measurable_fst)).smul hUm
  have hC : 0 ≤ C := (abs_nonneg _).trans (hCV 0)
  have huB (z : FT) : ‖u z‖ ≤ ‖C • (J z.2 • U₁ z)‖ := by
    have hJ := japaneseBracket_pos z.2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hC, norm_smul, Real.norm_of_nonneg hJ.le]
    by_cases hz : H z.1 * J z.2 ≤ 1
    · simp only [hU₀ z hz, norm_zero, mul_zero, le_refl]
    · have he : (H z.1 ^ 2)⁻¹ ≤ J z.2 ^ 2 := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (hH z.1).le)
          ((inv_le_iff_one_le_mul₀ (hH z.1)).2 (by
            simpa only [mul_comm (H z.1)] using (not_le.mp hz).le)) _
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le),
        Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (H z.1))]
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (U₁ z))
      rw [div_eq_mul_inv]
      calc
        _ ≤ (J z.2)⁻¹ * (C * J z.2 ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hCV _) he (inv_nonneg.mpr (sq_nonneg _)) hC)
            (inv_nonneg.mpr hJ.le)
        _ = C * J z.2 := by field_simp [hJ.ne']
  have hu := (hU₂.const_smul C).mono hum.aestronglyMeasurable (.of_forall huB)
  have hRw := memLp_high_physical_weight hR
  refine (hu.add hRw).ae_eq ?_
  filter_upwards [he] with z hz
  change Frapid z - ((V z.1 / H z.1 ^ 2 : ℝ) : ℂ) * U₁ z = R z at hz
  simp only [u, Pi.add_apply, Complex.real_smul, Complex.ofReal_mul]
  linear_combination -(↑((J z.2)⁻¹) : ℂ) * hz

/-- The inverse-square contribution is a vanishing uncut midpoint pairing
whenever the logarithmic band test provides its inverse-square envelope. -/
theorem tendsto_graph_join_principal_rapid_of_synthesis
    {q p : ℕ → ℝ → Space → Space → ℂ} {B : ℕ → ℝ → Space → Space → ℂ}
    (hqm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ q n w.1 w.2.1 w.2.2))
    (hpm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ p n w.1 w.2.1 w.2.2))
    (hBm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦ B n w.1 w.2.1 w.2.2))
    (hc : ∀ n, ∃ C : ℝ, ∀ t (z : Space × Space) ξ, ‖q n t z.1 ξ * p n t z.2 ξ‖ ≤ C)
    {W : Space → ℝ} (hW : Integrable W radianShiftMeasure) (hW₀ : ∀ z, 0 ≤ W z)
    {ε : ℕ → ℝ} (hε₀ : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hB : ∀ᶠ n in atTop, ∀ t z ξ, ‖B n t z ξ‖ ≤ ε n * W z)
    (hSynth : ∀ n t y x, weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
      (fun z ξ ↦ q n t z.1 ξ * p n t z.2 ξ) y x = weylShiftSymbol radianShiftMeasure (B n t) y x)
    {u v : ℕ → FT → ℂ}
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : ∀ n, MemLp (u n) 2 MFT) (hv : ∀ n, MemLp (v n) 2 MFT)
    {C D : ℝ} (huB : ∀ n, lpNorm (u n) 2 MFT ≤ C) (hvB : ∀ n, lpNorm (v n) 2 MFT ≤ D) :
    let ν := highSignedShiftMeasure
    let P (n : ℕ) := highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t z ξ ↦ q n t z.1 ξ * p n t z.2 ξ) (u n) (v n)
    (∀ n, Integrable (P n) ((ν.prod ν).prod MFT)) ∧
      Tendsto (fun n ↦ ∫ w, P n w ∂((ν.prod ν).prod MFT)) atTop (𝓝 0) := by
  intro ν P
  have hAm (n : ℕ) : Measurable (fun w : ℝ × (Space × Space) × Space ↦ q n w.1 w.2.1.1 w.2.2 *
      p n w.1 w.2.1.2 w.2.2) :=
    ((hqm n).comp (show Measurable (fun w : ℝ × (Space × Space) × Space ↦
      (w.1, w.2.1.1, w.2.2)) by fun_prop)).mul
      ((hpm n).comp (show Measurable (fun w : ℝ × (Space × Space) × Space ↦
        (w.1, w.2.1.2, w.2.2)) by fun_prop))
  have hP (n : ℕ) : Integrable (P n) ((ν.prod ν).prod MFT) :=
    integrable_high_separated_shift_kernel (measurable_fst.add measurable_snd) (hAm n) (integrable_const _)
      (hc n).choose_spec (hum n) (hvm n) (hu n) (hv n)
  refine ⟨hP, ?_⟩
  have hsmall := tendsto_integral_high_physical_midpoint_small (s := id) measurable_id hBm hW hW₀ hε₀ hε hB
    hum hvm hu hv huB hvB
  refine hsmall.congr' ?_
  filter_upwards [hB] with n hn
  exact (integral_high_physical_principal_synthesis (hAm n) (hBm n) measurable_const
    (integrable_const _) (hW.const_mul (ε n)) (hc n).choose_spec hn (hSynth n) (hum n) (hvm n) (hu n) (hv n)).symm

/-- At each finite scale, the ordered current terms are absolutely integrable
as soon as the generator has order one on the compact time support of the
order-minus-one test. Constants in this assertion may depend on the scale. -/
theorem integrable_graph_join_signed_ordered_test
    {q G : ℝ → Space → Space → ℂ}
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hGm : Measurable (fun p : ℝ × Space × Space ↦ G p.1 p.2.1 p.2.2))
    {s : Set ℝ} (hs : MeasurableSet s) (hqs : ∀ t ∉ s, q t = 0)
    {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hq : ∀ t z ξ, ‖q t z ξ‖ ≤ D * (J ξ)⁻¹)
    (hG : ∀ t ∈ s, ∀ z ξ, ‖G t z ξ‖ ≤ C * J ξ)
    {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    let ν := highSignedShiftMeasure
    let act (F : ℝ → Space → Space → ℂ) (w : FT → ℂ) (p : FT) :=
      weylFourierOp ν (F p.1) (fun x ↦ w (p.1, x)) p.2
    let O (r : Bool) := highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t z x ↦ if r then weylComposeAmplitude (G t) (q t) z.2 z.1 x
        else weylComposeAmplitude (q t) (G t) z.1 z.2 x) u v
    Integrable (highPhysicalMidpointKernel id q (act G u) v) (ν.prod MFT) ∧
    Integrable (highPhysicalMidpointKernel id q u (act G v)) (ν.prod MFT) ∧
    Integrable (highPhysicalMidpointKernel id G (act q u) v) (ν.prod MFT) ∧
    Integrable (O false) ((ν.prod ν).prod MFT) ∧ Integrable (O true) ((ν.prod ν).prod MFT) := by
  classical
  intro ν act O
  let Gₛ (t : ℝ) (z ξ : Space) := if t ∈ s then G t z ξ else 0
  have hGₛm : Measurable (fun p : ℝ × Space × Space ↦ Gₛ p.1 p.2.1 p.2.2) :=
    hGm.indicator (measurable_fst hs)
  have hGₛ (t : ℝ) (z ξ : Space) : ‖Gₛ t z ξ‖ ≤ C * J ξ := by
    by_cases ht : t ∈ s
    · simpa only [Gₛ, ite_eq_left ht] using hG t ht z ξ
    · simp only [Gₛ, ite_eq_right ht, norm_zero]
      positivity [japaneseBracket_pos ξ]
  have hC₂ : Integrable (fun z : Space ↦ C * (2 * J z) ^ (2 : ℕ)) ν := by
    refine (graph_join_signedShift_weight_six.const_mul C).mono'
      (((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2).pow_const 2
        |>.const_mul C |>.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity [japaneseBracket_pos z])]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide)) hC
  have hq₁ := graph_join_integrable_const_shift_bracket D hD
  have hactm {F : ℝ → Space → Space → ℂ} {w : FT → ℂ}
      (hFm : Measurable (fun p : ℝ × Space × Space ↦ F p.1 p.2.1 p.2.2))
      (hwm : Measurable w) : Measurable (act F w) :=
    measurable_positive_joint_weyl hFm hwm
  have hi₁ := integrable_high_physical_midpoint_one_rate hqm hq hq₁ (hactm hGₛm hum) hvm true
    (memLp_high_physical_order_one hGₛm (.of_forall fun t ↦ .of_forall (hGₛ t)) hC₂ hum hu).1
    (by simpa only [ite_true, one_smul] using hv)
  have hi₂ := integrable_high_physical_midpoint_one_rate hqm hq hq₁ hum (hactm hGₛm hvm) false
    (by simpa only [Bool.false_eq_true, ite_false, one_smul] using hu)
    (memLp_high_physical_order_one hGₛm (.of_forall fun t ↦ .of_forall (hGₛ t)) hC₂ hvm hv).1
  have hqu : MemLp (fun p : FT ↦ J p.2 • act q u p) 2 MFT := by
    have he : spatialFourierWeight (0 - (-1)) (timeWeylShiftIntegral ν (fun p : ℝ × Space × Space ↦
        q p.1 p.2.1 p.2.2) u) = fun p : FT ↦ J p.2 • act q u p := by
      funext p
      simp only [zero_sub, neg_neg, spatialFourierWeight, Real.rpow_one]
      rfl
    rw [← he]
    refine (memLp_timeWeylShiftIntegral (ν := ν) 0 (-1) hqm hum
      (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_neg_one] using hq t z ξ) ?_
      (le_max_left (0 : ℝ) _) (le_max_right (0 : ℝ) _) (by simpa only [spatialFourierWeight_zero] using hu)).1
    refine (graph_join_signedShift_weight_six.const_mul D).mono'
      (((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2).pow_const _
        |>.const_mul D |>.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    norm_num [Real.rpow_two, Real.norm_of_nonneg (by positivity [japaneseBracket_pos z] :
        0 ≤ D * (2 * J z) ^ (2 : ℕ))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide)) hD
  have hGq : Integrable (highPhysicalMidpointKernel id Gₛ (act q u) v) (ν.prod MFT) := by
    let F (t : ℝ) (z x : Space) := ((J (x - (1 / 2 : ℝ) • z))⁻¹ : ℝ) • Gₛ t z x
    have hFm : Measurable (fun p : ℝ × Space × Space ↦ F p.1 p.2.1 p.2.2) := by
      change Measurable (fun p : ℝ × Space × Space ↦
        (J (p.2.2 - (1 / 2 : ℝ) • p.2.1))⁻¹ • Gₛ p.1 p.2.1 p.2.2)
      refine (Measurable.inv (f := fun p : ℝ × Space × Space ↦ J (p.2.2 - (1 / 2 : ℝ) • p.2.1)) ?_).smul hGₛm
      exact (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp (by fun_prop)
    have hF (t : ℝ) (z x : Space) : ‖F t z x‖ ≤ C * (2 * J z) := by
      have h := graph_join_shift_bracket_one (x - (1 / 2 : ℝ) • z) z (s := 1 / 2) (by norm_num)
      rw [sub_add_cancel] at h
      change J x ≤ (2 * J z) * J (x - (1 / 2 : ℝ) • z) at h
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos _).le)]
      exact (mul_le_mul_of_nonneg_left ((hGₛ t z x).trans (mul_le_mul_of_nonneg_left h hC))
        (inv_nonneg.mpr (japaneseBracket_pos _).le)).trans_eq (by field_simp [(japaneseBracket_pos _).ne'])
    refine (integrable_high_separated_shift_kernel measurable_id hFm
      (graph_join_integrable_const_shift_bracket C hC) hF
      (show Measurable (fun p : FT ↦ J p.2 • act q u p) from
        ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd).smul
          (hactm hqm hum)) hvm hqu hv).congr (.of_forall fun p ↦ ?_)
    have hp : p.2.2 - (1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.1 = p.2.2 - p.1 := by module
    simp only [F, highPhysicalMidpointKernel, id_eq, hp, Complex.real_smul, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr (japaneseBracket_pos _).ne']
  refine ⟨hi₁.congr (.of_forall fun p ↦ ?_), hi₂.congr (.of_forall fun p ↦ ?_),
    hGq.congr (.of_forall fun p ↦ ?_), ?_⟩
  · by_cases ht : p.2.1 ∈ s
    · simp only [highPhysicalMidpointKernel, id_eq, act, Gₛ, ite_eq_left ht]
    · simp only [highPhysicalMidpointKernel, id_eq, hqs _ ht, Pi.zero_apply, zero_mul]
  · by_cases ht : p.2.1 ∈ s
    · simp only [highPhysicalMidpointKernel, id_eq, act, Gₛ, ite_eq_left ht]
    · simp only [highPhysicalMidpointKernel, id_eq, hqs _ ht, Pi.zero_apply, zero_mul]
  · by_cases ht : p.2.1 ∈ s
    · simp only [highPhysicalMidpointKernel, id_eq, Gₛ, ite_eq_left ht]
    · have hzero : ∀ x, act q u (p.2.1, x) = 0 := by
        intro x
        simp only [act, hqs _ ht, weylFourierOp, Pi.zero_apply, zero_mul, integral_zero]
      simp only [highPhysicalMidpointKernel, id_eq, hzero, mul_zero, zero_mul]
  suffices h : ∀ r, Integrable (O r) ((ν.prod ν).prod MFT) from ⟨h false, h true⟩
  intro r
  let F (t : ℝ) (z : Space × Space) (x : Space) := if r then
    weylComposeAmplitude (G t) (q t) z.2 z.1 x else weylComposeAmplitude (q t) (G t) z.1 z.2 x
  have hFm : Measurable (fun p : ℝ × (Space × Space) × Space ↦ F p.1 p.2.1 p.2.2) := by
    cases r <;> simp only [F, Bool.false_eq_true, ite_false, ite_true, weylComposeAmplitude]
    · exact (hqm.comp (show Measurable (fun p : ℝ × (Space × Space) × Space ↦
        (p.1, p.2.1.1, p.2.2 + (1 / 2 : ℝ) • p.2.1.2)) by fun_prop)).mul
        (hGm.comp (show Measurable (fun p : ℝ × (Space × Space) × Space ↦
          (p.1, p.2.1.2, p.2.2 - (1 / 2 : ℝ) • p.2.1.1)) by fun_prop))
    · exact (hGm.comp (show Measurable (fun p : ℝ × (Space × Space) × Space ↦
        (p.1, p.2.1.2, p.2.2 + (1 / 2 : ℝ) • p.2.1.1)) by fun_prop)).mul
        (hqm.comp (show Measurable (fun p : ℝ × (Space × Space) × Space ↦
          (p.1, p.2.1.1, p.2.2 - (1 / 2 : ℝ) • p.2.1.2)) by fun_prop))
  have hF (t : ℝ) (z : Space × Space) (x : Space) :
      ‖F t z x‖ ≤ (D * C) * ((2 * J z.1) * (2 * J z.2)) := by
    by_cases ht : t ∈ s
    · have hq' (a b : Space) (c : ℝ) (hc : |c| ≤ 1) :
          ‖q t a (x + c • b)‖ ≤ D * ((2 * J b) * (J x)⁻¹) := by
        refine (hq t a _).trans (mul_le_mul_of_nonneg_left ?_ hD)
        simpa only [Real.rpow_neg_one, abs_neg, abs_one, Real.rpow_one] using
          japaneseBracket_add_smul_rpow_le x b hc (-1)
      have hG' (a b : Space) (c : ℝ) (hc : |c| ≤ 1) :
          ‖G t a (x + c • b)‖ ≤ C * ((2 * J b) * J x) :=
        (hG t ht a _).trans (mul_le_mul_of_nonneg_left (graph_join_shift_bracket_one x b hc) hC)
      cases r
      · simp only [F, Bool.false_eq_true, ite_false, weylComposeAmplitude, norm_mul, sub_eq_add_neg, ← neg_smul]
        exact (mul_le_mul (hq' z.1 z.2 (1 / 2) (by norm_num)) (hG' z.2 z.1 (-(1 / 2)) (by norm_num))
          (norm_nonneg _) (mul_nonneg hD (mul_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z.2).le) (inv_nonneg.mpr (japaneseBracket_pos x).le)))).trans_eq
            (by field_simp [(japaneseBracket_pos x).ne'])
      · simp only [F, ite_true, weylComposeAmplitude, norm_mul, sub_eq_add_neg, ← neg_smul]
        exact (mul_le_mul (hG' z.2 z.1 (1 / 2) (by norm_num)) (hq' z.1 z.2 (-(1 / 2)) (by norm_num))
          (norm_nonneg _) (mul_nonneg hC (mul_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z.1).le) (japaneseBracket_pos x).le))).trans_eq
            (by field_simp [(japaneseBracket_pos x).ne'])
    · cases r <;> simp only [F, Bool.false_eq_true, ite_false, ite_true, weylComposeAmplitude,
        hqs _ ht, Pi.zero_apply, zero_mul, mul_zero, norm_zero] <;>
        positivity [japaneseBracket_pos z.1, japaneseBracket_pos z.2]
  exact integrable_high_separated_shift_kernel (measurable_fst.add measurable_snd) hFm
    (((graph_join_integrable_const_shift_bracket 1 zero_le_one).congr (.of_forall fun _ ↦ one_mul _)).mul_prod
      ((graph_join_integrable_const_shift_bracket 1 zero_le_one).congr (.of_forall fun _ ↦ one_mul _))
      |>.const_mul (D * C)) hF hum hvm hu hv

/-- An uncut mixed balance closes on a positive logarithmic band once
the evaluated test and the two physical rows are supplied. The rapid ordered
errors are controlled on the Weyl displacement itself. The only decay
assumed of a field is the vanishing mass of the original cutoff carrier. -/
theorem tendsto_graph_join_mixed_of_evaluated_signed_rows
    {q qt : ℕ → ℝ → Space → Space → ℂ} {Q B : ℕ → ℝ → Space → Space → ℂ}
    {G : Fin 3 → ℕ → ℝ → Space → Space → ℂ}
    (b : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ)
    (hbm : ∀ n i j, Measurable (fun p : FT ↦ b n p.1 i j p.2))
    {H V : ℕ → ℝ → ℝ}
    (hHc : ∀ n, Continuous (H n)) (hH₀ : ∀ n t, 0 < H n t) (hV : ∀ n, Measurable (V n))
    (hF : ∀ n t, G 0 n t = graphJoinMetricSignedAmplitude (b n t) false)
    (hP : ∀ n t, G 2 n t = graphJoinRapidReciprocalAmplitude (b n t) (H n t) (V n t))
    (hGre : ∀ i n t z ξ, conj (G i n t (-z) ξ) = G i n t z ξ)
    {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hVb : ∀ n t, |V n t| ≤ C)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hFbound : ∀ i : Fin 2, ∀ n t, WeylAmplitudeBounds (G (Fin.castLE (by decide) i) n t) 1)
    (hp : ∀ n t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b n t) true) (-1))
    (hqb : ∀ n t, (hq n t).C₀ ≤ D ∧ (hq n t).C₁ ≤ D ∧ (hq n t).C₂ ≤ D)
    (hQtb : ∀ n t z ξ, ‖qt n t z ξ‖ ≤ D * J ξ ^ (-1 : ℝ))
    (hGb : ∀ i n t, (hFbound i n t).C₀ ≤ E ∧ (hFbound i n t).C₁ ≤ E ∧ (hFbound i n t).C₂ ≤ E)
    (hpb : ∀ n t, (hp n t).C₀ ≤ E ∧ (hp n t).C₁ ≤ E)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hqtm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ qt n p.1 p.2.1 p.2.2))
    (hGm : ∀ i n, Measurable (fun p : ℝ × Space × Space ↦ G i n p.1 p.2.1 p.2.2))
    (hQm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ Q n p.1 p.2.1 p.2.2))
    (hBm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ B n p.1 p.2.1 p.2.2))
    {WQ WB : Space → ℝ} (hWQ : Integrable WQ highSignedShiftMeasure)
    (hWB : Integrable WB radianShiftMeasure) (hWB₀ : ∀ z, 0 ≤ WB z)
    (hQB : ∀ n t z ξ, ‖Q n t z ξ‖ ≤ WQ z)
    {ε : ℕ → ℝ} (hε₀ : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hB : ∀ᶠ n in atTop, ∀ t z ξ, ‖B n t z ξ‖ ≤ ε n * WB z)
    (hSynthQ : ∀ᶠ n in atTop, ∀ t y x,
      weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (fun z ξ ↦ 2 * (q n t z.1 ξ * G 0 n t z.2 ξ)) y x =
          weylShiftSymbol highSignedShiftMeasure (Q n t) y x)
    (hSynthB : ∀ n t y x, weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
      (fun z ξ ↦ q n t z.1 ξ * G 2 n t z.2 ξ) y x = weylShiftSymbol radianShiftMeasure (B n t) y x)
    (U₁ : ℕ → FT → ℂ) (hU₁m : ∀ n, Measurable (U₁ n)) (hU₁ : ∀ n, MemLp (U₁ n) 2 MFT)
    (hU₁c : ∀ n (p : FT), H n p.1 * J p.2 ≤ 1 → U₁ n p = 0)
    (hU₁₀ : Tendsto (fun n ↦ lpNorm (U₁ n) 2 MFT) atTop (𝓝 0))
    {u v Lu Lv : ℕ → FT → ℂ}
    (hu : free_of_bounded_frequencies MFT u) (hv : free_of_bounded_frequencies MFT v)
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hLum : ∀ n, Measurable (Lu n)) (hLvm : ∀ n, Measurable (Lv n))
    (hLu : ∀ n, MemLp (Lu n) 2 MFT) (hLv : ∀ n, MemLp (Lv n) 2 MFT)
    {A₁ A₂ : ℝ} (hLuB : ∀ n, lpNorm (Lu n) 2 MFT ≤ A₁) (hLvB : ∀ n, lpNorm (Lv n) 2 MFT ≤ A₂)
    (hX : ∀ n (p : FT), v n p + u n p = weylFourierOp highSignedShiftMeasure
      (graphJoinMetricSignedAmplitude (b n p.1) false) (fun x ↦ U₁ n (p.1, x)) p.2)
    (a₀ a₁ a₂ a₃ : ℕ → ℝ) (ha₁ : ∀ n, a₁ n ≤ a₂ n)
    (ha₀ : ∀ n, a₀ n < a₁ n) (ha₃ : ∀ n, a₂ n < a₃ n)
    (A : ℕ → ℝ → Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space))
    (hA : ∀ n, ContDiff ℝ 1 (A n)) (hAS : ∀ n, tsupport (A n) ⊆ Ioo (a₁ n) (a₂ n))
    (hAq : ∀ n t w, A n t w =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q n t) w)
    (hAqt : ∀ n t w, deriv (A n) t w =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt n t) w)
    (hqs : ∀ n t, t ∉ Ioo (a₁ n) (a₂ n) → q n t = 0)
    (hqts : ∀ n t, t ∉ Ioo (a₁ n) (a₂ n) → qt n t = 0) :
    let ν := highSignedShiftMeasure
    let act (i : Fin 3) (n : ℕ) (U₀ : FT → ℂ) (p : FT) :=
      weylFourierOp ν (G i n p.1) (fun x ↦ U₀ (p.1, x)) p.2
    let w (n : ℕ) (p : FT) := v n p + u n p
    let f (n : ℕ) (p : FT) := highCrossRadianRate ν (G 0 n p.1) (G 1 n p.1) (G 2 n p.1) false
      (fun x ↦ u n (p.1, x)) (fun x ↦ v n (p.1, x)) (fun x ↦ Lu n (p.1, x)) p.2
    let g (n : ℕ) (p : FT) := highCrossRadianRate ν (G 0 n p.1) (G 1 n p.1) (G 2 n p.1) true
      (fun x ↦ v n (p.1, x)) (fun x ↦ u n (p.1, x)) (fun x ↦ Lv n (p.1, x)) p.2
    let O (r : Bool) (i : Fin 3) (n : ℕ) (U₀ W : FT → ℂ) :=
      highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
        (fun t z x ↦ if r then weylComposeAmplitude (G i n t) (q n t) z.2 z.1 x
          else weylComposeAmplitude (q n t) (G i n t) z.1 z.2 x) U₀ W
    (∀ n x t, t ∈ Ioo (a₀ n) (a₃ n) → DifferentiableAt ℝ (fun s ↦ u n (s, x)) t) →
    (∀ n x t, t ∈ Ioo (a₀ n) (a₃ n) → DifferentiableAt ℝ (fun s ↦ v n (s, x)) t) →
    (∀ n t, t ∈ Ioo (a₀ n) (a₃ n) → ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u n (s, x)) t = f n (t, x)) →
    (∀ n t, t ∈ Ioo (a₀ n) (a₃ n) → ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ v n (s, x)) t = g n (t, x)) →
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (Q n) (v n) (u n) p ∂(ν.prod MFT)) atTop (𝓝 0) := by
  intro ν act w f g O hdu hdv heu hev
  let s (z : Space × Space) := z.1 + z.2
  let P (i : Fin 3) (n : ℕ) := highPhysicalMidpointKernel s
    (fun t z x ↦ q n t z.1 x * G i n t z.2 x)
  let E₀ (r : Bool) (i : Fin 3) (n : ℕ) :=
    highPhysicalMidpointKernel s (fun t ↦ highCrossCompositionError r (q n t) (G i n t))
  let T (n : ℕ) := highPhysicalMidpointKernel id (qt n) (v n) (u n)
  let L₁ (n : ℕ) := highPhysicalMidpointKernel id (q n) (Lv n) (u n)
  let L₂ (n : ℕ) := highPhysicalMidpointKernel id (q n) (v n) (Lu n)
  obtain ⟨Cu, hCu⟩ := hu.2.1
  obtain ⟨Cv, hCv⟩ := hv.2.1
  have hwm (n : ℕ) : Measurable (w n) := (hvm n).add (hum n)
  have hw (n : ℕ) : MemLp (w n) 2 MFT := (hv.1 n).add (hu.1 n)
  have hwB (n : ℕ) : lpNorm (w n) 2 MFT ≤ Cv + Cu :=
    (lpNorm_add_le (hv.1 n) (by norm_num)).trans (add_le_add (hCv n) (hCu n))
  have hν₇ : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) ν := by
    have he : weylPairMoment (-1) (-1) = fun z ↦ (2 * J z) ^ (7 : ℕ) := by
      funext z
      have hh : (6 : ℝ) + |(-1 : ℝ) - -1| + |-1| = (7 : ℕ) := by norm_num
      rw [weylPairMoment, hh, Real.rpow_natCast]
    rw [← he]
    exact integrable_highSignedShiftMeasure_moment
  have hν₁ : Integrable (fun z : Space ↦ D * (2 * J z)) ν :=
    graph_join_integrable_const_shift_bracket D hD
  have hqB (n : ℕ) (t : ℝ) (z ξ : Space) : ‖q n t z ξ‖ ≤ D * (J ξ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact ((hq n t).norm_le z ξ).trans (mul_le_mul_of_nonneg_right (hqb n t).1 (by positivity [japaneseBracket_pos ξ]))
  have hqtB (n : ℕ) (t : ℝ) (z ξ : Space) : ‖qt n t z ξ‖ ≤ D * (J ξ)⁻¹ := by
    simpa only [Real.rpow_neg_one] using hQtb n t z ξ
  have hTi (n : ℕ) : Integrable (T n) (ν.prod MFT) :=
    integrable_high_physical_midpoint_one_rate (hqtm n) (hqtB n) hν₁ (hvm n) (hum n) true
      (memLp_high_physical_weight (hv.1 n)) (by simpa only [ite_true, one_smul] using hu.1 n)
  have hL₁i (n : ℕ) : Integrable (L₁ n) (ν.prod MFT) :=
    integrable_high_physical_midpoint_one_rate (hqm n) (hqB n) hν₁ (hLvm n) (hum n) false
      (by simpa only [Bool.false_eq_true, ite_false, one_smul] using hLv n) (memLp_high_physical_weight (hu.1 n))
  have hL₂i (n : ℕ) : Integrable (L₂ n) (ν.prod MFT) :=
    integrable_high_physical_midpoint_one_rate (hqm n) (hqB n) hν₁ (hvm n) (hLum n) true
      (memLp_high_physical_weight (hv.1 n)) (by simpa only [ite_true, one_smul] using hLu n)
  have hT₀ := tendsto_integral_high_physical_midpoint_neg_one measurable_id hqtm hν₁ hQtb hvm hum true hv hu.1 hCu
  have hL₁₀ := tendsto_integral_high_physical_midpoint_neg_one measurable_id hqm hν₁
    (fun n t z ξ ↦ by simpa only [Real.rpow_neg_one] using hqB n t z ξ)
    hLvm hum false hu hLv hLvB
  have hL₂₀ := tendsto_integral_high_physical_midpoint_neg_one measurable_id hqm hν₁
    (fun n t z ξ ↦ by simpa only [Real.rpow_neg_one] using hqB n t z ξ)
    hvm hLum true hv hLu hLuB
  have hH (n : ℕ) : Measurable (H n) := (hHc n).measurable
  have hSlab (n : ℕ) : ∃ K ≥ 0, ∀ i (t : ℝ) (_ : t ∈ Icc (a₀ n) (a₃ n)) (z ξ : Space),
      ‖G i n t z ξ‖ ≤ K * J ξ ∧ (i = 2 → ‖G i n t z ξ‖ ≤ K * (J ξ)⁻¹) := by
    have hab : a₀ n ≤ a₃ n := (ha₀ n).le.trans ((ha₁ n).trans (ha₃ n).le)
    obtain ⟨s, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) ((hHc n).continuousOn)
    let K := max E (C / (2 * H n s ^ 2) * E)
    have hEK : E ≤ K := le_max_left _ _
    refine ⟨K, hE.trans hEK, fun i t ht z ξ ↦ ?_⟩
    fin_cases i
    · refine ⟨?_, fun h ↦ ((show (0 : Fin 3) ≠ 2 by decide) h).elim⟩
      exact ((hFbound 0 n t).norm_le z ξ).trans (by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right ((hGb 0 n t).1.trans hEK) (japaneseBracket_pos ξ).le)
    · refine ⟨?_, fun h ↦ ((show (1 : Fin 3) ≠ 2 by decide) h).elim⟩
      exact ((hFbound 1 n t).norm_le z ξ).trans (by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right ((hGb 1 n t).1.trans hEK) (japaneseBracket_pos ξ).le)
    · have hHs := hH₀ n s
      have hHt := hH₀ n t
      have hsle : H n s ≤ H n t := isMinOn_iff.mp hm t ht
      have hVt : |V n t| / (2 * H n t ^ 2) ≤ C / (2 * H n s ^ 2) := by
        calc
          _ ≤ C / (2 * H n t ^ 2) := div_le_div_of_nonneg_right (hVb n t) (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left hC (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHs.le hsle 2) (by norm_num))
      have hp₀ := (hp n t).norm_le z ξ
      rw [Real.rpow_neg_one] at hp₀
      have hGb₂ : ‖G 2 n t z ξ‖ ≤ K * (J ξ)⁻¹ := by
        rw [hP, graphJoinRapidReciprocalAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * H n t ^ 2)]
        refine (mul_le_mul hVt (hp₀.trans (mul_le_mul_of_nonneg_right (hpb n t).1
          (inv_nonneg.mpr (japaneseBracket_pos ξ).le))) (norm_nonneg _)
          (div_nonneg hC (by positivity))).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (japaneseBracket_pos ξ).le)
      refine ⟨hGb₂.trans (mul_le_mul_of_nonneg_left ?_ (hE.trans hEK)), fun _ ↦ hGb₂⟩
      exact (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)).trans (one_le_japaneseBracket ξ)
  have hPB (n : ℕ) : ∃ C₀ : ℝ, ∀ t (z : Space × Space) ξ, ‖q n t z.1 ξ * G 2 n t z.2 ξ‖ ≤ C₀ := by
    obtain ⟨K, hK, h⟩ := hSlab n
    refine ⟨D * K, fun t z ξ ↦ ?_⟩
    by_cases ht : t ∈ Ioo (a₁ n) (a₂ n)
    · have ht' : t ∈ Icc (a₀ n) (a₃ n) := ⟨(ha₀ n).le.trans ht.1.le, ht.2.le.trans (ha₃ n).le⟩
      rw [norm_mul]
      refine (mul_le_mul (hqB n t z.1 ξ) (h 2 t ht' z.2 ξ).1 (norm_nonneg _)
        (mul_nonneg hD (inv_nonneg.mpr (japaneseBracket_pos ξ).le))).trans_eq ?_
      field_simp [(japaneseBracket_pos ξ).ne']
    · simp only [hqs n t ht, Pi.zero_apply, zero_mul, norm_zero]
      exact mul_nonneg hD hK
  have hOrd (n : ℕ) (i : Fin 3) (U₀ : FT → ℂ) (hU₀ : U₀ ∈ ({u n, v n, w n} : Set (FT → ℂ)))
      (W : FT → ℂ) (hW : W ∈ ({u n, v n, w n} : Set (FT → ℂ))) :
      Integrable (highPhysicalMidpointKernel id (q n) (act i n U₀) W) (ν.prod MFT) ∧
      Integrable (highPhysicalMidpointKernel id (q n) U₀ (act i n W)) (ν.prod MFT) ∧
      Integrable (highPhysicalMidpointKernel id (G i n)
        (fun p : FT ↦ weylFourierOp ν (q n p.1) (fun x ↦ U₀ (p.1, x)) p.2) W) (ν.prod MFT) ∧
      Integrable (O false i n U₀ W) ((ν.prod ν).prod MFT) ∧
      Integrable (O true i n U₀ W) ((ν.prod ν).prod MFT) := by
    have hs (F : FT → ℂ) (hF : F ∈ ({u n, v n, w n} : Set (FT → ℂ))) :
        Measurable F ∧ MemLp F 2 MFT := by
      rcases (show F = u n ∨ F = v n ∨ F = w n from by simpa using hF) with rfl | rfl | rfl
      · exact ⟨hum n, hu.1 n⟩
      · exact ⟨hvm n, hv.1 n⟩
      · exact ⟨hwm n, hw n⟩
    obtain ⟨K, hK, hn⟩ := hSlab n
    exact integrable_graph_join_signed_ordered_test (hqm n) (hGm i n) measurableSet_Ioo (hqs n)
      hD hK (hqB n) (fun t ht z ξ ↦
        (hn i t ⟨(ha₀ n).le.trans ht.1.le, ht.2.le.trans (ha₃ n).le⟩ z ξ).1)
      (hs U₀ hU₀).1 (hs W hW).1 (hs U₀ hU₀).2 (hs W hW).2
  have hRate (r : Bool) (n : ℕ) (U₀ W L : FT → ℂ)
      (hUm : Measurable U₀) (hWm : Measurable W) (hLm : Measurable L)
      (hU : MemLp U₀ 2 MFT) (hW : MemLp W 2 MFT) (hL : MemLp L 2 MFT) :
      let R (p : FT) := highCrossRadianRate ν (G 0 n p.1) (G 1 n p.1) (G 2 n p.1) r
        (fun x ↦ U₀ (p.1, x)) (fun x ↦ W (p.1, x)) (fun x ↦ L (p.1, x)) p.2
      Measurable R ∧ MemLp (fun p : FT ↦ (J p.2)⁻¹ • R p) 2
        (((volume : Measure ℝ).restrict (Ioo (a₀ n) (a₃ n))).prod volume) := by
    intro R
    let τ := (volume : Measure ℝ).restrict (Ioo (a₀ n) (a₃ n))
    let εr := if r then Complex.I else -Complex.I
    have hμ : τ.prod (volume : Measure Space) ≤ MFT := Measure.prod_mono Measure.restrict_le_self le_rfl
    have hmem (i : Fin 3) (Y : FT → ℂ) (hYm : Measurable Y) (hY : MemLp Y 2 MFT) :
        Measurable (act i n Y) ∧ MemLp (fun p : FT ↦ (J p.2)⁻¹ • act i n Y p) 2 (τ.prod volume) := by
      obtain ⟨K, hK, hG⟩ := hSlab n
      have hK₂ : Integrable (fun z : Space ↦ K * (2 * J z) ^ (2 : ℕ)) ν := by
        refine (graph_join_signedShift_weight_six.const_mul K).mono'
          (((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul 2).pow_const 2
            |>.const_mul K |>.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity [japaneseBracket_pos z])]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide)) hK
      refine ⟨measurable_positive_joint_weyl (hGm i n) hYm, ?_⟩
      refine (memLp_high_physical_order_one (hGm i n) ?_ hK₂ hYm (hY.mono_measure hμ)).1
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact .of_forall fun z x ↦ (hG i t ⟨ht.1.le, ht.2.le⟩ z x).1
    obtain ⟨hm₀, h₀⟩ := hmem 0 U₀ hUm hU
    obtain ⟨hm₁, h₁⟩ := hmem 1 U₀ hUm hU
    obtain ⟨hm₂, h₂⟩ := hmem 2 (U₀ + W) (hUm.add hWm) (hU.add hW)
    have he : R = fun p ↦ εr * (act 0 n U₀ p + act 2 n (U₀ + W) p) -
        Complex.I * act 1 n U₀ p + L p := by
      funext p
      rfl
    refine ⟨by rw [he]; exact (((hm₀.add hm₂).const_mul εr).sub (hm₁.const_mul Complex.I)).add hLm, ?_⟩
    have ht := (((h₀.add h₂).const_smul εr).sub (h₁.const_smul Complex.I)).add
      (memLp_high_physical_weight (hL.mono_measure hμ))
    convert ht using 1
    funext p
    simp only [he, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hfR (n : ℕ) := hRate false n (u n) (v n) (Lu n) (hum n) (hvm n) (hLum n) (hu.1 n) (hv.1 n) (hLu n)
  have hgR (n : ℕ) := hRate true n (v n) (u n) (Lv n) (hvm n) (hum n) (hLvm n) (hv.1 n) (hu.1 n) (hLv n)
  have hP₁ := tendsto_graph_join_principal_rapid_of_synthesis hqm (hGm 2) hBm hPB hWB hWB₀ hε₀ hε hB hSynthB
    hwm hum hw hu.1 hwB hCu
  have hP₂ := tendsto_graph_join_principal_rapid_of_synthesis hqm (hGm 2) hBm hPB hWB hWB₀ hε₀ hε hB hSynthB
    hvm hwm hv.1 hw hCv hwB
  have hR₁ := tendsto_graph_join_physical_rapid_metric_ordered_error b hbm hH hH₀ hV hC hE hE hD hVb
    hq hp (fun n t ↦ ⟨(hqb n t).1, (hqb n t).2.1⟩) hpb
    (fun n t z ξ ↦ by
      have hb := (hFbound 0 n t).norm_le z ξ
      change ‖G 0 n t z ξ‖ ≤ _ at hb
      rw [hF n t] at hb
      exact (by simpa only [Real.rpow_one] using hb : _ ≤ _ * J ξ).trans
        (mul_le_mul_of_nonneg_right (hGb 0 n t).1 (japaneseBracket_pos ξ).le))
    hqm U₁ u hU₁m hum hU₁ hu.1 hU₁c hU₁₀ hCu true false
  have hR₂ := tendsto_graph_join_physical_rapid_metric_ordered_error b hbm hH hH₀ hV hC hE hE hD hVb
    hq hp (fun n t ↦ ⟨(hqb n t).1, (hqb n t).2.1⟩) hpb
    (fun n t z ξ ↦ by
      have hb := (hFbound 0 n t).norm_le z ξ
      change ‖G 0 n t z ξ‖ ≤ _ at hb
      rw [hF n t] at hb
      exact (by simpa only [Real.rpow_one] using hb : _ ≤ _ * J ξ).trans
        (mul_le_mul_of_nonneg_right (hGb 0 n t).1 (japaneseBracket_pos ξ).le))
    hqm U₁ v hU₁m hvm hU₁ hv.1 hU₁c hU₁₀ hCv false true
  have hRq₁ : (∀ n, Integrable (E₀ false 2 n (w n) (u n)) ((ν.prod ν).prod MFT)) ∧
      Tendsto (fun n ↦ ∫ p, E₀ false 2 n (w n) (u n) p ∂((ν.prod ν).prod MFT)) atTop (𝓝 0) := by
    dsimp only at hR₁
    simpa only [ite_true, E₀, hP, w, hX] using hR₁
  have hRq₂ : (∀ n, Integrable (E₀ true 2 n (v n) (w n)) ((ν.prod ν).prod MFT)) ∧
      Tendsto (fun n ↦ ∫ p, E₀ true 2 n (v n) (w n) p ∂((ν.prod ν).prod MFT)) atTop (𝓝 0) := by
    dsimp only at hR₂
    simpa only [Bool.false_eq_true, ite_false, E₀, hP, w, hX] using hR₂
  have hPm (i : Fin 3) (n : ℕ) : Measurable (fun z : ℝ × (Space × Space) × Space ↦
      q n z.1 z.2.1.1 z.2.2 * G i n z.1 z.2.1.2 z.2.2) :=
    ((hqm n).comp (show Measurable (fun z : ℝ × (Space × Space) × Space ↦
      (z.1, z.2.1.1, z.2.2)) by fun_prop)).mul
      ((hGm i n).comp (show Measurable (fun z : ℝ × (Space × Space) × Space ↦
        (z.1, z.2.1.2, z.2.2)) by fun_prop))
  have hBound (i : Fin 2) (n : ℕ) (t : ℝ) (z : Space × Space) (ξ : Space) :
      ‖q n t z.1 ξ * G (Fin.castLE (by decide) i) n t z.2 ξ‖ ≤ D * E := by
    have hg := ((hFbound i n t).norm_le z.2 ξ).trans
      (mul_le_mul_of_nonneg_right (hGb i n t).1 (by positivity [japaneseBracket_pos ξ]))
    rw [norm_mul]
    refine (mul_le_mul (hqB n t z.1 ξ) hg (norm_nonneg _) (by positivity [japaneseBracket_pos ξ])).trans_eq ?_
    rw [Real.rpow_one]
    field_simp [(japaneseBracket_pos ξ).ne']
  have hIP (i : Fin 2) (n : ℕ) {U₀ W : FT → ℂ} (hmU : Measurable U₀) (hmW : Measurable W)
      (hU : MemLp U₀ 2 MFT) (hW : MemLp W 2 MFT) :
      Integrable (P (Fin.castLE (by decide) i) n U₀ W) ((ν.prod ν).prod MFT) :=
    integrable_high_separated_shift_kernel (measurable_fst.add measurable_snd)
      (hPm _ n) (integrable_const _) (hBound i n) hmU hmW hU hW
  have hIE (r : Bool) (i : Fin 3) (n : ℕ) {U₀ W : FT → ℂ}
      (hord : Integrable (O r i n U₀ W) ((ν.prod ν).prod MFT))
      (hp : Integrable (P i n U₀ W) ((ν.prod ν).prod MFT)) :
      Integrable (E₀ r i n U₀ W) ((ν.prod ν).prod MFT) := by
    refine (hord.sub hp).congr (.of_forall fun z ↦ ?_)
    simp only [O, P, E₀, Pi.sub_apply, highPhysicalMidpointKernel, highCrossCompositionError]
    ring
  have hI (n : ℕ) (i : Fin 3) :
      let X := if i = 2 then w n else v n
      let Y := if i = 2 then w n else u n
      Integrable (P i n X (u n)) ((ν.prod ν).prod MFT) ∧
      Integrable (P i n (v n) Y) ((ν.prod ν).prod MFT) ∧
      Integrable (E₀ false i n X (u n)) ((ν.prod ν).prod MFT) ∧
      Integrable (E₀ true i n (v n) Y) ((ν.prod ν).prod MFT) := by
    fin_cases i
    · have h := hIP 0 n (hvm n) (hum n) (hv.1 n) (hu.1 n)
      have hh := hOrd n 0 (v n) (by simp) (u n) (by simp)
      exact ⟨h, h, hIE false 0 n hh.2.2.2.1 h, hIE true 0 n hh.2.2.2.2 h⟩
    · have h := hIP 1 n (hvm n) (hum n) (hv.1 n) (hu.1 n)
      have hh := hOrd n 1 (v n) (by simp) (u n) (by simp)
      exact ⟨h, h, hIE false 1 n hh.2.2.2.1 h, hIE true 1 n hh.2.2.2.2 h⟩
    · exact ⟨hP₁.1 n, hP₂.1 n, hRq₁.1 n, hRq₂.1 n⟩
  have hmain : ∀ᶠ n in atTop, 2 * (∫ z, P 0 n (v n) (u n) z ∂((ν.prod ν).prod MFT)) =
      ∫ z, highPhysicalMidpointKernel id (Q n) (v n) (u n) z ∂(ν.prod MFT) := by
    filter_upwards [hSynthQ] with n hn
    have h := integral_high_physical_principal_synthesis
      ((hPm 0 n).const_mul 2) (hQm n) (W := fun _ ↦ 2 * (D * E)) measurable_const
      (integrable_const _) hWQ (fun t z ξ ↦ by
        rw [norm_mul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (hBound 0 n t z ξ) (by norm_num)) (hQB n)
      hn (hvm n) (hum n) (hv.1 n) (hu.1 n)
    have hprod : (fun p ↦ 2 * P 0 n (v n) (u n) p) =
        highPhysicalMidpointKernel s (fun t z x ↦ 2 * (q n t z.1 x * G 0 n t z.2 x)) (v n) (u n) := by
      funext p
      simp only [P, highPhysicalMidpointKernel, mul_assoc]
    rw [← integral_const_mul, hprod]
    exact h
  have hEregular (r : Bool) (i : Fin 2) :
      Tendsto (fun n ↦ ∫ p, E₀ r (Fin.castLE (by decide) i) n (v n) (u n) p
        ∂((ν.prod ν).prod MFT)) atTop (𝓝 0) :=
    tendsto_graph_join_signed_ordered_composition_error hq (hFbound i) hqm
      (hGm _) hD hE hqb (hGb i) hν₇ hν₇ hvm hum hv hu.1 hCu r
  have hE₁ (i : Fin 3) : let X (n : ℕ) := if i = 2 then w n else v n
      Tendsto (fun n ↦ ∫ z, E₀ false i n (X n) (u n) z ∂((ν.prod ν).prod MFT)) atTop (𝓝 0) := by
    fin_cases i
    · exact hEregular false 0
    · exact hEregular false 1
    · exact hRq₁.2
  have hE₂ (i : Fin 3) : let Y (n : ℕ) := if i = 2 then w n else u n
      Tendsto (fun n ↦ ∫ z, E₀ true i n (v n) (Y n) z ∂((ν.prod ν).prod MFT)) atTop (𝓝 0) := by
    fin_cases i
    · exact hEregular true 0
    · exact hEregular true 1
    · exact hRq₂.2
  have hbalance : ∀ᶠ n in atTop,
      (∫ z, T n z ∂(ν.prod MFT)) + Complex.I *
        ((∫ z, O false 0 n (v n) (u n) z ∂((ν.prod ν).prod MFT)) +
         (∫ z, O true 0 n (v n) (u n) z ∂((ν.prod ν).prod MFT)) +
         ((∫ z, O true 1 n (v n) (u n) z ∂((ν.prod ν).prod MFT)) -
          (∫ z, O false 1 n (v n) (u n) z ∂((ν.prod ν).prod MFT))) +
         ((∫ z, O false 2 n (w n) (u n) z ∂((ν.prod ν).prod MFT)) +
          (∫ z, O true 2 n (v n) (w n) z ∂((ν.prod ν).prod MFT)))) +
      (∫ z, L₁ n z ∂(ν.prod MFT)) + (∫ z, L₂ n z ∂(ν.prod MFT)) = 0 := by
    refine .of_forall fun n ↦ ?_
    let χ (t : ℝ) := Real.smoothTransition (1 - t)
    have hχc : Continuous χ := Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)
    have hχ₀ : χ 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hχ (t : ℝ) : χ t ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hχ₁ (t : ℝ) (ht : 1 ≤ t) : χ t = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
    have hslab : (((volume : Measure ℝ).restrict (Ioo (a₀ n) (a₃ n))).prod (volume : Measure Space)) ≤ MFT :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    refine integral_high_physical_ordered_signed_difference_eq_zero
      (F := G 0 n) (D := G 1 n) (P := G 2 n) (Lu := Lu n) (Lv := Lv n)
      (show (0 : ℝ) ≤ 1 by norm_num) hχc hχ₀ hχ hχ₁ (ha₁ n) (ha₀ n) (ha₃ n)
      (hA n) (hAS n) (hAq n) (hAqt n) (hqs n) (hqts n)
      (hum n) (hvm n) (hfR n).1 (hgR n).1 ((hu.1 n).mono_measure hslab) ((hv.1 n).mono_measure hslab)
      (hfR n).2 (hgR n).2 (hdu n) (hdv n) (heu n) (hev n) (fun _ ↦ rfl) (fun _ ↦ rfl)
      high_signed_shift_measure_map_neg (hGre 0 n) (hGre 1 n) (hGre 2 n) (hTi n) (hL₁i n) (hL₂i n) ?_
    intro G₀ hG₀ U₀ hU₀ W₀ hW₀
    rcases (show G₀ = G 0 n ∨ G₀ = G 1 n ∨ G₀ = G 2 n from by simpa using hG₀) with rfl | rfl | rfl
    · exact hOrd n 0 U₀ hU₀ W₀ hW₀
    · exact hOrd n 1 U₀ hU₀ W₀ hW₀
    · exact hOrd n 2 U₀ hU₀ W₀ hW₀
  exact tendsto_high_physical_mixed_of_ordered_balance hI hmain hbalance
    hT₀ hL₁₀ hL₂₀ hE₁ hE₂ hP₁.2 hP₂.2

end NLW
