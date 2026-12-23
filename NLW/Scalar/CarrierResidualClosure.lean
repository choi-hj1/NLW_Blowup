module

public import NLW.Scalar.AdjointCarrierGraphAssembly
public import NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.AdjointCarrierGraphAssembly
import all NLW.Scalar.AdjointGraphConvergence
import all NLW.Scalar.AdjointPhysicalDouble
import all NLW.Scalar.AdjointDriftMoments
import all NLW.Scalar.AdjointMetricCommutator
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointWeightedPairing
import NLW.Oscillator.Existence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The weighted residual of a saturated physical carrier test -/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "σ" => Measure.map (adjointAngularFrequency (n := 3)) volume

private theorem transport_slice_apply {B : Fin 3 → CT → ℝ} {w : CT → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w)
    (a : ℝ) (b : Fin 3 → S) (s st : S)
    (hb : ∀ i y, b i y = (B i (scalarSliceMap a y) : ℂ))
    (hs : ∀ y, s y = w (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv w (scalarSliceMap a y)) (y : Space) :
    (st + adjointSpatialDriftSlice b s : S) y = scalarTransport B w (scalarSliceMap a y) := by
  rw [_root_.add_apply, hst, adjointSpatialDriftSlice_eq_adjointSpatialDrift a y
    (fun i ↦ (hB i).differentiable (by simp) _) (hw.differentiable (by simp) _) hb hs]
  rfl

private theorem transport_twice_slice_apply {B : Fin 3 → CT → ℝ} {w : CT → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w)
    (a : ℝ) (b bt : Fin 3 → S) (s st stt : S)
    (hb : ∀ i y, b i y = (B i (scalarSliceMap a y) : ℂ))
    (hbt : ∀ i y, bt i y = (fderiv ℝ (B i) (scalarSliceMap a y) (1, 0) : ℝ))
    (hs : ∀ y, s y = w (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv w (scalarSliceMap a y))
    (hstt : ∀ y, stt y = scalarTimeDeriv (scalarTimeDeriv w) (scalarSliceMap a y)) (y : Space) :
    (stt + adjointSpatialDriftSlice bt s + (2 : ℝ) • adjointSpatialDriftSlice b st +
      adjointSpatialDriftSlice b (adjointSpatialDriftSlice b s) : S) y =
      scalarTransport B (scalarTransport B w) (scalarSliceMap a y) := by
  let L := adjointSpatialDrift B
  have hBd (i : Fin 3) (z : Space) := (hB i).differentiable (by simp) (scalarSliceMap a z)
  have hwd (z : Space) := hw.differentiable (by simp) (scalarSliceMap a z)
  have hL : DifferentiableAt ℝ (L w) (scalarSliceMap a y) := by
    change DifferentiableAt ℝ (∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) w) _
    exact DifferentiableAt.sum fun i _ ↦
      (smooth_scalarSkewDirection _ (hB i) hw).differentiable (by simp) _
  rw [scalarTransport_twice_eq_time_spatial hB hw]
  simp only [_root_.add_apply, _root_.smul_apply, Pi.add_apply, Pi.smul_apply, hstt]
  rw [adjointSpatialDriftSlice_eq_adjointSpatialDrift a y
      (fun i ↦ (smooth_directional (hB i) (1, 0)).differentiable (by simp) _)
      (hwd y) hbt hs,
    adjointSpatialDriftSlice_eq_adjointSpatialDrift a y (fun i ↦ hBd i y)
      ((smooth_directional hw (1, 0)).differentiable (by simp) _) hb hst,
    adjointSpatialDriftSlice_eq_adjointSpatialDrift a y (fun i ↦ hBd i y) hL hb
      (fun z ↦ adjointSpatialDriftSlice_eq_adjointSpatialDrift a z
        (fun i ↦ hBd i z) (hwd z) hb hs)]
  rfl

private theorem lpNorm_const_smul_two {X : Type*} [MeasureSpace X] {f : X → ℂ}
    (c : ℝ) : lpNorm (c • f) 2 volume = |c| * lpNorm f 2 volume := by
  rw [lpNorm_const_smul c f volume, coe_nnNorm, Real.norm_eq_abs]

/-- The divergence form on a physical time slice agrees with the Schwartz
divergence form with the same coefficient entries. -/
theorem adjointMetricDivergenceSlice_eq_scalarDivergenceOperator
    {m : Fin 3 → Fin 3 → CT → ℝ} {w : CT → ℂ}
    (hm : ∀ i j, ContDiff ℝ ∞ (m i j)) (hw : ContDiff ℝ ∞ w)
    (a : ℝ) (b : Fin 3 × Fin 3 → S) (c : Fin 3 × Fin 3 → ℂ) (u : S)
    (hb : ∀ i j y, c (i, j) + b (i, j) y = (m i j (scalarSliceMap a y) : ℂ))
    (hu : ∀ y, u y = w (scalarSliceMap a y)) (y : Space) :
    adjointMetricDivergenceSlice c b u y = scalarDivergenceOperator m w (scalarSliceMap a y) := by
  let A : Space →L[ℝ] CT := (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hA (z : Space) : HasFDerivAt (scalarSliceMap a) A z := by
    convert (hasFDerivAt_const (a, (0 : Fin 3 → ℝ)) z).add A.hasFDerivAt using 1
    · ext q <;> simp [scalarSliceMap, A]
    · simp
  have hdir (i : Fin 3) : A (EuclideanSpace.single i 1) = scalarSpatialDirection i := by
    rfl
  have hres {v : CT → ℂ} (hv : ContDiff ℝ ∞ v) (i : Fin 3) (z : Space) :
      fderiv ℝ (v ∘ scalarSliceMap a) z (EuclideanSpace.single i 1) =
        fderiv ℝ v (scalarSliceMap a z) (scalarSpatialDirection i) := by
    rw [((hv.differentiable (by simp) _).hasFDerivAt.comp z (hA z)).fderiv,
      ContinuousLinearMap.comp_apply, hdir]
  simp only [adjointMetricDivergenceSlice, _root_.sum_apply, adjointMetricEntry_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [hb, show (u : Space → ℂ) = w ∘ scalarSliceMap a from funext hu, hres hw]
  simp only [scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply, Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let flux (j : Fin 3) := m i j • fun z ↦ fderiv ℝ w z (scalarSpatialDirection j)
  have hf (j : Fin 3) : ContDiff ℝ ∞ (flux j) :=
    (hm i j).smul (smooth_directional hw _)
  have he : (fun z : Space ↦ ∑ j, flux j (scalarSliceMap a z)) =
      (∑ j, flux j) ∘ scalarSliceMap a :=
    funext fun z ↦ (Finset.sum_apply (scalarSliceMap a z) _ _).symm
  simp only [← Complex.real_smul, ← _root_.sum_apply]
  change (∑ j, fderiv ℝ (flux j ∘ scalarSliceMap a) y) (EuclideanSpace.single i 1) = _
  rw [← fderiv_sum (fun j _ ↦ ((hf j).comp (carrier_slice_smooth a)).differentiable
    (by simp) y)]
  rw [show (∑ j, flux j ∘ scalarSliceMap a) = (∑ j, flux j) ∘ scalarSliceMap a from
    funext fun z ↦ (Finset.sum_apply z _ _).trans (congrFun he z)]
  have hsum : ContDiff ℝ ∞ (∑ j, flux j) := by
    rw [show (∑ j, flux j) = (fun z ↦ ∑ j, flux j z) from funext fun z ↦ Finset.sum_apply z _ _]
    exact ContDiff.sum fun j _ ↦ hf j
  exact hres hsum i y


private theorem fourier_first_weighted_drift_slice
    {v : CT → ℂ} {a h δ : ℝ} (b : Fin 3 → S) (s : S)
    (hs : ∀ y, s y = v (scalarSliceMap a y)) (x : Space) :
    let R := carrierR (carrierScale h δ a)
    let Rt := fun y : Space ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) y) a
    let M := adjointAngularMultiplierSlice R
    let A := adjointSpatialDriftSlice b
    (𝓕 (adjointAngularMultiplierSlice Rt s + (A (M s) - M (A s)) + δ • M s) : S) x =
      adjointFirstWeightedCommutator σ (fun _ ↦ adjointSpatialDriftAmplitude b) h δ
        (scalarSpatialFourier v) (a, x) := by
  intro R Rt M A
  have ht := temperate_weighted_carrier_jets h δ a
  rw [FourierAdd.fourier_add, FourierAdd.fourier_add, FourierSMul.fourier_smul,
    _root_.add_apply, _root_.add_apply, _root_.smul_apply,
    fourier_adjointAngularMultiplierSlice Rt ht.2.1,
    fourier_adjointAngularMultiplierSlice R ht.1,
    fourier_adjointSpatialDriftSlice_commutator b R ht.1]
  simp_rw [← angularProfile_eq_of_slice hs, fourier_eq_of_slice hs]
  rw [adjointFirstWeightedCommutator]
  have htime := (hasDerivAt_carrierR h δ a (adjointAngularFrequency x)).deriv
  simp only [Rt, R, htime, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_neg]
  ring

private theorem scalarSpatialFourier_time_smul_weight
    (k : ℝ → ℝ) (v : CT → ℂ) (z : ST) :
    scalarSpatialFourier (scalarTimeWeight k v) z = k z.1 • scalarSpatialFourier v z :=
  scalarSpatialFourier_time_smul k v z

private theorem first_weighted_drift_time_weight
    (q : ℝ → Space → Space → ℂ) (h δ : ℝ) (k : ℝ → ℝ) (v : CT → ℂ) (a : ℝ) (x : Space) :
    adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier (scalarTimeWeight k v)) (a, x) =
      k a • adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier v) (a, x) := by
  have he (y : Space) : scalarSpatialFourier (scalarTimeWeight k v) (a, y) =
      k a • scalarSpatialFourier v (a, y) := scalarSpatialFourier_time_smul k v (a, y)
  have he' (y : Space) :
      adjointAngularProfile (scalarSpatialFourier (scalarTimeWeight k v)) (a, y) =
        k a • adjointAngularProfile (scalarSpatialFourier v) (a, y) :=
    he (adjointAngularFrequency.symm y)
  simp only [adjointFirstWeightedCommutator, he, he', weylFourierOp, smul_add,
    smul_comm (k a)]
  congr 1
  rw [← integral_smul]
  apply integral_congr_ae
  exact .of_forall fun z ↦ mul_smul_comm _ _ _

private theorem scalarTransport_shift_sq_apply
    {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (c : ℝ) (z : CT) :
    (scalarTransport B (scalarTransport B w + c • w) + c • (scalarTransport B w + c • w)) z =
      scalarTransport B (scalarTransport B w) z + (2 * c) • scalarTransport B w z +
        c ^ 2 • w z := by
  have hDs : ContDiff ℝ ∞ (scalarTransport B w) := by
    unfold scalarTransport
    apply (smooth_directional hw _).add
    rw [show (∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) w) =
      (fun x ↦ ∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) w x) from
        funext fun x ↦ Finset.sum_apply x _ _]
    exact ContDiff.sum fun i _ ↦ smooth_scalarSkewDirection _ (hB i) hw
  have hd := hw.differentiable (by simp) z
  have hdd := hDs.differentiable (by simp) z
  have he₁ (e : CT) : fderiv ℝ (scalarTransport B w + c • w) z e =
      fderiv ℝ (scalarTransport B w) z e + c • fderiv ℝ w z e := by
    rw [(hdd.hasFDerivAt.add (hd.hasFDerivAt.const_smul c)).fderiv]
    rfl
  have hBd (i : Fin 3) := (hB i).differentiable (by simp) z
  have hlin : scalarTransport B (scalarTransport B w + c • w) z =
      scalarTransport B (scalarTransport B w) z + c • scalarTransport B w z := by
    rw [scalarTransport_apply hBd (hdd.add (hd.const_smul c)),
      scalarTransport_apply hBd hdd]
    simp only [scalarTransport_apply hBd hd, he₁, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib]
    have he₂ : (∑ i, B i z • c • fderiv ℝ w z (scalarSpatialDirection i)) =
        c • ∑ i, B i z • fderiv ℝ w z (scalarSpatialDirection i) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    rw [he₂, smul_comm _ c (w z)]
    abel
  simp only [Pi.add_apply, Pi.smul_apply, hlin, smul_add]
  module

/-- The squared transport of the actual saturated test splits into the
saturated squared transport, the first weighted commutator on weighted
transport, and the double weighted commutator on displacement. -/
theorem scalarSpatialFourier_weighted_transport_twice_adjointCarrierQPhysical
    {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {h : ℝ} (hh : 0 ≤ h) (δ a : ℝ) (x : Space) (b bt : Fin 3 → S)
    (hb : ∀ i y, b i y = (B i (scalarSliceMap a y) : ℂ))
    (hbt : ∀ i y, bt i y = (fderiv ℝ (B i) (scalarSliceMap a y) (1, 0) : ℝ))
    {A₀ : Space → ℝ} (hA₀ : ∀ z, 0 ≤ A₀ z)
    (hqm : Measurable (Function.uncurry (adjointSpatialDriftAmplitude b)))
    (hqA : ∀ z η, ‖adjointSpatialDriftAmplitude b z η‖ ≤ A₀ z * japaneseBracket η)
    (hI : Integrable (fun z ↦ A₀ z * (2 * japaneseBracket z) ^ 2) σ) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let D := scalarTransport B
    let q := fun _ : ℝ ↦ adjointSpatialDriftAmplitude b
    let qt := fun _ : ℝ ↦ adjointSpatialDriftAmplitude bt
    scalarSpatialFourier (scalarTimeWeight (fun t ↦ H t ^ 2) (D (D u))) (a, x) =
      carrierR (H a) (adjointAngularFrequency x) •
        scalarSpatialFourier (scalarTimeWeight H (D (D w))) (a, x) +
      (2 : ℝ) • adjointFirstWeightedCommutator σ q h δ
        (scalarSpatialFourier (scalarTimeWeight H (D w))) (a, x) +
      H a • adjointSecondWeightedCommutator σ q qt h δ (scalarSpatialFourier w) (a, x) := by
  intro H u D q qt
  let f := (carrier_slice_compact hc a).toSchwartzMap (hw.comp (carrier_slice_smooth a))
  let j := hc.toSchwartzMap hw
  let jt := graphDeriv (1, 0) j
  let jtt := graphDeriv (1, 0) jt
  let ft := scalarSchwartzSlice jt a
  let ftt := scalarSchwartzSlice jtt a
  let A := adjointSpatialDriftSlice b
  let R : Space → ℝ := carrierR (H a)
  let df := ft + A f
  let ddf := ftt + adjointSpatialDriftSlice bt f + (2 : ℝ) • A ft + A (A f)
  have hf (y : Space) : f y = w (scalarSliceMap a y) := rfl
  have ht : (jt : CT → ℂ) = scalarTimeDeriv w := funext (graphDeriv_apply _ _)
  have htt : (jtt : CT → ℂ) = scalarTimeDeriv (scalarTimeDeriv w) := by
    funext z
    rw [graphDeriv_apply, ht]
    rfl
  have hft (y : Space) : ft y = scalarTimeDeriv w (scalarSliceMap a y) := by
    rw [scalarSchwartzSlice_apply, ht]
  have hftt (y : Space) : ftt y = scalarTimeDeriv (scalarTimeDeriv w) (scalarSliceMap a y) := by
    rw [scalarSchwartzSlice_apply, htt]
  have hdf (y : Space) : df y = D w (scalarSliceMap a y) :=
    transport_slice_apply hB hw a b f ft hb hf hft y
  have hddf (y : Space) : ddf y = D (D w) (scalarSliceMap a y) :=
    transport_twice_slice_apply hB hw a b bt f ft ftt hb hbt hf hft hftt y
  have he := adjointSecondWeightedCommutator_eq_physicalCarrierQ_twice_of_moments
    hB hw hc hh δ a x (fun _ ↦ b) (fun _ ↦ bt) hb hbt hA₀ hqm hqA hI
  change H a • scalarSpatialFourier (D (D u)) (a, x) -
    (𝓕 (adjointAngularMultiplierSlice R ddf) : S) x -
    (2 : ℝ) • (𝓕 _ : S) x =
    adjointSecondWeightedCommutator σ q qt h δ (scalarSpatialFourier w) (a, x) at he
  let Rt := fun y : Space ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) y) a
  let M := adjointAngularMultiplierSlice R
  change H a • scalarSpatialFourier (D (D u)) (a, x) - (𝓕 (M ddf) : S) x -
    (2 : ℝ) • (𝓕 (adjointAngularMultiplierSlice Rt df + (A (M df) - M (A df)) +
      δ • M df) : S) x = _ at he
  rw [fourier_first_weighted_drift_slice (h := h) (δ := δ) b df hdf x,
    fourier_adjointAngularMultiplierSlice R (temperate_weighted_carrier_jets h δ a).1,
    fourier_eq_of_slice hddf, ← Complex.real_smul] at he
  simp only [first_weighted_drift_time_weight, scalarSpatialFourier_time_smul_weight]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat] at he ⊢
  linear_combination (H a : ℂ) * he


private theorem shifted_fourier_of_slices
    {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (m : Fin 3 → Fin 3 → CT → ℝ) (V : ℝ → ℝ) (W : CT → ℝ)
    (c a : ℝ) (x : Space) {v : CT → ℂ} (hv : ContDiff ℝ ∞ v)
    (s sd sdd sm sw : S)
    (hs : ∀ y, s y = v (scalarSliceMap a y))
    (hsd : ∀ y, sd y = scalarTransport B v (scalarSliceMap a y))
    (hsdd : ∀ y, sdd y = scalarTransport B (scalarTransport B v) (scalarSliceMap a y))
    (hsm : ∀ y, sm y = scalarDivergenceOperator m v (scalarSliceMap a y))
    (hsw : ∀ y, sw y = W (scalarSliceMap a y) • v (scalarSliceMap a y)) :
    let P := scalarShiftedOperator B m (fun z ↦ V z.1 + W z) c v
    scalarSpatialFourier P (a, x) =
      (𝓕 sdd : S) x + (2 * c) • (𝓕 sd : S) x +
        (c ^ 2 + V a) • (𝓕 s : S) x + (𝓕 sm : S) x + (𝓕 sw : S) x := by
  intro P
  have he (y : Space) : (sdd + (2 * c) • sd + (c ^ 2 + V a) • s + sm + sw : S) y =
      P (scalarSliceMap a y) := by
    unfold P scalarShiftedOperator
    simp only [_root_.add_apply, _root_.smul_apply, hs, hsd, hsdd, hsm, hsw]
    rw [show ∀ f g k : CT → ℂ, (f + g + k) (scalarSliceMap a y) =
      (f + g) (scalarSliceMap a y) + k (scalarSliceMap a y) from fun _ _ _ ↦ rfl]
    rw [show ∀ f g : CT → ℂ, (f + g) (scalarSliceMap a y) =
      f (scalarSliceMap a y) + g (scalarSliceMap a y) from fun _ _ ↦ rfl]
    rw [scalarTransport_shift_sq_apply hB hv]
    change _ = _ + _ + (V a + W (scalarSliceMap a y)) • v (scalarSliceMap a y)
    module
  rw [← fourier_eq_of_slice he]
  simp only [FourierAdd.fourier_add, FourierSMul.fourier_smul, _root_.add_apply, _root_.smul_apply]

private theorem schwartz_fourier_weighted_carrier
    (H : ℝ) (s : S) (x : Space) :
    (𝓕 (H • adjointCarrierQSchwartz H s) : S) x =
      carrierR H (adjointAngularFrequency x) • (𝓕 s : S) x := by
  rw [FourierSMul.fourier_smul, _root_.smul_apply, fourier_adjointCarrierQSchwartz_apply,
    smul_smul]
  rfl

/-- The full weighted scalar residual on a physical time slice. The
time-only potential cancels through the saturation and the bounded potential
and divergence terms appear with the signs of their physical commutators. -/
theorem scalarSpatialFourier_weighted_residual_adjointCarrierQPhysical
    {B : Fin 3 → CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {m : Fin 3 → Fin 3 → CT → ℝ} (hm : ∀ i j, ContDiff ℝ ∞ (m i j))
    (V : ℝ → ℝ) (W : CT → ℝ) (c : ℝ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {h : ℝ} (hh : 0 ≤ h) (δ a : ℝ) (x : Space) (b bt : Fin 3 → S)
    (hb : ∀ i y, b i y = (B i (scalarSliceMap a y) : ℂ))
    (hbt : ∀ i y, bt i y = (fderiv ℝ (B i) (scalarSliceMap a y) (1, 0) : ℝ))
    (g : Fin 3 × Fin 3 → S) (I : Fin 3 × Fin 3 → ℂ)
    (hg : ∀ i j y, I (i, j) + g (i, j) y = (m i j (scalarSliceMap a y) : ℂ))
    (hW : (W ∘ scalarSliceMap a).HasTemperateGrowth)
    {A₀ : Space → ℝ} (hA₀ : ∀ z, 0 ≤ A₀ z)
    (hqm : Measurable (Function.uncurry (adjointSpatialDriftAmplitude b)))
    (hqA : ∀ z η, ‖adjointSpatialDriftAmplitude b z η‖ ≤ A₀ z * japaneseBracket η)
    (hI : Integrable (fun z ↦ A₀ z * (2 * japaneseBracket z) ^ 2) σ) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let D := scalarTransport B
    let P := scalarShiftedOperator B m (fun z ↦ V z.1 + W z) c
    let q := fun _ : ℝ ↦ adjointSpatialDriftAmplitude b
    let qt := fun _ : ℝ ↦ adjointSpatialDriftAmplitude bt
    let s := scalarSchwartzSlice (hc.toSchwartzMap hw) a
    let sm := adjointMetricDivergenceSlice I g
    let Q := adjointCarrierQSchwartz (H a)
    let EM := H a • (sm (Q s) - Q (sm s))
    let EW := adjointPotentialCommutatorSlice (H a) (W ∘ scalarSliceMap a) s
    scalarSpatialFourier (scalarTimeWeight (fun t ↦ H t ^ 2) (P u)) (a, x) =
      carrierR (H a) (adjointAngularFrequency x) •
        scalarSpatialFourier (scalarTimeWeight H (P w)) (a, x) +
      (2 : ℝ) • adjointFirstWeightedCommutator σ q h δ
        (scalarSpatialFourier (scalarTimeWeight H (D w))) (a, x) +
      H a • adjointSecondWeightedCommutator σ q qt h δ (scalarSpatialFourier w) (a, x) +
      (2 * c) • (H a • adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier w) (a, x)) +
      H a • (𝓕 EM : S) x + H a • (𝓕 EW : S) x := by
  intro H u D P q qt s sm Q EM EW
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  obtain ⟨f, hf, _⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  change (f : CT → ℂ) = u at hf
  have hu : ContDiff ℝ ∞ u := hf ▸ f.smooth ⊤
  let R := carrierR (H a) (adjointAngularFrequency x)
  let mulW := SchwartzMap.smulLeftCLM ℂ (W ∘ scalarSliceMap a)
  have hwEval (y : Space) : s y = w (scalarSliceMap a y) := scalarSchwartzSlice_apply _ _ _
  have huEval (y : Space) : Q s y = u (scalarSliceMap a y) := by
    change Q s y = adjointCarrierQTest hw hc H a y
    congr 1
  have hmulEval {v : CT → ℂ} {g : S} (hg : ∀ y, g y = v (scalarSliceMap a y)) (y : Space) :
      mulW g y = W (scalarSliceMap a y) • v (scalarSliceMap a y) := by
    simpa only [mulW, Function.comp_apply, hg] using
      SchwartzMap.smulLeftCLM_apply_apply hW g y
  have hshift {v : CT → ℂ} (hv : ContDiff ℝ ∞ v) (f : 𝓢(CT, ℂ)) (hf : (f : CT → ℂ) = v)
      (s : S) (hs : ∀ y, s y = v (scalarSliceMap a y)) :
      scalarSpatialFourier (P v) (a, x) =
        scalarSpatialFourier (D (D v)) (a, x) + (2 * c) • scalarSpatialFourier (D v) (a, x) +
          (c ^ 2 + V a) • scalarSpatialFourier v (a, x) +
          (𝓕 (sm s) : S) x + (𝓕 (mulW s) : S) x := by
    let ft := graphDeriv (1, 0) f
    let ftt := graphDeriv (1, 0) ft
    let st := scalarSchwartzSlice ft a
    let stt := scalarSchwartzSlice ftt a
    have ht : (ft : CT → ℂ) = scalarTimeDeriv v := by
      funext z
      rw [graphDeriv_apply, hf]
      rfl
    have htt : (ftt : CT → ℂ) = scalarTimeDeriv (scalarTimeDeriv v) := by
      funext z
      rw [graphDeriv_apply, ht]
      rfl
    have hst (y : Space) : st y = scalarTimeDeriv v (scalarSliceMap a y) := by
      rw [scalarSchwartzSlice_apply, ht]
    have hstt (y : Space) : stt y = scalarTimeDeriv (scalarTimeDeriv v) (scalarSliceMap a y) := by
      rw [scalarSchwartzSlice_apply, htt]
    have hsd := transport_slice_apply hB hv a b s st hb hs hst
    have hsdd := transport_twice_slice_apply hB hv a b bt s st stt hb hbt hs hst hstt
    have hEq := shifted_fourier_of_slices hB m V W c a x hv _ _ _ _ _ hs hsd hsdd
      (adjointMetricDivergenceSlice_eq_scalarDivergenceOperator hm hv a g I s hg hs) (hmulEval hs)
    rwa [fourier_eq_of_slice hsd, fourier_eq_of_slice hsdd, fourier_eq_of_slice hs] at hEq
  have hD := scalarSpatialFourier_weighted_transport_adjointCarrierQPhysical hw hc h δ a x b
    (fun i _ ↦ (hB i).differentiable (by simp) _) hb
  have hDD := scalarSpatialFourier_weighted_transport_twice_adjointCarrierQPhysical
    hB hw hc hh δ a x b bt hb hbt hA₀ hqm hqA hI
  have h0 : H a • scalarSpatialFourier u (a, x) = R • scalarSpatialFourier w (a, x) := by
    rw [← fourier_eq_of_slice huEval]
    change (H a • (𝓕 (Q s) : S) : S) x = _
    rw [← FourierSMul.fourier_smul, schwartz_fourier_weighted_carrier, fourier_eq_of_slice hwEval]
  have hM : (𝓕 EM : S) x = H a • (𝓕 (sm (Q s)) : S) x - R • (𝓕 (sm s) : S) x := by
    dsimp only [EM]
    rw [smul_sub, show ∀ u v : S, (𝓕 (u - v) : S) = 𝓕 u - 𝓕 v from
      fun u v ↦ (fourierCLM ℂ S).map_sub u v, _root_.sub_apply, FourierSMul.fourier_smul,
      _root_.smul_apply, schwartz_fourier_weighted_carrier]
  have hW' : (𝓕 EW : S) x = H a • (𝓕 (mulW (Q s)) : S) x - R • (𝓕 (mulW s) : S) x := by
    dsimp only [EW]
    rw [adjointPotentialCommutatorSlice_eq_smul, smul_sub, show ∀ u v : S, (𝓕 (u - v) : S) = 𝓕 u - 𝓕 v from
      fun u v ↦ (fourierCLM ℂ S).map_sub u v, _root_.sub_apply,
      FourierSMul.fourier_smul, _root_.smul_apply, schwartz_fourier_weighted_carrier]
  simp only [scalarSpatialFourier_time_smul_weight] at hD hDD ⊢
  change H a ^ 2 • scalarSpatialFourier (P u) (a, x) = _
  rw [hshift hu f hf (Q s) huEval, hshift hw (hc.toSchwartzMap hw) rfl s hwEval, hM, hW']
  change H a • scalarSpatialFourier (D u) (a, x) =
    R • scalarSpatialFourier (D w) (a, x) +
      adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier w) (a, x) at hD
  simp only [smul_add, smul_sub, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_ofNat] at hD hDD h0 ⊢
  linear_combination hDD + (2 * (c : ℂ) * H a) * hD +
    ((c : ℂ) ^ 2 + V a) * H a * h0


private theorem memLp_time_weight_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k : X → ℝ} {f : X → ℂ} (hk : Measurable k) (hf : MemLp f 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, f x ≠ 0 → |k x| ≤ C) :
    MemLp (fun x ↦ k x • f x) 2 μ ∧
      lpNorm (fun x ↦ k x • f x) 2 μ ≤ C * lpNorm f 2 μ := by
  have he : ∀ x, ‖k x • f x‖ ≤ C * ‖f x‖ := by
    intro x
    by_cases hz : f x = 0
    · simp [hz]
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h x hz) (norm_nonneg _)
  have hg : MemLp (C • fun x ↦ ‖f x‖) 2 μ := hf.norm.const_smul C
  have hh : ∀ x, ‖(C • fun x ↦ ‖f x‖) x‖ = C * ‖f x‖ := by
    intro x
    change ‖C * ‖f x‖‖ = _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  refine ⟨hg.of_le (hk.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ (he x).trans_eq (hh x).symm), ?_⟩
  have hn := lpNorm_mono_real hg he
  rwa [lpNorm_const_smul C _ μ, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hC, lpNorm_norm hf.aestronglyMeasurable] at hn

private theorem memLp_fourier_schwartz_family (s : ℝ → S)
    (hm : Measurable (fun z : ST ↦ s z.1 z.2))
    (hs : MemLp (fun z : ST ↦ s z.1 z.2) 2 volume) :
    MemLp (fun z : ST ↦ (𝓕 (s z.1) : S) z.2) 2 volume ∧
      lpNorm (fun z : ST ↦ (𝓕 (s z.1) : S) z.2) 2 volume ≤
        lpNorm (fun z : ST ↦ s z.1 z.2) 2 volume := by
  obtain ⟨hF, hFb⟩ := spacetime_lpNorm_le_of_slices zero_le_one
    (measurable_metric_slice_fourier s hm) hs
    (fun a ↦ integrable_sq_metric_slice (𝓕 (s a)))
    (.of_forall fun a ↦ by simpa only [one_mul] using (lpNorm_fourier_metric_slice (s a)).le)
  exact ⟨hF, by simpa only [one_mul] using hFb⟩

private theorem norm_weighted_transport_le
    {B : Fin 3 → CT → ℝ} {m : Fin 3 → Fin 3 → CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hm : ∀ i j, ContDiff ℝ ∞ (m i j))
    {V : ℝ → ℝ} {W : CT → ℝ} (hV : Continuous V) (hW : Continuous W)
    {K h δ : ℝ} (hK : 0 ≤ K) (hmK : ∀ i j x, |m i j x| ≤ K)
    (hVK : ∀ a, |V a| ≤ K) (hWK : ∀ x, |W x| ≤ K)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (c : ℝ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hw₀ : ∀ z ∈ tsupport w, 0 ≤ z.1) :
    let H := carrierScale h δ
    let P := scalarShiftedOperator B m (fun x ↦ (H x.1)⁻¹ ^ 2 * V x.1 + W x) c w
    let A := scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z)
    scalarL2Norm (scalarTimeWeight H (scalarTransport B w)) ≤
      Real.sqrt (2 * (3 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1) * A +
        scalarL2Norm (scalarTimeWeight (fun a ↦ H a ^ 2) P) := by
  intro H P A
  have he := scalarShiftedOperator_carrier_transport_sq_le_weighted_residual hB hm hV hW
    hK hmK hVK hWK hh hh₁ hδ c hw hc hw₀
  have hn := (scalarBracketFrequency_plancherel hw hc).2
  change A ^ 2 = scalarL2Norm w ^ 2 + ∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2 at hn
  have hwA : scalarL2Norm w ≤ A := le_of_sq_le_sq
    (hn.symm ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (scalarL2Norm_nonneg _)
  have hd (i : Fin 3) : scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H w)) ≤
      scalarL2Norm (scalarSpatialDeriv i w) := by
    rw [scalarSpatialDeriv_timeWeight ((contDiff_carrierScale h δ).differentiable (by simp))
      (hw.differentiable (by simp))]
    have ht : IsTest (scalarSpatialDeriv i w) :=
      ⟨smooth_directional hw _, hc.of_isClosed_subset isClosed_closure
        (tsupport_fderiv_apply_subset ℝ (scalarSpatialDirection i))⟩
    exact scalarL2Norm_weight_le (contDiff_carrierScale h δ).continuous ht.1.continuous ht.2
      (fun z hz ↦ by
        have ha : 0 < carrierScale h δ z.1 := mul_pos hh (Real.exp_pos _)
        rw [abs_of_pos ha]
        exact (carrierScale_mem_Icc hh.le hδ
          (hw₀ z (tsupport_fderiv_apply_subset ℝ (scalarSpatialDirection i) (subset_tsupport _ hz)))).2.trans hh₁)
  have hs : ∑ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H w)) ^ 2 ≤ A ^ 2 := by
    calc
      _ ≤ ∑ i, scalarL2Norm (scalarSpatialDeriv i w) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (scalarL2Norm_nonneg _) (hd i) 2
      _ ≤ _ := hn.symm ▸ le_add_of_nonneg_left (sq_nonneg _)
  let C := Real.sqrt (2 * (3 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1)
  let F := scalarL2Norm (scalarTimeWeight (fun a ↦ H a ^ 2) P)
  have hA := scalarL2Norm_nonneg (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z)
  have hF : 0 ≤ F := scalarL2Norm_nonneg _
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCs : C ^ 2 = 2 * (3 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1 :=
    Real.sq_sqrt (by positivity)
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hC hA) hF)
  change scalarL2Norm (scalarTimeWeight H (scalarTransport B w)) ^ 2 ≤ (C * A + F) ^ 2
  rw [add_sq, mul_pow, hCs]
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 3 * K by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scalarL2Norm_nonneg _) hwA 2)
    (show 0 ≤ c ^ 2 + 2 * K + 2 * (δ + c) ^ 2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hwA hF
  change scalarL2Norm (scalarTimeWeight H (scalarTransport B w)) ^ 2 ≤
    2 * (3 * K * (∑ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H w)) ^ 2) +
      (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * scalarL2Norm w ^ 2 + F * scalarL2Norm w) at he
  nlinarith only [he, h₁, h₂, h₃, sq_nonneg (F - A), mul_nonneg (mul_nonneg hC hA) hF]


private theorem measurable_metric_commutator_family (H : ℝ → ℝ) (hH : Measurable H)
    (b : Fin 3 × Fin 3 → ℝ → S) (s : ℝ → S)
    (hb : ∀ k, Measurable (fun p : ST ↦ b k p.1 p.2))
    (hs : Measurable (fun p : ST ↦ s p.1 p.2)) :
    Measurable (graphAdjointMetricCommutator H b s) := by
  unfold graphAdjointMetricCommutator
  simp_rw [adjointMetricDivergence_commutator_eq, _root_.sum_apply]
  exact Finset.measurable_sum _ fun k _ ↦ by
    apply measurable_metric_slice_of_fourier
      (fun a ↦ adjointMetricEntryCommutator k.1 k.2 (H a) _ (b k a) (s a))
    simp_rw [fourier_adjointMetricEntryCommutator]
    have hh := (measurable_metric_shift_kernel hH k.1 k.2 (b k) s (hb k) hs).stronglyMeasurable
    exact (hh.integral_prod_right' (ν := (volume : Measure Space))).measurable

private theorem measurable_potential_commutator_family (H : ℝ → ℝ) (hH : Measurable H)
    (W : ℝ → Space → ℝ) (s : ℝ → S)
    (hW : Measurable (Function.uncurry W)) (hWt : ∀ a, (W a).HasTemperateGrowth)
    (hs : Measurable (fun p : ST ↦ s p.1 p.2)) :
    Measurable (fun p : ST ↦ adjointPotentialCommutatorSlice (H p.1) (W p.1) (s p.1) p.2) := by
  let R := fun a (f : S) ↦ adjointWeightedCarrierSlice (H a) f
  let B := fun a (f : S) ↦ SchwartzMap.smulLeftCLM ℂ (W a) f
  have hB (f : ℝ → S) (hf : Measurable (fun p : ST ↦ f p.1 p.2)) :
      Measurable (fun p : ST ↦ B p.1 (f p.1) p.2) := by
    simp only [B, SchwartzMap.smulLeftCLM_apply_apply (hWt _)]
    exact hW.smul hf
  change Measurable (fun p : ST ↦ B p.1 (R p.1 (s p.1)) p.2 - R p.1 (B p.1 (s p.1)) p.2)
  exact (hB (fun a ↦ R a (s a)) (measurable_weighted_carrier_slice hH s hs)).sub
    (measurable_weighted_carrier_slice hH (fun a ↦ B a (s a)) (hB s hs))

private theorem isTest_shifted {B : Fin 3 → CT → ℝ} {m : Fin 3 → Fin 3 → CT → ℝ}
    {V : CT → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hm : ∀ i j, ContDiff ℝ ∞ (m i j))
    (hV : ContDiff ℝ ∞ V) (c : ℝ) {w : CT → ℂ} (hw : IsTest w) :
    IsTest (scalarShiftedOperator B m V c w) := by
  have hA {w : CT → ℂ} (hw : IsTest w) : IsTest (scalarTransport B w + c • w) :=
    (isTest_transport hB hw).add (hw.const_smul _)
  exact ((hA (hA hw)).add (isTest_divergence hm hw)).add ⟨hV.smul hw.1, hw.2.smul_left⟩

private theorem norm_le_of_six_terms {f₁ f₂ f₃ f₄ f₅ f₆ : ST → ℂ}
    (h₁ : MemLp f₁ 2 volume) (h₂ : MemLp f₂ 2 volume) (h₃ : MemLp f₃ 2 volume)
    (h₄ : MemLp f₄ 2 volume) (h₅ : MemLp f₅ 2 volume) (h₆ : MemLp f₆ 2 volume) :
    MemLp (f₁ + f₂ + f₃ + f₄ + f₅ + f₆) 2 volume ∧
    lpNorm (f₁ + f₂ + f₃ + f₄ + f₅ + f₆) 2 volume ≤
      lpNorm f₁ 2 volume + lpNorm f₂ 2 volume + lpNorm f₃ 2 volume +
        lpNorm f₄ 2 volume + lpNorm f₅ 2 volume + lpNorm f₆ 2 volume := by
  have h₁₂ := h₁.add h₂
  have h₁₃ := h₁₂.add h₃
  have h₁₄ := h₁₃.add h₄
  have h₁₅ := h₁₄.add h₅
  refine ⟨h₁₅.add h₆, ?_⟩
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have e₂ : lpNorm (f₁ + f₂) 2 volume ≤ lpNorm f₁ 2 volume + lpNorm f₂ 2 volume :=
    lpNorm_add_le h₁ hp
  have e₃ : lpNorm (f₁ + f₂ + f₃) 2 volume ≤ _ := lpNorm_add_le h₁₂ (g := f₃) hp
  have e₄ : lpNorm (f₁ + f₂ + f₃ + f₄) 2 volume ≤ _ := lpNorm_add_le h₁₃ (g := f₄) hp
  have e₅ : lpNorm (f₁ + f₂ + f₃ + f₄ + f₅) 2 volume ≤ _ := lpNorm_add_le h₁₄ (g := f₅) hp
  have e₆ : lpNorm (f₁ + f₂ + f₃ + f₄ + f₅ + f₆) 2 volume ≤ _ :=
    lpNorm_add_le h₁₅ (g := f₆) hp
  linarith only [e₂, e₃, e₄, e₅, e₆]

private theorem exists_schwartz_weighted_shifted_of_time_support
    {J : Set ℝ} (hJ : IsCompact J)
    {B : Fin 3 → CT → ℝ} {m : Fin 3 → Fin 3 → CT → ℝ} {V H : ℝ → ℝ} {W : CT → ℝ}
    (hB : ∀ i, (B i).HasTemperateGrowth) (hm : ∀ i j, (m i j).HasTemperateGrowth)
    (hV : ContDiff ℝ ∞ V) (hH : ContDiff ℝ ∞ H) (hW : W.HasTemperateGrowth)
    (c : ℝ) (u : 𝓢(CT, ℂ)) (hu : tsupport u ⊆ J ×ˢ univ) :
    ∃ g : 𝓢(CT, ℂ), (g : CT → ℂ) = scalarTimeWeight H
      (scalarShiftedOperator B m (fun x ↦ V x.1 + W x) c u) := by
  obtain ⟨H', hHt, hHe⟩ := exists_temperate_time_extension hJ hH
  obtain ⟨V', hVt, hVe⟩ := exists_temperate_time_extension hJ hV
  let V'' : CT → ℝ := fun x ↦ V' x.1 + W x
  have hV'' : V''.HasTemperateGrowth :=
    (hVt.comp (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).hasTemperateGrowth).add hW
  have hHt' : (H' ∘ (Prod.fst : CT → ℝ)).HasTemperateGrowth :=
    hHt.comp (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).hasTemperateGrowth
  refine ⟨graphMul (H' ∘ Prod.fst) (graphShifted B m V'' c u), ?_⟩
  rw [graphMul, SchwartzMap.smulLeftCLM_apply hHt']
  change scalarTimeWeight H' (graphShifted B m V'' c u) = _
  rw [graphShifted_apply hB hm hV'']
  have he : scalarShiftedOperator B m V'' c u =
      scalarShiftedOperator B m (fun x ↦ V x.1 + W x) c u := by
    funext x
    have hx : V'' x • u x = (V x.1 + W x) • u x := by
      by_cases ha : x.1 ∈ J
      · rw [show V'' x = V x.1 + W x from congrArg (· + W x) (hVe ha)]
      · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ha (hu h).1), smul_zero, smul_zero]
    simp only [scalarShiftedOperator, Pi.add_apply, Pi.smul_apply', hx]
  rw [he]
  exact scalarTimeWeight_eq_of_eqOn ((tsupport_scalarShiftedOperator_subset _ _ _ c _).trans hu) hHe

local notation "F" => graphTrialProductChart.symm

private theorem exists_graph_drift_schwartz_jets_of_eqOn
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {B' : Fin 3 → CT → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hBe : ∀ i, EqOn (B' i) (graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F) (U ×ˢ univ))
    {a : ℝ} (hta : t₀ < a) (hau : a ∈ U) :
    let Bg := graphAdjointExtendedDrift t₀ hr hrR ψ
    ∃ b bt : Fin 3 → S,
      (∀ i y, b i y = (B' i (scalarSliceMap a y) : ℂ)) ∧
      (∀ i y, bt i y = (fderiv ℝ (B' i) (scalarSliceMap a y) (1, 0) : ℝ)) ∧
      adjointSpatialDriftAmplitude b = adjointGraphDriftAmplitude Bg a ∧
      adjointSpatialDriftAmplitude bt =
        adjointGraphDriftAmplitude (fun i ↦ graphAdjointTimeJet 1 (Bg i)) a := by
  intro Bg
  have hs' z hz := hs.trans_le (hslo z hz)
  have hd' z hz := hd.trans_le (hdlo z hz)
  obtain ⟨b, hb, _⟩ := exists_schwartz_graph_adjoint_drift_slice
    hr hrR hta (graph_fixed_smooth hψ) hs' hd'
  obtain ⟨hBt, _⟩ := graph_adjoint_extended_metric_jets hr hrR
    (fun _ _ ↦ (le_rfl : (1 : ℝ) ≤ 1)) ((by decide : (0 : WithTop ℕ) ≤ 8).trans hn) hψ hs hd hslo hdlo
    (m := 1) (by decide)
  have hbtc (i : Fin 3) :
      HasCompactSupport (fun y : Space ↦ graphAdjointTimeJet 1 (Bg i) (a, y)) :=
    (graph_source_cutoff_spec hr hrR).2.1.of_isClosed_subset isClosed_closure
      (graph_extended_drift_time_jet_support hr hrR ψ i a 1)
  let bt (i : Fin 3) : S :=
    ((hbtc i).comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ((hBt i).smooth a hta))
  have hbe (i : Fin 3) (y : Space) : b i y = (B' i (scalarSliceMap a y) : ℂ) := by
    rw [hb, hBe i (show scalarSliceMap a y ∈ U ×ˢ univ from ⟨hau, mem_univ _⟩)]
    rfl
  have hbte (i : Fin 3) (y : Space) : bt i y =
      (fderiv ℝ (B' i) (scalarSliceMap a y) (1, 0) : ℝ) := by
    have he : B' i =ᶠ[𝓝 (scalarSliceMap a y)] Bg i ∘ F := by
      filter_upwards [(hU.prod isOpen_univ).mem_nhds
        (show scalarSliceMap a y ∈ U ×ˢ univ from ⟨hau, mem_univ _⟩)] with z hz
      exact hBe i hz
    have hBd := (((contDiffOn_graph_adjoint_extended_metric hr hrR
      (graph_fixed_smooth hψ) hs' hd').1 i).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (a, y) ∈ Ioi t₀ ×ˢ (univ : Set Space) from ⟨hta, mem_univ _⟩))).differentiableAt
          (by simp)
    change DifferentiableAt ℝ (Bg i) (F (scalarSliceMap a y)) at hBd
    have hBdf := hBd.hasFDerivAt.comp (scalarSliceMap a y)
      graphTrialProductChart.symm.toContinuousLinearMap.hasFDerivAt
    rw [he.fderiv_eq, hBdf.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hqe : adjointSpatialDriftAmplitude b = adjointGraphDriftAmplitude Bg a :=
    funext fun z ↦ funext fun η ↦
      (adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude Bg a b
        (fun i ↦ funext (hb i)) z η).symm
  have hqte : adjointSpatialDriftAmplitude bt =
      adjointGraphDriftAmplitude (fun i ↦ graphAdjointTimeJet 1 (Bg i)) a :=
    funext fun z ↦ funext fun η ↦
      (adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude
        (fun i ↦ graphAdjointTimeJet 1 (Bg i)) a bt (fun _ ↦ rfl) z η).symm
  exact ⟨b, bt, hbe, hbte, hqe, hqte⟩

private theorem first_weighted_drift_congr_slice {q q' : ℝ → Space → Space → ℂ}
    {a : ℝ} (h : q a = q' a) (h₀ δ : ℝ) (v : ST → ℂ) (x : Space) :
    adjointFirstWeightedCommutator σ q h₀ δ v (a, x) =
      adjointFirstWeightedCommutator σ q' h₀ δ v (a, x) := by
  simp only [adjointFirstWeightedCommutator, h]

private theorem second_weighted_drift_congr_slice {q q' qt qt' : ℝ → Space → Space → ℂ}
    {a : ℝ} (h : q a = q' a) (ht : qt a = qt' a) (h₀ δ : ℝ) (v : ST → ℂ) (x : Space) :
    adjointSecondWeightedCommutator σ q qt h₀ δ v (a, x) =
      adjointSecondWeightedCommutator σ q' qt' h₀ δ v (a, x) := by
  simp only [adjointSecondWeightedCommutator, h, ht]

private theorem graph_weighted_residual_on_slice
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {B' : Fin 3 → CT → ℝ} {m' : Fin 3 → Fin 3 → CT → ℝ}
    (hB' : ∀ i, ContDiff ℝ ∞ (B' i)) (hm' : ∀ i j, ContDiff ℝ ∞ (m' i j))
    {U : Set ℝ} (hU : IsOpen U)
    (hBe : ∀ i, EqOn (B' i) (graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F) (U ×ˢ univ))
    (hme : ∀ i j, EqOn (m' i j) (graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F) (U ×ˢ univ))
    (bg : Fin 3 × Fin 3 → ℝ → S)
    (hbg : ∀ k a y, bg k a y =
      ((graphAdjointExtendedMatrix t₀ hr hrR ψ k.1 k.2 (a, y) - (if k.1 = k.2 then (1 : ℝ) else 0) : ℝ) : ℂ))
    (V' : ℝ → ℝ) (W' : CT → ℝ) (c : ℝ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {h : ℝ} (hh : 0 ≤ h) (δ a : ℝ) (hta : t₀ < a) (hau : a ∈ U) (x : Space)
    (hWst : (W' ∘ scalarSliceMap a).HasTemperateGrowth)
    {A : Space → ℝ} (hA : ∀ z, 0 ≤ A z)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦
      adjointGraphDriftAmplitude (graphAdjointExtendedDrift t₀ hr hrR ψ) p.1 p.2.1 p.2.2))
    (hq₀ : ∀ a z η, ‖adjointGraphDriftAmplitude (graphAdjointExtendedDrift t₀ hr hrR ψ) a z η‖ ≤
      A z * japaneseBracket η)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) σ) :
    let Bg := graphAdjointExtendedDrift t₀ hr hrR ψ
    let q := adjointGraphDriftAmplitude Bg
    let qt := adjointGraphDriftAmplitude (fun i ↦ graphAdjointTimeJet 1 (Bg i))
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let D : (CT → ℂ) → CT → ℂ := scalarTransport B'
    let Pc' : (CT → ℂ) → CT → ℂ := scalarShiftedOperator B' m' (fun z ↦ V' z.1 + W' z) c
    let s := scalarSchwartzSlice (hc.toSchwartzMap hw) a
    let M := adjointMetricDivergenceSlice
      (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ)) (fun k ↦ bg k a)
    let Q := adjointCarrierQSchwartz (H a)
    let EM := H a • (M (Q s) - Q (M s))
    let EW := adjointPotentialCommutatorSlice (H a) (W' ∘ scalarSliceMap a) s
    scalarSpatialFourier (scalarTimeWeight (fun t ↦ H t ^ 2) (Pc' u)) (a, x) =
      carrierR (H a) (adjointAngularFrequency x) •
        scalarSpatialFourier (scalarTimeWeight H (Pc' w)) (a, x) +
      (2 : ℝ) • adjointFirstWeightedCommutator σ q h δ
        (scalarSpatialFourier (scalarTimeWeight H (D w))) (a, x) +
      H a • adjointSecondWeightedCommutator σ q qt h δ (scalarSpatialFourier w) (a, x) +
      (2 * c) • (H a • adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier w) (a, x)) +
      H a • (𝓕 EM : S) x + H a • (𝓕 EW : S) x := by
  intro Bg q qt H u D Pc' f M Q EM EW
  obtain ⟨b, bt, hbe, hbte, hqe, hqte⟩ :=
    exists_graph_drift_schwartz_jets_of_eqOn hr hrR hn hψ hs hd hslo hdlo hU hBe hta hau
  change adjointSpatialDriftAmplitude b = q a at hqe
  change adjointSpatialDriftAmplitude bt = qt a at hqte
  have hge (i j : Fin 3) (y : Space) :
      ((if i = j then (1 : ℝ) else 0) : ℂ) + bg (i, j) a y =
        (m' i j (scalarSliceMap a y) : ℂ) := by
    rw [hbg, hme i j (show scalarSliceMap a y ∈ U ×ˢ univ from ⟨hau, mem_univ _⟩)]
    simp only [Function.comp_apply]
    change _ = Complex.ofReal (graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, y))
    by_cases hij : i = j
    · simp only [ite_eq_left hij, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    · simp only [ite_eq_right hij, sub_zero, zero_add]
  have hqm' : Measurable (Function.uncurry (adjointSpatialDriftAmplitude b)) := by
    rw [hqe]
    have hmap : Measurable (fun z : Space × Space ↦ (a, z)) :=
      measurable_const.prodMk measurable_id
    change Measurable ((fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) ∘
      (fun z : Space × Space ↦ (a, z)))
    exact hqm.comp hmap
  have hqb (z η : Space) : ‖adjointSpatialDriftAmplitude b z η‖ ≤ A z * japaneseBracket η := by
    rw [hqe]
    exact hq₀ a z η
  have he := scalarSpatialFourier_weighted_residual_adjointCarrierQPhysical
    hB' hm' V' W' c hw hc hh δ a x b bt hbe hbte (fun k ↦ bg k a)
    (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ)) hge hWst hA hqm' hqb hI
  have e₁ (v : ST → ℂ) :=
    first_weighted_drift_congr_slice (q := fun _ ↦ adjointSpatialDriftAmplitude b)
      (q' := q) hqe h δ v x
  have e₂ (v : ST → ℂ) :=
    second_weighted_drift_congr_slice (q := fun _ ↦ adjointSpatialDriftAmplitude b)
      (q' := q) (qt := fun _ ↦ adjointSpatialDriftAmplitude bt) (qt' := qt) hqe hqte h δ v x
  simpa only [e₁, e₂] using he

/-- The weighted graph residual of the actual saturated test is bounded by
the original spatial bracket and original residual. The constant is chosen
before the scale and the compact test, including its time support. -/
theorem exists_graph_adjoint_weighted_carrier_residual_le
    {t₀ r R K δ c : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (p : ℕ) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {V : ST → ℝ} {P : ℝ → ℝ},
      ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R) →
      ContDiffOn ℝ ∞ P (Ioi t₀) →
      (∀ a > t₀, |(p : ℝ) * P a ^ (p - 1)| ≤ K) →
      (∀ z : ST, t₀ < z.1 →
        |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) P z| ≤ K) →
      ∀ {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
        (∀ x ∈ tsupport w, t₀ < x.1) → (∀ x ∈ tsupport w, 0 ≤ x.1) →
        let H := carrierScale h δ
        let B i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
        let m i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
        let u := adjointCarrierQPhysical hw hc H
        let Pc := scalarShiftedOperator B m (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
          graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) c
        let Q := scalarTimeWeight (fun a ↦ H a ^ 2) (Pc u)
        MemLp Q 2 volume ∧ scalarL2Norm Q ≤ C *
          (scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) +
            scalarL2Norm (Pc w)) := by
  let Bg := graphAdjointExtendedDrift t₀ hr hrR ψ
  let q := adjointGraphDriftAmplitude Bg
  let qt := adjointGraphDriftAmplitude (fun i ↦ graphAdjointTimeJet 1 (Bg i))
  obtain ⟨Ce, hCe, hAm, hA, hqm, hqtm, hq, hq₀, hq₁, hqt₀, hI⟩ :=
    exists_adjoint_graph_drift_envelope hr hrR hn hψ hs hd hslo hdlo
  let A := fun z : Space ↦ Ce * japaneseBracket z ^ (-8 : ℤ)
  let N (k : ℕ) := ∫ z, A z * (2 * japaneseBracket z) ^ k ∂σ
  let C₁ := |δ| + N 3
  let C₂ := 5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)
  have hN (k : ℕ) : 0 ≤ N k :=
    integral_nonneg fun z ↦ mul_nonneg (hA z)
      (pow_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos _).le) _)
  have hC₁ : 0 ≤ C₁ := add_nonneg (abs_nonneg _) (hN 3)
  have hC₂ : 0 ≤ C₂ := by
    have h₂ := hN 2
    have h₃ := hN 3
    have h₄ := hN 4
    dsimp only [C₂]
    positivity
  obtain ⟨Cm, hCm, bg, hbg, hMb⟩ :=
    exists_lpNorm_graph_adjoint_metric_commutator_le_of_compact_test hr hrR hn hψ hs hd hslo hdlo
  let C₀ := Real.sqrt (2 * (3 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨1 + 2 * C₁ * (C₀ + 1) + C₂ + |2 * c| * C₁ + Cm + 2 * K, by positivity, ?_⟩
  intro h hh hh₁ V P hV hP hPK hWK w hw hc hwt hw₀ H B m u Pc Q
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₀ (a : ℝ) : 0 ≤ H a := (hHpos a).le
  let T := Prod.fst '' tsupport w
  let a₀ := max (t₀ + 1) 0
  have ha₀ : t₀ < a₀ := (lt_add_of_pos_right t₀ one_pos).trans_le (le_max_left _ _)
  have hTc : IsCompact (insert a₀ T) := (hc.image continuous_fst).insert _
  obtain ⟨a₁, ha₁⟩ := hTc.exists_isLeast (insert_nonempty _ _)
  obtain ⟨a₂, ha₂⟩ := hTc.exists_isGreatest (insert_nonempty _ _)
  have ht : t₀ < a₁ := by
    rcases mem_insert_iff.mp ha₁.1 with he | ⟨z, hz, he⟩
    · exact he.symm ▸ ha₀
    · exact he ▸ hwt z hz
  have hTa : ∀ a ∈ T, t₀ < a := fun _ ⟨z, hz, he⟩ ↦ he ▸ hwt z hz
  have hscale : ∀ a ∈ T, |H a| ≤ 1 := fun a ⟨z, hz, he⟩ ↦ by
    rw [abs_of_pos (hHpos _)]
    exact (carrierScale_mem_Icc hh.le hδ (he ▸ hw₀ z hz)).2.trans hh₁
  have hs' z hz := hs.trans_le (hslo z hz)
  have hd' z hz := hd.trans_le (hdlo z hz)
  obtain ⟨U, B', m', W', V₀, hU, hTU, hB', hm', hW', hV₀, hbK, hW'K, hV₀K,
      hBe, hme, hWe, hV₀e⟩ :=
    exists_temperate_graph_adjoint_coefficients_on_slab hr hrR ht (ha₂.2 ha₁.1)
      p (graph_fixed_smooth hψ) hV hH.contDiffOn hP (fun a _ ↦ (hHpos a).ne')
      hs' hd' hK hmK hWK hPK
  have hUT : T ⊆ U := fun _ ha ↦ hTU
    ⟨ha₁.2 (mem_insert_of_mem _ ha), ha₂.2 (mem_insert_of_mem _ ha)⟩
  let V' : ℝ → ℝ := fun a ↦ (H a)⁻¹ ^ 2 * V₀ a
  let Pc' : (CT → ℂ) → CT → ℂ := scalarShiftedOperator B' m' (fun x ↦ V' x.1 + W' x) c
  have hpot : EqOn (fun x : CT ↦ V' x.1 + W' x)
      (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) (U ×ˢ univ) := by
    intro z hz
    have hfst : (F z).1 = z.1 := rfl
    simp only [V', hV₀e hz.1, hWe hz, graphTrialOscillatorPotential, Function.comp_apply,
      hfst, div_eq_mul_inv, inv_pow, mul_comm ((H z.1 ^ 2)⁻¹)]
  obtain ⟨sw, hsw, hst⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  change (sw : CT → ℂ) = u at hsw
  have hut : tsupport u ⊆ T ×ˢ univ := hsw ▸ hst
  have hwt' : tsupport w ⊆ T ×ˢ univ := fun z hz ↦ ⟨⟨z, hz, rfl⟩, mem_univ _⟩
  have hsame {v : CT → ℂ} (hv : tsupport v ⊆ T ×ˢ univ) :
      scalarTransport B' v = scalarTransport B v ∧ Pc' v = Pc v :=
    scalar_adjoint_images_eq_of_eqOn_tsupport (hU.prod isOpen_univ)
      (fun z hz ↦ ⟨hUT (hv hz).1, mem_univ _⟩) c hBe hme hpot
  have hQ : Q = scalarTimeWeight (fun a ↦ H a ^ 2) (Pc' u) := by
    rw [(hsame hut).2]
  have hPc := isTest_shifted (fun i ↦ (hB' i).1) (fun i j ↦ (hm' i j).1)
    ((((hH.inv fun a ↦ (hHpos a).ne').pow 2).mul hV₀).comp contDiff_fst |>.add hW'.1)
    c ⟨hw, hc⟩
  change IsTest (Pc' w) at hPc
  have hPcT : tsupport (Pc' w) ⊆ T ×ˢ univ :=
    (tsupport_scalarShiftedOperator_subset _ _ _ c w).trans hwt'
  have hD := scalarTimeWeight_isTest hH
    (isTest_transport (fun i ↦ (hB' i).1) (show IsTest w from ⟨hw, hc⟩))
  let G := scalarTimeWeight H (scalarTransport B' w)
  have hGt : tsupport G ⊆ T ×ˢ univ :=
    (tsupport_smul_subset_right (fun z : CT ↦ H z.1) _).trans
      ((tsupport_scalarTransport_subset _ _).trans hwt')
  let f := scalarTimeWeight H (Pc' w)
  have hf := scalarTimeWeight_isTest hH hPc
  have hft : tsupport f ⊆ T ×ˢ univ :=
    (tsupport_smul_subset_right (fun z : CT ↦ H z.1) _).trans hPcT
  have hfbd : scalarL2Norm f ≤ scalarL2Norm (Pc w) := by
    rw [← (hsame hwt').2]
    exact scalarL2Norm_weight_le hH.continuous hPc.1.continuous hPc.2
      (fun z hz ↦ hscale _ (hPcT (subset_tsupport _ hz)).1)
  have hff : scalarL2Norm (scalarTimeWeight (fun a ↦ H a ^ 2) (Pc' w)) ≤
      scalarL2Norm (Pc w) := by
    rw [← (hsame hwt').2]
    exact scalarL2Norm_weight_le (hH.continuous.pow 2) hPc.1.continuous hPc.2
      (fun z hz ↦ by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _)
        (hscale _ (hPcT (subset_tsupport _ hz)).1) 2).trans_eq (one_pow _))
  let W := scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z)
  let L := scalarL2Norm (Pc w)
  have hW₀ : 0 ≤ W := scalarL2Norm_nonneg _
  have hL₀ : 0 ≤ L := scalarL2Norm_nonneg _
  have hwW : scalarL2Norm w ≤ W := by
    apply le_of_sq_le_sq _ hW₀
    change _ ≤ scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) ^ 2
    rw [(scalarBracketFrequency_plancherel hw hc).2]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hGbd : scalarL2Norm G ≤ C₀ * W + L :=
    (norm_weighted_transport_le (fun i ↦ (hB' i).1) (fun i j ↦ (hm' i j).1)
      hV₀.continuous hW'.1.continuous hK₀ hbK hV₀K hW'K hh hh₁ hδ c hw hc hw₀).trans
        (add_le_add le_rfl hff)
  let J₁ := adjointFirstWeightedCommutator σ q h δ
  let J₂ := adjointSecondWeightedCommutator σ q qt h δ
  obtain ⟨hfw, hfwn⟩ := memLp_scalarSpatialFourier hw hc
  obtain ⟨hfg, hfgn⟩ := memLp_scalarSpatialFourier hD.1 hD.2
  obtain ⟨hfs, hfsn⟩ := memLp_scalarSpatialFourier hf.1 hf.2
  obtain ⟨h₁, h₁b⟩ := memLp_adjoint_carrierR_physical hH.continuous.measurable hH₀ hfs
  obtain ⟨h₂, h₂b⟩ := memLp_adjointFirstWeightedCommutator hqm hA hq₀ (hI 3 (by decide))
    hh.le δ (measurable_scalarSpatialFourier hD.1.continuous) hfg
  obtain ⟨h₃, h₃b⟩ := memLp_adjointSecondWeightedCommutator hh.le δ hqm hqtm hAm hA
    hq hq₀ hq₁ hqt₀ (hI 2 (by decide)) (hI 3 (by decide)) (hI 4 (by decide))
    (measurable_scalarSpatialFourier hw.continuous) hfw
  obtain ⟨h₄, h₄b⟩ := memLp_adjointFirstWeightedCommutator hqm hA hq₀ (hI 3 (by decide))
    hh.le δ (measurable_scalarSpatialFourier hw.continuous) hfw
  let s := fun a ↦ scalarSchwartzSlice (hc.toSchwartzMap hw) a
  let EM (a : ℝ) := H a •
    (adjointMetricDivergenceSlice (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ))
      (fun k ↦ bg k a) (adjointCarrierQSchwartz (H a) (s a)) -
      adjointCarrierQSchwartz (H a)
        (adjointMetricDivergenceSlice (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ))
          (fun k ↦ bg k a) (s a)))
  let Ws (a : ℝ) : Space → ℝ := W' ∘ scalarSliceMap a
  let EW (a : ℝ) := adjointPotentialCommutatorSlice (H a) (Ws a) (s a)
  have hsm : Measurable (fun z : ST ↦ s z.1 z.2) := by
    simp only [s, scalarSchwartzSlice_apply]
    exact (hw.continuous.comp graphTrialProductChart.continuous).measurable
  have hWs : Measurable (Function.uncurry Ws) :=
    (hW'.1.continuous.comp graphTrialProductChart.continuous).measurable
  have hWst (a : ℝ) : (Ws a).HasTemperateGrowth := by
    apply hW'.comp
    let i := ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
    change (scalarSliceMap a).HasTemperateGrowth
    rw [show scalarSliceMap a = (fun _ ↦ (a, (0 : Fin 3 → ℝ))) + ⇑(i.comp e)
      from funext fun _ ↦ by simp [i, e, scalarSliceMap]; rfl]
    exact (Function.HasTemperateGrowth.const _).add (i.comp e).hasTemperateGrowth
  have hvol : MeasurePreserving graphTrialProductChart volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp (Fin 3))
  have hsw₂ : MemLp (fun z : ST ↦ s z.1 z.2) 2 volume :=
    (memLp_of_continuous_compact hw.continuous hc).comp_measurePreserving hvol
  have hsn : lpNorm (fun z : ST ↦ s z.1 z.2) 2 volume = scalarL2Norm w := by
    change lpNorm (w ∘ graphTrialProductChart) 2 volume = _
    rw [← toReal_eLpNorm, eLpNorm_comp_measurePreserving hw.continuous.aestronglyMeasurable hvol,
      toReal_eLpNorm, scalarL2Norm_eq_lpNorm hw.continuous.aestronglyMeasurable]
  obtain ⟨_, _, bg', hbg', hbgm, _⟩ :=
    exists_graph_adjoint_metric_fourth_moments hr hrR hn hψ hs hd hslo hdlo
  have hbgm' (k : Fin 3 × Fin 3) : Measurable (fun z : ST ↦ bg k z.1 z.2) := by
    have he : (fun z : ST ↦ bg k z.1 z.2) = (fun z : ST ↦ bg' k z.1 z.2) :=
      funext fun z ↦ (hbg k z.1 z.2).trans (hbg' k z.1 z.2).symm
    rw [he]
    exact hbgm k
  obtain ⟨h₅, h₅b⟩ := hMb hH.continuous.measurable hH₀ hw hc
  obtain ⟨h₆, h₆b⟩ := lpNorm_adjointPotentialCommutator_le H Ws s hK₀ hH.continuous.measurable
    hH₀ hWs hWst (fun a y ↦ by simpa only [Ws, Function.comp_apply, Real.norm_eq_abs] using hW'K (scalarSliceMap a y))
    hsm hsw₂
  obtain ⟨h₅F, h₅Fb⟩ := memLp_fourier_schwartz_family EM
    (measurable_metric_commutator_family H hH.continuous.measurable bg s hbgm' hsm) h₅
  obtain ⟨h₆F, h₆Fb⟩ := memLp_fourier_schwartz_family EW
    (measurable_potential_commutator_family H hH.continuous.measurable Ws s hWs hWst hsm) h₆
  have hz {v : CT → ℂ} (hv : tsupport v ⊆ T ×ˢ univ) {a : ℝ} (ha : a ∉ T) (y : Space) :
      v (scalarSliceMap a y) = 0 := image_eq_zero_of_notMem_tsupport fun hz ↦ ha (hv hz).1
  have hFz {v : CT → ℂ} (hv : tsupport v ⊆ T ×ˢ univ) {a : ℝ} (ha : a ∉ T) (x : Space) :
      scalarSpatialFourier v (a, x) = 0 :=
    scalarSpatialFourier_eq_zero_of_slice_eq_zero (hz hv ha) x
  have hsz {a : ℝ} (ha : a ∉ T) : s a = 0 :=
    DFunLike.ext _ _ fun y ↦ (scalarSchwartzSlice_apply _ _ _).trans (hz hwt' ha y)
  have hJ₁z {v : CT → ℂ} (hv : tsupport v ⊆ T ×ˢ univ) {a : ℝ} (ha : a ∉ T) (x : Space) :
      J₁ (scalarSpatialFourier v) (a, x) = 0 := by
    have he (y : Space) : adjointAngularProfile (scalarSpatialFourier v) (a, y) = 0 :=
      hFz hv ha _
    simp only [J₁, adjointFirstWeightedCommutator, hFz hv ha, he, weylFourierOp,
      smul_zero, mul_zero, integral_zero, add_zero]
  have hJ₂z {a : ℝ} (ha : a ∉ T) (x : Space) : J₂ (scalarSpatialFourier w) (a, x) = 0 := by
    have he (y : Space) : adjointAngularProfile (scalarSpatialFourier w) (a, y) = 0 :=
      hFz hwt' ha _
    simp only [J₂, adjointSecondWeightedCommutator, hFz hwt' ha, he, weylFourierOp,
      weylPairIntegral, smul_zero, mul_zero, integral_zero, add_zero]
  have hEMz {a : ℝ} (ha : a ∉ T) : EM a = 0 := by
    simp [EM, hsz ha, adjointMetricDivergenceSlice, adjointMetricEntry]
  have hEWz {a : ℝ} (ha : a ∉ T) : EW a = 0 := by
    simp only [EW, hsz ha, adjointPotentialCommutatorSlice_eq_smul, map_zero, sub_zero, smul_zero]
  let HJ (v : ST → ℂ) := fun z : ST ↦ H z.1 • v z
  have hHJ {v : ST → ℂ} (hv : MemLp v 2 volume) (hz : ∀ a ∉ T, ∀ x, v (a, x) = 0) :
      MemLp (HJ v) 2 volume ∧ lpNorm (HJ v) 2 volume ≤ lpNorm v 2 volume := by
    obtain ⟨hm, hb⟩ := memLp_time_weight_le (k := fun z : ST ↦ H z.1)
      (hH.continuous.measurable.comp measurable_fst) hv zero_le_one
      (fun z hnz ↦ hscale _ (by exact Classical.byContradiction fun ha ↦ hnz (hz _ ha _)))
    exact ⟨hm, by rwa [one_mul] at hb⟩
  have h₃H := hHJ h₃ (fun _ ↦ hJ₂z)
  have h₄H := hHJ h₄ (fun _ ↦ hJ₁z hwt')
  have h₅H := hHJ h₅F (fun _ ha _ ↦ by rw [hEMz ha]; simp)
  have h₆H := hHJ h₆F (fun _ ha _ ↦ by rw [hEWz ha]; simp)
  let Rf (z : ST) := carrierR (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier f z
  have hE : scalarSpatialFourier Q = Rf + (2 : ℝ) • J₁ (scalarSpatialFourier G) +
      HJ (J₂ (scalarSpatialFourier w)) + (2 * c) • HJ (J₁ (scalarSpatialFourier w)) +
      HJ (fun z ↦ (𝓕 (EM z.1) : S) z.2) + HJ (fun z ↦ (𝓕 (EW z.1) : S) z.2) := by
    funext z
    obtain ⟨a, x⟩ := z
    by_cases ha : a ∈ T
    · rw [hQ]
      exact graph_weighted_residual_on_slice hr hrR hn hψ hs hd hslo hdlo
        (fun i ↦ (hB' i).1) (fun i j ↦ (hm' i j).1)
        hU hBe hme bg hbg V' W' c hw hc hh.le δ a (hTa a ha) (hUT ha) x (hWst a)
        hA hqm hq₀ (hI 2 (by decide))
    · have hQt : tsupport (scalarTimeWeight (fun z ↦ H z ^ 2) (Pc' u)) ⊆ T ×ˢ univ :=
        (tsupport_smul_subset_right (fun z : CT ↦ H z.1 ^ 2) _).trans
          ((tsupport_scalarShiftedOperator_subset B' m' (fun z ↦ V' z.1 + W' z) c u).trans hut)
      rw [hQ, hFz hQt ha x]
      simp [Rf, hFz hft ha, HJ, hJ₁z hGt ha, hJ₂z ha, hJ₁z hwt' ha,
        hEMz ha, hEWz ha, Pi.add_apply, Pi.smul_apply]
  have hsum := norm_le_of_six_terms h₁ (h₂.const_smul (2 : ℝ)) h₃H.1
    (h₄H.1.const_smul (2 * c)) h₅H.1 h₆H.1
  rw [← hE] at hsum
  obtain ⟨v, hv⟩ := exists_schwartz_weighted_shifted_of_time_support
    (hc.image continuous_fst) hB' hm' (((hH.inv fun a ↦ (hHpos a).ne').pow 2).mul hV₀)
    (hH.pow 2) hW' c sw hst
  have hvQ : (v : CT → ℂ) = Q := by
    rw [hv, hsw, hQ]
    rfl
  have hQs (a : ℝ) : ∃ s : S, (s : Space → ℂ) = Q ∘ scalarSliceMap a :=
    ⟨scalarSchwartzSlice v a, funext fun y ↦ by rw [scalarSchwartzSlice_apply, hvQ]; rfl⟩
  obtain ⟨hQ₂, hQnorm⟩ := memLp_and_scalarL2Norm_eq_of_schwartz_spatial_slices
    (hvQ ▸ v.continuous.measurable) hQs hsum.1
  refine ⟨hQ₂, ?_⟩
  rw [hQnorm, scalarL2Norm_eq_lpNorm hsum.1.aestronglyMeasurable]
  rw [lpNorm_const_smul_two, lpNorm_const_smul_two, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
  have e₁ := h₁b.trans (hfsn.le.trans hfbd)
  have e₂ := mul_le_mul_of_nonneg_left (h₂b.trans
    (mul_le_mul_of_nonneg_left (hfgn.le.trans hGbd) hC₁)) (show (0 : ℝ) ≤ 2 by norm_num)
  have e₃ := h₃H.2.trans (h₃b.trans (mul_le_mul_of_nonneg_left (hfwn.le.trans hwW) hC₂))
  have e₄ := mul_le_mul_of_nonneg_left (h₄H.2.trans
    (h₄b.trans (mul_le_mul_of_nonneg_left (hfwn.le.trans hwW) hC₁))) (abs_nonneg (2 * c))
  have e₅ := h₅H.2.trans (h₅Fb.trans h₅b)
  have e₆ := h₆H.2.trans (h₆Fb.trans (h₆b.trans
    (mul_le_mul_of_nonneg_left (hsn.le.trans hwW) (by positivity))))
  have htot := hsum.2.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    e₁ e₂) e₃) e₄) e₅) e₆)
  change lpNorm (scalarSpatialFourier Q) 2 volume ≤ _
  refine htot.trans ?_
  change L + 2 * (C₁ * (C₀ * W + L)) + C₂ * W + |2 * c| * (C₁ * W) + Cm * W +
    2 * K * W ≤ (1 + 2 * C₁ * (C₀ + 1) + C₂ + |2 * c| * C₁ + Cm + 2 * K) * (W + L)
  have hextra : 0 ≤ (1 + 2 * C₁) * W + (2 * C₁ * C₀ + C₂ + |2 * c| * C₁ + Cm + 2 * K) * L :=
    add_nonneg (mul_nonneg (by positivity) hW₀) (mul_nonneg (by positivity) hL₀)
  linear_combination hextra


/-- On every actual compact graph test, the saturated transport is
controlled by the original test norms with a support-independent constant. -/
theorem exists_graph_adjoint_saturated_transport_le_original_residual
    {t₀ r R K δ c : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (p : ℕ) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {V : ST → ℝ} {P : ℝ → ℝ},
      ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R) →
      ContDiffOn ℝ ∞ P (Ioi t₀) →
      (∀ a > t₀, |(p : ℝ) * P a ^ (p - 1)| ≤ K) →
      (∀ z : ST, t₀ < z.1 →
        |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) P z| ≤ K) →
      ∀ {w : CT → ℂ}, ContDiff ℝ ∞ w → HasCompactSupport w →
        (∀ x ∈ tsupport w, t₀ < x.1) → (∀ x ∈ tsupport w, 0 ≤ x.1) →
        let H := carrierScale h δ
        let B i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
        let m i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
        let Pc := scalarShiftedOperator B m (fun x ↦ graphTrialOscillatorPotential p H P (F x) +
          graphAdjointExtendedPotential t₀ hr hrR p ψ V H P (F x)) c
        let Z := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
          scalarSpatialFourier (scalarTimeWeight H (scalarTransport B w)) z
        MemLp Z 2 volume ∧ lpNorm Z 2 volume ≤ C *
          (scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) +
            scalarL2Norm (Pc w)) := by
  obtain ⟨C, hC, hres⟩ := exists_graph_adjoint_weighted_carrier_residual_le (c := c)
    hr hrR hn hψ hs hd hslo hdlo p hK hδ hmK
  obtain ⟨D, hD, hcompare⟩ := exists_graph_adjoint_carrierQ_transport_compare (δ := δ)
    hr hrR hn hψ hs hd hslo hdlo
  let A := Real.sqrt (2 * (9 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨D + A + C, by positivity, ?_⟩
  intro h hh hh₁ V P hV hP hPK hWK w hw hc hwt hw₀ H B m Pc Z
  let W := scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z)
  let L := scalarL2Norm (Pc w)
  let u := adjointCarrierQPhysical hw hc H
  let Q := scalarTimeWeight (fun a ↦ H a ^ 2) (Pc u)
  obtain ⟨hZ, hZb⟩ := hcompare hh.le hw hc hwt
  have hE := graph_adjoint_carrierQ_transport_le_bracket_and_residual hr hrR p
    (graph_fixed_smooth hψ) hV hP (fun z hz ↦ hs.trans_le (hslo z hz))
    (fun z hz ↦ hd.trans_le (hdlo z hz)) hK hmK hWK hPK hh hh₁ hδ c hw hc hwt hw₀
  change scalarL2Norm (scalarTimeWeight H (scalarTransport B u)) ≤ A * W + scalarL2Norm Q at hE
  obtain ⟨_, hQ⟩ := hres hh hh₁ hV hP hPK hWK hw hc hwt hw₀
  change scalarL2Norm Q ≤ C * (W + L) at hQ
  have hW : scalarL2Norm w ≤ W := by
    apply le_of_sq_le_sq _ (scalarL2Norm_nonneg _)
    change _ ≤ scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) ^ 2
    rw [(scalarBracketFrequency_plancherel hw hc).2]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨hZ, hZb.trans ?_⟩
  have hL : 0 ≤ L := scalarL2Norm_nonneg _
  calc
    _ ≤ A * W + C * (W + L) + D * W :=
      add_le_add (hE.trans (add_le_add le_rfl hQ)) (mul_le_mul_of_nonneg_left hW hD)
    _ = (D + A) * W + C * (W + L) := by ring
    _ ≤ (D + A) * (W + L) + C * (W + L) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL) (add_nonneg hD hA)) le_rfl
    _ = (D + A + C) * (W + L) := (add_mul _ _ _).symm


private theorem graph_global_drift_slice_bounds
    {t₀ η r R : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    {ψ : ST → ℝ} {n : WithTop ℕ} (hn : 8 ≤ n)
    (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    let B (i : Fin 3) (z : CT) := graphGlobalDrift t₀ η hr hrR ψ (F z) i
    (∀ i, ContDiff ℝ ∞ (B i)) ∧
    (∀ i a, tsupport (B i ∘ scalarSliceMap a) ⊆ tsupport (graphSourceCutoff hr hrR)) ∧
    ∃ J ≥ (0 : ℝ), ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (B i ∘ scalarSliceMap a) y‖ ≤ J := by
  intro B
  have hB := (contDiff_graph_global_metric hη hr hrR (graph_fixed_smooth hψ)
    (fun z hz ↦ hs.trans_le (hslo z hz)) (fun z hz ↦ hd.trans_le (hdlo z hz))).1
  have hcoord (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space ↦ x i) :=
    ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff)
  have he (i : Fin 3) (a : ℝ) : B i ∘ scalarSliceMap a =
      fun y ↦ graphAdjointExtendedDrift t₀ hr hrR ψ i (graphCoefficientTime t₀ η a, y) := by
    funext y
    exact graph_global_drift_apply hr hrR ψ (a, y) i
  refine ⟨fun i ↦ ((hcoord i).comp hB).comp graphTrialProductChart.symm.contDiff, fun i a ↦ ?_, ?_⟩
  · rw [he]
    exact graph_extended_drift_time_jet_support hr hrR ψ i (graphCoefficientTime t₀ η a) 0
  · have hjets := (graph_adjoint_extended_metric_jets hr hrR (fun _ _ ↦ le_rfl)
      ((by decide : (0 : WithTop ℕ) ≤ 8).trans hn) hψ hs hd hslo hdlo (m := 0) (by decide)).1
    choose C hC hbd using fun i ↦ (hjets i).bounds
    let J := ∑ i : Fin 3, ∑ j ∈ Finset.range 9, C i j
    refine ⟨J, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j, ?_⟩
    intro i a j hj y
    rw [he]
    have hj' : (j : WithTop ℕ) ≤ 8 := by exact_mod_cast hj
    have hb := hbd i j (hj'.trans hn) _ (lt_graph_coefficient_time hη a) y
    simp only [one_pow, mul_one] at hb
    exact hb.trans ((Finset.single_le_sum (fun j _ ↦ hC i j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
        (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hC k j)
          (Finset.mem_univ i)))

/-- The carrier closure on compact tests of the actual graph adjoint.
The time retraction is fixed before the tests, and the original spatial
bracket and source norms control all carrier outputs. -/
theorem physical_carrier_closure_of_graph
    {t₀ η r R K δ c : ℝ} (hη : 0 < η) (hstart : t₀ + 2 * η < 0)
    (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : ST), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    {χ : ℝ → ℝ} {K₀ L : ℝ}
    (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K₀ → χ a = 1) (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {V : ST → ℝ} {θ : ℝ → ℝ},
      ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) R) →
      (∀ a, HasDerivAt θ ((carrierScale h δ a)⁻¹) a) →
      (∀ z : ST, t₀ < z.1 →
        |graphAdjointExtendedPotential t₀ hr hrR p ψ V (carrierScale h δ) (P ∘ θ) z| ≤ K) →
      ∀ {w : CT → ℂ}, ContDiff ℝ ∞ w → HasCompactSupport w →
        (∀ x ∈ tsupport w, 0 ≤ x.1) →
      let H := carrierScale h δ
      let B i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
      let m i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
      let f := scalarShiftedOperator B m (fun x ↦ graphTrialOscillatorPotential p H (P ∘ θ) (F x) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H (P ∘ θ) (F x)) c w
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ B c δ w x).1
      let v := fun x ↦ (physicalCarrierAmplitudes p P g H θ B c δ w x).2
      let Uq := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier u z
      let Usp := fun z : ST ↦ scalarBracketFrequency z.2 • adjointLowFourier χ H u z
      let Ut := adjointLowFourierTime χ h δ u
      let err := fun z : ST ↦ scalarSpatialFourier w z - g (θ z.1) • adjointLowFourier χ H u z
      let A := scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) +
        scalarL2Norm f
      HasCompactSupport u ∧ HasCompactSupport v ∧
      MemLp Uq 2 volume ∧ MemLp Usp 2 volume ∧ MemLp Ut 2 volume ∧ MemLp err 2 volume ∧
      lpNorm Uq 2 volume + scalarL2Norm v + lpNorm Usp 2 volume + lpNorm Ut 2 volume ≤ C * A ∧
      lpNorm err 2 volume ≤ C * h * A := by
  have hs' z hz := hs.trans_le (hslo z hz)
  have hd' z hz := hd.trans_le (hdlo z hz)
  have hψ' := graph_fixed_smooth hψ
  let B' (i : Fin 3) (z : CT) := graphGlobalDrift t₀ η hr hrR ψ (F z) i
  let m' (i j : Fin 3) := graphGlobalMatrix t₀ η hr hrR ψ i j ∘ F
  obtain ⟨hB', hBs, J, hJ, hBj⟩ := graph_global_drift_slice_bounds hη hr hrR hn hψ hs hd hslo hdlo
  obtain ⟨C, hC, hcarrier⟩ := physical_carrier_closure (b₀ := fun _ _ ↦ 0) (d := B') (c := c)
    hp ho hP hg h₀ (graph_source_cutoff_spec hr hrR).2.1 hJ (fun _ ↦ contDiff_const)
    hB' hBs (fun _ _ ↦ by simpa only [abs_zero] using hJ)
    hBj hK₀ hχ hχb hone hzero hL hlog (zero_le_one.trans hK) hδ
  obtain ⟨Cz, hCz, hZ⟩ := exists_graph_adjoint_saturated_transport_le_original_residual
    (c := c) hr hrR hn hψ hs hd hslo hdlo p hK hδ hmK
  refine ⟨C * (Cz + 1), mul_nonneg hC (by positivity), ?_⟩
  intro h hh hh₁ V θ hV hθ' hWK w hw hc hw₀ H B m f u v Uq Usp Ut err A
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hHne (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hθ : ContDiff ℝ ∞ θ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ' a).differentiableAt, ?_⟩
    rw [show deriv θ = fun a ↦ (H a)⁻¹ from funext fun a ↦ (hθ' a).deriv]
    exact hH.inv hHne
  have hPθ := (oscillator_contDiff hP hg).1.comp hθ
  let W' := graphGlobalPotential t₀ η hr hrR p ψ V H (P ∘ θ) ∘ F
  have hW' : ContDiff ℝ ∞ W' :=
    (contDiff_graph_global_potential hη hr hrR p hψ' hV hH.contDiffOn hPθ.contDiffOn
      (fun a _ ↦ hHne a) hs' hd').comp graphTrialProductChart.symm.contDiff
  have hm' (i j : Fin 3) : ContDiff ℝ ∞ (m' i j) :=
    ((contDiff_graph_global_metric hη hr hrR hψ' hs' hd').2 i j).comp graphTrialProductChart.symm.contDiff
  have hm'K (i j : Fin 3) (z : CT) : |m' i j z| ≤ K :=
    hmK i j _ (lt_graph_coefficient_time hη (F z).1)
  have hW'K (z : CT) : |W' z| ≤ K :=
    hWK _ (lt_graph_coefficient_time hη (F z).1)
  let U : Set CT := Ioi (t₀ + 2 * η) ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hwU : tsupport w ⊆ U := fun x hx ↦ ⟨hstart.trans_le (hw₀ x hx), mem_univ _⟩
  have htime (z : CT) (hz : z ∈ U) : graphCoefficientTime t₀ η z.1 = z.1 :=
    graph_coefficient_time_eq hη hz.1.le
  have hBe (i : Fin 3) : EqOn (B' i) (B i) U := by
    intro z hz
    simp only [B', B, graph_global_drift_apply, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact htime z hz
  have hme (i j : Fin 3) : EqOn (m' i j) (m i j) U := by
    intro z hz
    simp only [m', m, graphGlobalMatrix, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact htime z hz
  have hWe : EqOn W' (graphAdjointExtendedPotential t₀ hr hrR p ψ V H (P ∘ θ) ∘ F) U := by
    intro z hz
    simp only [W', graphGlobalPotential, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact htime z hz
  have hpot : EqOn (fun z : CT ↦ (H z.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ z.1) ^ (p - 1)) + W' z)
      (fun z ↦ graphTrialOscillatorPotential p H (P ∘ θ) (F z) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ V H (P ∘ θ) (F z)) U := by
    intro z hz
    have he : (F z).1 = z.1 := rfl
    simp only [graphTrialOscillatorPotential, Function.comp_apply, he, hWe hz, div_eq_mul_inv,
      inv_pow, mul_comm ((H z.1 ^ 2)⁻¹)]
  obtain ⟨hDe, hfe⟩ := scalar_adjoint_images_eq_of_eqOn_tsupport hU hwU c hBe hme hpot
  have hAmp :
      physicalCarrierAmplitudes p P g H θ B' c δ w = physicalCarrierAmplitudes p P g H θ B c δ w := by
    exact congrArg (fun D : CT → ℂ ↦ fun x : CT ↦
      let z := H x.1 • (D x + (c + δ / 2) • w x)
      let uv := carrierInverse p P g (θ x.1) (w x) z
      (uv.1, (H x.1)⁻¹ • uv.2)) hDe
  have ht0 : t₀ < 0 := (lt_add_of_pos_right t₀ (by positivity : 0 < 2 * η)).trans hstart
  obtain ⟨hz, hzb⟩ := hZ hh hh₁ hV hPθ.contDiffOn (fun a _ ↦ hPK (θ a)) hWK hw hc
    (fun x hx ↦ ht0.trans_le (hw₀ x hx)) hw₀
  have hA : 0 ≤ A := add_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _)
  let E := (Cz + 1) * A
  have hAE : A ≤ E := by dsimp only [E]; nlinarith only [mul_nonneg hCz hA]
  have hEB : 0 ≤ E := hA.trans hAE
  have hWlp := (scalarBracketFrequency_plancherel hw hc).1
  have hWB : lpNorm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) 2 volume ≤ E := by
    rw [← scalarL2Norm_eq_lpNorm hWlp.aestronglyMeasurable]
    exact (le_add_of_nonneg_right (scalarL2Norm_nonneg f)).trans hAE
  have hfB : scalarL2Norm f ≤ E :=
    (le_add_of_nonneg_left (scalarL2Norm_nonneg
      (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z))).trans hAE
  have hZB := hzb.trans (show Cz * A ≤ E by dsimp only [E]; linarith only [hA])
  have hwf (x : CT) (hx : x.1 < 0) : w x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦ (not_le_of_gt hx) (hw₀ x ht)
  have hCl := hcarrier (h := h) (B := E) (θ := θ) (m := m') (W₀ := W') (w := w)
    hh hh₁ hEB hθ' hm' hm'K hW' hW'K hw hc hwf
  dsimp only at hCl
  simp only [zero_add] at hCl
  change scalarTransport (fun i x ↦ B' i x) w = scalarTransport B w at hDe
  change scalarShiftedOperator (fun i x ↦ B' i x) m'
    (fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W' x)
    c w = f at hfe
  change physicalCarrierAmplitudes p P g (carrierScale h δ) θ (fun i x ↦ B' i x) c δ w =
    physicalCarrierAmplitudes p P g H θ B c δ w at hAmp
  rw [hfe] at hCl
  simp only [hDe, hAmp] at hCl
  obtain ⟨hu, hv, hUq, hUsp, hUt, herr, hmain, herror⟩ := hCl hz hWB hZB hfB
  refine ⟨hu, hv, hUq, hUsp, hUt, herr, ?_, ?_⟩
  · simpa only [E, mul_assoc] using hmain
  · calc
      lpNorm err 2 volume ≤ C * h * E := herror
      _ = C * (Cz + 1) * h * A := by dsimp only [E]; ring

end NLW
