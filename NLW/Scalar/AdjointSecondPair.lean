module

public import NLW.Scalar.AdjointWeightedPairing
public import NLW.Scalar.AdjointCoercivity
public import NLW.Scalar.AdjointLowPair
public import Mathlib.Analysis.Distribution.FourierMultiplier
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.AdjointWeightedPairing
import all NLW.Scalar.CarrierCutoff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The saturated test for the second adjoint carrier pairing -/

public section

open Filter MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace NLW

variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "CT" => ScalarCoordinates n
local notation "FT" => ℝ × Y

/-- The physical Fourier symbol of the saturated carrier multiplier preserves Schwartz space
at every fixed value of the scale. -/
theorem hasTemperateGrowth_carrierQ_angular (H : ℝ) :
    (fun ξ : Y ↦ carrierQ H (adjointAngularFrequency ξ)).HasTemperateGrowth := by
  let A := 1 + H ^ 2
  let k := H / Real.sqrt A
  have hA : 0 < A := by dsimp [A]; positivity
  have hc (ξ : Y) : 1 + (H * japaneseBracket ξ) ^ 2 = A * (1 + ‖k • ξ‖ ^ 2) := by
    rw [japaneseBracket, mul_pow, Real.sq_sqrt (by positivity), norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    dsimp [k]
    rw [div_pow, Real.sq_sqrt hA.le]
    field_simp [hA.ne']
    dsimp [A]
    ring
  have he (ξ : Y) : carrierQ H ξ =
      (1 + ‖ξ‖ ^ 2) ^ (1 / (2 : ℝ)) *
        ((Real.sqrt A)⁻¹ * (1 + ‖k • ξ‖ ^ 2) ^ (-(1 / (2 : ℝ))) ) := by
    rw [carrierQ, hc, Real.sqrt_mul hA.le, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, japaneseBracket, div_eq_mul_inv, mul_inv_rev,
      mul_comm (Real.sqrt A)⁻¹]
  change (fun ξ : Y ↦ carrierQ H (adjointAngularFrequency ξ)).HasTemperateGrowth
  simp_rw [he]
  have h₁ : (fun ξ : Y ↦ adjointAngularFrequency ξ).HasTemperateGrowth := by
    change (fun ξ : Y ↦ (2 * Real.pi) • ξ).HasTemperateGrowth
    fun_prop
  have h₂ : (fun ξ : Y ↦ k • adjointAngularFrequency ξ).HasTemperateGrowth :=
    (show (fun ξ : Y ↦ k • ξ).HasTemperateGrowth by fun_prop).comp h₁
  have hconst : (fun _ : Y ↦ (Real.sqrt A)⁻¹).HasTemperateGrowth := by fun_prop
  exact ((Function.hasTemperateGrowth_one_add_norm_sq_rpow Y _).comp h₁).mul
    (hconst.mul
      ((Function.hasTemperateGrowth_one_add_norm_sq_rpow Y _).comp h₂))

/-- The actual spatial carrier cutoff on a Schwartz slice, with frequency
`η = 2πξ` in the symbol and Mathlib's frequency `ξ` in the transform. -/
@[expose] noncomputable def adjointCarrierQSchwartz (H : ℝ) :
    𝓢(Y, ℂ) →L[ℂ] 𝓢(Y, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : Y ↦ (carrierQ H (adjointAngularFrequency ξ) : ℂ))

/-- A scalar depending only on time commutes with the saturated cutoff on
each spatial slice. This applies to the carrier scale and the rapid potential. -/
theorem adjointCarrierQSchwartz_real_smul (H r : ℝ) (f : 𝓢(Y, ℂ)) :
    adjointCarrierQSchwartz H (r • f) = r • adjointCarrierQSchwartz H f :=
  (adjointCarrierQSchwartz H).map_smul_of_tower r f

/-- The Fourier transform of the saturated Schwartz test is exactly the
original Fourier transform multiplied by the physical carrier symbol. -/
theorem fourier_adjointCarrierQSchwartz_apply (H : ℝ) (f : 𝓢(Y, ℂ)) (ξ : Y) :
    𝓕 (adjointCarrierQSchwartz H f) ξ = carrierQ H (adjointAngularFrequency ξ) • (𝓕 f) ξ := by
  have hs : (fun ξ : Y ↦ (carrierQ H (adjointAngularFrequency ξ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_carrierQ_angular H)
  rw [adjointCarrierQSchwartz, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hs,
    smul_eq_mul, Complex.real_smul]

/-- The spatially nonlocal carrier test can be approximated in the Schwartz topology
by smooth compact spatial tests. Any continuous Schwartz operator converges on
the same approximating family. -/
theorem mem_closure_graph_adjointCarrierQSchwartz (H : ℝ) (f : 𝓢(Y, ℂ))
    {E : Type*} [TopologicalSpace E] (A : 𝓢(Y, ℂ) → E) (hA : Continuous A) :
    (adjointCarrierQSchwartz H f, A (adjointCarrierQSchwartz H f)) ∈
      closure ((fun g : 𝓢(Y, ℂ) ↦ (g, A g)) ''
        {g : 𝓢(Y, ℂ) | HasCompactSupport (g : Y → ℂ)}) :=
  mem_closure_image (continuous_id.prodMk hA).continuousAt
    (SchwartzMap.dense_hasCompactSupport (adjointCarrierQSchwartz H f))

/-- A spatial slice of a compact spacetime test has compact spatial support. -/
theorem carrier_slice_compact {w : CT → ℂ} (hc : HasCompactSupport w) (a : ℝ) :
    HasCompactSupport (w ∘ scalarSliceMap a) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  apply HasCompactSupport.of_support_subset_isCompact
    (K := e ⁻¹' (Prod.snd '' tsupport w))
    (e.toHomeomorph.isCompact_preimage.mpr (hc.image continuous_snd))
  exact fun y hy ↦ ⟨(a, WithLp.ofLp y), subset_tsupport w hy, rfl⟩

/-- The spatial slice map is smooth in the spatial variable. -/
theorem carrier_slice_smooth (a : ℝ) : ContDiff ℝ ∞ (scalarSliceMap (n := n) a) :=
  contDiff_const.prodMk (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).contDiff

/-- Apply the saturated cutoff to the spatial slice of a smooth compact
spacetime test. Its physical spatial support need not be compact. -/
@[expose] noncomputable def adjointCarrierQTest {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (H : ℝ → ℝ) (a : ℝ) : 𝓢(Y, ℂ) :=
  adjointCarrierQSchwartz (H a)
    ((carrier_slice_compact hc a).toSchwartzMap (hw.comp (carrier_slice_smooth a)))

/-- The cutoff preserves vanishing of a whole spatial slice, so the
time interval occupied by the original test is preserved. -/
theorem adjointCarrierQTest_eq_zero_of_slice_eq_zero {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (H : ℝ → ℝ) (a : ℝ)
    (ha : ∀ y, w (a, y) = 0) : adjointCarrierQTest hw hc H a = 0 := by
  unfold adjointCarrierQTest
  rw [show (carrier_slice_compact hc a).toSchwartzMap
      (hw.comp (carrier_slice_smooth a)) = 0 by
    ext y
    exact ha (WithLp.ofLp y)]
  exact map_zero _

/-- The physical Fourier profile of the actual saturated test. -/
theorem fourier_adjointCarrierQTest_apply {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (H : ℝ → ℝ) (a : ℝ) (ξ : Y) :
    𝓕 (adjointCarrierQTest hw hc H a) ξ =
      carrierQ (H a) (adjointAngularFrequency ξ) • scalarSpatialFourier w (a, ξ) := by
  rw [adjointCarrierQTest, fourier_adjointCarrierQSchwartz_apply, SchwartzMap.fourier_coe]
  rfl

/-- Time differentiation of the actual saturated test in Fourier coordinates.
The time dependence of the symbol contributes the cubic saturation term
after multiplication by the scale. -/
theorem hasDerivAt_fourier_adjointCarrierQTest {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (h δ a : ℝ) (ξ : Y) :
    let H := carrierScale h δ
    let Q := carrierQ (H a) (adjointAngularFrequency ξ)
    let R := carrierR (H a) (adjointAngularFrequency ξ)
    HasDerivAt (fun t ↦ 𝓕 (adjointCarrierQTest hw hc H t) ξ)
      (Q • scalarSpatialFourier (scalarTimeDeriv w) (a, ξ) +
        (δ * Q * R ^ 2) • scalarSpatialFourier w (a, ξ)) a := by
  simp only [fourier_adjointCarrierQTest_apply]
  exact (hasDerivAt_carrierQ h δ a (adjointAngularFrequency ξ)).smul
    (hasDerivAt_scalarSpatialFourier_time hw hc a ξ)


local notation "Y₃" => EuclideanSpace ℝ (Fin 3)
local notation "FT₃" => ℝ × Y₃

/-- The physical spacetime field obtained from the saturated Schwartz slices. -/
@[expose] noncomputable def adjointCarrierQPhysical {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (H : ℝ → ℝ) (x : CT) : ℂ :=
  adjointCarrierQTest hw hc H x.1 (WithLp.toLp 2 x.2)

/-- The scalar spatial Fourier transform of the actual spacetime test is the
saturated profile on every slice. -/
theorem scalarSpatialFourier_adjointCarrierQPhysical {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (H : ℝ → ℝ) (p : FT) :
    scalarSpatialFourier (adjointCarrierQPhysical hw hc H) p =
      carrierQ (H p.1) (adjointAngularFrequency p.2) • scalarSpatialFourier w p := by
  rw [← fourier_adjointCarrierQTest_apply hw hc H p.1 p.2, SchwartzMap.fourier_coe]
  rfl

/-- The saturated spacetime field is jointly measurable. The inverse spatial
Fourier integral has a jointly measurable integrand. -/
theorem measurable_adjointCarrierQPhysical {w : CT → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) {H : ℝ → ℝ} (hH : Measurable H) :
    Measurable (adjointCarrierQPhysical hw hc H) := by
  let k (z : FT) := carrierQ (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier w z
  have hk : Measurable k := ((measurable_carrierQ (E := Y) hH).comp
    (adjointAngularCoordinates (n := n)).measurable).smul
      (measurable_scalarSpatialFourier hw.continuous)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have he (x : CT) : adjointCarrierQPhysical hw hc H x = 𝓕⁻ (fun ξ ↦ k (x.1, ξ)) (e x.2) := by
    unfold adjointCarrierQPhysical
    rw [show (fun ξ ↦ k (x.1, ξ)) =
        ((𝓕 (adjointCarrierQTest hw hc H x.1) : 𝓢(Y, ℂ)) : Y → ℂ) from
      funext fun ξ ↦ (fourier_adjointCarrierQTest_apply hw hc H x.1 ξ).symm]
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    rfl
  rw [show adjointCarrierQPhysical hw hc H = fun x : CT ↦ ∫ ξ : Y,
      Complex.exp ((↑(2 * Real.pi * inner ℝ ξ (e x.2)) : ℂ) * Complex.I) •
        k (x.1, ξ) from funext fun x ↦ (he x).trans (Real.fourierInv_eq' _ _)]
  have hphase : Continuous (fun p : CT × Y ↦ Complex.exp
      ((↑(2 * Real.pi * inner ℝ p.2 (e p.1.2)) : ℂ) * Complex.I)) := by
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_snd.inner (e.continuous.comp
          (continuous_snd.comp continuous_fst))))).mul continuous_const))
  have hm := hphase.measurable.smul (hk.comp (measurable_fst.fst.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Spatial Plancherel for the actual saturated spacetime test. Both the test
and its Fourier profile are square integrable on the full spacetime. -/
theorem adjointCarrierQPhysical_plancherel {w : ScalarCoordinates 3 → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) {H : ℝ → ℝ} (hH : Measurable H) :
    let u := adjointCarrierQPhysical hw hc H
    let F := fun p : FT₃ ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) • scalarSpatialFourier w p
    MemLp u 2 volume ∧ scalarL2Norm u = lpNorm F 2 volume := by
  intro u F
  have hum : Measurable u := measurable_adjointCarrierQPhysical hw hc hH
  have hF := (memLp_adjoint_carrierQ_of_test H hH hw hc).1
  have hFi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hs (a : ℝ) : (∫ y : Fin 3 → ℝ, ‖u (a, y)‖ ^ 2) =
      ∫ ξ : Y₃, ‖F (a, ξ)‖ ^ 2 := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
    rw [← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      e.symm.toHomeomorph.measurableEmbedding (fun y ↦ ‖u (a, y)‖ ^ 2)]
    change (∫ y : Y₃, ‖adjointCarrierQTest hw hc H a y‖ ^ 2) = _
    simp_rw [F, ← fourier_adjointCarrierQTest_apply hw hc H a]
    exact (SchwartzMap.integral_norm_sq_fourier (adjointCarrierQTest hw hc H a)).symm
  have hui : Integrable (fun p ↦ ‖u p‖ ^ 2) volume := by
    rw [Measure.volume_eq_prod] at hFi ⊢
    apply (integrable_prod_iff (hum.norm.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨.of_forall fun a ↦ ?_, ?_⟩
    · let f := adjointCarrierQTest hw hc H a
      have hf : Integrable (fun x : Y₃ ↦ ‖f x‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2 (by norm_num) volume)
      exact (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_of_integrable hf
    · simpa only [Real.norm_of_nonneg (sq_nonneg _), hs] using hFi.integral_prod_left
  refine ⟨(memLp_two_iff_integrable_sq_norm hum.aestronglyMeasurable).mpr hui, ?_⟩
  rw [← scalarL2Norm_eq_lpNorm hF.aestronglyMeasurable, scalarL2Norm, scalarL2Norm]
  congr 1
  rw [Measure.volume_eq_prod] at hui hFi
  rw [Measure.volume_eq_prod ℝ (Fin 3 → ℝ), Measure.volume_eq_prod ℝ Y₃]
  rw [integral_prod _ hui, integral_prod _ hFi]
  simp only [hs, F]

/-- The once-weighted transport of the saturated test in physical Fourier
coordinates. The spatial drift uses its Weyl coefficient in angular coordinates. -/
@[expose] noncomputable def adjointCarrierQWeightedDrift {w : ScalarCoordinates 3 → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (h δ : ℝ) (σ : Measure Y₃)
    (q : ℝ → Y₃ → Y₃ → ℂ) (p : FT₃) : ℂ :=
  let H := carrierScale h δ
  H p.1 •
    (deriv (fun a ↦ 𝓕 (adjointCarrierQTest hw hc H a) p.2) p.1 +
      weylFourierOp σ (q p.1)
        (fun ξ ↦ adjointAngularProfile
          (fun r : FT₃ ↦ 𝓕 (adjointCarrierQTest hw hc H r.1) r.2) (p.1, ξ))
        (adjointAngularFrequency p.2))

/-- Move the cutoff past the weighted transport of the actual saturated test.
The comparison term is precisely the Fourier field in
`adjointCarrierTransportNorm`. -/
theorem adjointCarrierQWeightedDrift_eq {σ : Measure Y₃}
    {q : ℝ → Y₃ → Y₃ → ℂ} {B : Fin 3 → ScalarCoordinates 3 → ℝ}
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h δ : ℝ) (p : FT₃)
    (hD : scalarSpatialFourier (scalarTransport B w) p =
      scalarSpatialFourier (scalarTimeDeriv w) p +
        weylFourierOp σ (q p.1) (fun ξ ↦ adjointAngularProfile
          (scalarSpatialFourier w) (p.1, ξ)) (adjointAngularFrequency p.2))
    (hq : Integrable (fun z ↦ q p.1 z (adjointAngularFrequency p.2 - (1 / 2 : ℝ) • z) *
      adjointAngularProfile (scalarSpatialFourier w) (p.1, adjointAngularFrequency p.2 - z)) σ)
    (hqQ : Integrable (fun z ↦ q p.1 z (adjointAngularFrequency p.2 - (1 / 2 : ℝ) • z) *
      ((carrierQ (carrierScale h δ p.1) (adjointAngularFrequency p.2 - z) : ℂ) *
        adjointAngularProfile (scalarSpatialFourier w) (p.1, adjointAngularFrequency p.2 - z))) σ) :
    adjointCarrierQWeightedDrift hw hc h δ σ q p =
      carrierR (carrierScale h δ p.1) (adjointAngularFrequency p.2) •
        scalarSpatialFourier (scalarTransport B w) p +
      adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier w) p := by
  let H := carrierScale h δ
  let η := adjointAngularFrequency p.2
  let v := adjointAngularProfile (scalarSpatialFourier w)
  have hv (t : ℝ) : v (t, η) = scalarSpatialFourier w (t, p.2) := by
    change adjointAngularProfile (scalarSpatialFourier w)
      (adjointAngularCoordinates (t, p.2)) = _
    rw [adjointAngularProfile, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  have hvd : HasDerivAt (fun t ↦ v (t, η))
      (scalarSpatialFourier (scalarTimeDeriv w) p) p.1 := by
    simp only [hv]
    exact hasDerivAt_scalarSpatialFourier_time hw hc p.1 p.2
  have hcut (t : ℝ) (ξ : Y₃) :
      adjointAngularProfile (fun r : FT₃ ↦ 𝓕 (adjointCarrierQTest hw hc H r.1) r.2) (t, ξ) =
        carrierQ (H t) ξ • v (t, ξ) := by
    simp only [adjointAngularProfile, Function.comp_apply, v]
    rw [fourier_adjointCarrierQTest_apply]
    have ht : (adjointAngularCoordinates.symm (t, ξ)).1 = t := rfl
    have hx : adjointAngularFrequency (adjointAngularCoordinates.symm (t, ξ)).2 = ξ :=
      congrArg Prod.snd (adjointAngularCoordinates.apply_symm_apply (t, ξ))
    rw [hx, show H (adjointAngularCoordinates.symm (t, ξ)).1 = H t from congrArg H ht]
  have he := carrierScale_smul_transport_commutator_fourier q v h δ p.1 η
    hvd.differentiableAt hq hqQ
  simp only [hvd.deriv] at he
  have hD' : scalarSpatialFourier (scalarTimeDeriv w) p +
      weylFourierOp σ (q p.1) (fun x ↦ v (p.1, x)) η =
        scalarSpatialFourier (scalarTransport B w) p := hD.symm
  have hcut' : (fun x ↦ carrierQ (H p.1) x • v (p.1, x)) =
      fun x ↦ adjointAngularProfile
        (fun r : FT₃ ↦ 𝓕 (adjointCarrierQTest hw hc H r.1) r.2) (p.1, x) :=
    funext fun x ↦ (hcut p.1 x).symm
  have ht : (fun t ↦ carrierQ (H t) η • v (t, η)) =
      fun t ↦ 𝓕 (adjointCarrierQTest hw hc H t) p.2 := by
    funext t
    rw [hv, fourier_adjointCarrierQTest_apply]
  rw [ht, hD', hcut'] at he
  rw [smul_sub, smul_smul] at he
  apply sub_eq_iff_eq_add'.mp
  simpa only [adjointCarrierQWeightedDrift, adjointFirstWeightedCommutator, carrierR, ← hv, H, η, v]
    using he

/-- The first commutator bounds the error in recovering the carrier norm
from the transport of the actual saturated test. -/
theorem adjointCarrierTransportNorm_le_weightedDrift {σ : Measure Y₃} [SFinite σ]
    {q : ℝ → Y₃ → Y₃ → ℂ} {A : Y₃ → ℝ} {B : Fin 3 → ScalarCoordinates 3 → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {h : ℝ} (hh : 0 ≤ h) (δ : ℝ)
    (hqm : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ q p.1 p.2.1 p.2.2))
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hD : ∀ p : FT₃, scalarSpatialFourier (scalarTransport B w) p =
      scalarSpatialFourier (scalarTimeDeriv w) p +
        weylFourierOp σ (q p.1) (fun ξ ↦ adjointAngularProfile
          (scalarSpatialFourier w) (p.1, ξ)) (adjointAngularFrequency p.2))
    (hq : ∀ p : FT₃, Integrable (fun z ↦ q p.1 z (adjointAngularFrequency p.2 - (1 / 2 : ℝ) • z) *
      adjointAngularProfile (scalarSpatialFourier w) (p.1, adjointAngularFrequency p.2 - z)) σ)
    (hqQ : ∀ p : FT₃, Integrable
      (fun z ↦ q p.1 z (adjointAngularFrequency p.2 - (1 / 2 : ℝ) • z) *
        ((carrierQ (carrierScale h δ p.1) (adjointAngularFrequency p.2 - z) : ℂ) *
          adjointAngularProfile (scalarSpatialFourier w) (p.1, adjointAngularFrequency p.2 - z))) σ) :
    adjointCarrierTransportNorm (carrierScale h δ) B w ≤
      lpNorm (adjointCarrierQWeightedDrift hw hc h δ σ q) 2 volume +
        (|δ| + ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ) * adjointBracketNorm w := by
  let F := scalarSpatialFourier w
  let J := adjointFirstWeightedCommutator σ q h δ F
  let T := adjointCarrierQWeightedDrift hw hc h δ σ q
  let Z := fun p : FT₃ ↦ carrierR (carrierScale h δ p.1) (adjointAngularFrequency p.2) •
    scalarSpatialFourier (scalarTransport B w) p
  have hZ : Z = T - J := funext fun p ↦
    eq_sub_of_add_eq (adjointCarrierQWeightedDrift_eq hw hc h δ p (hD p) (hq p) (hqQ p)).symm
  have hF := memLp_scalarSpatialFourier_test hw hc
  obtain ⟨hJ, hJn⟩ := memLp_adjointFirstWeightedCommutator hqm hA hqA hI hh δ
    (measurable_scalarSpatialFourier hw.continuous) hF
  have hDw := isTest_transport hB (show IsTest w from ⟨hw, hc⟩)
  have hH : Continuous (carrierScale h δ) := by
    unfold carrierScale
    fun_prop
  have hZ₂ : MemLp Z 2 volume :=
    (memLp_adjoint_carrierR_physical hH.measurable
      (fun a ↦ mul_nonneg hh (Real.exp_pos _).le)
      (memLp_scalarSpatialFourier_test hDw.1 hDw.2)).1
  have hT : MemLp T 2 volume := by
    rw [show T = Z + J by rw [hZ, sub_add_cancel]]
    exact hZ₂.add hJ
  have hL := (scalarBracketFrequency_plancherel hw hc).1
  have hFn : lpNorm F 2 volume ≤ adjointBracketNorm w := by
    rw [adjointBracketNorm, scalarL2Norm_eq_lpNorm hL.aestronglyMeasurable,
      ← toReal_eLpNorm, ← toReal_eLpNorm]
    apply ENNReal.toReal_mono hL.eLpNorm_ne_top
    apply eLpNorm_mono_ae hF.aestronglyMeasurable
    refine .of_forall fun p ↦ ?_
    rw [norm_smul, ← japaneseBracket_adjointAngularFrequency,
      Real.norm_of_nonneg (japaneseBracket_pos _).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket _)
  change scalarL2Norm Z ≤ _
  rw [hZ, scalarL2Norm_eq_lpNorm (hT.sub hJ).aestronglyMeasurable]
  exact (lpNorm_sub_le hT (by norm_num)).trans
    (add_le_add_right (hJn.trans (mul_le_mul_of_nonneg_left hFn (by
      apply add_nonneg (abs_nonneg _)
      exact integral_nonneg fun z ↦ mul_nonneg (hA z) (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _)))) _)

/-- Smooth compact spacetime approximations to a Schwartz function preserve
its support restriction. The same approximations converge under every
continuous graph component. -/
theorem mem_closure_graph_schwartz_support
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [TopologicalSpace E] {S : Set X} (f : 𝓢(X, ℂ)) (hf : tsupport f ⊆ S)
    (A : 𝓢(X, ℂ) → E) (hA : Continuous A) :
    (f, A f) ∈ closure ((fun g : 𝓢(X, ℂ) ↦ (g, A g)) ''
      {g : 𝓢(X, ℂ) | HasCompactSupport (g : X → ℂ) ∧ tsupport g ⊆ S}) := by
  let b : ContDiffBump (0 : X) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : 𝓢(X, ℂ) :=
    (b.hasCompactSupport.smul_right (f' := fun _ : X ↦ (1 : ℂ))).toSchwartzMap
      (b.contDiff.smul contDiff_const)
  have hg : g 0 = 1 := by
    change b 0 • (1 : ℂ) = 1
    have hb : b 0 = 1 := b.eventuallyEq_one.eq_of_nhds
    rw [hb, one_smul]
  let v (ε : ℝ) := SchwartzMap.smulLeftCLM ℂ (fun x ↦ g (ε • x)) f
  have ht : Tendsto v (𝓝[({0} : Set ℝ)ᶜ] 0) (𝓝 f) :=
    (SchwartzMap.tendsto_smulLeftCLM_comp_smul f hg).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ((continuous_id.prodMk hA).continuousAt.tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine ⟨v ε, ⟨?_, ?_⟩, rfl⟩
  · have hgcs : HasCompactSupport (g : X → ℂ) :=
      b.hasCompactSupport.smul_right
    have hcs : HasCompactSupport (fun x ↦ g (ε • x)) := hgcs.comp_smul hε
    change HasCompactSupport (SchwartzMap.smulLeftCLM ℂ (fun x ↦ g (ε • x)) f : X → ℂ)
    rw [SchwartzMap.smulLeftCLM_apply (hcs.hasTemperateGrowth (by fun_prop))]
    exact hcs.smul_right
  · exact ((SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans Set.inter_subset_left).trans hf

/-- The first weighted pairing with the entire carrier scale on the
residual. In addition to the test norm, only the once-weighted spatial
derivatives of the test occur. -/
theorem scalarShiftedOperator_carrier_transport_sq_le_weighted_residual
    {B : Fin n → CT → ℝ} {b : Fin n → Fin n → CT → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    {V₀ : ℝ → ℝ} {W₀ : CT → ℝ} (hV₀ : Continuous V₀) (hW₀ : Continuous W₀)
    {K h δ : ℝ} (hK : 0 ≤ K) (hbK : ∀ i j x, |b i j x| ≤ K)
    (hVK : ∀ a, |V₀ a| ≤ K) (hWK : ∀ x, |W₀ x| ≤ K)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (c : ℝ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hfwd : ∀ x ∈ tsupport w, 0 ≤ x.1) :
    let H := carrierScale h δ
    let P := scalarShiftedOperator B b (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c w
    scalarL2Norm (scalarTimeWeight H (scalarTransport B w)) ^ 2 ≤
      2 * ((n : ℝ) * K * (∑ i, scalarL2Norm (scalarSpatialDeriv i (scalarTimeWeight H w)) ^ 2) +
        (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * scalarL2Norm w ^ 2 +
        scalarL2Norm (scalarTimeWeight (fun a ↦ H a ^ 2) P) * scalarL2Norm w) := by
  intro H P
  let U := scalarTimeWeight H w
  let T := scalarTimeWeight H (scalarTransport B w)
  let U₂ := scalarTimeWeight (fun a ↦ H a ^ 2) w
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hscale (x : CT) (hx : x ∈ tsupport w) : |H x.1| ≤ 1 := by
    rw [abs_of_pos (hHp _)]
    exact (carrierScale_mem_Icc hh.le hδ (hfwd x hx)).2.trans hh₁
  have tw : IsTest w := ⟨hw, hwc⟩
  have tU : IsTest U := scalarTimeWeight_isTest hH tw
  have tT : IsTest T := scalarTimeWeight_isTest hH (isTest_transport hB tw)
  have hU := scalarL2Norm_weight_le hH.continuous hw.continuous hwc
    (fun x hx ↦ hscale x (subset_tsupport w hx))
  let V : CT → ℝ := fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x
  have hV : Continuous V :=
    ((((hH.continuous.comp continuous_fst).inv₀ (fun x : CT ↦ (hHp x.1).ne')).pow 2).mul
      (hV₀.comp continuous_fst)).add hW₀
  have hA {v : CT → ℂ} (tv : IsTest v) :
      IsTest (scalarTransport B v + c • v) :=
    (isTest_transport hB tv).add (tv.const_smul c)
  have hP := (hA (hA tw)).add (isTest_divergence hb tw)
  have hPc : Continuous P := hP.1.continuous.add (hV.smul hw.continuous)
  have hPs : HasCompactSupport P := hP.2.add hwc.smul_left
  have hh₂ := (hH.continuous.pow 2).comp (continuous_fst : Continuous (Prod.fst : CT → ℝ))
  have hU₂c : Continuous U₂ := hh₂.smul hw.continuous
  have hP₂c : Continuous (scalarTimeWeight (fun a ↦ H a ^ 2) P) := hh₂.smul hPc
  have hP₂s : HasCompactSupport (scalarTimeWeight (fun a ↦ H a ^ 2) P) :=
    hPs.mono fun x hx hz ↦ hx (by simp only [scalarTimeWeight, hz, smul_zero])
  have hmove : scalarRealPairing P U₂ =
      scalarRealPairing (scalarTimeWeight (fun a ↦ H a ^ 2) P) w := by
    rw [scalarRealPairing_eq_testPairing hPc hU₂c hPs,
      scalarRealPairing_eq_testPairing hP₂c hw.continuous hP₂s, testPairing, testPairing]
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      simp only [U₂, scalarTimeWeight, map_smul, smul_apply]
  have hp := (neg_le_abs (scalarRealPairing P U₂)).trans
    (hmove ▸ abs_scalarRealPairing_le hP₂c hw.continuous hP₂s hwc)
  have hcross := (abs_scalarRealPairing_le tT.1.continuous tU.1.continuous tT.2 tU.2).trans
    (mul_le_mul_of_nonneg_left hU (scalarL2Norm_nonneg T))
  have habsorb : 2 * (δ + c) * scalarRealPairing T U ≤
      (1 / 2) * scalarL2Norm T ^ 2 + 2 * (δ + c) ^ 2 * scalarL2Norm w ^ 2 := by
    calc
      _ ≤ |2 * (δ + c) * scalarRealPairing T U| := le_abs_self _
      _ ≤ 2 * |δ + c| * (scalarL2Norm T * scalarL2Norm w) := by
        rw [abs_mul, abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left hcross (by positivity)
      _ ≤ _ := by
        have hs := sq_nonneg (scalarL2Norm T - 2 * (|δ + c| * scalarL2Norm w))
        rw [sub_sq, mul_pow, mul_pow, sq_abs] at hs
        nlinarith only [hs]
  have hspace := integral_scalar_spatial_energy_le hK (fun i j ↦ (hb i j).continuous) hbK tU
  have hpot :
      (∫ x : CT, (c ^ 2 + W₀ x) * ‖U x‖ ^ 2 + V₀ x.1 * ‖w x‖ ^ 2) ≤
        (c ^ 2 + 2 * K) * scalarL2Norm w ^ 2 := by
    have hI := integrable_sq_of_continuous_compact hw.continuous hwc
    have hIU := integrable_sq_of_continuous_compact tU.1.continuous tU.2
    have hWV : Integrable (fun x : CT ↦ (c ^ 2 + W₀ x) * ‖U x‖ ^ 2) :=
      ((continuous_const.add hW₀).mul (tU.1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (tU.2.mono fun x hx hz ↦ hx (by simp [hz]))
    have hVV : Integrable (fun x : CT ↦ V₀ x.1 * ‖w x‖ ^ 2) :=
      ((hV₀.comp continuous_fst).mul (hw.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hwc.mono fun x hx hz ↦ hx (by simp [hz]))
    rw [integral_add hWV hVV]
    have hWbd := integral_mono hWV (hIU.const_mul (c^2 + K)) (fun x ↦
      mul_le_mul_of_nonneg_right (add_le_add_right ((le_abs_self _).trans (hWK x)) _) (sq_nonneg _))
    have hVbd := integral_mono hVV (hI.const_mul K) (fun x ↦
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hVK x.1)) (sq_nonneg _))
    rw [integral_const_mul, ← scalarL2Norm_sq] at hWbd hVbd
    have hUbd := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (scalarL2Norm_nonneg _) hU 2) (show 0 ≤ c^2 + K by positivity)
    linarith only [hWbd, hVbd, hUbd]
  have he := scalarShiftedOperator_carrier_weighted_pairing hB hb hV₀ hW₀ hh δ c hw hwc
  change scalarRealPairing P U₂ =
    -scalarL2Norm T ^ 2 + 2 * (δ + c) * scalarRealPairing T U +
      (∫ x, ∑ i, ∑ j, b i j x *
        (scalarSpatialDeriv j U x * star (scalarSpatialDeriv i U x)).re) +
      ∫ x, (c ^ 2 + W₀ x) * ‖U x‖ ^ 2 + V₀ x.1 * ‖w x‖ ^ 2 at he
  change scalarL2Norm T ^ 2 ≤ _
  linarith only [he, hp, habsorb, hspace, hpot]

/-- The full second weighted drift commutator amplitude. Its terms are the
second time derivative of the saturated symbol, the slow derivative of the
drift coefficient, the mixed and double spatial commutators, and the terms
from differentiating the external scale. -/
@[expose] noncomputable def adjointSecondWeightedCommutator (σ : Measure Y₃)
    (q qt : ℝ → Y₃ → Y₃ → ℂ) (h δ : ℝ) (v : FT₃ → ℂ) (p : FT₃) : ℂ :=
  let R (a : ℝ) (x : Y₃) := carrierR (carrierScale h δ a) x
  let Rt (a : ℝ) (x : Y₃) := deriv (fun t ↦ R t x) a
  let Rtt (a : ℝ) (x : Y₃) := deriv (deriv (fun t ↦ R t x)) a
  let a := p.1
  let ξ := adjointAngularFrequency p.2
  let U (x : Y₃) := adjointAngularProfile v (a, x)
  let J (b : Y₃ → Y₃ → ℂ) (m : Y₃ → ℝ) :=
    weylFourierOp σ (adjointMultiplierCommutatorAmplitude b m) U ξ
  Rtt a ξ • v p + J (qt a) (R a) + (2 : ℝ) • J (q a) (Rt a) +
    weylPairIntegral σ σ
      (adjointWeylCommutatorAmplitude (q a)
        (adjointMultiplierCommutatorAmplitude (q a) (R a))) U ξ +
    (2 * δ) • (Rt a ξ • v p + J (q a) (R a)) + δ ^ 2 • (R a ξ • v p)

/-- The second weighted commutator has order zero in physical coordinates,
with the same moment constant as in angular coordinates. -/
theorem memLp_adjointSecondWeightedCommutator {σ : Measure Y₃} [SFinite σ]
    {q qt : ℝ → Y₃ → Y₃ → ℂ} {A : Y₃ → ℝ}
    {v : FT₃ → ℂ} {h : ℝ} (hh : 0 ≤ h) (δ : ℝ)
    (hqm : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ qt p.1 p.2.1 p.2.2))
    (hAm : Measurable A) (hA : ∀ z, 0 ≤ A z)
    (hq : ∀ a z, Differentiable ℝ (q a z))
    (hq₀ : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hq₁ : ∀ a z x, ‖fderiv ℝ (q a z) x‖ ≤ A z)
    (hqt₀ : ∀ a z x, ‖qt a z x‖ ≤ A z * japaneseBracket x)
    (hA₂ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) σ)
    (hA₃ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hA₄ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 4) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
    let F := adjointSecondWeightedCommutator σ q qt h δ v
    let N (k : ℕ) := ∫ z, A z * (2 * japaneseBracket z) ^ k ∂σ
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤
      (5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)) * lpNorm v 2 volume := by
  intro F N
  have hvA : MemLp (adjointAngularProfile v) 2 (adjointAngularMeasure 3) := by
    simpa only [one_smul] using
      (memLp_adjointAngularProfile_iff v (fun _ _ ↦ 1) 2).2 (by simpa only [one_smul] using hv₂)
  have hvA' : MemLp (adjointAngularProfile v) 2 (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact memLp_adjointAngularMeasure_iff.mp hvA
  obtain ⟨_, hF, hFn⟩ := memLp_adjoint_weighted_drift_commutators hh δ hqm hqtm
    hAm hA hq hq₀ hq₁ hqt₀ hA₂ hA₃ hA₄ (hv.comp adjointAngularCoordinates.symm.measurable) hvA'
  rw [← Measure.volume_eq_prod] at hF hFn
  have hvEq : adjointAngularProfile v ∘ adjointAngularCoordinates = v := by
    funext p
    rw [Function.comp_apply, adjointAngularProfile, Function.comp_apply,
      MeasurableEquiv.symm_apply_apply]
  let R (a : ℝ) (x : Y₃) := carrierR (carrierScale h δ a) x
  let Rt (a : ℝ) (x : Y₃) := deriv (fun t ↦ R t x) a
  let Rtt (a : ℝ) (x : Y₃) := deriv (deriv (fun t ↦ R t x)) a
  let u := adjointAngularProfile v
  let J (b : ℝ → Y₃ → Y₃ → ℂ) (m : ℝ → Y₃ → ℝ) (p : FT₃) :=
    weylFourierOp σ (adjointMultiplierCommutatorAmplitude (b p.1) (m p.1))
      (fun x ↦ u (p.1, x)) p.2
  let G (p : FT₃) := Rtt p.1 p.2 • u p + J qt R p + (2 : ℝ) • J q Rt p +
    weylPairIntegral σ σ (adjointWeylCommutatorAmplitude (q p.1)
      (adjointMultiplierCommutatorAmplitude (q p.1) (R p.1))) (fun x ↦ u (p.1, x)) p.2 +
    (2 * δ) • (Rt p.1 p.2 • u p + J q R p) + δ ^ 2 • (R p.1 p.2 • u p)
  let C := 5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)
  change MemLp G 2 volume at hF
  change lpNorm G 2 volume ≤ C * lpNorm u 2 volume at hFn
  have he : G ∘ adjointAngularCoordinates = F := by
    funext p
    have hu : u (p.1, adjointAngularFrequency p.2) = v p := congrFun hvEq p
    simp only [F, G, J, Function.comp_apply, adjointAngularCoordinates_apply,
      adjointSecondWeightedCommutator, hu, R, Rt, Rtt, u]
  have hFm := (memLp_adjointAngularCoordinates_comp_iff G 2).2
    (memLp_adjointAngularMeasure_iff.mpr hF)
  have hFb := (lpNorm_adjointAngularMeasure_le_iff G u C).2 hFn
  rw [← he]
  refine ⟨hFm, ?_⟩
  rw [lpNorm_adjointAngularCoordinates_comp, ← hvEq, lpNorm_adjointAngularCoordinates_comp]
  exact hFb

/-- Pair the explicit double transport remainder with the actual saturated test.
Moving the outer time weight to the test produces the bounded symbol `Hq₀`,
so the estimate costs only the original unweighted test norm. -/
theorem abs_adjointSecondWeightedCommutator_pairing_le {σ : Measure Y₃} [SFinite σ]
    {q qt : ℝ → Y₃ → Y₃ → ℂ} {A : Y₃ → ℝ}
    {w : ScalarCoordinates 3 → ℂ} {h : ℝ} (hh : 0 ≤ h) (δ : ℝ)
    (hqm : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ q p.1 p.2.1 p.2.2))
    (hqtm : Measurable (fun p : ℝ × Y₃ × Y₃ ↦ qt p.1 p.2.1 p.2.2))
    (hAm : Measurable A) (hA : ∀ z, 0 ≤ A z)
    (hq : ∀ a z, Differentiable ℝ (q a z))
    (hq₀ : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x)
    (hq₁ : ∀ a z x, ‖fderiv ℝ (q a z) x‖ ≤ A z)
    (hqt₀ : ∀ a z x, ‖qt a z x‖ ≤ A z * japaneseBracket x)
    (hA₂ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2) σ)
    (hA₃ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hA₄ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 4) σ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    let H := carrierScale h δ
    let v := scalarSpatialFourier w
    let F := adjointSecondWeightedCommutator σ q qt h δ v
    let N (k : ℕ) := ∫ z, A z * (2 * japaneseBracket z) ^ k ∂σ
    |(∫ p : FT₃, ((H p.1 • F p) * star
        (𝓕 (adjointCarrierQTest hw hc H p.1) p.2)).re)| ≤
      (5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)) * scalarL2Norm w ^ 2 := by
  intro H v F N
  obtain ⟨hv, hvn⟩ := memLp_scalarSpatialFourier hw hc
  obtain ⟨hF, hFn⟩ := memLp_adjointSecondWeightedCommutator hh δ hqm hqtm hAm hA hq
    hq₀ hq₁ hqt₀ hA₂ hA₃ hA₄ (measurable_scalarSpatialFourier hw.continuous) hv
  have hH : Continuous H := (contDiff_carrierScale h δ).continuous
  obtain ⟨hR, hRn⟩ := memLp_adjoint_carrierR_physical hH.measurable
    (fun a ↦ mul_nonneg hh (Real.exp_pos _).le) hv
  have he (p : FT₃) :
      ((H p.1 • F p) * star (𝓕 (adjointCarrierQTest hw hc H p.1) p.2)).re =
        (F p * star (carrierR (H p.1) (adjointAngularFrequency p.2) • v p)).re := by
    rw [fourier_adjointCarrierQTest_apply]
    simp only [v, carrierR, Complex.real_smul, Complex.ofReal_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    ring_nf
  simp_rw [he]
  let C := 5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)
  calc
    _ ≤ lpNorm F 2 volume * _ := abs_scalarRealPairing_le_lpNorm hF hR
    _ ≤ (C * lpNorm v 2 volume) * lpNorm v 2 volume :=
      mul_le_mul hFn hRn lpNorm_nonneg (lpNorm_nonneg.trans hFn)
    _ = C * scalarL2Norm w ^ 2 := by rw [hvn, pow_two, mul_assoc]

end NLW
