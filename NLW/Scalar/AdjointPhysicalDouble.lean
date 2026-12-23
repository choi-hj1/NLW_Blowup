module

public import NLW.Scalar.AdjointSecondPair
import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical transport and the second carrier commutator -/

public section

open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap Convolution

namespace NLW

local notation "Y" => EuclideanSpace ℝ (Fin 3)
local notation "S" => 𝓢(Y, ℂ)
local notation "FT" => ℝ × Y

open FourierTransform

/-- The shift measure in angular coordinates has the inverse three-dimensional
Fourier dilation Jacobian. -/
theorem adjoint_angular_shift_measure_eq_smul_volume :
    Measure.map (adjointAngularFrequency (n := 3)) (volume : Measure Y) =
      ENNReal.ofReal (((2 * Real.pi) ^ (3 : ℕ))⁻¹) • (volume : Measure Y) := by
  have h := Measure.map_addHaar_smul (volume : Measure Y)
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [show (adjointAngularFrequency : Y → Y) = (fun x ↦ (2 * Real.pi) • x) from
    funext adjointAngularFrequency_apply]
  simpa only [finrank_euclideanSpace_fin,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) 3))] using h

local notation "coordinate" => (fun i : Fin 3 ↦ (EuclideanSpace.single i 1 : Y))

private theorem inner_coordinate (i : Fin 3) (x : Y) :
    inner ℝ x (coordinate i) = x i := by
  rw [real_inner_comm]
  simp [EuclideanSpace.inner_single_left]

private theorem fourier_lineDeriv_coordinate (f : S) (i : Fin 3) (x : Y) :
    (𝓕 (LineDeriv.lineDerivOp (coordinate i) f) : S) x =
      (↑(adjointAngularFrequency x i) * Complex.I) * (𝓕 f : S) x := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun y : Y ↦ inner ℝ y (coordinate i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (coordinate i)).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [inner_coordinate,
    adjointAngularFrequency_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- A constant drift direction contributes an unweighted atom at zero
angular shift. The covector is still measured in angular frequency. -/
theorem fourier_adjoint_constant_spatial_drift (i : Fin 3) (c : ℝ) (u : S) (x : Y) :
    (𝓕 (c • LineDeriv.lineDerivOp (coordinate i) u) : S) x =
      weylFourierOp (Measure.dirac (0 : Y))
        (fun _ η ↦ (c : ℂ) * (↑(η i) * Complex.I))
        (fun η ↦ (𝓕 u : S) (adjointAngularFrequency.symm η)) (adjointAngularFrequency x) := by
  rw [FourierSMul.fourier_smul, smul_apply, fourier_lineDeriv_coordinate]
  simp only [weylFourierOp, integral_dirac, smul_zero, sub_zero,
    MeasurableEquiv.symm_apply_apply, Complex.real_smul, mul_assoc]

/-- The Fourier transform of a product of two Schwartz functions is the explicit
convolution of their Fourier transforms in Mathlib frequency. -/
theorem fourier_schwartz_product_integral (b u : S) (x : Y) :
    𝓕 (fun y ↦ b y * u y) x = ∫ z : Y, (𝓕 b : S) z * (𝓕 u : S) (x - z) := by
  have hb : ((b : Y → ℂ)).HasTemperateGrowth := b.hasTemperateGrowth
  let p := SchwartzMap.smulLeftCLM ℂ (b : Y → ℂ) u
  have hp : (p : Y → ℂ) = fun y ↦ b y * u y :=
    funext fun y ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply hb, smul_eq_mul]
  let f := (𝓕 b : S)
  let g := (𝓕 u : S)
  let c := f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure Y)] g
  have hci : Integrable c :=
    f.integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) g.integrable
  have hcc : Continuous c :=
    (show BddAbove (Set.range fun y ↦ ‖f y‖) from ⟨SchwartzMap.seminorm ℝ 0 0 f, by rintro _ ⟨y, rfl⟩; exact SchwartzMap.norm_le_seminorm ℝ f y⟩).continuous_convolution_left_of_integrable _ f.continuous g.integrable
  have hcp : 𝓕⁻ c = (p : Y → ℂ) := by
    funext y
    rw [hp, Real.fourierInv_eq_fourier_neg, Real.fourier_mul_convolution_eq f.integrable g.integrable,
      ← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg,
      ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_fourier_eq]
  have hcf : (𝓕 c : Y → ℂ) = (p : Y → ℂ) ∘ Neg.neg := by
    funext y
    change 𝓕 c y = p (-y)
    rw [← hcp, Real.fourierInv_eq_fourier_neg, neg_neg]
  have hinv := hcc.fourier_fourierInv_eq hci (hcf ▸
    (Measure.measurePreserving_neg (volume : Measure Y)).integrable_comp_of_integrable
      p.integrable)
  change 𝓕 (fun y ↦ b y * u y) x = c x
  rw [← hp, ← hcp, hinv]


/-- Pointwise multiplication of two complex Schwartz functions. -/
@[expose] noncomputable def adjointSchwartzProduct (b u : S) : S :=
  SchwartzMap.smulLeftCLM ℂ (b : Y → ℂ) u

private theorem adjointSchwartzProduct_apply (b u : S) (y : Y) :
    adjointSchwartzProduct b u y = b y * u y := by
  rw [adjointSchwartzProduct, SchwartzMap.smulLeftCLM_apply_apply b.hasTemperateGrowth, smul_eq_mul]

private theorem fourier_adjointSchwartzProduct (b u : S) (x : Y) :
    (𝓕 (adjointSchwartzProduct b u) : S) x =
      ∫ z : Y, (𝓕 b : S) z * (𝓕 u : S) (x - z) := by
  rw [SchwartzMap.fourier_coe]
  exact (congrArg (fun f : Y → ℂ ↦ 𝓕 f x) (funext (adjointSchwartzProduct_apply b u))).trans
    (fourier_schwartz_product_integral b u x)

private theorem integrable_schwartz_convolution (b u : S) (x : Y) :
    Integrable (fun z ↦ b z * u (x - z)) := by
  refine (b.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 u)).mono'
    ((b.continuous.mul (u.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ u (x - z)) (norm_nonneg _)

/-- A single symmetrized spatial drift direction, acting on a Schwartz slice. -/
@[expose] noncomputable def adjointSpatialSkewSlice (i : Fin 3) (b u : S) : S :=
  (2 : ℂ)⁻¹ • (adjointSchwartzProduct b (LineDeriv.lineDerivOp (coordinate i) u) +
    LineDeriv.lineDerivOp (coordinate i) (adjointSchwartzProduct b u))

/-- The slice operator evaluates to the two physical terms of the symmetrized derivative. -/
theorem adjointSpatialSkewSlice_apply (i : Fin 3) (b u : S) (y : Y) :
    adjointSpatialSkewSlice i b u y = (2 : ℂ)⁻¹ *
      (b y * fderiv ℝ (u : Y → ℂ) y (coordinate i) +
        fderiv ℝ (fun x ↦ b x * u x) y (coordinate i)) := by
  have hprod : (adjointSchwartzProduct b u : Y → ℂ) = fun x ↦ b x * u x :=
    funext (adjointSchwartzProduct_apply b u)
  simp only [adjointSpatialSkewSlice, smul_apply, smul_eq_mul, add_apply,
    adjointSchwartzProduct_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hprod]

/-- The angular Weyl symbol of a symmetrized drift direction. The Fourier
coefficient is evaluated in Mathlib frequency and the midpoint in angular frequency. -/
@[expose] noncomputable def adjointSpatialSkewAmplitude (i : Fin 3) (b : S) (z η : Y) : ℂ :=
  (𝓕 b : S) (adjointAngularFrequency.symm z) * (↑(η i) * Complex.I)

private theorem adjoint_spatial_skew_integrand_eq (i : Fin 3) (b u : S) (x z : Y) :
    (2 : ℂ)⁻¹ *
      ((𝓕 b : S) z * (𝓕 (LineDeriv.lineDerivOp (coordinate i) u) : S) (x - z) +
       (↑(adjointAngularFrequency x i) * Complex.I) * ((𝓕 b : S) z * (𝓕 u : S) (x - z))) =
    adjointSpatialSkewAmplitude i b (adjointAngularFrequency z)
        (adjointAngularFrequency x - (1 / 2 : ℝ) • adjointAngularFrequency z) *
      (𝓕 u : S) (adjointAngularFrequency.symm (adjointAngularFrequency x - adjointAngularFrequency z)) := by
  simp only [adjointSpatialSkewAmplitude]
  rw [MeasurableEquiv.symm_apply_apply,
    ← (adjoint_angular_weyl_arguments x z).1, MeasurableEquiv.symm_apply_apply,
    ← (adjoint_angular_weyl_arguments x z).2, fourier_lineDeriv_coordinate]
  simp only [adjointAngularFrequency_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring

/-- Absolute integrability of the symmetrized drift convolution at every
output frequency of a Schwartz slice. -/
theorem integrable_adjointSpatialSkewAmplitude (i : Fin 3) (b u : S) (x : Y) :
    Integrable (fun z ↦ adjointSpatialSkewAmplitude i b z
      (adjointAngularFrequency x - (1 / 2 : ℝ) • z) *
        (𝓕 u : S) (adjointAngularFrequency.symm (adjointAngularFrequency x - z)))
      (Measure.map (adjointAngularFrequency (n := 3)) volume) := by
  rw [integrable_map_equiv]
  have h₁ := integrable_schwartz_convolution (𝓕 b) (𝓕 (LineDeriv.lineDerivOp (coordinate i) u)) x
  have h₂ := (integrable_schwartz_convolution (𝓕 b) (𝓕 u) x).const_mul
    (↑(adjointAngularFrequency x i) * Complex.I)
  exact ((h₁.add h₂).const_mul (2 : ℂ)⁻¹).congr
    (.of_forall (adjoint_spatial_skew_integrand_eq i b u x))

/-- The exact midpoint convolution for the physical drift. The angular shift
measure is the pushforward of Euclidean volume under multiplication by two pi. -/
theorem fourier_adjointSpatialSkewSlice (i : Fin 3) (b u : S) (x : Y) :
    (𝓕 (adjointSpatialSkewSlice i b u) : S) x =
      weylFourierOp (Measure.map (adjointAngularFrequency (n := 3)) volume)
        (adjointSpatialSkewAmplitude i b)
        (fun η ↦ (𝓕 u : S) (adjointAngularFrequency.symm η)) (adjointAngularFrequency x) := by
  have h₁ := integrable_schwartz_convolution (𝓕 b) (𝓕 (LineDeriv.lineDerivOp (coordinate i) u)) x
  have h₂ := (integrable_schwartz_convolution (𝓕 b) (𝓕 u) x).const_mul
    (↑(adjointAngularFrequency x i) * Complex.I)
  simp only [adjointSpatialSkewSlice, FourierSMul.fourier_smul, FourierAdd.fourier_add, smul_apply,
    smul_eq_mul, add_apply]
  rw [fourier_adjointSchwartzProduct, fourier_lineDeriv_coordinate, fourier_adjointSchwartzProduct,
    ← integral_const_mul, ← integral_add h₁ h₂, ← integral_const_mul]
  simp only [weylFourierOp, integral_map_equiv adjointAngularFrequency]
  apply integral_congr_ae
  exact .of_forall (adjoint_spatial_skew_integrand_eq i b u x)

/-- Fubini for ordered Weyl composition with absolute integrability of the
actual two-shift kernel. This form also applies to unweighted angular volume. -/
theorem weyl_fourier_op_comp_of_integrable {μ ν : Measure Y} [SFinite μ] [SFinite ν]
    (q f : Y → Y → ℂ) (v : Y → ℂ) (x : Y)
    (hi : Integrable (fun p : Y × Y ↦
      weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        v (x - (p.1 + p.2))) (μ.prod ν)) :
    weylFourierOp μ q (weylFourierOp ν f v) x =
      weylPairIntegral μ ν (fun p y ↦ weylComposeAmplitude q f p.1 p.2 y) v x := by
  unfold weylPairIntegral
  rw [integral_prod _ hi]
  unfold weylFourierOp
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z' ↦ ?_
  simp only [weylComposeAmplitude]
  rw [smul_add, show
    x - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z') + (1 / 2 : ℝ) • z' =
      x - (1 / 2 : ℝ) • z by abel, show
    x - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z') - (1 / 2 : ℝ) • z =
      x - z - (1 / 2 : ℝ) • z' by module, sub_add_eq_sub_sub, mul_assoc]

/-- Fubini and the exchange of the two shift variables identify the signed
two-shift amplitude with the commutator of the composed Weyl operators. -/
theorem weyl_fourier_commutator_of_integrable {σ : Measure Y} [SFinite σ]
    (q f : Y → Y → ℂ) (v : Y → ℂ) (x : Y)
    (hqf : Integrable (fun p : Y × Y ↦
      weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        v (x - (p.1 + p.2))) (σ.prod σ))
    (hfq : Integrable (fun p : Y × Y ↦
      weylComposeAmplitude f q p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        v (x - (p.1 + p.2))) (σ.prod σ)) :
    weylFourierOp σ q (weylFourierOp σ f v) x -
      weylFourierOp σ f (weylFourierOp σ q v) x =
      weylPairIntegral σ σ (adjointWeylCommutatorAmplitude q f) v x := by
  rw [weyl_fourier_op_comp_of_integrable q f v x hqf,
    weyl_fourier_op_comp_of_integrable f q v x hfq]
  exact adjoint_weyl_pair_integral_sub_swap q f v x hqf hfq

/-- The first and second weighted time jets of the physical cutoff. The terms
from the exponential scale have positive coefficients when solving for
the derivatives of the unweighted cutoff. -/
theorem carrierScale_mul_carrierQ_time_jets (h δ a : ℝ) (x : Y) :
    let H := carrierScale h δ
    let Q := fun t ↦ carrierQ (H t) x
    let R := fun t ↦ carrierR (H t) x
    H a * deriv Q a = deriv R a + δ * R a ∧
      H a * deriv (deriv Q) a =
        deriv (deriv R) a + 2 * δ * deriv R a + δ ^ 2 * R a := by
  intro H Q R
  have hR : H a * carrierQ (H a) x = R a := rfl
  dsimp only [H, Q, R] at hR ⊢
  rw [(hasDerivAt_carrierQ h δ a x).deriv, (hasDerivAt_carrierR h δ a x).deriv,
    deriv_deriv_carrierQ, deriv_deriv_carrierR]
  constructor
  · calc
      _ = δ * (carrierScale h δ a * carrierQ (carrierScale h δ a) x) *
          carrierR (carrierScale h δ a) x ^ 2 := by ring
      _ = _ := by rw [hR]; ring
  · calc
      _ = δ ^ 2 * (carrierScale h δ a * carrierQ (carrierScale h δ a) x) *
          carrierR (carrierScale h δ a) x ^ 2 *
            (3 * carrierR (carrierScale h δ a) x ^ 2 - 2) := by ring
      _ = _ := by rw [hR]; ring


/-- The second carrier amplitude expressed as ordered Fourier actions.
The absolute integrability conditions are for the single and paired shift
kernels used by the three single commutators and the nested commutator. -/
theorem adjointSecondWeightedCommutator_eq_ordered_actions
    {σ : Measure Y} [SFinite σ] (q qt : ℝ → Y → Y → ℂ) (h δ : ℝ)
    (v : FT → ℂ) (a : ℝ) (x : Y) :
    let ξ := adjointAngularFrequency x
    let U := fun y ↦ adjointAngularProfile v (a, y)
    let R := carrierR (carrierScale h δ a)
    let Rt := fun y ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) y) a
    let B := weylFourierOp σ (q a)
    let Bt := weylFourierOp σ (qt a)
    let J := weylFourierOp σ (adjointMultiplierCommutatorAmplitude (q a) R)
    let M := fun (m : Y → ℝ) (F : Y → ℂ) y ↦ (m y : ℂ) * F y
    let A := fun (b : Y → Y → ℂ) (F : Y → ℂ) y ↦
      Integrable (fun z ↦ b z (y - (1 / 2 : ℝ) • z) * F (y - z)) σ
    let P := fun (b c : Y → Y → ℂ) ↦ Integrable (fun p : Y × Y ↦
      weylComposeAmplitude b c p.1 p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) *
        U (ξ - (p.1 + p.2))) (σ.prod σ)
    (A (q a) U ξ ∧ A (q a) (M R U) ξ) →
    A (qt a) U ξ → A (qt a) (M R U) ξ → A (q a) (M Rt U) ξ →
    P (q a) (adjointMultiplierCommutatorAmplitude (q a) R) →
    P (adjointMultiplierCommutatorAmplitude (q a) R) (q a) →
    adjointSecondWeightedCommutator σ q qt h δ v (a, x) =
      deriv (deriv (fun t ↦ carrierR (carrierScale h δ t) ξ)) a • U ξ +
      (Bt (M R U) ξ - M R (Bt U) ξ) + (2 : ℝ) • (B (M Rt U) ξ - M Rt (B U) ξ) +
      (B (J U) ξ - J (B U) ξ) +
      (2 * δ) • (Rt ξ • U ξ + (B (M R U) ξ - M R (B U) ξ)) +
      δ ^ 2 • (R ξ • U ξ) := by
  intro ξ U R Rt B Bt J M A P hq ht htR hqRt hp hp'
  have hU : U ξ = v (a, x) := by
    change adjointAngularProfile v (adjointAngularCoordinates (a, x)) = _
    rw [adjointAngularProfile, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  have e₁ := weyl_fourier_commutator_multiplier (qt a) R U ξ ht htR
  have e₂ := weyl_fourier_commutator_multiplier (q a) Rt U ξ hq.1 hqRt
  have e₃ := weyl_fourier_commutator_multiplier (q a) R U ξ hq.1 hq.2
  have e₄ := weyl_fourier_commutator_of_integrable (q a)
    (adjointMultiplierCommutatorAmplitude (q a) R) U ξ hp hp'
  change Bt (M R U) ξ - M R (Bt U) ξ = _ at e₁
  change B (M Rt U) ξ - M Rt (B U) ξ = _ at e₂
  change B (M R U) ξ - M R (B U) ξ = _ at e₃
  change B (J U) ξ - J (B U) ξ = _ at e₄
  rw [e₁, e₂, e₃, e₄, hU]
  rfl


/-- The transport product rule through order two, expressed at a single
time. Here the three multiplier jets are those of the weighted symbol
and the displacement jets are weighted only after differentiation. -/
theorem adjoint_second_transport_jet_identity
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B Bt R Rt Rtt : E →ₗ[ℝ] E) (δ : ℝ) (v vt vtt : E) :
    let L := fun f ft ftt ↦ ftt + Bt f + (2 : ℝ) • B ft + B (B f)
    let J := fun f ↦ B (R f) - R (B f)
    let Dv := vt + B v
    let u := R v
    let ut := R vt + Rt v + δ • R v
    let utt := R vtt + (2 : ℝ) • Rt vt + Rtt v +
      (2 * δ) • (R vt + Rt v) + δ ^ 2 • R v
    L u ut utt - R (L v vt vtt) -
      (2 : ℝ) • (Rt Dv + J Dv + δ • R Dv) =
    Rtt v + (Bt (R v) - R (Bt v)) + (2 : ℝ) • (B (Rt v) - Rt (B v)) +
      (B (J v) - J (B v)) + (2 * δ) • (Rt v + J v) + δ ^ 2 • R v := by
  dsimp only
  simp only [map_add, map_sub, map_smul]
  module

/-- Time differentiation of the angular midpoint symbol of a compact
spacetime drift coefficient. The midpoint is fixed during differentiation,
and the coefficient derivative is the physical time derivative. -/
theorem hasDerivAt_adjoint_spatial_skew_amplitude {b : ScalarCoordinates 3 → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (i : Fin 3) (a : ℝ) (z η : Y) :
    HasDerivAt
      (fun t ↦ scalarSpatialFourier b (t, adjointAngularFrequency.symm z) *
        (↑(η i) * Complex.I))
      (scalarSpatialFourier (scalarTimeDeriv b) (a, adjointAngularFrequency.symm z) *
        (↑(η i) * Complex.I)) a :=
  (hasDerivAt_scalarSpatialFourier_time hb hc a
    (adjointAngularFrequency.symm z)).mul_const _

/-- The second time derivative at fixed frequency of the actual saturated
test, with both differentiated multiplier terms. -/
theorem deriv_deriv_fourier_adjointCarrierQTest {w : ScalarCoordinates 3 → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (h δ a : ℝ) (x : Y) :
    let H := carrierScale h δ
    let Q := fun t ↦ carrierQ (H t) (adjointAngularFrequency x)
    deriv (deriv (fun t ↦ 𝓕 (adjointCarrierQTest hw hc H t) x)) a =
      Q a • scalarSpatialFourier (scalarTimeDeriv (scalarTimeDeriv w)) (a, x) +
      (2 * deriv Q a) • scalarSpatialFourier (scalarTimeDeriv w) (a, x) +
      deriv (deriv Q) a • scalarSpatialFourier w (a, x) := by
  intro H Q
  have htw : ContDiff ℝ ∞ (scalarTimeDeriv w) :=
    (hw.fderiv_right (by simp)).clm_apply contDiff_const
  have htc : HasCompactSupport (scalarTimeDeriv w) := hc.fderiv_apply ℝ (1, 0)
  have hQ (t : ℝ) : DifferentiableAt ℝ Q t :=
    (hasDerivAt_carrierQ h δ t (adjointAngularFrequency x)).differentiableAt
  have hQt : DifferentiableAt ℝ (deriv Q) a := by
    have he : deriv Q = fun t ↦ δ * Q t * carrierR (H t) (adjointAngularFrequency x) ^ 2 :=
      funext fun t ↦ (hasDerivAt_carrierQ h δ t (adjointAngularFrequency x)).deriv
    rw [he]
    exact (((hasDerivAt_carrierQ h δ a (adjointAngularFrequency x)).const_mul δ).mul
      ((hasDerivAt_carrierR h δ a (adjointAngularFrequency x)).pow 2)).differentiableAt
  have hd₁ : deriv (fun t ↦ 𝓕 (adjointCarrierQTest hw hc H t) x) =
      fun t ↦ Q t • scalarSpatialFourier (scalarTimeDeriv w) (t, x) +
        deriv Q t • scalarSpatialFourier w (t, x) := by
    funext t
    rw [show (fun s ↦ 𝓕 (adjointCarrierQTest hw hc H s) x) =
        (fun s ↦ Q s • scalarSpatialFourier w (s, x)) from
      funext fun s ↦ fourier_adjointCarrierQTest_apply hw hc H s x]
    exact ((hQ t).hasDerivAt.smul (hasDerivAt_scalarSpatialFourier_time hw hc t x)).deriv
  have ht := (((hQ a).hasDerivAt.smul
      (hasDerivAt_scalarSpatialFourier_time htw htc a x)).add
    (hQt.hasDerivAt.smul (hasDerivAt_scalarSpatialFourier_time hw hc a x))).deriv
  rw [hd₁]
  change deriv ((Q • fun t ↦ scalarSpatialFourier (scalarTimeDeriv w) (t, x)) +
    deriv Q • fun t ↦ scalarSpatialFourier w (t, x)) a = _
  rw [ht]
  module

section Physical

variable {n : ℕ}
local notation "X" => ScalarCoordinates n
local notation "T" => ((1, 0) : X)

/-- The spatial summand in the physical transport, including half the divergence. -/
@[expose] noncomputable def adjointSpatialDrift (B : Fin n → X → ℝ) (u : X → ℂ) : X → ℂ :=
  ∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) u

private theorem smooth_directional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} (hu : ContDiff ℝ ∞ u) (d : X) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ u x d) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem fderiv_directional_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} (hu : ContDiff ℝ ∞ u) (x d e : X) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y d) x e =
      fderiv ℝ (fun y ↦ fderiv ℝ u y e) x d := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have heval (v w : X) :
      fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
    have hd := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x hD.hasFDerivAt
    exact DFunLike.congr_fun hd.fderiv w
  rw [heval, heval]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq e d

private theorem smooth_scalarSkewDirection {b : X → ℝ} {u : X → ℂ} (d : X)
    (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (scalarSkewDirection d b u) := by
  unfold scalarSkewDirection
  exact ((hb.smul (smooth_directional hu d)).add
    (smooth_directional (hb.smul hu) d)).const_smul (1 / 2 : ℝ)

private theorem timeDeriv_scalarSkewDirection {b : X → ℝ} {u : X → ℂ} (d : X)
    (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u) (x : X) :
    scalarTimeDeriv (scalarSkewDirection d b u) x =
      scalarSkewDirection d (fun y ↦ fderiv ℝ b y T) u x +
      scalarSkewDirection d b (scalarTimeDeriv u) x := by
  have hb₁ := hb.differentiable (by simp)
  have hu₁ := hu.differentiable (by simp)
  have hbd (e : X) := (smooth_directional hb e).differentiable (by simp)
  have hud (e : X) := (smooth_directional hu e).differentiable (by simp)
  have hsk : scalarSkewDirection d b u =
      fun y ↦ b y • fderiv ℝ u y d + (fderiv ℝ b y d / 2) • u y :=
    funext fun y ↦ scalarSkewDirection_apply (hb₁ y) (hu₁ y)
  have hhalf : fderiv ℝ (fun y ↦ fderiv ℝ b y d / 2) x =
      (2 : ℝ)⁻¹ • fderiv ℝ (fun y ↦ fderiv ℝ b y d) x := by
    simpa only [div_eq_mul_inv, mul_comm] using ((hbd d x).hasFDerivAt.const_mul (2 : ℝ)⁻¹).fderiv
  have hf : DifferentiableAt ℝ (fun y ↦ b y • fderiv ℝ u y d) x :=
    (hb₁ x).smul (hud d x)
  have hh : DifferentiableAt ℝ (fun y ↦ fderiv ℝ b y d / (2 : ℝ)) x := by
    simpa only [div_eq_mul_inv, mul_comm] using (hbd d x).const_mul ((2 : ℝ)⁻¹)
  have hg : DifferentiableAt ℝ (fun y ↦ (fderiv ℝ b y d / 2) • u y) x :=
    hh.smul (hu₁ x)
  rw [scalarTimeDeriv, hsk,
    fderiv_fun_add hf hg,
    fderiv_fun_smul (hb₁ x) (hud d x),
    fderiv_fun_smul hh (hu₁ x),
    hhalf,
    scalarSkewDirection_apply (hbd T x) (hu₁ x),
    scalarSkewDirection_apply (u := scalarTimeDeriv u) (hb₁ x) (hud T x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    scalarTimeDeriv, smul_eq_mul, div_eq_mul_inv, mul_comm (2 : ℝ)⁻¹]
  rw [fderiv_directional_swap hu x d T, fderiv_directional_swap hb x d T]
  have et : scalarTimeDeriv u = (fun y ↦ fderiv ℝ u y T) := rfl
  simp only [et]
  abel

/-- The exact square of the physical transport. The differentiated drift is
the whole symmetrized spatial operator with coefficient `∂ₐ B`. -/
theorem scalarTransport_twice_eq_time_spatial
    {B : Fin n → X → ℝ} {u : X → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ContDiff ℝ ∞ u) :
    let L := adjointSpatialDrift B
    let Bt := fun i y ↦ fderiv ℝ (B i) y T
    scalarTransport B (scalarTransport B u) =
      scalarTimeDeriv (scalarTimeDeriv u) + adjointSpatialDrift Bt u +
        (2 : ℝ) • L (scalarTimeDeriv u) + L (L u) := by
  intro L Bt
  have htu : ContDiff ℝ ∞ (scalarTimeDeriv u) := smooth_directional hu T
  have hLu : ContDiff ℝ ∞ (L u) := by
    change ContDiff ℝ ∞ (∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) u)
    rw [show (∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) u) =
        (fun x ↦ ∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) u x) from
      funext fun x ↦ Finset.sum_apply x _ _]
    exact ContDiff.sum fun i _ ↦ smooth_scalarSkewDirection (scalarSpatialDirection i) (hB i) hu
  have hts (x : X) : scalarTimeDeriv (L u) x =
      adjointSpatialDrift Bt u x + L (scalarTimeDeriv u) x := by
    change fderiv ℝ (∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) u) x T = _
    rw [fderiv_sum (fun i _ ↦
      (smooth_scalarSkewDirection _ (hB i) hu).differentiable (by simp) x)]
    simp only [_root_.sum_apply]
    change (∑ i, scalarTimeDeriv (scalarSkewDirection (scalarSpatialDirection i) (B i) u) x) = _
    simp only [timeDeriv_scalarSkewDirection _ (hB _) hu, Finset.sum_add_distrib,
      adjointSpatialDrift, Bt, L, Finset.sum_apply]
  have hsum : L (scalarTimeDeriv u + L u) = L (scalarTimeDeriv u) + L (L u) := by
    funext x
    have happly (f : X → ℂ) :
        L f x = ∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) f x :=
      Finset.sum_apply x _ _
    rw [Pi.add_apply, happly (scalarTimeDeriv u + L u), happly (scalarTimeDeriv u),
      happly (L u), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd : DifferentiableAt ℝ (scalarTimeDeriv u + L u) x :=
      (htu.differentiable (by simp) x).add (hLu.differentiable (by simp) x)
    rw [scalarSkewDirection_apply ((hB i).differentiable (by simp) x) hd,
      scalarSkewDirection_apply ((hB i).differentiable (by simp) x)
      (htu.differentiable (by simp) x),
      scalarSkewDirection_apply ((hB i).differentiable (by simp) x)
        (hLu.differentiable (by simp) x),
      fderiv_add (htu.differentiable (by simp) x) (hLu.differentiable (by simp) x)]
    simp only [add_apply, Pi.add_apply, smul_add]
    abel
  change scalarTimeDeriv (scalarTimeDeriv u + L u) + L (scalarTimeDeriv u + L u) = _
  rw [hsum]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply]
  change fderiv ℝ (scalarTimeDeriv u + L u) x T + _ = _
  rw [fderiv_add (htu.differentiable (by simp) x) (hLu.differentiable (by simp) x)]
  simp only [add_apply]
  change scalarTimeDeriv (scalarTimeDeriv u) x + scalarTimeDeriv (L u) x + _ = _
  rw [hts]
  module

end Physical

/-- The skew derivative of a physical spacetime field on a fixed slice.
The two Schwartz inputs are the restrictions of the physical coefficient
and field in the Cartesian chart. -/
theorem adjointSpatialSkewSlice_eq_scalarSkewDirection
    {b : ScalarCoordinates 3 → ℝ} {u : ScalarCoordinates 3 → ℂ} {r s : S}
    (a : ℝ) (i : Fin 3) (y : Y)
    (hb : DifferentiableAt ℝ b (scalarSliceMap a y))
    (hu : DifferentiableAt ℝ u (scalarSliceMap a y))
    (hr : ∀ z, r z = (b (scalarSliceMap a z) : ℂ))
    (hs : ∀ z, s z = u (scalarSliceMap a z)) :
    adjointSpatialSkewSlice i r s y =
      scalarSkewDirection (scalarSpatialDirection i) b u (scalarSliceMap a y) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let A := (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)).comp e.toContinuousLinearMap
  have hslice : HasFDerivAt (scalarSliceMap a) A y := by
    have ht := (A.hasFDerivAt (x := y)).const_add (a, 0)
    convert ht using 1
    ext z <;> simp [scalarSliceMap, A, e]
  have hed : A (coordinate i) = scalarSpatialDirection i := by
    change (0, WithLp.ofLp (coordinate i)) = scalarSpatialDirection i
    rfl
  have hs' : (s : Y → ℂ) = u ∘ scalarSliceMap a := funext hs
  have hp : (fun z ↦ r z * s z) = (b • u) ∘ scalarSliceMap a := by
    funext z
    rw [hr, hs]
    exact Complex.real_smul.symm
  have hd := (hu.hasFDerivAt.comp y hslice).fderiv
  have hm' : fderiv ℝ ((b • u) ∘ scalarSliceMap a) y =
      (fderiv ℝ (b • u) (scalarSliceMap a y)).comp A :=
    (((hb.smul hu).hasFDerivAt).comp y hslice).fderiv
  rw [adjointSpatialSkewSlice_apply, hp, hs', hd, hm', hr]
  simp only [ContinuousLinearMap.comp_apply, hed, scalarSkewDirection,
    Pi.smul_apply, Pi.smul_apply', Pi.add_apply, Complex.real_smul, one_div]
  norm_num

/-- The normalized Weyl action of a single drift direction is the spatial
Fourier transform of the corresponding physical skew derivative. -/
theorem scalarSpatialFourier_scalarSkewDirection
    {b : ScalarCoordinates 3 → ℝ} {u : ScalarCoordinates 3 → ℂ} {r s : S}
    (a : ℝ) (i : Fin 3) (x : Y)
    (hb : ∀ y, DifferentiableAt ℝ b (scalarSliceMap a y))
    (hu : ∀ y, DifferentiableAt ℝ u (scalarSliceMap a y))
    (hr : ∀ y, r y = (b (scalarSliceMap a y) : ℂ))
    (hs : ∀ y, s y = u (scalarSliceMap a y)) :
    scalarSpatialFourier (scalarSkewDirection (scalarSpatialDirection i) b u) (a, x) =
      weylFourierOp (Measure.map (adjointAngularFrequency (n := 3)) volume)
        (adjointSpatialSkewAmplitude i r)
        (fun η ↦ (𝓕 s : S) (adjointAngularFrequency.symm η)) (adjointAngularFrequency x) := by
  have he : (adjointSpatialSkewSlice i r s : Y → ℂ) =
      scalarSkewDirection (scalarSpatialDirection i) b u ∘ scalarSliceMap a :=
    funext fun y ↦ adjointSpatialSkewSlice_eq_scalarSkewDirection a i y (hb y) (hu y) hr hs
  rw [← fourier_adjointSpatialSkewSlice, SchwartzMap.fourier_coe, he]
  rfl

/-- The full spatial drift on a Schwartz slice with Schwartz coefficients. -/
@[expose] noncomputable def adjointSpatialDriftSlice (b : Fin 3 → S) (u : S) : S :=
  ∑ i, adjointSpatialSkewSlice i (b i) u

/-- The full angular drift amplitude, summed over the Cartesian directions. -/
@[expose] noncomputable def adjointSpatialDriftAmplitude (b : Fin 3 → S) (z η : Y) : ℂ :=
  ∑ i, adjointSpatialSkewAmplitude i (b i) z η

/-- Fourier conjugation of the complete spatial drift on a Schwartz slice. -/
theorem fourier_adjointSpatialDriftSlice (b : Fin 3 → S) (u : S) (x : Y) :
    (𝓕 (adjointSpatialDriftSlice b u) : S) x =
      weylFourierOp (Measure.map (adjointAngularFrequency (n := 3)) volume)
        (adjointSpatialDriftAmplitude b)
        (fun η ↦ (𝓕 u : S) (adjointAngularFrequency.symm η)) (adjointAngularFrequency x) := by
  change (fourierCLM ℂ S (∑ i, adjointSpatialSkewSlice i (b i) u)) x = _
  rw [map_sum, _root_.sum_apply]
  simp_rw [fourierCLM_apply, fourier_adjointSpatialSkewSlice]
  simp only [weylFourierOp, adjointSpatialDriftAmplitude, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_adjointSpatialSkewAmplitude i (b i) u x)]

/-- A real angular spatial multiplier on a Schwartz slice. -/
@[expose] noncomputable def adjointAngularMultiplierSlice (m : Y → ℝ) : S →L[ℂ] S :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun x : Y ↦ (m (adjointAngularFrequency x) : ℂ))

/-- The angular multiplier acts by its symbol at the physical frequency. -/
theorem fourier_adjointAngularMultiplierSlice (m : Y → ℝ)
    (hm : (fun x ↦ m (adjointAngularFrequency x)).HasTemperateGrowth) (u : S) (x : Y) :
    (𝓕 (adjointAngularMultiplierSlice m u) : S) x =
      (m (adjointAngularFrequency x) : ℂ) * (𝓕 u : S) x := by
  have hmc : (fun y : Y ↦ (m (adjointAngularFrequency y) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hm
  rw [adjointAngularMultiplierSlice, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply hmc, smul_eq_mul]

private theorem integrable_adjointSpatialDriftAmplitude (b : Fin 3 → S) (u : S) (x : Y) :
    Integrable (fun z ↦ adjointSpatialDriftAmplitude b z
      (adjointAngularFrequency x - (1 / 2 : ℝ) • z) *
        (𝓕 u : S) (adjointAngularFrequency.symm (adjointAngularFrequency x - z)))
      (Measure.map (adjointAngularFrequency (n := 3)) volume) := by
  simp only [adjointSpatialDriftAmplitude, Finset.sum_mul]
  exact integrable_finsetSum _ (fun i _ ↦ integrable_adjointSpatialSkewAmplitude i (b i) u x)

/-- Fourier representation of the physical spatial commutator, with the
drift first. It uses the signed difference of the input and output multipliers. -/
theorem fourier_adjointSpatialDriftSlice_commutator (b : Fin 3 → S) (m : Y → ℝ)
    (hm : (fun x ↦ m (adjointAngularFrequency x)).HasTemperateGrowth) (u : S) (x : Y) :
    let B := adjointSpatialDriftSlice b
    let M := adjointAngularMultiplierSlice m
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    (𝓕 (B (M u) - M (B u)) : S) x =
      weylFourierOp σ (adjointMultiplierCommutatorAmplitude (adjointSpatialDriftAmplitude b) m)
        (fun η ↦ (𝓕 u : S) (adjointAngularFrequency.symm η)) (adjointAngularFrequency x) := by
  intro B M σ
  let V := fun η ↦ (𝓕 u : S) (adjointAngularFrequency.symm η)
  have hM (η : Y) :
      (𝓕 (M u) : S) (adjointAngularFrequency.symm η) = (m η : ℂ) * V η := by
    rw [fourier_adjointAngularMultiplierSlice m hm, MeasurableEquiv.apply_symm_apply]
  have hi := integrable_adjointSpatialDriftAmplitude b (M u) x
  simp only [hM] at hi
  change (fourierCLM ℂ S (B (M u) - M (B u))) x = _
  rw [map_sub, sub_apply, fourierCLM_apply, fourierCLM_apply,
    fourier_adjointSpatialDriftSlice, fourier_adjointAngularMultiplierSlice m hm,
    fourier_adjointSpatialDriftSlice]
  simp_rw [hM]
  exact weyl_fourier_commutator_multiplier (adjointSpatialDriftAmplitude b) m V
    (adjointAngularFrequency x) (integrable_adjointSpatialDriftAmplitude b u x) hi

/-- Fourier conjugation of the nested physical spatial commutator. Absolute
integrability of the ordered kernels justifies the two-shift Fubini step. -/
theorem fourier_adjointSpatialDriftSlice_double_commutator (b : Fin 3 → S) (m : Y → ℝ)
    (hm : (fun x ↦ m (adjointAngularFrequency x)).HasTemperateGrowth) (u : S) (x : Y) :
    let B := adjointSpatialDriftSlice b
    let M := adjointAngularMultiplierSlice m
    let J := fun f ↦ B (M f) - M (B f)
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let q := adjointSpatialDriftAmplitude b
    let c := adjointMultiplierCommutatorAmplitude q m
    let ξ := adjointAngularFrequency x
    let V := fun η ↦ (𝓕 u : S) (adjointAngularFrequency.symm η)
    let I := fun Q C ↦ Integrable (fun p : Y × Y ↦
      weylComposeAmplitude Q C p.1 p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) *
        V (ξ - (p.1 + p.2))) (σ.prod σ)
    I q c → I c q →
    (𝓕 (B (J u) - J (B u)) : S) x =
      weylPairIntegral σ σ (adjointWeylCommutatorAmplitude q c) V ξ := by
  intro B M J σ q c ξ V I hqc hcq
  have hB (η : Y) : (𝓕 (B u) : S) (adjointAngularFrequency.symm η) = weylFourierOp σ q V η := by
    have h := fourier_adjointSpatialDriftSlice b u (adjointAngularFrequency.symm η)
    rw [MeasurableEquiv.apply_symm_apply] at h
    exact h
  have hJ (η : Y) : (𝓕 (J u) : S) (adjointAngularFrequency.symm η) = weylFourierOp σ c V η := by
    have h := fourier_adjointSpatialDriftSlice_commutator b m hm u (adjointAngularFrequency.symm η)
    rw [MeasurableEquiv.apply_symm_apply] at h
    exact h
  have hJB := fourier_adjointSpatialDriftSlice_commutator b m hm (B u) x
  change (𝓕 (J (B u)) : S) x =
    weylFourierOp σ c (fun η ↦ (𝓕 (B u) : S) (adjointAngularFrequency.symm η)) ξ at hJB
  change (fourierCLM ℂ S (B (J u) - J (B u))) x = _
  rw [map_sub, sub_apply, fourierCLM_apply, fourierCLM_apply,
    fourier_adjointSpatialDriftSlice, hJB]
  simp_rw [hJ, hB]
  have : SFinite σ := inferInstanceAs (SFinite (Measure.map (adjointAngularFrequency (n := 3)) volume))
  exact weyl_fourier_commutator_of_integrable q c V ξ hqc hcq

private theorem temperate_weighted_carrier_jets (h δ a : ℝ) :
    let R := fun t (y : Y) ↦ carrierR (carrierScale h δ t) (adjointAngularFrequency y)
    (R a).HasTemperateGrowth ∧
      (fun y ↦ deriv (fun t ↦ R t y) a).HasTemperateGrowth ∧
      (fun y ↦ deriv (deriv fun t ↦ R t y) a).HasTemperateGrowth := by
  intro R
  have hR : (R a).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (carrierScale h δ a)).mul
      (hasTemperateGrowth_carrierQ_angular (carrierScale h δ a))
  have hh (y : Y) : deriv (fun t ↦ R t y) a = -δ * R a y * (1 - R a y ^ 2) :=
    (hasDerivAt_carrierR h δ a (adjointAngularFrequency y)).deriv
  have hh₂ (y : Y) : deriv (deriv fun t ↦ R t y) a =
      δ ^ 2 * R a y * (1 - R a y ^ 2) * (1 - 3 * R a y ^ 2) :=
    deriv_deriv_carrierR h δ a (adjointAngularFrequency y)
  simp_rw [hh, hh₂]
  exact ⟨hR, ((Function.HasTemperateGrowth.const (-δ)).mul hR).mul
    ((Function.HasTemperateGrowth.const 1).sub (hR.pow 2)),
    (((Function.HasTemperateGrowth.const (δ ^ 2)).mul hR).mul
      ((Function.HasTemperateGrowth.const 1).sub (hR.pow 2))).mul
      ((Function.HasTemperateGrowth.const 1).sub
        ((Function.HasTemperateGrowth.const 3).mul (hR.pow 2)))⟩

/-- The complete second carrier amplitude is the Fourier transform of
the physical spatial commutators and the exact temporal multiplier jets.
The two paired-kernel hypotheses allow the use of Fubini. -/
theorem adjointSecondWeightedCommutator_eq_fourier_spatialSlices
    (b bt : ℝ → Fin 3 → S) (u : ℝ → S) (h δ a : ℝ) (x : Y) :
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let q := fun t ↦ adjointSpatialDriftAmplitude (b t)
    let qt := fun t ↦ adjointSpatialDriftAmplitude (bt t)
    let R := fun y : Y ↦ carrierR (carrierScale h δ a) y
    let Rt := fun y : Y ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) y) a
    let Rtt := fun y : Y ↦ deriv (deriv fun t ↦ carrierR (carrierScale h δ t) y) a
    let B := adjointSpatialDriftSlice (b a)
    let Bt := adjointSpatialDriftSlice (bt a)
    let M := adjointAngularMultiplierSlice R
    let Mt := adjointAngularMultiplierSlice Rt
    let Mtt := adjointAngularMultiplierSlice Rtt
    let J := fun f ↦ B (M f) - M (B f)
    let c := adjointMultiplierCommutatorAmplitude (q a) R
    let ξ := adjointAngularFrequency x
    let V := fun η ↦ (𝓕 (u a) : S) (adjointAngularFrequency.symm η)
    let I := fun Q C ↦ Integrable (fun p : Y × Y ↦
      weylComposeAmplitude Q C p.1 p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) *
        V (ξ - (p.1 + p.2))) (σ.prod σ)
    I (q a) c → I c (q a) →
    adjointSecondWeightedCommutator σ q qt h δ (fun p ↦ (𝓕 (u p.1) : S) p.2) (a, x) =
      (𝓕 (Mtt (u a) + (Bt (M (u a)) - M (Bt (u a))) +
        (2 : ℝ) • (B (Mt (u a)) - Mt (B (u a))) + (B (J (u a)) - J (B (u a))) +
        (2 * δ) • (Mt (u a) + J (u a)) + δ ^ 2 • M (u a)) : S) x := by
  intro σ q qt R Rt Rtt B Bt M Mt Mtt J c ξ V I hqc hcq
  obtain ⟨hR, hRt, hRtt⟩ := temperate_weighted_carrier_jets h δ a
  have hU (y : Y) : adjointAngularProfile
      (fun p : FT ↦ (𝓕 (u p.1) : S) p.2) (a, y) = V y := rfl
  have e₁ := fourier_adjointSpatialDriftSlice_commutator (bt a) R hR (u a) x
  have e₂ := fourier_adjointSpatialDriftSlice_commutator (b a) Rt hRt (u a) x
  have e₃ := fourier_adjointSpatialDriftSlice_commutator (b a) R hR (u a) x
  have e₄ := fourier_adjointSpatialDriftSlice_double_commutator (b a) R hR (u a) x hqc hcq
  change (𝓕 (Bt (M (u a)) - M (Bt (u a))) : S) x = _ at e₁
  change (𝓕 (B (Mt (u a)) - Mt (B (u a))) : S) x = _ at e₂
  change (𝓕 (J (u a)) : S) x = _ at e₃
  change (𝓕 (B (J (u a)) - J (B (u a))) : S) x = _ at e₄
  simp only [FourierAdd.fourier_add, FourierSMul.fourier_smul, add_apply, smul_apply]
  rw [e₁, e₂, e₃, e₄, fourier_adjointAngularMultiplierSlice Rtt hRtt,
    fourier_adjointAngularMultiplierSlice Rt hRt, fourier_adjointAngularMultiplierSlice R hR]
  simp only [adjointSecondWeightedCommutator, hU, ← Complex.real_smul, σ, q, qt, R, Rt, Rtt, V]

private noncomputable def skewSliceCLM (i : Fin 3) (b : S) : S →L[ℂ] S :=
  let M := SchwartzMap.smulLeftCLM ℂ (b : Y → ℂ)
  let D := LineDeriv.lineDerivOpCLM ℂ S (coordinate i)
  (2 : ℂ)⁻¹ • (M.comp D + D.comp M)

private noncomputable def driftSliceLinear (b : Fin 3 → S) : S →ₗ[ℝ] S :=
  ((∑ i, skewSliceCLM i (b i)).toLinearMap).restrictScalars ℝ

private theorem driftSliceLinear_apply (b : Fin 3 → S) (u : S) :
    driftSliceLinear b u = adjointSpatialDriftSlice b u := by
  change (∑ i, skewSliceCLM i (b i)) u = _
  rw [_root_.sum_apply]
  rfl

/-- The complete amplitude equals the second transport commutator on time
jets of Schwartz slices. The cutoff jets on the left carry the weight
after time differentiation, as in the physical transport identity. -/
theorem adjointSecondWeightedCommutator_eq_fourier_transport_jet
    (b bt : ℝ → Fin 3 → S) (u : ℝ → S) (ut utt : S) (h δ a : ℝ) (x : Y) :
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let q := fun t ↦ adjointSpatialDriftAmplitude (b t)
    let qt := fun t ↦ adjointSpatialDriftAmplitude (bt t)
    let R := fun y : Y ↦ carrierR (carrierScale h δ a) y
    let Rt := fun y : Y ↦ deriv (fun t ↦ carrierR (carrierScale h δ t) y) a
    let Rtt := fun y : Y ↦ deriv (deriv fun t ↦ carrierR (carrierScale h δ t) y) a
    let M := adjointAngularMultiplierSlice R
    let Mt := adjointAngularMultiplierSlice Rt
    let Mtt := adjointAngularMultiplierSlice Rtt
    let B := adjointSpatialDriftSlice (b a)
    let L := fun f ft ftt ↦ ftt + adjointSpatialDriftSlice (bt a) f + (2 : ℝ) • B ft + B (B f)
    let f := u a
    let Df := ut + B f
    let c := adjointMultiplierCommutatorAmplitude (q a) R
    let ξ := adjointAngularFrequency x
    let V := fun η ↦ (𝓕 f : S) (adjointAngularFrequency.symm η)
    let I := fun Q C ↦ Integrable (fun p : Y × Y ↦
      weylComposeAmplitude Q C p.1 p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) *
        V (ξ - (p.1 + p.2))) (σ.prod σ)
    I (q a) c → I c (q a) →
    (𝓕 (L (M f) (M ut + Mt f + δ • M f)
       (M utt + (2 : ℝ) • Mt ut + Mtt f + (2 * δ) • (M ut + Mt f) + δ ^ 2 • M f) -
       M (L f ut utt) - (2 : ℝ) • (Mt Df + (B (M Df) - M (B Df)) + δ • M Df)) : S) x =
      adjointSecondWeightedCommutator σ q qt h δ (fun p ↦ (𝓕 (u p.1) : S) p.2) (a, x) := by
  intro σ q qt R Rt Rtt M Mt Mtt B L f Df c ξ V I hqc hcq
  rw [adjointSecondWeightedCommutator_eq_fourier_spatialSlices b bt u h δ a x hqc hcq]
  have he := adjoint_second_transport_jet_identity (driftSliceLinear (b a))
    (driftSliceLinear (bt a)) (M.toLinearMap.restrictScalars ℝ)
    (Mt.toLinearMap.restrictScalars ℝ) (Mtt.toLinearMap.restrictScalars ℝ) δ f ut utt
  dsimp only at he
  simp only [driftSliceLinear_apply, LinearMap.restrictScalars_apply,
    ContinuousLinearMap.coe_coe] at he
  exact congrArg (fun g : S ↦ (𝓕 g : S) x) he

/-- The complete Schwartz spatial drift gives the actual physical drift
when its Schwartz inputs represent the Cartesian slices. -/
theorem adjointSpatialDriftSlice_eq_adjointSpatialDrift
    {B : Fin 3 → ScalarCoordinates 3 → ℝ} {u : ScalarCoordinates 3 → ℂ}
    {b : Fin 3 → S} {s : S} (a : ℝ) (y : Y)
    (hB : ∀ i, DifferentiableAt ℝ (B i) (scalarSliceMap a y))
    (hu : DifferentiableAt ℝ u (scalarSliceMap a y))
    (hb : ∀ i z, b i z = (B i (scalarSliceMap a z) : ℂ))
    (hs : ∀ z, s z = u (scalarSliceMap a z)) :
    adjointSpatialDriftSlice b s y = adjointSpatialDrift B u (scalarSliceMap a y) := by
  simp only [adjointSpatialDriftSlice, adjointSpatialDrift, _root_.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact adjointSpatialSkewSlice_eq_scalarSkewDirection a i y (hB i) hu (hb i) hs

/-- The spatial Fourier transform of the two composed physical transports is
the angular Weyl formula with its exact two time jets and the differentiated
symmetrized drift. This applies on any slice on which the indicated physical
jets and coefficients are Schwartz. -/
theorem scalarSpatialFourier_scalarTransport_twice_eq_weyl
    {B : Fin 3 → ScalarCoordinates 3 → ℝ} {u : ScalarCoordinates 3 → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ContDiff ℝ ∞ u)
    (a : ℝ) (x : Y) (b bt : Fin 3 → S) (s st stt : S)
    (hb : ∀ i y, b i y = (B i (scalarSliceMap a y) : ℂ))
    (hbt : ∀ i y, bt i y = (fderiv ℝ (B i) (scalarSliceMap a y) (1, 0) : ℝ))
    (hs : ∀ y, s y = u (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv u (scalarSliceMap a y))
    (hstt : ∀ y, stt y = scalarTimeDeriv (scalarTimeDeriv u) (scalarSliceMap a y)) :
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let ξ := adjointAngularFrequency x
    let F (g : S) := fun η ↦ (𝓕 g : S) (adjointAngularFrequency.symm η)
    let A := weylFourierOp σ (adjointSpatialDriftAmplitude b)
    scalarSpatialFourier (scalarTransport B (scalarTransport B u)) (a, x) =
      (𝓕 stt : S) x + weylFourierOp σ (adjointSpatialDriftAmplitude bt) (F s) ξ +
        (2 : ℝ) • A (F st) ξ + A (A (F s)) ξ := by
  intro σ ξ F A
  let Bt := fun i (p : ScalarCoordinates 3) ↦ fderiv ℝ (B i) p (1, 0)
  let L := adjointSpatialDrift B
  let P := adjointSpatialDriftSlice b
  have hBd (i : Fin 3) (y : Y) := (hB i).differentiable (by simp) (scalarSliceMap a y)
  have hud (y : Y) := hu.differentiable (by simp) (scalarSliceMap a y)
  have hBtd (i : Fin 3) (y : Y) : DifferentiableAt ℝ (Bt i) (scalarSliceMap a y) :=
    (smooth_directional (hB i) (1, 0)).differentiable (by simp) _
  have hutd (y : Y) : DifferentiableAt ℝ (scalarTimeDeriv u) (scalarSliceMap a y) :=
    (smooth_directional hu (1, 0)).differentiable (by simp) _
  have hLud (y : Y) : DifferentiableAt ℝ (L u) (scalarSliceMap a y) := by
    change DifferentiableAt ℝ (∑ i, scalarSkewDirection (scalarSpatialDirection i) (B i) u) _
    exact DifferentiableAt.sum fun i _ ↦
      (smooth_scalarSkewDirection _ (hB i) hu).differentiable (by simp) _
  have hP (y : Y) : P s y = L u (scalarSliceMap a y) :=
    adjointSpatialDriftSlice_eq_adjointSpatialDrift a y (fun i ↦ hBd i y) (hud y) hb hs
  let j := stt + adjointSpatialDriftSlice bt s + (2 : ℝ) • P st + P (P s)
  have hj : (j : Y → ℂ) = scalarTransport B (scalarTransport B u) ∘ scalarSliceMap a := by
    funext y
    rw [Function.comp_apply, scalarTransport_twice_eq_time_spatial hB hu]
    simp only [j, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, hstt]
    rw [adjointSpatialDriftSlice_eq_adjointSpatialDrift a y
        (fun i ↦ hBtd i y) (hud y) hbt hs,
      adjointSpatialDriftSlice_eq_adjointSpatialDrift a y
        (fun i ↦ hBd i y) (hutd y) hb hst,
      adjointSpatialDriftSlice_eq_adjointSpatialDrift a y
        (fun i ↦ hBd i y) (hLud y) hb hP]
  have hF : F (P s) = A (F s) := by
    funext η
    have h := fourier_adjointSpatialDriftSlice b s (adjointAngularFrequency.symm η)
    rw [MeasurableEquiv.apply_symm_apply] at h
    exact h
  change 𝓕 (scalarTransport B (scalarTransport B u) ∘ scalarSliceMap a) x = _
  rw [← hj, ← SchwartzMap.fourier_coe]
  simp only [j, FourierAdd.fourier_add, FourierSMul.fourier_smul, add_apply, smul_apply]
  rw [fourier_adjointSpatialDriftSlice, fourier_adjointSpatialDriftSlice,
    fourier_adjointSpatialDriftSlice]
  change _ + _ + (2 : ℝ) • A (F st) ξ + A (F (P s)) ξ = _
  rw [hF]

/-- Time differentiation under the spatial Fourier integral for a noncompact
physical test. The only spatial domination required locally is an integrable
envelope on the physical time derivative. -/
theorem hasDerivAt_scalarSpatialFourier_time_of_dominated
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ 1 u)
    {a : ℝ} {s : Set ℝ} (hs : s ∈ nhds a) (x : Y)
    (hi : Integrable (u ∘ scalarSliceMap a))
    {g : Y → ℝ} (hg : Integrable g)
    (hbound : ∀ᵐ y ∂(volume : Measure Y), ∀ t ∈ s,
      ‖scalarTimeDeriv u (scalarSliceMap t y)‖ ≤ g y) :
    HasDerivAt (fun t ↦ scalarSpatialFourier u (t, x))
      (scalarSpatialFourier (scalarTimeDeriv u) (a, x)) a := by
  let k := fun y : Y ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ y x) * Complex.I)
  let F := fun t y ↦ k y • u (scalarSliceMap t y)
  let G := fun t y ↦ k y • scalarTimeDeriv u (scalarSliceMap t y)
  have hk : Continuous k := by
    dsimp [k]
    fun_prop
  have hn (y : Y) : ‖k y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hF (t : ℝ) : Continuous (F t) :=
    hk.smul (hu.continuous.comp (carrier_slice_smooth t).continuous)
  have hG (t : ℝ) : Continuous (G t) :=
    hk.smul (((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (carrier_slice_smooth t).continuous)
  have hFi : Integrable (F a) :=
    hi.norm.mono' (hF a).aestronglyMeasurable (.of_forall fun y ↦ by
      simp only [F, norm_smul, hn, one_mul, Function.comp_apply, le_refl])
  have hGb : ∀ᵐ y ∂(volume : Measure Y), ∀ t ∈ s, ‖G t y‖ ≤ g y := by
    filter_upwards [hbound] with y hy t ht
    simpa only [G, norm_smul, hn, one_mul] using hy t ht
  have hd (t : ℝ) (y : Y) : HasDerivAt (fun r ↦ F r y) (G t y) t := by
    have hpath : HasDerivAt (fun r : ℝ ↦ (r, WithLp.ofLp y))
        ((1, 0) : ScalarCoordinates 3) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (WithLp.ofLp y))
    exact ((hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hpath).const_smul (k y)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hs
    (.of_forall fun t ↦ (hF t).aestronglyMeasurable) hFi
    (hG a).aestronglyMeasurable hGb hg (.of_forall fun y t _ ↦ hd t y)).2
  simpa only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, F, G, k] using hh

/-- On the actual saturated physical test, the first and second classical
time derivatives have the differentiated Fourier symbols. The local
integrable envelopes permit differentiation of the noncompact physical slices. -/
theorem scalarSpatialFourier_time_jets_adjointCarrierQPhysical
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h δ a : ℝ) (x : Y) {s : Set ℝ} (hs : s ∈ nhds a) {g₁ g₂ : Y → ℝ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let Q := fun t ↦ carrierQ (H t) (adjointAngularFrequency x)
    ContDiff ℝ 2 u →
    (∀ᵐ y ∂(volume : Measure Y), ∀ t ∈ s, ‖scalarTimeDeriv u (scalarSliceMap t y)‖ ≤ g₁ y) →
    (∀ᵐ y ∂(volume : Measure Y), ∀ t ∈ s,
      ‖scalarTimeDeriv (scalarTimeDeriv u) (scalarSliceMap t y)‖ ≤ g₂ y) →
    scalarSpatialFourier (scalarTimeDeriv u) (a, x) =
        Q a • scalarSpatialFourier (scalarTimeDeriv w) (a, x) +
          deriv Q a • scalarSpatialFourier w (a, x) ∧
      scalarSpatialFourier (scalarTimeDeriv (scalarTimeDeriv u)) (a, x) =
        Q a • scalarSpatialFourier (scalarTimeDeriv (scalarTimeDeriv w)) (a, x) +
          (2 * deriv Q a) • scalarSpatialFourier (scalarTimeDeriv w) (a, x) +
          deriv (deriv Q) a • scalarSpatialFourier w (a, x) := by
  intro H u Q hu h₁ h₂
  have hut : ContDiff ℝ 1 (scalarTimeDeriv u) :=
    (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hFourier (t : ℝ) :
      scalarSpatialFourier u (t, x) = 𝓕 (adjointCarrierQTest hw hc H t) x := by
    rw [scalarSpatialFourier_adjointCarrierQPhysical hw hc H,
      fourier_adjointCarrierQTest_apply hw hc H]
  have hi (t : ℝ) : Integrable (u ∘ scalarSliceMap t) := by
    change Integrable ((adjointCarrierQTest hw hc H t : S) : Y → ℂ)
    exact (adjointCarrierQTest hw hc H t).integrable
  have hti : Integrable (scalarTimeDeriv u ∘ scalarSliceMap a) :=
    hg₁.mono' (hut.continuous.comp (carrier_slice_smooth a).continuous).aestronglyMeasurable
      (h₁.mono fun y hy ↦ hy a (mem_of_mem_nhds hs))
  have heq : (fun t ↦ 𝓕 (adjointCarrierQTest hw hc H t) x) =
      (fun t ↦ scalarSpatialFourier u (t, x)) := funext fun t ↦ (hFourier t).symm
  have hd₁ := hasDerivAt_scalarSpatialFourier_time_of_dominated hu₁ hs x (hi a) hg₁ h₁
  have hd₂ := hasDerivAt_scalarSpatialFourier_time_of_dominated hut hs x hti hg₂ h₂
  have hd : deriv (fun t ↦ scalarSpatialFourier u (t, x)) =ᶠ[nhds a]
      (fun t ↦ scalarSpatialFourier (scalarTimeDeriv u) (t, x)) := by
    filter_upwards [interior_mem_nhds.mpr hs] with t ht
    exact (hasDerivAt_scalarSpatialFourier_time_of_dominated hu₁
      (mem_interior_iff_mem_nhds.mp ht) x (hi t) hg₁ h₁).deriv
  constructor
  · rw [← hd₁.deriv, ← heq, (hasDerivAt_fourier_adjointCarrierQTest hw hc h δ a x).deriv,
      (hasDerivAt_carrierQ h δ a (adjointAngularFrequency x)).deriv]
  · rw [← hd₂.deriv, ← hd.deriv_eq, ← heq]
    exact deriv_deriv_fourier_adjointCarrierQTest hw hc h δ a x

/-- The two composed physical transports on the actual saturated carrier
test, expressed in angular Fourier coordinates. The two time derivatives
are the classical derivatives of the saturated test on the physical slice. -/
theorem scalarSpatialFourier_scalarTransport_twice_adjointCarrierQPhysical
    {B : Fin 3 → ScalarCoordinates 3 → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h δ a : ℝ) (x : Y) (b bt : Fin 3 → S) (st stt : S)
    (hb : ∀ i y, b i y = (B i (scalarSliceMap a y) : ℂ))
    (hbt : ∀ i y, bt i y = (fderiv ℝ (B i) (scalarSliceMap a y) (1, 0) : ℝ)) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let U := fun η ↦ carrierQ (H a) η •
      adjointAngularProfile (scalarSpatialFourier w) (a, η)
    let Ut := fun η ↦ adjointAngularProfile (scalarSpatialFourier (scalarTimeDeriv u)) (a, η)
    let A := weylFourierOp σ (adjointSpatialDriftAmplitude b)
    ContDiff ℝ ∞ u →
    (∀ y, st y = scalarTimeDeriv u (scalarSliceMap a y)) →
    (∀ y, stt y = scalarTimeDeriv (scalarTimeDeriv u) (scalarSliceMap a y)) →
    scalarSpatialFourier (scalarTransport B (scalarTransport B u)) (a, x) =
      scalarSpatialFourier (scalarTimeDeriv (scalarTimeDeriv u)) (a, x) +
        weylFourierOp σ (adjointSpatialDriftAmplitude bt) U (adjointAngularFrequency x) +
        (2 : ℝ) • A Ut (adjointAngularFrequency x) +
        A (A U) (adjointAngularFrequency x) := by
  intro H u σ U Ut A hu hst hstt
  let s := adjointCarrierQTest hw hc H a
  have hs (y : Y) : s y = u (scalarSliceMap a y) := rfl
  have he := scalarSpatialFourier_scalarTransport_twice_eq_weyl hB hu a x b bt s st stt
    hb hbt hs hst hstt
  have hF : (fun η ↦ (𝓕 s : S) (adjointAngularFrequency.symm η)) = U := by
    funext η
    rw [fourier_adjointCarrierQTest_apply hw hc H a, MeasurableEquiv.apply_symm_apply]
    rfl
  have hFt : (fun η ↦ (𝓕 st : S) (adjointAngularFrequency.symm η)) = Ut := by
    funext η
    rw [SchwartzMap.fourier_coe, show (st : Y → ℂ) = scalarTimeDeriv u ∘ scalarSliceMap a
      from funext hst]
    rfl
  have hFtt : (𝓕 stt : S) x =
      scalarSpatialFourier (scalarTimeDeriv (scalarTimeDeriv u)) (a, x) := by
    rw [SchwartzMap.fourier_coe, show (stt : Y → ℂ) =
      scalarTimeDeriv (scalarTimeDeriv u) ∘ scalarSliceMap a from funext hstt]
    rfl
  dsimp only at he
  rw [hF, hFt, hFtt] at he
  exact he

private theorem fourier_eq_scalarSpatialFourier_of_slice
    {f : ScalarCoordinates 3 → ℂ} {g : S} {a : ℝ}
    (hg : ∀ y, g y = f (scalarSliceMap a y)) (x : Y) :
    (𝓕 g : S) x = scalarSpatialFourier f (a, x) := by
  rw [SchwartzMap.fourier_coe, show (g : Y → ℂ) = f ∘ scalarSliceMap a from funext hg]
  rfl

private theorem schwartz_eq_of_fourier_eq {f g : S}
    (h : ∀ x, (𝓕 f : S) x = (𝓕 g : S) x) : f = g := by
  have he : (𝓕 f : S) = 𝓕 g := SchwartzMap.ext h
  simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg (𝓕⁻ · : S → S) he

/-- The weighted Schwartz jets in the commutator formula are the actual
physical slices of the saturated test and its first two time derivatives.
The local envelopes are those used for Fourier differentiation. -/
theorem adjointCarrierQPhysical_weighted_schwartz_jets
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h δ a : ℝ) {s : Set ℝ} (hs : s ∈ nhds a) {g₁ g₂ : Y → ℝ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) (f ft ftt st stt : S)
    (hf : ∀ y, f y = w (scalarSliceMap a y))
    (hft : ∀ y, ft y = scalarTimeDeriv w (scalarSliceMap a y))
    (hftt : ∀ y, ftt y = scalarTimeDeriv (scalarTimeDeriv w) (scalarSliceMap a y)) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let R := fun y : Y ↦ carrierR (H a) y
    let Rt := fun y : Y ↦ deriv (fun t ↦ carrierR (H t) y) a
    let Rtt := fun y : Y ↦ deriv (deriv fun t ↦ carrierR (H t) y) a
    let M := adjointAngularMultiplierSlice R
    let Mt := adjointAngularMultiplierSlice Rt
    let Mtt := adjointAngularMultiplierSlice Rtt
    ContDiff ℝ 2 u →
    (∀ᵐ y ∂(volume : Measure Y), ∀ t ∈ s, ‖scalarTimeDeriv u (scalarSliceMap t y)‖ ≤ g₁ y) →
    (∀ᵐ y ∂(volume : Measure Y), ∀ t ∈ s,
      ‖scalarTimeDeriv (scalarTimeDeriv u) (scalarSliceMap t y)‖ ≤ g₂ y) →
    (∀ y, st y = scalarTimeDeriv u (scalarSliceMap a y)) →
    (∀ y, stt y = scalarTimeDeriv (scalarTimeDeriv u) (scalarSliceMap a y)) →
    H a • adjointCarrierQTest hw hc H a = M f ∧
      H a • st = M ft + Mt f + δ • M f ∧
      H a • stt = M ftt + (2 : ℝ) • Mt ft + Mtt f +
        (2 * δ) • (M ft + Mt f) + δ ^ 2 • M f := by
  intro H u R Rt Rtt M Mt Mtt hu h₁ h₂ hst hstt
  obtain ⟨hR, hRt, hRtt⟩ := temperate_weighted_carrier_jets h δ a
  have eM (g : S) (y : Y) : (𝓕 (M g) : S) y = R (adjointAngularFrequency y) • (𝓕 g : S) y :=
    (fourier_adjointAngularMultiplierSlice R hR g y).trans Complex.real_smul.symm
  have eMt (g : S) (y : Y) : (𝓕 (Mt g) : S) y = Rt (adjointAngularFrequency y) • (𝓕 g : S) y :=
    (fourier_adjointAngularMultiplierSlice Rt hRt g y).trans Complex.real_smul.symm
  have eMtt (g : S) (y : Y) : (𝓕 (Mtt g) : S) y = Rtt (adjointAngularFrequency y) • (𝓕 g : S) y :=
    (fourier_adjointAngularMultiplierSlice Rtt hRtt g y).trans Complex.real_smul.symm
  refine ⟨schwartz_eq_of_fourier_eq ?_, schwartz_eq_of_fourier_eq ?_,
    schwartz_eq_of_fourier_eq ?_⟩ <;> intro x
  · rw [FourierSMul.fourier_smul, smul_apply, fourier_adjointCarrierQTest_apply hw hc H,
      fourier_adjointAngularMultiplierSlice R hR,
      fourier_eq_scalarSpatialFourier_of_slice hf, ← Complex.real_smul, smul_smul]
    rfl
  · obtain ⟨hs₁, _⟩ := scalarSpatialFourier_time_jets_adjointCarrierQPhysical hw hc h δ a x
      hs hg₁ hg₂ hu h₁ h₂
    obtain ⟨hm₁, _⟩ := carrierScale_mul_carrierQ_time_jets h δ a (adjointAngularFrequency x)
    simp only [FourierSMul.fourier_smul, FourierAdd.fourier_add, smul_apply, add_apply, eM, eMt,
      fourier_eq_scalarSpatialFourier_of_slice hst, fourier_eq_scalarSpatialFourier_of_slice hft,
      fourier_eq_scalarSpatialFourier_of_slice hf]
    rw [hs₁]
    simp only [smul_add, smul_smul]
    rw [hm₁]
    change R (adjointAngularFrequency x) • _ + _ = _
    simp only [R, Rt]
    module
  · obtain ⟨_, hs₂⟩ := scalarSpatialFourier_time_jets_adjointCarrierQPhysical hw hc h δ a x
      hs hg₁ hg₂ hu h₁ h₂
    obtain ⟨hm₁, hm₂⟩ := carrierScale_mul_carrierQ_time_jets h δ a (adjointAngularFrequency x)
    simp only [FourierSMul.fourier_smul, FourierAdd.fourier_add, smul_apply, add_apply, eM, eMt, eMtt,
      fourier_eq_scalarSpatialFourier_of_slice hstt, fourier_eq_scalarSpatialFourier_of_slice hftt,
      fourier_eq_scalarSpatialFourier_of_slice hft, fourier_eq_scalarSpatialFourier_of_slice hf]
    rw [hs₂]
    simp only [smul_add, smul_smul, mul_left_comm (H a) (2 : ℝ)]
    rw [hm₁, hm₂]
    change R (adjointAngularFrequency x) • _ + _ + _ = _
    simp only [R, Rt, Rtt]
    module

/-- The full second amplitude is the remainder in commuting the actual
weighted square of the physical transport through the saturated carrier
multiplier. The comparison terms retain the uncut transport square and
twice the first weighted commutator on the transported test. -/
theorem adjointSecondWeightedCommutator_eq_physicalCarrierQ_twice
    {B : Fin 3 → ScalarCoordinates 3 → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (h δ a : ℝ) (x : Y) {s : Set ℝ} (hs : s ∈ nhds a) {g₁ g₂ : Y → ℝ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (b bt : ℝ → Fin 3 → S) (ft ftt st stt : S)
    (hb : ∀ i y, b a i y = (B i (scalarSliceMap a y) : ℂ))
    (hbt : ∀ i y, bt a i y = (fderiv ℝ (B i) (scalarSliceMap a y) (1, 0) : ℝ))
    (hft : ∀ y, ft y = scalarTimeDeriv w (scalarSliceMap a y))
    (hftt : ∀ y, ftt y = scalarTimeDeriv (scalarTimeDeriv w) (scalarSliceMap a y)) :
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let f := fun t ↦ (carrier_slice_compact hc t).toSchwartzMap (hw.comp (carrier_slice_smooth t))
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let q := fun t ↦ adjointSpatialDriftAmplitude (b t)
    let qt := fun t ↦ adjointSpatialDriftAmplitude (bt t)
    let R := fun y : Y ↦ carrierR (H a) y
    let Rt := fun y : Y ↦ deriv (fun t ↦ carrierR (H t) y) a
    let M := adjointAngularMultiplierSlice R
    let Mt := adjointAngularMultiplierSlice Rt
    let A := adjointSpatialDriftSlice (b a)
    let L := fun v vt vtt ↦ vtt + adjointSpatialDriftSlice (bt a) v +
      (2 : ℝ) • A vt + A (A v)
    let Df := ft + A (f a)
    let c := adjointMultiplierCommutatorAmplitude (q a) R
    let ξ := adjointAngularFrequency x
    let V := fun η ↦ (𝓕 (f a) : S) (adjointAngularFrequency.symm η)
    let I := fun Q C ↦ Integrable (fun p : Y × Y ↦
      weylComposeAmplitude Q C p.1 p.2 (ξ - (1 / 2 : ℝ) • (p.1 + p.2)) *
        V (ξ - (p.1 + p.2))) (σ.prod σ)
    ContDiff ℝ ∞ u →
    (∀ᵐ y ∂(volume : Measure Y), ∀ t ∈ s, ‖scalarTimeDeriv u (scalarSliceMap t y)‖ ≤ g₁ y) →
    (∀ᵐ y ∂(volume : Measure Y), ∀ t ∈ s,
      ‖scalarTimeDeriv (scalarTimeDeriv u) (scalarSliceMap t y)‖ ≤ g₂ y) →
    (∀ y, st y = scalarTimeDeriv u (scalarSliceMap a y)) →
    (∀ y, stt y = scalarTimeDeriv (scalarTimeDeriv u) (scalarSliceMap a y)) →
    I (q a) c → I c (q a) →
    H a • scalarSpatialFourier (scalarTransport B (scalarTransport B u)) (a, x) -
      (𝓕 (M (L (f a) ft ftt)) : S) x -
      (2 : ℝ) • (𝓕 (Mt Df + (A (M Df) - M (A Df)) + δ • M Df) : S) x =
        adjointSecondWeightedCommutator σ q qt h δ (scalarSpatialFourier w) (a, x) := by
  intro H u f σ q qt R Rt M Mt A L Df c ξ V I hu h₁ h₂ hst hstt hqc hcq
  let v := adjointCarrierQTest hw hc H a
  let Rtt := fun y : Y ↦ deriv (deriv fun t ↦ carrierR (H t) y) a
  let Mtt := adjointAngularMultiplierSlice Rtt
  have hf (y : Y) : f a y = w (scalarSliceMap a y) := rfl
  have hv (y : Y) : v y = u (scalarSliceMap a y) := rfl
  have hF (p : FT) : (𝓕 (f p.1) : S) p.2 = scalarSpatialFourier w p :=
    fourier_eq_scalarSpatialFourier_of_slice (fun _ ↦ rfl) p.2
  have hlinear (r : ℝ) (j jt jtt : S) :
      L (r • j) (r • jt) (r • jtt) = r • L j jt jtt := by
    simp only [L, A, ← driftSliceLinear_apply, map_smul, smul_add, smul_comm (2 : ℝ) r]
  have hL : (𝓕 (L v st stt) : S) x =
      scalarSpatialFourier (scalarTransport B (scalarTransport B u)) (a, x) := by
    have h := scalarSpatialFourier_scalarTransport_twice_eq_weyl hB hu a x
      (b a) (bt a) v st stt hb hbt hv hst hstt
    rw [h]
    simp only [L, A, FourierAdd.fourier_add, FourierSMul.fourier_smul, add_apply, smul_apply]
    rw [fourier_adjointSpatialDriftSlice, fourier_adjointSpatialDriftSlice,
      fourier_adjointSpatialDriftSlice]
    change _ + _ + _ +
      weylFourierOp σ (q a) (fun η ↦ (𝓕 (A v) : S) (adjointAngularFrequency.symm η)) ξ = _
    have hA (η : Y) : (𝓕 (A v) : S) (adjointAngularFrequency.symm η) =
        weylFourierOp σ (q a) (fun ζ ↦ (𝓕 v : S) (adjointAngularFrequency.symm ζ)) η := by
      have he := fourier_adjointSpatialDriftSlice (b a) v (adjointAngularFrequency.symm η)
      rw [MeasurableEquiv.apply_symm_apply] at he
      exact he
    simp only [hA]
    rfl
  have hj := adjointCarrierQPhysical_weighted_schwartz_jets hw hc h δ a hs hg₁ hg₂
    (f a) ft ftt st stt hf hft hftt (hu.of_le (by norm_num)) h₁ h₂ hst hstt
  obtain ⟨hj₀, hj₁, hj₂⟩ := hj
  have h := adjointSecondWeightedCommutator_eq_fourier_transport_jet b bt f ft ftt h δ a x hqc hcq
  change (𝓕 (L (M (f a)) (M ft + Mt (f a) + δ • M (f a))
    (M ftt + (2 : ℝ) • Mt ft + Mtt (f a) +
      (2 * δ) • (M ft + Mt (f a)) + δ ^ 2 • M (f a)) -
    M (L (f a) ft ftt) - (2 : ℝ) • (Mt Df + (A (M Df) - M (A Df)) + δ • M Df)) : S) x = _ at h
  rw [← hj₂, ← hj₁, ← hj₀, hlinear] at h
  change (fourierCLM ℝ S _ : S) x = _ at h
  simp only [map_sub, map_smul, sub_apply, smul_apply, fourierCLM_apply] at h
  rw [show (fun p : FT ↦ (𝓕 (f p.1) : S) p.2) = scalarSpatialFourier w from funext hF] at h
  rw [← hL]
  exact h

end NLW
