module

public import NLW.Radial.OuterParts
public import NLW.Angular.SphericalGreen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import NLW.Angular.SpectralDecay
import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! # Averaging the outer multiplier divergence

Time differentiation is taken along a translation flow on the two-torus.
The angular gradient is represented in rotation coordinates on the rescaled
sphere, with the normalization for ordered rotation pairs.
-/

public section

open Function MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Interval NNReal

namespace NLW

/-- The two phase circles in period-one coordinates. -/
abbrev OuterTorus := UnitAddCircle × UnitAddCircle

/-- Normalized product Haar measure on the two phase circles. -/
@[expose] noncomputable def outerTorusMeasure : Measure OuterTorus :=
  (volume : Measure UnitAddCircle).prod volume

/-- The product Haar measure on the phase torus has mass one. -/
instance : IsProbabilityMeasure outerTorusMeasure where
  measure_univ := by
    rw [outerTorusMeasure, ← univ_prod_univ, Measure.prod_prod,
      UnitAddCircle.measure_univ, mul_one]

/-- Displacement under the constant phase velocity `Ω` in period-one coordinates. -/
@[expose] noncomputable def outerPhaseShift (Ω : ℝ × ℝ) (t : ℝ) : OuterTorus :=
  ((↑(Ω.1 * t) : UnitAddCircle), (↑(Ω.2 * t) : UnitAddCircle))

private theorem outerPhaseShift_add (Ω : ℝ × ℝ) (s t : ℝ) :
    outerPhaseShift Ω (s + t) = outerPhaseShift Ω s + outerPhaseShift Ω t := by
  simp only [outerPhaseShift, mul_add, AddCircle.coe_add, Prod.mk_add_mk]

private theorem outerPhaseShift_zero (Ω : ℝ × ℝ) : outerPhaseShift Ω 0 = 0 := by
  simp [outerPhaseShift]

private theorem continuous_outerPhaseShift (Ω : ℝ × ℝ) : Continuous (outerPhaseShift Ω) :=
  ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))

/-- A continuous directional derivative along the phase flow has zero Haar mean.
The velocity can have any slope, including zero. -/
theorem integral_outer_torus_derivative_eq_zero (Ω : ℝ × ℝ) {f D : OuterTorus → ℝ}
    (hf : Continuous f) (hD : Continuous D)
    (hd : ∀ θ, HasDerivAt (fun t => f (θ + outerPhaseShift Ω t)) (D θ) 0) :
    (∫ θ, D θ ∂outerTorusMeasure) = 0 := by
  let φ := fun (p : ℝ × OuterTorus) => p.2 + outerPhaseShift Ω p.1
  have hφ : Continuous φ := continuous_snd.add ((continuous_outerPhaseShift Ω).comp continuous_fst)
  have hpoint (t : ℝ) (θ : OuterTorus) :
      HasDerivAt (fun s => f (θ + outerPhaseShift Ω s)) (D (φ (t, θ))) t := by
    have h := HasDerivAt.comp_sub_const t t (by simpa only [sub_self] using hd (φ (t, θ)))
    have hshift (s : ℝ) : t + (s - t) = s := by ring
    simpa only [φ, add_assoc, ← outerPhaseShift_add, hshift] using h
  have h := hasDerivAt_compact_integral (μ := outerTorusMeasure)
    (F := fun t θ => f (φ (t, θ))) (F' := fun t θ => D (φ (t, θ)))
    (hf.comp hφ) (hD.comp hφ) hpoint 0
  have hmean : (fun t => ∫ θ, f (φ (t, θ)) ∂outerTorusMeasure) =
      fun _ => ∫ θ, f θ ∂outerTorusMeasure := by
    funext t
    unfold φ outerTorusMeasure
    exact integral_add_right_eq_self f (outerPhaseShift Ω t)
  rw [hmean] at h
  simpa only [φ, outerPhaseShift_zero, add_zero, deriv_const] using h.deriv.symm

/-- The scaled angular gradient in ordered rotation coordinates. Its Euclidean
norm agrees with the spherical gradient norm because each plane occurs twice. -/
@[expose] noncomputable def outerRotationGradient (R : ℝ) (f : Space → ℝ) (y : Space) :
    EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun ij => (Real.sqrt 2)⁻¹ * scaledAngularWord R [ij] f y

/-- The spherical Dirichlet pairing in normalized rotation coordinates. -/
theorem inner_outerRotationGradient (R : ℝ) (f g : Space → ℝ) (y : Space) :
    ⟪outerRotationGradient R f y, outerRotationGradient R g y⟫_ℝ =
      (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3,
        scaledAngularWord R [ij] f y * scaledAngularWord R [ij] g y := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  have h : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  change inner ℝ ((Real.sqrt 2)⁻¹ * scaledAngularWord R [ij] f y)
    ((Real.sqrt 2)⁻¹ * scaledAngularWord R [ij] g y) = _
  rw [real_inner_comm, Real.inner_apply, ← h]
  ring

private theorem continuous_outerRotationGradient (R : ℝ) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) : Continuous (outerRotationGradient R f) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro ij
  exact ((contDiff_angular_derivative hf ij.1 ij.2).continuous.const_mul _).const_mul _

/-- The rotation generator divided by the physical radius is skew for the
spherical measure, with the same normalization as the outer angular jets. -/
theorem integral_mul_scaled_sphere_rotation_eq_neg (R : ℝ) {u v : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i j : Fin 3) :
    (∫ y : UnitSphere, u y * scaledAngularWord R [(i, j)] v y ∂sphereProb) =
      -(∫ y : UnitSphere, scaledAngularWord R [(i, j)] u y * v y ∂sphereProb) := by
  simp only [scaledAngularWord, mul_left_comm _ R⁻¹, mul_assoc, integral_const_mul,
    integral_mul_angularDerivative_eq_neg hu hv i j, mul_neg]

/-- The weighted angular product divergence has zero spherical integral.
The two inner products distinguish the derivative of the multiplier from
the derivative of the density. -/
theorem integral_outer_angular_product_div_eq_zero (R : ℝ) {ρ M F : Space → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hM : ContDiff ℝ ∞ M) (hF : ContDiff ℝ ∞ F) :
    (∫ y : UnitSphere, ρ y * M y * ((R ^ 2)⁻¹ * sphereLaplacian (fun z => F z) y) +
      ρ y * ⟪outerRotationGradient R M y, outerRotationGradient R F y⟫_ℝ +
      M y * ⟪outerRotationGradient R ρ y, outerRotationGradient R F y⟫_ℝ ∂sphereProb) = 0 := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hcont {v : Space → ℝ} (hv : ContDiff ℝ ∞ v) :
      Continuous (fun y : UnitSphere =>
        ⟪outerRotationGradient R v y, outerRotationGradient R F y⟫_ℝ) :=
    ((continuous_outerRotationGradient R hv).inner (continuous_outerRotationGradient R hF)).comp
      continuous_subtypeVal
  have h₁ : Integrable (fun y : UnitSphere =>
      ρ y * M y * ((R ^ 2)⁻¹ * sphereLaplacian (fun z => F z) y)) sphereProb := by
    have hLap : Continuous (fun y : UnitSphere =>
        sphereLaplacian (fun z => F z) y) := by
      simp_rw [sphereLaplacian_restrict hF]
      exact (contDiff_sphericalLaplaceAt hF).continuous.comp continuous_subtypeVal
    exact (((hρ.mul hM).continuous.comp continuous_subtypeVal).mul
      (hLap.const_mul _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun y : UnitSphere => ρ y *
      ⟪outerRotationGradient R M y, outerRotationGradient R F y⟫_ℝ) sphereProb :=
    ((hρ.continuous.comp continuous_subtypeVal).mul (hcont hM)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₃ : Integrable (fun y : UnitSphere => M y *
      ⟪outerRotationGradient R ρ y, outerRotationGradient R F y⟫_ℝ) sphereProb :=
    ((hM.continuous.comp continuous_subtypeVal).mul (hcont hρ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₁₂ : Integrable (fun y : UnitSphere =>
      ρ y * M y * ((R ^ 2)⁻¹ * sphereLaplacian (fun z => F z) y) +
      ρ y * ⟪outerRotationGradient R M y, outerRotationGradient R F y⟫_ℝ) sphereProb :=
    h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂,
    integral_mul_inv_sq_sphereLaplacian_weighted R hρ hM hF]
  have hpair (u v : Space → ℝ) :
      (∫ y : UnitSphere, u y *
        ⟪outerRotationGradient R v y, outerRotationGradient R F y⟫_ℝ ∂sphereProb) =
      (1 / 2 : ℝ) * ∫ y : UnitSphere, ∑ ij : Fin 3 × Fin 3,
        u y * (scaledAngularWord R [ij] v y * scaledAngularWord R [ij] F y) ∂sphereProb := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [inner_outerRotationGradient, ← Finset.mul_sum, mul_left_comm]
  rw [hpair ρ M, hpair M ρ]
  ring

/-- The angular logarithmic derivative of a positive density in rotation
coordinates, written as its gradient divided by its value. -/
@[expose] noncomputable def outerLogWeightGradient (R : ℝ) (ρ : Space → ℝ) (y : Space) :
    EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  (ρ y)⁻¹ • outerRotationGradient R ρ y

/-- The outer field along the phase orbit through `θ` at the angular point `y`.
The angular jets are the actual scaled rotation gradient and Laplacian. -/
@[expose] noncomputable def outerOrbitFields
    (R : ℝ) (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ)
    (θ : OuterTorus) (y : UnitSphere) : OuterFields (EuclideanSpace ℝ (Fin 3 × Fin 3)) where
  F := fun x t => F x (θ + outerPhaseShift Ω t) y
  U := fun x t => U x (θ + outerPhaseShift Ω t) y
  V := fun x t => V x (θ + outerPhaseShift Ω t) y
  G := fun x t => outerRotationGradient R (F x (θ + outerPhaseShift Ω t)) y
  GU := fun x t => outerRotationGradient R (U x (θ + outerPhaseShift Ω t)) y
  GV := fun x t => outerRotationGradient R (V x (θ + outerPhaseShift Ω t)) y
  lap := fun x t => (R ^ 2)⁻¹ * sphereLaplacian (fun z => F x (θ + outerPhaseShift Ω t) z) y

private theorem outerRotationGradient_multiplier (R a b : ℝ) {F U V : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) (y : Space) :
    outerRotationGradient R (fun z => U z + a * V z + b * F z) y =
      outerRotationGradient R U y + a • outerRotationGradient R V y +
        b • outerRotationGradient R F y := by
  have hdF := hF.differentiable (by simp) y
  have hdU := hU.differentiable (by simp) y
  have hdV := hV.differentiable (by simp) y
  have hs := ((hdU.hasFDerivAt.fun_add (hdV.hasFDerivAt.const_mul a)).fun_add
    (hdF.hasFDerivAt.const_mul b)).fderiv
  apply PiLp.ext
  intro ij
  simp only [outerRotationGradient, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply,
    smul_eq_mul, scaledAngularWord, angularDerivative]
  rw [hs]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Spherical averaging cancels the angular divergence in the outer multiplier
identity. The density derivative remains in the weighted bulk of that identity. -/
theorem integral_outer_angularFluxDiv_eq_zero
    (c : OuterCoefficients) (R : ℝ) (Ω : ℝ × ℝ)
    {ρ : Space → ℝ} {F U V : ℝ → OuterTorus → Space → ℝ} (x : ℝ) (θ : OuterTorus)
    (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ y : UnitSphere, 0 < ρ y)
    (hF : ContDiff ℝ ∞ (F x θ)) (hU : ContDiff ℝ ∞ (U x θ)) (hV : ContDiff ℝ ∞ (V x θ)) :
    (∫ y : UnitSphere, c.angularFluxDiv (outerOrbitFields R Ω F U V θ y)
      (ρ y) (outerLogWeightGradient R ρ y) x 0 ∂sphereProb) = 0 := by
  let M := fun z => U x θ z + c.eta x * V x θ z + (c.eps * c.lam) * F x θ z
  have hM : ContDiff ℝ ∞ M :=
    (hU.add (contDiff_const.mul hV)).add (contDiff_const.mul hF)
  calc
    _ = (c.b x / 4) * ∫ y : UnitSphere,
        ρ y * M y * ((R ^ 2)⁻¹ * sphereLaplacian (fun z => F x θ z) y) +
        ρ y * ⟪outerRotationGradient R M y, outerRotationGradient R (F x θ) y⟫_ℝ +
        M y * ⟪outerRotationGradient R ρ y, outerRotationGradient R (F x θ) y⟫_ℝ ∂sphereProb := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [OuterCoefficients.angularFluxDiv, outerAngularProductDiv, outerOrbitFields,
        OuterCoefficients.multiplier, outerLogWeightGradient, outerPhaseShift_zero, add_zero]
      have hgrad := outerRotationGradient_multiplier R (c.eta x) (c.eps * c.lam) hF hU hV (y : Space)
      have hcancel : (M y * ρ y) * (ρ y)⁻¹ = M y := by
        rw [mul_assoc, mul_inv_cancel₀ (hρpos y).ne', mul_one]
      dsimp only [M] at hcancel
      simp only [← hgrad, inner_add_left, real_inner_smul_left, ← mul_assoc, hcancel]
      simp only [M, add_assoc]
    _ = 0 := by rw [integral_outer_angular_product_div_eq_zero R hρ hM hF, mul_zero]

private theorem differentiableAt_outer_timeFlux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : OuterCoefficients} {f : OuterFields E} {x t : ℝ}
    (h : OuterHasDerivatives c f x t) (ρ : ℝ) :
    DifferentiableAt ℝ (c.timeFlux f ρ x) t := by
  unfold OuterCoefficients.timeFlux
  exact ((((((h.Ut.hasDerivAt.pow 2).const_mul _).add
    ((h.Ft.const_mul _).mul h.Ut.hasDerivAt)).sub
    (h.Gt.norm_sq.const_mul _)).sub
    ((h.Ft.pow 2).const_mul _)).const_mul _).differentiableAt

/-- Averaging the outer temporal flux derivative over the torus gives zero at
each radius and angular point. -/
theorem integral_outer_timeFlux_deriv_eq_zero
    (c : OuterCoefficients) (R : ℝ) (Ω : ℝ × ℝ)
    (F U V : ℝ → OuterTorus → Space → ℝ) (x ρ : ℝ) (y : UnitSphere)
    (h : ∀ θ, OuterHasDerivatives c (outerOrbitFields R Ω F U V θ y) x 0)
    (hflux : Continuous (fun θ => c.timeFlux (outerOrbitFields R Ω F U V θ y) ρ x 0))
    (hdiv : Continuous (fun θ => deriv (c.timeFlux (outerOrbitFields R Ω F U V θ y) ρ x) 0)) :
    (∫ θ, deriv (c.timeFlux (outerOrbitFields R Ω F U V θ y) ρ x) 0 ∂outerTorusMeasure) =
      0 := by
  apply integral_outer_torus_derivative_eq_zero Ω hflux hdiv
  intro θ
  have horbit (t : ℝ) :
      c.timeFlux (outerOrbitFields R Ω F U V (θ + outerPhaseShift Ω t) y) ρ x 0 =
        c.timeFlux (outerOrbitFields R Ω F U V θ y) ρ x t := by
    simp only [OuterCoefficients.timeFlux, outerOrbitFields, outerPhaseShift_zero, add_zero]
  simp_rw [horbit]
  exact (differentiableAt_outer_timeFlux (h θ) ρ).hasDerivAt

/-- A homogeneous Dirichlet trace kills both transverse derivatives of the field.
The signed left endpoint is therefore the radial kinetic flux alone. -/
theorem neg_outer_radialFlux_of_dirichlet
    (c : OuterCoefficients) (R : ℝ) (Ω : ℝ × ℝ)
    {F U V : ℝ → OuterTorus → Space → ℝ} {a : ℝ}
    (hs : ∀ θ, ContDiff ℝ ∞ (F a θ))
    (hzero : ∀ (θ : OuterTorus) (y : UnitSphere), F a θ y = 0)
    (θ : OuterTorus) (y : UnitSphere) (ρ : ℝ)
    (h : OuterHasDerivatives c (outerOrbitFields R Ω F U V θ y) a 0) :
    -c.radialFlux (outerOrbitFields R Ω F U V θ y) ρ a 0 =
      -(ρ * (c.P a / 2 * U a θ y ^ 2)) := by
  let f := outerOrbitFields R Ω F U V θ y
  have hvalue : f.F a = fun _ => 0 :=
    funext fun t => hzero (θ + outerPhaseShift Ω t) y
  have hV : f.V a 0 = 0 := by
    rw [← h.Ft.deriv, hvalue, deriv_const]
  have hG : f.G a 0 = 0 := by
    have htrace : (fun z : UnitSphere => F a θ z) = fun _ => 0 := funext (hzero θ)
    simp only [f, outerOrbitFields, outerPhaseShift_zero, add_zero]
    apply PiLp.ext
    intro ij
    simp only [outerRotationGradient, PiLp.toLp_apply, scaledAngularWord, PiLp.zero_apply]
    rw [← sphereAngularDerivative_restrict (hs θ), htrace]
    simp only [sphereAngularDerivative, deriv_const, dite_eq_ite, ite_self, mul_zero]
  simpa only [f, outerOrbitFields, outerPhaseShift_zero, add_zero] using
    c.neg_radialFlux_of_zero_trace f ρ a 0 (congrFun hvalue 0) hV hG

/-- The product of normalized phase and spherical measures. -/
@[expose] noncomputable def outerTransverseMeasure : Measure (OuterTorus × UnitSphere) :=
  outerTorusMeasure.prod sphereProb

/-- The transverse measure has mass one. -/
instance : IsProbabilityMeasure outerTransverseMeasure := by
  unfold outerTransverseMeasure
  infer_instance

private theorem continuousOn_annulus_slice {Y : Type*} [TopologicalSpace Y]
    {a b : ℝ} {f : ℝ → Y → ℝ}
    (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ univ)) (y : Y) :
    ContinuousOn (fun x => f x y) (Icc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, mem_univ _⟩)

private theorem continuous_annulus_transverse {Y : Type*} [TopologicalSpace Y]
    {a b : ℝ} {f : ℝ → Y → ℝ}
    (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ univ)) {x : ℝ} (hx : x ∈ Icc a b) :
    Continuous (f x) :=
  continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, mem_univ _⟩))

private theorem integrable_outer_annulus {a b : ℝ} {f : ℝ → OuterTorus × UnitSphere → ℝ}
    (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ univ)) :
    Integrable (uncurry f) ((volume.restrict (Ioc a b)).prod outerTransverseMeasure) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set <|
    prod_mono Ioc_subset_Icc_self Subset.rfl

private theorem integrable_outer_radialIntegral {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → OuterTorus × UnitSphere → ℝ}
    (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ univ)) :
    Integrable (fun y => ∫ x in a..b, f x y) outerTransverseMeasure := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (integrable_outer_annulus hf).integral_prod_right

private theorem integral_outer_radialIntegral_eq_zero {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → OuterTorus × UnitSphere → ℝ}
    (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ univ))
    (hz : ∀ x ∈ Icc a b, (∫ y, f x y ∂outerTransverseMeasure) = 0) :
    (∫ y, (∫ x in a..b, f x y) ∂outerTransverseMeasure) = 0 := by
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [← integral_integral_swap (integrable_outer_annulus hf)]
  calc
    _ = ∫ _ in Ioc a b, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc (fun x hx => hz x (Ioc_subset_Icc_self hx))
    _ = 0 := by simp only [integral_zero]

/-- The averaged outer multiplier identity on a closed annulus. Both transverse
divergences cancel by integration on the respective compact spaces. The radial
endpoint fluxes and the entire weighted bulk, including the logarithmic density
term, retain their signs and coefficients from the pointwise identity.

The fields `U` and `V` are the radial and phase derivatives of `F` as specified by
`OuterHasDerivatives`. The continuity hypotheses ensure integrability on the
compact annulus and justify the two changes of integration order. Set
`angularArea` to one for normalized angular means or to the physical sphere
area for surface integrals. -/
theorem integral_outer_multiplier_eq_flux_add_bulk
    (c : OuterCoefficients) (R : ℝ) (Ω : ℝ × ℝ) (angularArea : ℝ≥0)
    {ρ : Space → ℝ} {F U V : ℝ → OuterTorus → Space → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ y : UnitSphere, 0 < ρ y)
    (hF : ∀ x ∈ Icc a b, ∀ θ, ContDiff ℝ ∞ (F x θ))
    (hU : ∀ x ∈ Icc a b, ∀ θ, ContDiff ℝ ∞ (U x θ))
    (hV : ∀ x ∈ Icc a b, ∀ θ, ContDiff ℝ ∞ (V x θ))
    (h : ∀ x ∈ Icc a b, ∀ (θ : OuterTorus) (y : UnitSphere),
      OuterHasDerivatives c (outerOrbitFields R Ω F U V θ y) x 0) :
    let f := fun y : OuterTorus × UnitSphere => outerOrbitFields R Ω F U V y.1 y.2
    let flux := fun x (y : OuterTorus × UnitSphere) => c.radialFlux (f y) (ρ y.2) x 0
    let timeFlux := fun x (y : OuterTorus × UnitSphere) => c.timeFlux (f y) (ρ y.2) x
    let timeDiv := fun x y => deriv (timeFlux x y) 0
    let angDiv := fun x (y : OuterTorus × UnitSphere) =>
      c.angularFluxDiv (f y) (ρ y.2) (outerLogWeightGradient R ρ y.2) x 0
    let bulk := fun x (y : OuterTorus × UnitSphere) =>
      c.bulk (f y) (ρ y.2) (outerLogWeightGradient R ρ y.2) x 0
    (∀ y, IntervalIntegrable (fun x => deriv (flux · y) x) volume a b) →
    Continuous (flux a) → Continuous (flux b) →
    (∀ x ∈ Icc a b, Continuous (fun y => timeFlux x y 0)) →
    ContinuousOn (uncurry timeDiv) (Icc a b ×ˢ univ) →
    ContinuousOn (uncurry angDiv) (Icc a b ×ˢ univ) →
    ContinuousOn (uncurry bulk) (Icc a b ×ˢ univ) →
    (∫ y, (∫ x in a..b, ρ y.2 * c.multiplier (f y) x 0 * c.operator (f y) x 0)
      ∂(angularArea • outerTransverseMeasure)) =
    (∫ y, flux b y ∂(angularArea • outerTransverseMeasure)) - (∫ y, flux a y ∂(angularArea • outerTransverseMeasure)) +
    (∫ y, (∫ x in a..b, bulk x y) ∂(angularArea • outerTransverseMeasure)) := by
  intro f flux timeFlux timeDiv angDiv bulk hr hfa hfb htf ht ha hq
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_sub, ← mul_add]
  congr 1
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hzeroTime (x : ℝ) (hx : x ∈ Icc a b) :
      (∫ y, timeDiv x y ∂outerTransverseMeasure) = 0 := by
    have hc := continuous_annulus_transverse ht hx
    have hi := hc.integrable_of_hasCompactSupport (μ := outerTransverseMeasure)
      (HasCompactSupport.of_compactSpace _)
    change Integrable (timeDiv x) (outerTorusMeasure.prod sphereProb) at hi
    unfold outerTransverseMeasure
    rw [integral_prod_symm _ hi]
    simp_rw [show ∀ y : UnitSphere, (∫ θ, timeDiv x (θ, y) ∂outerTorusMeasure) = 0 from
      fun y => integral_outer_timeFlux_deriv_eq_zero c R Ω F U V x (ρ y) y
        (fun θ => h x hx θ y) ((htf x hx).comp (continuous_id.prodMk continuous_const))
        (hc.comp (continuous_id.prodMk continuous_const)), integral_zero]
  have hzeroAng (x : ℝ) (hx : x ∈ Icc a b) :
      (∫ y, angDiv x y ∂outerTransverseMeasure) = 0 := by
    have hi := (continuous_annulus_transverse ha hx).integrable_of_hasCompactSupport
      (μ := outerTransverseMeasure) (HasCompactSupport.of_compactSpace _)
    change Integrable (angDiv x) (outerTorusMeasure.prod sphereProb) at hi
    unfold outerTransverseMeasure
    rw [integral_prod _ hi]
    simp_rw [show ∀ θ : OuterTorus, (∫ y, angDiv x (θ, y) ∂sphereProb) = 0 from
      fun θ => integral_outer_angularFluxDiv_eq_zero c R Ω x θ hρ hρpos
        (hF x hx θ) (hU x hx θ) (hV x hx θ), integral_zero]
  have hleft := hfa.integrable_of_hasCompactSupport (μ := outerTransverseMeasure)
    (HasCompactSupport.of_compactSpace _)
  have hright := hfb.integrable_of_hasCompactSupport (μ := outerTransverseMeasure)
    (HasCompactSupport.of_compactSpace _)
  have hpair (y : OuterTorus × UnitSphere) :
      (∫ x in a..b, ρ y.2 * c.multiplier (f y) x 0 * c.operator (f y) x 0) =
      flux b y - flux a y + (∫ x in a..b, timeDiv x y) + (∫ x in a..b, angDiv x y) +
        (∫ x in a..b, bulk x y) :=
    intervalIntegral_outer_multiplier_divergence (outerLogWeightGradient R ρ y.2)
      hab (fun x hx => h x hx y.1 y.2) (hr y)
      ((continuousOn_annulus_slice ht y).intervalIntegrable_of_Icc hab)
      ((continuousOn_annulus_slice ha y).intervalIntegrable_of_Icc hab)
      ((continuousOn_annulus_slice hq y).intervalIntegrable_of_Icc hab)
  calc
    _ = ∫ y, flux b y - flux a y + (∫ x in a..b, timeDiv x y) +
        (∫ x in a..b, angDiv x y) + (∫ x in a..b, bulk x y) ∂outerTransverseMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall hpair)
    _ = _ := by
      have hit := integrable_outer_radialIntegral hab ht
      have hia := integrable_outer_radialIntegral hab ha
      have hiq := integrable_outer_radialIntegral hab hq
      have hiFlux : Integrable (fun y => flux b y - flux a y) outerTransverseMeasure :=
        hright.sub hleft
      have hiTime : Integrable (fun y => flux b y - flux a y + (∫ x in a..b, timeDiv x y))
          outerTransverseMeasure := hiFlux.add hit
      have hiAng : Integrable (fun y => flux b y - flux a y + (∫ x in a..b, timeDiv x y) +
          (∫ x in a..b, angDiv x y)) outerTransverseMeasure := hiTime.add hia
      rw [integral_add hiAng hiq, integral_add hiTime hia, integral_add hiFlux hit,
        integral_sub hright hleft, integral_outer_radialIntegral_eq_zero hab ht hzeroTime,
        integral_outer_radialIntegral_eq_zero hab ha hzeroAng, add_zero, add_zero]

end NLW
