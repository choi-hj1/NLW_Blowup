module

public import NLW.Radial.BallParts
public import NLW.Radial.OuterAverage

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Averaging the ball multiplier divergence

The angular fluxes use the unit-sphere rotation gradient. The temporal fluxes
are differentiated along the translation flow on the phase torus.
-/

public section

open MeasureTheory Metric
open scoped ContDiff InnerProductSpace

namespace NLW

/-- Ball fields along the phase orbit through `θ`, with angular jets taken on
the unit sphere. The profiles are given by ambient extensions in the angular variable. -/
@[expose] noncomputable def ballOrbitFields
    (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ)
    (θ : OuterTorus) (y : UnitSphere) : BallFields (EuclideanSpace ℝ (Fin 3 × Fin 3)) where
  F := fun r τ => F r (θ + outerPhaseShift Ω τ) y
  U := fun r τ => U r (θ + outerPhaseShift Ω τ) y
  V := fun r τ => V r (θ + outerPhaseShift Ω τ) y
  G := fun r τ => outerRotationGradient 1 (F r (θ + outerPhaseShift Ω τ)) y
  GU := fun r τ => outerRotationGradient 1 (U r (θ + outerPhaseShift Ω τ)) y
  GV := fun r τ => outerRotationGradient 1 (V r (θ + outerPhaseShift Ω τ)) y
  lap := fun r τ => sphereLaplacian (fun z => F r (θ + outerPhaseShift Ω τ) z) y

/-- The time-independent ball weights and their unit-sphere gradients. -/
@[expose] noncomputable def ballAngularWeights (w a : ℝ → Space → ℝ) (y : UnitSphere) :
    BallWeights (EuclideanSpace ℝ (Fin 3 × Fin 3)) where
  w := fun r => w r y
  a := fun r => a r y
  Gw := fun r => outerRotationGradient 1 (w r) y
  Ga := fun r => outerRotationGradient 1 (a r) y

private theorem ball_phaseShift_zero (Ω : ℝ × ℝ) : outerPhaseShift Ω 0 = 0 := by
  simp [outerPhaseShift]

private theorem ball_rotationGradient_sub {u v : Space → ℝ} {y : Space}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    outerRotationGradient 1 (fun z => u z - v z) y =
      outerRotationGradient 1 u y - outerRotationGradient 1 v y := by
  apply PiLp.ext
  intro ij
  simp only [outerRotationGradient, PiLp.sub_apply, PiLp.toLp_apply, scaledAngularWord,
    angularDerivative, (hu.hasFDerivAt.fun_sub hv.hasFDerivAt).fderiv, sub_apply, mul_sub]

private theorem integral_ball_weighted_angular_div_eq_zero (C : ℝ) {w M F : Space → ℝ}
    (hw : ContDiff ℝ ∞ w) (hM : ContDiff ℝ ∞ M) (hF : ContDiff ℝ ∞ F) :
    (∫ y : UnitSphere, C * outerAngularProductDiv (w y * M y)
      (w y • outerRotationGradient 1 M y + M y • outerRotationGradient 1 w y)
      (outerRotationGradient 1 F y) (sphereLaplacian (fun z => F z) y) ∂sphereProb) = 0 := by
  rw [integral_const_mul]
  simp only [outerAngularProductDiv, inner_add_left, real_inner_smul_left, ← add_assoc]
  have h := integral_outer_angular_product_div_eq_zero 1 hw hM hF
  simp only [one_pow, inv_one, one_mul] at h
  rw [h, mul_zero]

/-- The temporal multiplier's angular flux has zero mean on each sphere. -/
theorem integral_ball_temporalAngularFluxDiv_eq_zero
    (c : BallCoefficients) (Ω : ℝ × ℝ)
    {F U V : ℝ → OuterTorus → Space → ℝ} {w a : ℝ → Space → ℝ}
    (r : ℝ) (θ : OuterTorus)
    (hw : ContDiff ℝ ∞ (w r)) (hF : ContDiff ℝ ∞ (F r θ))
    (hV : ContDiff ℝ ∞ (V r θ)) :
    (∫ y : UnitSphere, c.temporalAngularFluxDiv (ballOrbitFields Ω F U V θ y)
      (ballAngularWeights w a y) r 0 ∂sphereProb) = 0 := by
  simp only [BallCoefficients.temporalAngularFluxDiv, ballOrbitFields, ballAngularWeights,
    ball_phaseShift_zero, add_zero]
  simp_rw [← ball_rotationGradient_sub (hV.differentiable (by simp) _)
    (hF.differentiable (by simp) _)]
  exact integral_ball_weighted_angular_div_eq_zero (c.C r) hw (hV.sub hF) hF

/-- The radial multiplier's angular flux has zero mean on each sphere. -/
theorem integral_ball_radialAngularFluxDiv_eq_zero
    (c : BallCoefficients) (Ω : ℝ × ℝ)
    {F U V : ℝ → OuterTorus → Space → ℝ} {w a : ℝ → Space → ℝ}
    (r : ℝ) (θ : OuterTorus)
    (ha : ContDiff ℝ ∞ (a r)) (hF : ContDiff ℝ ∞ (F r θ))
    (hU : ContDiff ℝ ∞ (U r θ)) :
    (∫ y : UnitSphere, c.radialAngularFluxDiv (ballOrbitFields Ω F U V θ y)
      (ballAngularWeights w a y) r 0 ∂sphereProb) = 0 := by
  simpa only [BallCoefficients.radialAngularFluxDiv, ballOrbitFields, ballAngularWeights,
    ball_phaseShift_zero, add_zero] using
    integral_ball_weighted_angular_div_eq_zero (c.C r) ha hU hF

/-- The sum of the two time-flux derivatives has zero phase-torus mean at each
radius and angular point. -/
theorem integral_ball_timeFlux_deriv_eq_zero
    (c : BallCoefficients) (Ω : ℝ × ℝ) (F U V : ℝ → OuterTorus → Space → ℝ)
    (r : ℝ) (w a : ℝ → ℝ) (y : UnitSphere)
    (h : ∀ θ, BallHasDerivatives (ballOrbitFields Ω F U V θ y) r 0) :
    let f := fun θ => ballOrbitFields Ω F U V θ y
    let timeFlux := fun θ τ => c.radialTimeFlux (f θ) a r τ + c.temporalTimeFlux (f θ) w r τ
    let timeDiv := fun θ => deriv (c.radialTimeFlux (f θ) a r) 0 +
      deriv (c.temporalTimeFlux (f θ) w r) 0
    Continuous (fun θ => timeFlux θ 0) → Continuous timeDiv →
      (∫ θ, timeDiv θ ∂outerTorusMeasure) = 0 := by
  intro f timeFlux timeDiv hflux hdiv
  apply integral_outer_torus_derivative_eq_zero Ω hflux hdiv
  intro θ
  have horbit (τ : ℝ) : timeFlux (θ + outerPhaseShift Ω τ) 0 = timeFlux θ τ := by
    simp only [timeFlux, f, BallCoefficients.radialTimeFlux, BallCoefficients.temporalTimeFlux,
      ballOrbitFields, ball_phaseShift_zero, add_zero]
  simp_rw [horbit]
  have hrad : DifferentiableAt ℝ (c.radialTimeFlux (f θ) a r) 0 := by
    unfold BallCoefficients.radialTimeFlux
    exact (((h θ).Ut.hasDerivAt.pow 2).const_mul _).differentiableAt
  have htemp : DifferentiableAt ℝ (c.temporalTimeFlux (f θ) w r) 0 := by
    unfold BallCoefficients.temporalTimeFlux
    have hU := ((h θ).Ut.hasDerivAt.pow 2).div_const 2
    have hFU := ((h θ).Ft.const_mul (2 * c.s)).mul (h θ).Ut.hasDerivAt
    have hG := (h θ).Gt.norm_sq.const_mul (c.C r / 2)
    have hF := ((h θ).Ft.pow 2).const_mul (c.Q r / 2)
    exact ((((hU.neg.add hFU).sub hG).sub hF).const_mul (w r)).differentiableAt
  exact hrad.hasDerivAt.add htemp.hasDerivAt

/-- The phase and sphere mean of the combined multiplier pairing at a fixed ball
radius equals the mean radial flux derivative plus the mean bulk. The radial
derivatives are taken before averaging. -/
theorem integral_ball_multiplier_divergence
    (c : BallCoefficients) (Ω : ℝ × ℝ)
    {F U V : ℝ → OuterTorus → Space → ℝ} {w a : ℝ → Space → ℝ} (r : ℝ)
    (hw : ContDiff ℝ ∞ (w r)) (ha : ContDiff ℝ ∞ (a r))
    (hF : ∀ θ, ContDiff ℝ ∞ (F r θ)) (hU : ∀ θ, ContDiff ℝ ∞ (U r θ))
    (hV : ∀ θ, ContDiff ℝ ∞ (V r θ))
    (h : ∀ (θ : OuterTorus) (y : UnitSphere),
      BallHasDerivatives (ballOrbitFields Ω F U V θ y) r 0)
    (hw₁ : ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => w x y) r)
    (hw₂ : ∀ y : UnitSphere, DifferentiableAt ℝ (deriv (fun x => w x y)) r)
    (ha₁ : ∀ y : UnitSphere, DifferentiableAt ℝ (fun x => a x y) r)
    (hC : DifferentiableAt ℝ c.C r) (hQ : DifferentiableAt ℝ c.Q r) :
    let f := fun z : OuterTorus × UnitSphere => ballOrbitFields Ω F U V z.1 z.2
    let p := fun z : OuterTorus × UnitSphere => ballAngularWeights w a z.2
    let radialDiv := fun z => deriv (fun x => c.radialRadialFlux (f z) (p z).a x 0) r +
      deriv (fun x => c.temporalRadialFlux (f z) (p z).w x 0) r
    let timeFlux := fun z τ =>
      c.radialTimeFlux (f z) (p z).a r τ + c.temporalTimeFlux (f z) (p z).w r τ
    let timeDiv := fun z => deriv (c.radialTimeFlux (f z) (p z).a r) 0 +
      deriv (c.temporalTimeFlux (f z) (p z).w r) 0
    let radialAngDiv := fun z => c.radialAngularFluxDiv (f z) (p z) r 0
    let temporalAngDiv := fun z => c.temporalAngularFluxDiv (f z) (p z) r 0
    let bulk := fun z => c.radialBulk (f z) (p z) r 0 + c.temporalBulk (f z) (p z) r 0
    Continuous (fun z => timeFlux z 0) → Continuous timeDiv →
    Integrable radialAngDiv outerTransverseMeasure → Integrable temporalAngDiv outerTransverseMeasure →
    Integrable radialDiv outerTransverseMeasure → Integrable bulk outerTransverseMeasure →
    (∫ z, ((p z).a r * (f z).U r 0 + (p z).w r * ((f z).V r 0 - (f z).F r 0)) *
      c.operator (f z) r 0 ∂outerTransverseMeasure) =
      (∫ z, radialDiv z ∂outerTransverseMeasure) + (∫ z, bulk z ∂outerTransverseMeasure) := by
  intro f p radialDiv timeFlux timeDiv radialAngDiv temporalAngDiv bulk
    hflux htime hrAng htAng hrDiv hbulk
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hiTime := htime.integrable_of_hasCompactSupport (μ := outerTransverseMeasure)
    (HasCompactSupport.of_compactSpace _)
  have hiRadTime : Integrable (fun z => radialDiv z + timeDiv z) outerTransverseMeasure :=
    hrDiv.add hiTime
  have hiAng : Integrable (fun z => radialAngDiv z + temporalAngDiv z) outerTransverseMeasure :=
    hrAng.add htAng
  have hiDiv : Integrable
      (fun z => radialDiv z + timeDiv z + (radialAngDiv z + temporalAngDiv z))
      outerTransverseMeasure := hiRadTime.add hiAng
  have hzeroTime : (∫ z, timeDiv z ∂outerTransverseMeasure) = 0 := by
    change Integrable timeDiv (outerTorusMeasure.prod sphereProb) at hiTime
    rw [outerTransverseMeasure, integral_prod_symm _ hiTime]
    have hslice (y : UnitSphere) :
        (∫ θ, timeDiv (θ, y) ∂outerTorusMeasure) = 0 :=
      integral_ball_timeFlux_deriv_eq_zero c Ω F U V r (fun x => w x y) (fun x => a x y) y
        (fun θ => h θ y) (hflux.comp (continuous_id.prodMk continuous_const))
        (htime.comp (continuous_id.prodMk continuous_const))
    simp only [hslice, integral_zero]
  have hzeroAng : (∫ z, radialAngDiv z + temporalAngDiv z ∂outerTransverseMeasure) = 0 := by
    rw [integral_add hrAng htAng, outerTransverseMeasure]
    change Integrable radialAngDiv (outerTorusMeasure.prod sphereProb) at hrAng
    change Integrable temporalAngDiv (outerTorusMeasure.prod sphereProb) at htAng
    rw [integral_prod _ hrAng, integral_prod _ htAng]
    have hrad (θ : OuterTorus) : (∫ y, radialAngDiv (θ, y) ∂sphereProb) = 0 :=
      integral_ball_radialAngularFluxDiv_eq_zero c Ω r θ ha (hF θ) (hU θ)
    have htemp (θ : OuterTorus) : (∫ y, temporalAngDiv (θ, y) ∂sphereProb) = 0 :=
      integral_ball_temporalAngularFluxDiv_eq_zero c Ω r θ hw (hF θ) (hV θ)
    simp only [hrad, htemp, integral_zero, add_zero]
  calc
    _ = ∫ z, radialDiv z + timeDiv z + (radialAngDiv z + temporalAngDiv z) + bulk z
        ∂outerTransverseMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun z =>
        ball_multiplier_divergence (h z.1 z.2) (hw₁ z.2) (hw₂ z.2) (ha₁ z.2) hC hQ)
    _ = _ := by
      rw [integral_add hiDiv hbulk, integral_add hiRadTime hiAng, integral_add hrDiv hiTime,
        hzeroTime, hzeroAng, add_zero, add_zero]

end NLW
