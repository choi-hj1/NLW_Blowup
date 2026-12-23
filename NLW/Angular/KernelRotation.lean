module

public import NLW.Angular.ZonalOperator
public import NLW.Cauchy.AngularAverage
public import NLW.Cauchy.Rotation
public import NLW.Cauchy.Sphere

import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Rotation covariance of zonal integral operators -/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

/-- An ambient zonal integral centered at `x`, with scalar kernel `k`. -/
@[expose] noncomputable def zonalIntegral (k : ℝ → ℝ) (f : Space → ℝ) (x : Space) : ℝ :=
  ∫ w : UnitSphere, k (inner ℝ x (w : Space)) * f (w : Space) ∂sphereProb

theorem zonalApply_eq_zonalIntegral (L : ℕ) (a : ℕ → ℝ) (f : Space → ℝ) (x : UnitSphere) :
    zonalApply L a (fun w => f (w : Space)) x = zonalIntegral (zonalSum L a) f (x : Space) := rfl

/-- Rotating the center transfers the same rotation to the input of the zonal integral. -/
theorem zonalIntegral_linearIsometryEquiv {k : ℝ → ℝ} {f : Space → ℝ}
    (hk : Continuous k) (hf : Continuous f) (e : Space ≃ₗᵢ[ℝ] Space) (x : Space) :
    zonalIntegral k f (e x) = zonalIntegral k (f ∘ e) x := by
  let g := fun y => k (inner ℝ (e x) y) * f y
  have hg : Continuous g := (hk.comp (innerSL ℝ (e x)).continuous).mul hf
  simpa only [g, zonalIntegral, sphereMean, one_smul, zero_add, Function.comp_apply,
    LinearIsometryEquiv.inner_map_map] using
      (sphereMean_linearIsometryEquiv g hg 1 0 e).symm

/-- A smooth scalar kernel and a smooth input give a smooth ambient zonal integral. -/
theorem contDiff_zonalIntegral {k : ℝ → ℝ} {f : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (zonalIntegral k f) := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hinner : ContDiff ℝ ∞ (fun p : Space × Space => inner ℝ p.1 p.2) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact contDiff_compact_integral_image (μ := sphereProb)
    (F := fun x w => k (inner ℝ x w) * f w) continuous_subtypeVal
    ((hk.comp hinner).mul (hf.comp contDiff_snd))

/-- Differentiation with respect to a plane rotation moves the infinitesimal
rotation derivative to the input of the zonal integral. -/
theorem hasDerivAt_zonalIntegral_rotPlane {k : ℝ → ℝ} {f : Space → ℝ}
    (hk : Continuous k) (hf : ContDiff ℝ ∞ f)
    (i j : Fin 3) (hij : i ≠ j) (x : Space) (s : ℝ) :
    HasDerivAt (fun t => zonalIntegral k f (rotPlane i j hij t x))
      (zonalIntegral k (angularDerivative i j f) (rotPlane i j hij s x)) s := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let A := fun w : UnitSphere => k (inner ℝ x (w : Space))
  let F := fun t (w : UnitSphere) => A w * f (rotPlane i j hij t (w : Space))
  let F' := fun t (w : UnitSphere) =>
    A w * angularDerivative i j f (rotPlane i j hij t (w : Space))
  have hA : Continuous A := hk.comp ((innerSL ℝ x).continuous.comp continuous_subtypeVal)
  have hrot : Continuous (fun p : ℝ × UnitSphere => rotPlane i j hij p.1 (p.2 : Space)) :=
    (continuous_rot_plane i j hij).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hF : Continuous (Function.uncurry F) := (hA.comp continuous_snd).mul (hf.continuous.comp hrot)
  have hang := (contDiff_angular_derivative hf i j).continuous
  have hF' : Continuous (Function.uncurry F') := (hA.comp continuous_snd).mul (hang.comp hrot)
  have hp (t : ℝ) (w : UnitSphere) : HasDerivAt (F · w) (F' t w) t :=
    (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_rot_plane i j hij t (w : Space))).const_mul (A w)
  have hD := hasDerivAt_compact_integral (μ := sphereProb) hF hF' hp s
  have heq : (fun t => zonalIntegral k f (rotPlane i j hij t x)) =
      fun t => ∫ w : UnitSphere, F t w ∂sphereProb :=
    funext fun t => zonalIntegral_linearIsometryEquiv hk hf.continuous (rotPlane i j hij t) x
  rw [heq, zonalIntegral_linearIsometryEquiv hk hang]
  exact hD

/-- The ambient infinitesimal angular derivative commutes with the zonal integral. -/
theorem angularDerivative_zonalIntegral {k : ℝ → ℝ} {f : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : Space) :
    angularDerivative i j (zonalIntegral k f) x =
      zonalIntegral k (angularDerivative i j f) x := by
  by_cases hij : i = j
  · subst j
    simp only [angularDerivative, sub_self, map_zero, zonalIntegral, mul_zero, integral_zero]
  have hdiff := (contDiff_zonalIntegral hk hf).differentiable (by simp) (rotPlane i j hij 0 x)
  have hcurve := hdiff.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rot_plane i j hij 0 x)
  simpa only [rot_plane_zero_apply, angularDerivative] using
    hcurve.unique (hasDerivAt_zonalIntegral_rotPlane hk.continuous hf i j hij x 0)

end NLW
