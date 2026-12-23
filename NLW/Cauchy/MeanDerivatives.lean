module

public import NLW.Cauchy.Sphere
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Derivatives of spherical means -/

public section

open Function MeasureTheory
open scoped BigOperators ContDiff

namespace NLW

variable {f : Space → ℝ}

private theorem continuous_sphere_sample_time (x : Space) :
    Continuous (fun z : ℝ × UnitSphere ↦ x + z.1 • (z.2 : Space)) :=
  continuous_const.add (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))

private theorem continuous_sphere_sample_space (t : ℝ) :
    Continuous (fun z : Space × UnitSphere ↦ z.1 + t • (z.2 : Space)) :=
  continuous_fst.add ((continuous_const_smul t).comp
    (continuous_subtypeVal.comp continuous_snd))

private theorem hasDerivAt_sphere_sample (t : ℝ) (x η : Space) :
    HasDerivAt (fun s : ℝ ↦ x + s • η) η t := by
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const η).const_add x)

/-- The spherical mean of a smooth function is jointly smooth in signed
radius and center. -/
theorem contDiff_sphereMean (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (uncurry (sphereMean f)) :=
  contDiff_compact_integral_add_smul (μ := sphereProb) hf continuous_subtypeVal

/-- The radius derivative of the spherical mean is the mean of the directional
derivative along the angular variable. -/
theorem hasDerivAt_sphereMean_time (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Space) :
    HasDerivAt (fun s ↦ sphereMean f s x)
      (∫ η : UnitSphere, fderiv ℝ f (x + t • (η : Space)) (η : Space) ∂sphereProb) t := by
  refine hasDerivAt_compact_integral (μ := sphereProb)
    (F := fun s η ↦ f (x + s • (η : Space)))
    (F' := fun s η ↦ fderiv ℝ f (x + s • (η : Space)) (η : Space)) ?_ ?_ ?_ t
  · exact hf.continuous.comp (continuous_sphere_sample_time x)
  · exact ((hf.continuous_fderiv (by simp)).comp (continuous_sphere_sample_time x)).clm_apply
      (continuous_subtypeVal.comp continuous_snd)
  · intro s η
    have hd := (hf.differentiable (by simp) (x + s • (η : Space))).hasFDerivAt
    exact hd.comp_hasDerivAt s (hasDerivAt_sphere_sample s x η)

/-- The second radius derivative of the spherical mean averages the Hessian
applied twice in the angular direction. -/
theorem hasDerivAt_deriv_sphereMean_time (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Space) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ sphereMean f r x) s)
      (∫ η : UnitSphere,
        fderiv ℝ (fderiv ℝ f) (x + t • (η : Space)) (η : Space) (η : Space) ∂sphereProb) t := by
  simp_rw [(hasDerivAt_sphereMean_time hf _ x).deriv]
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  refine hasDerivAt_compact_integral (μ := sphereProb)
    (F := fun s η ↦ fderiv ℝ f (x + s • (η : Space)) (η : Space))
    (F' := fun s η ↦ fderiv ℝ (fderiv ℝ f) (x + s • (η : Space))
      (η : Space) (η : Space)) ?_ ?_ ?_ t
  · exact ((hf.continuous_fderiv (by simp)).comp (continuous_sphere_sample_time x)).clm_apply
      (continuous_subtypeVal.comp continuous_snd)
  · have hη : Continuous (fun z : ℝ × UnitSphere ↦ (z.2 : Space)) :=
      continuous_subtypeVal.comp continuous_snd
    exact (((hdf.continuous_fderiv (by simp)).comp
      (continuous_sphere_sample_time x)).clm_apply hη).clm_apply hη
  · intro s η
    have hD := (hdf.differentiable (by simp) (x + s • (η : Space))).hasFDerivAt
    have hsample : HasDerivAt (fun r : ℝ ↦ fderiv ℝ f (x + r • (η : Space)))
        (fderiv ℝ (fderiv ℝ f) (x + s • (η : Space)) (η : Space)) s :=
      hD.comp_hasDerivAt s (hasDerivAt_sphere_sample s x η)
    exact (ContinuousLinearMap.apply ℝ ℝ (η : Space)).hasFDerivAt.comp_hasDerivAt s hsample

private theorem hasFDerivAt_sphere_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Space → G} (hg : ContDiff ℝ ∞ g) (t : ℝ) (x : Space) :
    HasFDerivAt (fun y ↦ ∫ η : UnitSphere, g (y + t • (η : Space)) ∂sphereProb)
      (∫ η : UnitSphere, fderiv ℝ g (x + t • (η : Space)) ∂sphereProb) x := by
  refine hasFDerivAt_compact_integral (μ := sphereProb)
    (F := fun y η ↦ g (y + t • (η : Space)))
    (F' := fun y η ↦ fderiv ℝ g (y + t • (η : Space))) ?_ ?_ ?_ x
  · exact hg.continuous.comp (continuous_sphere_sample_space t)
  · exact (hg.continuous_fderiv (by simp)).comp (continuous_sphere_sample_space t)
  · intro y η
    have h := ((hg.differentiable (by simp) (y + t • (η : Space))).hasFDerivAt).comp y
      ((hasFDerivAt_id y).add_const (t • (η : Space)))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using h

private theorem integrable_sphere_sample {G : Type*} [NormedAddCommGroup G]
    {g : Space → G} (hg : Continuous g) (t : ℝ) (x : Space) :
    Integrable (fun η : UnitSphere ↦ g (x + t • (η : Space))) sphereProb :=
  (hg.comp (Continuous.uncurry_left (f := fun y (η : UnitSphere) ↦ y + t • (η : Space)) x
    (continuous_sphere_sample_space t))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem sphere_mean_spatial_second_derivative (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x v w : Space) :
    fderiv ℝ (fderiv ℝ (sphereMean f t)) x v w =
      ∫ η : UnitSphere, fderiv ℝ (fderiv ℝ f) (x + t • (η : Space)) v w ∂sphereProb := by
  have hfirst : fderiv ℝ (sphereMean f t) =
      fun y ↦ ∫ η : UnitSphere, fderiv ℝ f (y + t • (η : Space)) ∂sphereProb :=
    funext fun y ↦ (hasFDerivAt_sphere_integral hf t y).fderiv
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hsecond := (hasFDerivAt_sphere_integral hdf t x).fderiv
  rw [hfirst, hsecond]
  let G := fun y : Space ↦ fderiv ℝ (fderiv ℝ f) y
  have hG : Continuous G := hdf.continuous_fderiv (by simp)
  rw [ContinuousLinearMap.integral_apply (integrable_sphere_sample hG t x) v]
  rw [ContinuousLinearMap.integral_apply
    (integrable_sphere_sample (hG.clm_apply continuous_const) t x) w]

/-- The spatial Laplacian commutes with taking a spherical mean. -/
theorem laplacian_sphereMean (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Space) :
    Laplacian.laplacian (sphereMean f t) x = sphereMean (Laplacian.laplacian f) t x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hG : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have hsample (i : Fin 3) : Integrable
      (fun η : UnitSphere ↦ fderiv ℝ (fderiv ℝ f) (x + t • (η : Space)) (e i) (e i))
      sphereProb :=
    integrable_sphere_sample ((hG.clm_apply continuous_const).clm_apply continuous_const) t x
  unfold sphereMean
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [integral_finsetSum _ (fun i _ ↦ hsample i)]
  exact Finset.sum_congr rfl fun i _ ↦ sphere_mean_spatial_second_derivative hf t x (e i) (e i)

/-- The spherical mean is even in its signed radius by antipodal symmetry. -/
theorem sphereMean_even (hf : Continuous f) (x : Space) :
    Function.Even (fun t ↦ sphereMean f t x) := by
  intro t
  simpa only [sphereMean, LinearIsometryEquiv.coe_neg, neg_smul, smul_neg] using
    sphereMean_linearIsometryEquiv f hf t x (LinearIsometryEquiv.neg ℝ)

/-- The first radius derivative vanishes at radius zero. -/
theorem deriv_sphereMean_time_zero (hf : ContDiff ℝ ∞ f) (x : Space) :
    deriv (fun t ↦ sphereMean f t x) 0 = 0 := by
  let m : ℝ → ℝ := fun t ↦ sphereMean f t x
  have heq : (fun t ↦ m (-t)) = m := funext (sphereMean_even hf.continuous x)
  have hd : HasDerivAt m (deriv m 0) 0 :=
    (hasDerivAt_sphereMean_time hf 0 x).differentiableAt.hasDerivAt
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have hn : HasDerivAt (fun t ↦ m (-t)) (-(deriv m 0)) 0 := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hd.comp_of_eq 0 hneg (neg_zero.symm)
  rw [heq] at hn
  linarith only [hn.deriv]

end NLW
