module

public import NLW.Cauchy.AngularAverage
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Radial extension from the unit sphere

Away from the origin, radial normalization is smooth and its derivative is
the tangential projection divided by the radius. The angular derivative
formula expresses this projection using the ordered infinitesimal rotations.
-/

public section

open Filter Metric
open scoped BigOperators ContDiff Topology

namespace NLW

/-- Radial normalization, with the first coordinate unit vector as its value at zero. -/
noncomputable def sphereNormalize (x : Space) : UnitSphere := by
  classical
  exact if hx : x = 0 then
    ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0)⟩
  else
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩

/-- The value used to totalize radial normalization at the origin. -/
theorem coe_sphereNormalize_zero :
    (sphereNormalize 0 : Space) = EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  simp [sphereNormalize]

/-- At a nonzero point, radial normalization divides the point by its norm. -/
theorem coe_sphereNormalize_of_ne_zero {x : Space} (hx : x ≠ 0) :
    (sphereNormalize x : Space) = ‖x‖⁻¹ • x := by
  simp only [sphereNormalize, dite_eq_right hx]

/-- Every normalized point has unit norm. -/
@[simp] theorem norm_sphereNormalize (x : Space) : ‖(sphereNormalize x : Space)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (sphereNormalize x).property

/-- Radial normalization fixes every point of the unit sphere. -/
@[simp] theorem sphereNormalize_coe (w : UnitSphere) : sphereNormalize (w : Space) = w := by
  have hw := mem_sphere_zero_iff_norm.mp w.property
  have hne : (w : Space) ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  apply Subtype.ext
  rw [coe_sphereNormalize_of_ne_zero hne, hw, inv_one, one_smul]

private theorem eventuallyEq_sphereNormalize {x : Space} (hx : x ≠ 0) :
    (fun y : Space => (sphereNormalize y : Space)) =ᶠ[𝓝 x] fun y => ‖y‖⁻¹ • y := by
  have h : ∀ᶠ y in 𝓝 x, y ∈ ({0} : Set Space)ᶜ :=
    isOpen_compl_singleton.mem_nhds hx
  filter_upwards [h] with y hy
  exact coe_sphereNormalize_of_ne_zero hy

/-- Radial normalization into the ambient space is smooth at each nonzero point. -/
theorem contDiffAt_sphereNormalize {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Space => (sphereNormalize y : Space)) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖⁻¹) x :=
    (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
  exact (hn.smul contDiffAt_id).congr_of_eventuallyEq (eventuallyEq_sphereNormalize hx)

/-- The radial extension of a smooth ambient function is smooth at every nonzero point. -/
theorem contDiffAt_comp_sphereNormalize {u : Space → ℝ} (hu : ContDiff ℝ ∞ u)
    {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Space => u (sphereNormalize y : Space)) x :=
  hu.contDiffAt.comp x (contDiffAt_sphereNormalize hx)

/-- The derivative of normalization is the tangential projection divided by the radius. -/
theorem hasFDerivAt_sphereNormalize {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space => (sphereNormalize y : Space))
      (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ Space -
        (innerSL ℝ (sphereNormalize x : Space)).smulRight (sphereNormalize x : Space))) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : HasFDerivAt (fun y : Space => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at hs
    apply hs.congr_fderiv
    rw [← ofNat_smul_eq_nsmul ℝ 2, smul_smul]
    congr 1
    field_simp
  have hinv := (hasFDerivAt_inv hn).comp x hnorm
  have hscaled := hinv.smul (hasFDerivAt_id x)
  apply (hscaled.congr_of_eventuallyEq (eventuallyEq_sphereNormalize hx)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, id, Function.comp_apply, smul_eq_mul,
    coe_sphereNormalize_of_ne_zero hx, innerSL_apply_apply, real_inner_smul_left,
    smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  apply congrArg (fun z : Space => ‖x‖⁻¹ • v + z)
  apply congrArg (fun c : ℝ => c • x)
  ring

/-- The derivative of a radial extension is the ambient derivative after the
tangential projection, scaled by the inverse radius. -/
theorem fderiv_comp_sphereNormalize {u : Space → ℝ} {x : Space} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ u (sphereNormalize x : Space)) :
    fderiv ℝ (fun y : Space => u (sphereNormalize y : Space)) x =
      (fderiv ℝ u (sphereNormalize x : Space)).comp
        (‖x‖⁻¹ • (ContinuousLinearMap.id ℝ Space -
          (innerSL ℝ (sphereNormalize x : Space)).smulRight (sphereNormalize x : Space))) :=
  (hu.hasFDerivAt.comp x (hasFDerivAt_sphereNormalize hx)).fderiv

private theorem eval_tangent_projection (w v : Space) (hw : ‖w‖ = 1) (L : Space →L[ℝ] ℝ) :
    L (v - inner ℝ w v • w) =
      ∑ i : Fin 3, ∑ j : Fin 3, w i * v j *
        L (w i • EuclideanSpace.basisFun (Fin 3) ℝ j -
          w j • EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hexpand (z : Space) : ∑ i, z i • e i = z := e.sum_repr z
  have hcoord (z : Space) : ∑ i, z i * L (e i) = L z := by
    calc
      _ = L (∑ i, z i • e i) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = L z := congrArg L (hexpand z)
  have hinner : ∑ j, v j * w j = inner ℝ w v := by
    change (∑ j, v j * w j) = innerSL ℝ w v
    calc
      _ = innerSL ℝ w (∑ j, v j • e j) := by
        simp only [map_sum, map_smul, smul_eq_mul, innerSL_apply_apply, e,
          EuclideanSpace.inner_basisFun_real]
      _ = _ := by rw [hexpand]
  have hnorm : ∑ i, w i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hw, one_pow]
  change _ = ∑ i, ∑ j, w i * v j * L (w i • e j - w j • e i)
  calc
    _ = (∑ i, w i ^ 2) * (∑ j, v j * L (e j)) -
        (∑ i, w i * L (e i)) * (∑ j, v j * w j) := by
      rw [hnorm, one_mul, hcoord, hcoord, hinner, map_sub, map_smul, smul_eq_mul, mul_comm (L w)]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib,
        map_sub, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The derivative of a radial extension is the ordered angular derivative
sum weighted by the direction and the increment, divided by the radius. -/
theorem fderiv_comp_sphereNormalize_apply {u : Space → ℝ}
    {x : Space} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u (sphereNormalize x : Space))
    (v : Space) :
    fderiv ℝ (fun y : Space => u (sphereNormalize y : Space)) x v =
      ‖x‖⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3,
        (sphereNormalize x : Space) i * v j * angularDerivative i j u (sphereNormalize x : Space) := by
  rw [fderiv_comp_sphereNormalize hx hu]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, smul_eq_mul]
  rw [eval_tangent_projection _ _ (norm_sphereNormalize x)]
  rfl

/-- The ordered angular derivative formula as a sum of coordinate functionals. -/
theorem fderiv_comp_sphereNormalize_eq_sum {u : Space → ℝ}
    {x : Space} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u (sphereNormalize x : Space)) :
    fderiv ℝ (fun y : Space => u (sphereNormalize y : Space)) x =
      ‖x‖⁻¹ • ∑ i : Fin 3, ∑ j : Fin 3,
        ((sphereNormalize x : Space) i * angularDerivative i j u (sphereNormalize x : Space)) •
          PiLp.proj 2 (fun _ : Fin 3 => ℝ) j := by
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_comp_sphereNormalize_apply hx hu]
  simp only [smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end NLW

end
