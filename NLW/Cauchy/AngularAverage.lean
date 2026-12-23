module

public import NLW.Cauchy.Sphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import NLW.Cauchy.AngularSum
import NLW.Cauchy.CompactIntegral
import NLW.Cauchy.Rotation
import Mathlib.Tactic.Ring

/-! # Angular derivatives integrate to zero on the unit sphere -/

public section

open Filter MeasureTheory Metric
open scoped BigOperators ContDiff Topology

namespace NLW

/-- Infinitesimal differentiation in the ordered coordinate plane `(i, j)`. -/
@[expose] noncomputable def angularDerivative (i j : Fin 3) (f : Space → ℝ) (z : Space) : ℝ :=
  fderiv ℝ f z (z i • EuclideanSpace.basisFun (Fin 3) ℝ j -
    z j • EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- Angular differentiation preserves smoothness of an ambient field. -/
theorem contDiff_angular_derivative {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    ContDiff ℝ ∞ (angularDerivative i j f) := by
  have hcoord (k : Fin 3) : ContDiff ℝ ∞ (fun z : Space => z k) := by
    let proj : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k
    have hproj : ContDiff ℝ ∞ (fun z : Space => proj z) := proj.contDiff
    simpa only [proj, PiLp.proj_apply] using hproj
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hd.clm_apply (((hcoord i).smul contDiff_const).sub ((hcoord j).smul contDiff_const))

/-- The first angular derivative has zero spherical average, by differentiating
the integral's invariance under the corresponding plane rotation. -/
theorem integral_angularDerivative_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    (∫ w : UnitSphere, angularDerivative i j f (w : Space) ∂sphereProb) = 0 := by
  by_cases hij : i = j
  · subst j
    simp only [angularDerivative, sub_self, map_zero, integral_zero]
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let F := fun s (w : UnitSphere) => f (rotPlane i j hij s (w : Space))
  let F' := fun s (w : UnitSphere) => angularDerivative i j f (rotPlane i j hij s (w : Space))
  have hrot : Continuous (fun z : ℝ × UnitSphere => rotPlane i j hij z.1 (z.2 : Space)) :=
    (continuous_rot_plane i j hij).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hF : Continuous (Function.uncurry F) := hf.continuous.comp hrot
  have hF' : Continuous (Function.uncurry F') := (contDiff_angular_derivative hf i j).continuous.comp hrot
  have hpoint (s : ℝ) (w : UnitSphere) : HasDerivAt (F · w) (F' s w) s :=
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_rot_plane i j hij s (w : Space)))
  have hD := hasDerivAt_compact_integral (μ := sphereProb) hF hF' hpoint 0
  have hmean : (fun s => ∫ w : UnitSphere, F s w ∂sphereProb) = fun _ => sphereMean f 1 0 := by
    funext s
    simpa only [F, one_smul, zero_add] using
      sphereMean_linearIsometryEquiv f hf.continuous 1 0 (rotPlane i j hij s)
  rw [hmean] at hD
  simpa only [F', rot_plane_zero_apply, deriv_const] using hD.deriv.symm

private theorem integral_angular_second_sum_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ w : UnitSphere, ∑ i : Fin 3, ∑ j : Fin 3,
      angularDerivative i j (angularDerivative i j f) (w : Space) ∂sphereProb) = 0 := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let g := fun (i j : Fin 3) (w : UnitSphere) => angularDerivative i j (angularDerivative i j f) (w : Space)
  have hg (i j : Fin 3) : Integrable (g i j) sphereProb :=
    ((contDiff_angular_derivative (contDiff_angular_derivative hf i j) i j).continuous.comp
      continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum (i : Fin 3) : Integrable (fun w : UnitSphere => ∑ j : Fin 3, g i j w) sphereProb :=
    integrable_finsetSum _ fun j _ => hg i j
  calc
    _ = ∑ i : Fin 3, ∫ w : UnitSphere, ∑ j : Fin 3, g i j w ∂sphereProb :=
      integral_finsetSum _ fun i _ => hsum i
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∫ w : UnitSphere, g i j w ∂sphereProb :=
      Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hg i j
    _ = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      integral_angularDerivative_eq_zero (contDiff_angular_derivative hf i j) i j

/-- The angular part of the polar Laplacian has zero average over the unit sphere. -/
theorem integral_spherical_laplacian_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ w : UnitSphere, Laplacian.laplacian f (w : Space) -
      fderiv ℝ (fderiv ℝ f) (w : Space) (w : Space) (w : Space) -
      2 * fderiv ℝ f (w : Space) (w : Space) ∂sphereProb) = 0 := by
  let H := fun w : UnitSphere => Laplacian.laplacian f (w : Space) -
    fderiv ℝ (fderiv ℝ f) (w : Space) (w : Space) (w : Space) -
    2 * fderiv ℝ f (w : Space) (w : Space)
  have hpoint (w : UnitSphere) :
      (∑ i : Fin 3, ∑ j : Fin 3, angularDerivative i j (angularDerivative i j f) (w : Space)) =
        2 * H w := by
    have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    unfold angularDerivative
    rw [sum_angular_derivatives_eq f hf (w : Space) hw]
    dsimp only [H]
    ring
  have hzero := integral_angular_second_sum_eq_zero hf
  simp_rw [hpoint, integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

end NLW

end
