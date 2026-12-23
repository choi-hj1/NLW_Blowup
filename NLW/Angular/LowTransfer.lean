module

public import NLW.Angular.LowWords
public import NLW.Angular.SpectralCutoff
public import NLW.Angular.SpectralDecay

import NLW.Angular.HeatSplit
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Transferring the Laplacian in the low-mode trace -/

public section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace NLW

private theorem angularDerivative_eq_of_eqOn_sphere {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (heq : EqOn f g (Metric.sphere (0 : Space) 1)) (i j : Fin 3) {x : Space}
    (hx : x ∈ Metric.sphere (0 : Space) 1) :
    angularDerivative i j f x = angularDerivative i j g x := by
  by_cases hij : i = j
  · subst j
    simp only [angularDerivative, sub_self, map_zero]
  have hpath : (fun t => f (rotPlane i j hij t x)) = fun t => g (rotPlane i j hij t x) := by
    funext t
    apply heq
    exact mem_sphere_zero_iff_norm.mpr
      (((rotPlane i j hij t).norm_map x).trans (mem_sphere_zero_iff_norm.mp hx))
  have hdF := ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0
    (hasDerivAt_rot_plane i j hij 0 x)
  have hdG := ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0
    (hasDerivAt_rot_plane i j hij 0 x)
  change HasDerivAt (fun t => f (rotPlane i j hij t x)) _ 0 at hdF
  rw [hpath] at hdF
  simpa only [angularDerivative, rot_plane_zero_apply] using hdF.unique hdG

/-- Scaled angular words depend only on the restrictions of their inputs
to the sphere. -/
theorem scaledAngularWord_eqOn_unitSphere (J : ℝ) (w : List (Fin 3 × Fin 3))
    {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (heq : EqOn f g (Metric.sphere (0 : Space) 1)) :
    EqOn (scaledAngularWord J w f) (scaledAngularWord J w g) (Metric.sphere (0 : Space) 1) := by
  induction w with
  | nil => exact heq
  | cons ij w ih =>
    intro x hx
    exact congrArg (J⁻¹ * ·) (angularDerivative_eq_of_eqOn_sphere
      (contDiff_scaledAngularWord J w hf) (contDiff_scaledAngularWord J w hg) ih ij.1 ij.2 hx)

/-- A scaled angular word is linear on smooth inputs. -/
theorem scaledAngularWord_add_const_mul (J c : ℝ) (w : List (Fin 3 × Fin 3))
    {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    scaledAngularWord J w (fun x => f x + c * g x) =
      fun x => scaledAngularWord J w f x + c * scaledAngularWord J w g x := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    let F := scaledAngularWord J w f
    let G := scaledAngularWord J w g
    funext x
    change J⁻¹ * angularDerivative ij.1 ij.2 (scaledAngularWord J w (fun x => f x + c * g x)) x =
      J⁻¹ * angularDerivative ij.1 ij.2 F x + c * (J⁻¹ * angularDerivative ij.1 ij.2 G x)
    rw [ih]
    have hFd := (contDiff_scaledAngularWord J w hf).differentiable (by simp) x
    have hGd := (contDiff_scaledAngularWord J w hg).differentiable (by simp) x
    have hd := (hFd.hasFDerivAt.add (hGd.hasFDerivAt.const_mul c)).fderiv
    change fderiv ℝ (fun y => F y + c * G y) x = _ at hd
    unfold angularDerivative
    rw [hd]
    let v := x ij.1 • EuclideanSpace.basisFun (Fin 3) ℝ ij.2 -
      x ij.2 • EuclideanSpace.basisFun (Fin 3) ℝ ij.1
    change J⁻¹ * (fderiv ℝ F x v + c * fderiv ℝ G x v) = _
    ring

/-- Multiplying the input Laplacian by `J⁻²` corresponds on the sphere to
multiplying the sampled symbol by `-4μ / D₁²`. -/
theorem zonalIntegral_low_laplace_transfer {D₁ J : ℝ} (hD₁ : 0 < D₁) (hJ : 0 < J)
    (L : ℕ) {U : Space → ℝ} (hU : ContDiff ℝ ∞ U) (x : UnitSphere) :
    let h := D₁ / (2 * J)
    let a := fun l => spectralCutoff (zonalEigen h l)
    let b := fun l => zonalEigen h l * spectralCutoff (zonalEigen h l)
    (J ^ 2)⁻¹ * zonalIntegral (zonalSum L a) (sphericalLaplaceAt U) (x : Space) =
      -(4 / D₁ ^ 2) * zonalIntegral (zonalSum L b) U (x : Space) := by
  intro h a b
  rw [← zonalApply_eq_zonalIntegral, ← zonalApply_eq_zonalIntegral,
    zonalApply_eq_sum_legendre_integrals _ _
      (f := fun w : UnitSphere => sphericalLaplaceAt U (w : Space))
      ((contDiff_sphericalLaplaceAt hU).continuous.comp continuous_subtypeVal),
    zonalApply_eq_sum_legendre_integrals _ _ (f := fun w : UnitSphere => U (w : Space))
      (hU.continuous.comp continuous_subtypeVal),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change (J ^ 2)⁻¹ * ((2 * (l : ℝ) + 1) * a l *
    zonalIntegral (legendre l) (sphericalLaplaceAt U) (x : Space)) =
      -(4 / D₁ ^ 2) * ((2 * (l : ℝ) + 1) * b l * zonalIntegral (legendre l) U (x : Space))
  rw [← sphericalLaplaceAt_zonalIntegral (contDiff_legendre l) hU
    (mem_sphere_zero_iff_norm.mp x.property), sphericalLaplaceAt_zonalIntegral_legendre l hU]
  dsimp only [a, b]
  generalize spectralCutoff (zonalEigen h l) = c
  dsimp only [h, zonalEigen]
  field_simp [hD₁.ne', hJ.ne']
  ring

/-- The cutoff of the trace error is the sum of the cutoff of the datum and
the spectral multiplier obtained by transferring the Laplacian. -/
theorem zonalIntegral_low_trace_eqOn {D₁ J : ℝ} (hD₁ : 0 < D₁) (hJ : 0 < J) (L : ℕ)
    {F U : Space → ℝ} (hF : ContDiff ℝ ∞ F) (hU : ContDiff ℝ ∞ U) :
    let h := D₁ / (2 * J)
    let a := fun l => spectralCutoff (zonalEigen h l)
    let b := fun l => zonalEigen h l * spectralCutoff (zonalEigen h l)
    EqOn (zonalIntegral (zonalSum L a) (fun x => F x - (J ^ 2)⁻¹ * sphericalLaplaceAt U x))
      (fun x => zonalIntegral (zonalSum L a) F x + (4 / D₁ ^ 2) * zonalIntegral (zonalSum L b) U x)
      (Metric.sphere (0 : Space) 1) := by
  intro h a b x hx
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let k := fun w : UnitSphere => zonalSum L a (inner ℝ x (w : Space))
  have hk : Continuous k :=
    (show ContDiff ℝ ∞ (zonalSum L a) from ContDiff.sum fun i _ =>
      contDiff_const.mul (contDiff_legendre i)).continuous.comp
      ((innerSL ℝ x).continuous.comp continuous_subtypeVal)
  have hIntF : Integrable (fun w : UnitSphere => k w * F (w : Space)) sphereProb :=
    (hk.mul (hF.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntU : Integrable (fun w : UnitSphere => k w * sphericalLaplaceAt U (w : Space)) sphereProb :=
    (hk.mul ((contDiff_sphericalLaplaceAt hU).continuous.comp continuous_subtypeVal))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt := hIntU.const_mul (J ^ 2)⁻¹
  have hsplit :
      zonalIntegral (zonalSum L a) (fun x => F x - (J ^ 2)⁻¹ * sphericalLaplaceAt U x) x =
        zonalIntegral (zonalSum L a) F x -
          (J ^ 2)⁻¹ * zonalIntegral (zonalSum L a) (sphericalLaplaceAt U) x := by
    unfold zonalIntegral
    change (∫ w : UnitSphere, k w * (F (w : Space) - (J ^ 2)⁻¹ * sphericalLaplaceAt U (w : Space))
      ∂sphereProb) = _
    simp_rw [mul_sub, mul_left_comm (k _) ((J ^ 2)⁻¹)]
    rw [integral_sub hIntF hInt, integral_const_mul]
  rw [hsplit, zonalIntegral_low_laplace_transfer hD₁ hJ L hU (⟨x, hx⟩ : UnitSphere)]
  ring

end NLW
