module

public import NLW.Angular.InverseEquation
public import NLW.Angular.LowWords
public import NLW.Cauchy.AngularAverage

import NLW.Angular.LaplacianCommute
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Green identities for the normalized measure on the unit sphere -/

public section

open MeasureTheory Metric
open scoped BigOperators ContDiff

namespace NLW

private theorem integrable_sphereProb_of_continuous {f : UnitSphere → ℝ}
    (hf : Continuous f) : Integrable f sphereProb := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- A rotation generator differentiates a product by the Leibniz rule. -/
theorem angularDerivative_mul (i j : Fin 3) {u v : Space → ℝ} {x : Space}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    angularDerivative i j (fun z => u z * v z) x =
      u x * angularDerivative i j v x + v x * angularDerivative i j u x := by
  simp only [angularDerivative, fderiv_fun_mul hu hv, add_apply, smul_apply, smul_eq_mul]

/-- Each rotation generator is skew with respect to the spherical integral. -/
theorem integral_mul_angularDerivative_eq_neg {u v : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i j : Fin 3) :
    (∫ y : UnitSphere, u y * angularDerivative i j v y ∂sphereProb) =
      -(∫ y : UnitSphere, angularDerivative i j u y * v y ∂sphereProb) := by
  have hu' := contDiff_angular_derivative hu i j
  have hv' := contDiff_angular_derivative hv i j
  have h₁ : Integrable (fun y : UnitSphere => u y * angularDerivative i j v y) sphereProb :=
    integrable_sphereProb_of_continuous ((hu.mul hv').continuous.comp continuous_subtypeVal)
  have h₂ : Integrable (fun y : UnitSphere => v y * angularDerivative i j u y) sphereProb :=
    integrable_sphereProb_of_continuous ((hv.mul hu').continuous.comp continuous_subtypeVal)
  have hzero := integral_angularDerivative_eq_zero (hu.mul hv) i j
  simp_rw [angularDerivative_mul i j (hu.differentiable (by simp) _)
    (hv.differentiable (by simp) _)] at hzero
  rw [integral_add h₁ h₂] at hzero
  exact (eq_neg_of_add_eq_zero_left hzero).trans (congrArg Neg.neg
    (integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)))

/-- The spherical Green identity in rotation form. The factor one half accounts
for summing over ordered pairs of coordinates. -/
theorem integral_mul_sphereLaplacian_eq_neg_dirichlet {u v : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    (∫ y : UnitSphere, u y * sphereLaplacian (fun z => v z) y ∂sphereProb) =
      -(1 / 2 : ℝ) * ∫ y : UnitSphere, ∑ ij : Fin 3 × Fin 3,
        angularDerivative ij.1 ij.2 u y * angularDerivative ij.1 ij.2 v y ∂sphereProb := by
  let a (ij : Fin 3 × Fin 3) := angularDerivative ij.1 ij.2
  have ha (ij : Fin 3 × Fin 3) :
      (∫ y : UnitSphere, u y * a ij (a ij v) y ∂sphereProb) =
        -(∫ y : UnitSphere, a ij u y * a ij v y ∂sphereProb) :=
    integral_mul_angularDerivative_eq_neg hu
      (contDiff_angular_derivative hv ij.1 ij.2) ij.1 ij.2
  have h₁ (ij : Fin 3 × Fin 3) :
      Integrable (fun y : UnitSphere => u y * a ij (a ij v) y) sphereProb :=
    integrable_sphereProb_of_continuous
      ((hu.mul (contDiff_angular_derivative (contDiff_angular_derivative hv ij.1 ij.2)
        ij.1 ij.2)).continuous.comp continuous_subtypeVal)
  have h₂ (ij : Fin 3 × Fin 3) :
      Integrable (fun y : UnitSphere => a ij u y * a ij v y) sphereProb :=
    integrable_sphereProb_of_continuous
      (((contDiff_angular_derivative hu ij.1 ij.2).mul
        (contDiff_angular_derivative hv ij.1 ij.2)).continuous.comp continuous_subtypeVal)
  have hlap (y : UnitSphere) :
      u y * sphereLaplacian (fun z => v z) y =
        (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, u y * a ij (a ij v) y := by
    simp only [sphereLaplacian_restrict hv, Fintype.sum_prod_type, a, ← Finset.mul_sum]
    rw [← two_mul_sphericalLaplaceAt_eq_sum_angularDerivative hv
      (mem_sphere_zero_iff_norm.mp y.property)]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hlap), integral_const_mul,
    integral_finsetSum _ (fun ij _ => h₁ ij), integral_finsetSum _ (fun ij _ => h₂ ij)]
  simp only [ha, Finset.sum_neg_distrib, mul_neg, neg_mul]

/-- The spherical Laplacian is symmetric on restrictions of smooth ambient functions. -/
theorem integral_mul_sphereLaplacian_comm {u v : Space → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    (∫ y : UnitSphere, u y * sphereLaplacian (fun z => v z) y ∂sphereProb) =
      ∫ y : UnitSphere, v y * sphereLaplacian (fun z => u z) y ∂sphereProb := by
  rw [integral_mul_sphereLaplacian_eq_neg_dirichlet hu hv,
    integral_mul_sphereLaplacian_eq_neg_dirichlet hv hu]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    Finset.sum_congr rfl fun ij _ => mul_comm _ _)

/-- In the weighted Green identity, differentiating the multiplier contributes
a separate term involving its first rotation derivatives. -/
theorem integral_mul_sphereLaplacian_weighted {w u v : Space → ℝ}
    (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    (∫ y : UnitSphere, w y * u y * sphereLaplacian (fun z => v z) y ∂sphereProb) =
      -(1 / 2 : ℝ) * (∫ y : UnitSphere, ∑ ij : Fin 3 × Fin 3,
        w y * (angularDerivative ij.1 ij.2 u y * angularDerivative ij.1 ij.2 v y) ∂sphereProb) -
      (1 / 2 : ℝ) * (∫ y : UnitSphere, ∑ ij : Fin 3 × Fin 3,
        u y * (angularDerivative ij.1 ij.2 w y * angularDerivative ij.1 ij.2 v y) ∂sphereProb) := by
  let term (f g : Space → ℝ) (ij : Fin 3 × Fin 3) (y : UnitSphere) :=
    f y * (angularDerivative ij.1 ij.2 g y * angularDerivative ij.1 ij.2 v y)
  have hterm {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (ij : Fin 3 × Fin 3) : Integrable (term f g ij) sphereProb :=
    integrable_sphereProb_of_continuous
      ((hf.mul ((contDiff_angular_derivative hg ij.1 ij.2).mul
        (contDiff_angular_derivative hv ij.1 ij.2))).continuous.comp continuous_subtypeVal)
  have hsplit (y : UnitSphere) :
      (∑ ij : Fin 3 × Fin 3, angularDerivative ij.1 ij.2 (fun z => w z * u z) y *
        angularDerivative ij.1 ij.2 v y) =
        (∑ ij, term w u ij y) + ∑ ij, term u w ij y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [angularDerivative_mul ij.1 ij.2 (hw.differentiable (by simp) _)
      (hu.differentiable (by simp) _)]
    dsimp only [term]
    ring
  rw [integral_mul_sphereLaplacian_eq_neg_dirichlet (hw.mul hu) hv,
    integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_add (integrable_finsetSum _ (fun ij _ => hterm hw hu ij))
      (integrable_finsetSum _ (fun ij _ => hterm hu hw ij))]
  change -(1 / 2 : ℝ) * (_ + _) = -(1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * _
  ring

/-- The weighted Green identity after scaling the Laplacian by the inverse
radius squared and each rotation generator by the inverse radius. The measure
is the normalized measure in unit-sphere coordinates. -/
theorem integral_mul_inv_sq_sphereLaplacian_weighted (R : ℝ) {w u v : Space → ℝ}
    (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    (∫ y : UnitSphere, w y * u y * ((R ^ 2)⁻¹ * sphereLaplacian (fun z => v z) y) ∂sphereProb) =
      -(1 / 2 : ℝ) * (∫ y : UnitSphere, ∑ ij : Fin 3 × Fin 3,
        w y * (scaledAngularWord R [ij] u y * scaledAngularWord R [ij] v y) ∂sphereProb) -
      (1 / 2 : ℝ) * (∫ y : UnitSphere, ∑ ij : Fin 3 × Fin 3,
        u y * (scaledAngularWord R [ij] w y * scaledAngularWord R [ij] v y) ∂sphereProb) := by
  have hscale (f g : Space → ℝ) :
      (∫ y : UnitSphere, ∑ ij : Fin 3 × Fin 3,
        f y * (scaledAngularWord R [ij] g y * scaledAngularWord R [ij] v y) ∂sphereProb) =
        (R ^ 2)⁻¹ * ∫ y : UnitSphere, ∑ ij : Fin 3 × Fin 3,
          f y * (angularDerivative ij.1 ij.2 g y * angularDerivative ij.1 ij.2 v y) ∂sphereProb := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [scaledAngularWord, ← inv_pow]
    ring
  calc
    _ = (R ^ 2)⁻¹ * (∫ y : UnitSphere, w y * u y *
        sphereLaplacian (fun z => v z) y ∂sphereProb) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    _ = _ := by
      rw [integral_mul_sphereLaplacian_weighted hw hu hv, hscale w u, hscale u w]
      ring

end NLW

end
