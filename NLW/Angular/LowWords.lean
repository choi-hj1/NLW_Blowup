module

public import NLW.Angular.KernelRotation
public import NLW.Angular.LowDerivative

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scaled angular words and low-mode derivative estimates -/

public section

open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

/-- A list of infinitesimal rotations, with each derivative divided by the
sphere radius. The head of the list acts last. -/
@[expose] noncomputable def scaledAngularWord (J : ℝ) :
    List (Fin 3 × Fin 3) → (Space → ℝ) → Space → ℝ
  | [], f => f
  | ij :: w, f => fun x => J⁻¹ * angularDerivative ij.1 ij.2 (scaledAngularWord J w f) x

/-- A scaled angular word preserves ambient smoothness. -/
theorem contDiff_scaledAngularWord (J : ℝ) (w : List (Fin 3 × Fin 3)) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (scaledAngularWord J w f) := by
  induction w with
  | nil => exact hf
  | cons ij w ih =>
    exact contDiff_const.mul (contDiff_angular_derivative ih ij.1 ij.2)

/-- Rotation covariance lets every scaled angular word pass from the center
of the zonal integral to its input. -/
theorem scaledAngularWord_zonalIntegral (J : ℝ) (w : List (Fin 3 × Fin 3))
    {k : ℝ → ℝ} {f : Space → ℝ} (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) :
    scaledAngularWord J w (zonalIntegral k f) = zonalIntegral k (scaledAngularWord J w f) := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    funext x
    change J⁻¹ * angularDerivative ij.1 ij.2 (scaledAngularWord J w (zonalIntegral k f)) x =
      zonalIntegral k (fun y => J⁻¹ * angularDerivative ij.1 ij.2 (scaledAngularWord J w f) y) x
    rw [ih, angularDerivative_zonalIntegral hk (contDiff_scaledAngularWord J w hf)]
    unfold zonalIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring

private theorem angular_direction_tangent (u : Space) (i j : Fin 3) :
    let v := u i • EuclideanSpace.basisFun (Fin 3) ℝ j -
      u j • EuclideanSpace.basisFun (Fin 3) ℝ i
    inner ℝ u v = 0 := by
  simp only [inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_basisFun_real]
  ring

private theorem norm_angular_direction_le_one (u : UnitSphere) (i j : Fin 3) :
    ‖(u : Space) i • EuclideanSpace.basisFun (Fin 3) ℝ j -
      (u : Space) j • EuclideanSpace.basisFun (Fin 3) ℝ i‖ ≤ 1 := by
  classical
  let x : Space := u
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  change ‖x i • e j - x j • e i‖ ≤ 1
  by_cases hij : i = j
  · subst j
    rw [sub_self, norm_zero]
    exact zero_le_one
  have he : inner ℝ (e j) (e i) = 0 := e.orthonormal.inner_eq_zero (Ne.symm hij)
  have hnorm : ‖x i • e j - x j • e i‖ ^ 2 = x i ^ 2 + x j ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, he, mul_zero, mul_zero,
      mul_zero, sub_zero, norm_smul, norm_smul, e.norm_eq_one, e.norm_eq_one, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  apply (sq_le_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 1 from zero_le_one)).mp
  rw [hnorm, one_pow]
  have hpair : (∑ k ∈ ({i, j} : Finset (Fin 3)), x k ^ 2) = x i ^ 2 + x j ^ 2 :=
    Finset.sum_pair hij
  rw [← hpair]
  calc
    _ ≤ ∑ k : Fin 3, x k ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
    _ = _ := by
      rw [← EuclideanSpace.real_norm_sq_eq, show ‖x‖ = 1 from mem_sphere_zero_iff_norm.mp u.property,
        one_pow]

/-- Moving the shorter word to the input leaves a single physical
tangential derivative on the localized kernel. -/
theorem abs_scaledAngularWord_zonalIntegral_cons_le {L : ℕ} {a : ℕ → ℝ} {A M D₁ J : ℝ}
    (hL : 1 ≤ L) (ha : ∀ j, |a j| ≤ A) (hsupport : ∀ j ≥ L, a j = 0)
    (hDiff : ∀ j, |(zonalDifference^[2]) a j| ≤ A / (L : ℝ) ^ 4)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (w : List (Fin 3 × Fin 3))
    (hM : ∀ z : UnitSphere, |scaledAngularWord J w f (z : Space)| ≤ M)
    (hD₁ : 0 < D₁) (hJ : 0 < J) (hscale : (L : ℝ) * (D₁ / (2 * J)) ≤ 3)
    (u : UnitSphere) :
    |scaledAngularWord J ((i, j) :: w) (zonalIntegral (zonalSum L a) f) (u : Space)| ≤
      756 * A * M / D₁ := by
  let v := (u : Space) i • EuclideanSpace.basisFun (Fin 3) ℝ j -
    (u : Space) j • EuclideanSpace.basisFun (Fin 3) ℝ i
  have hk : ContDiff ℝ ∞ (zonalSum L a) :=
    ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_legendre _)
  change |J⁻¹ * angularDerivative i j (scaledAngularWord J w (zonalIntegral (zonalSum L a) f))
    (u : Space)| ≤ _
  rw [scaledAngularWord_zonalIntegral J w hk hf]
  change |J⁻¹ * fderiv ℝ (zonalIntegral (zonalSum L a) (scaledAngularWord J w f)) (u : Space) v| ≤ _
  rw [← smul_eq_mul, ← map_smul]
  exact abs_fderiv_zonalIntegral_tangent_physical_le hL ha hsupport hDiff
    (contDiff_scaledAngularWord J w hf).continuous hM hD₁ hJ hscale u
    (angular_direction_tangent (u : Space) i j) (norm_angular_direction_le_one u i j)

end NLW
