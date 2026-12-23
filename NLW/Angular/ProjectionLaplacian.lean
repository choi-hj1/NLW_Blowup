module

public import NLW.Angular.HeatPolynomial
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spherical Laplacian in a two-coordinate projection chart -/

public section

namespace NLW

open scoped BigOperators

/-- The continuous linear projection onto the first two Cartesian coordinates. -/
@[expose] noncomputable def planeProjection : Space →L[ℝ] ℝ × ℝ :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).prod (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1)

/-- The projection evaluates to the first two Cartesian coordinates. -/
theorem planeProjection_apply (x : Space) : planeProjection x = (x 0, x 1) :=
  rfl

private theorem hessian_diag_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (y v : E) (a : ℝ) :
    iteratedFDeriv ℝ 2 f y ![a • v, a • v] =
      a ^ 2 * iteratedFDeriv ℝ 2 f y ![v, v] := by
  rw [show ![a • v, a • v] = (fun i : Fin 2 => a • (![v, v] : Fin 2 → E) i) by
    funext i
    fin_cases i <;> rfl]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [pow_two]

private theorem inv_sq_mul_sphericalLaplaceAt_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Space →L[ℝ] E) (Q : Space ≃ₗᵢ[ℝ] Space) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {J : ℝ} (hJ : J ≠ 0) (ω : Space) :
    let y := L (Q (J • ω))
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    (J ^ 2)⁻¹ * sphericalLaplaceAt (fun z => f (L (Q (J • z)))) ω =
      (∑ i, iteratedFDeriv ℝ 2 f y ![L (b i), L (b i)]) -
      (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 f y ![y, y] + 2 * fderiv ℝ f y y) := by
  intro y b
  let P := L.comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  let A := J • P
  have hA (z : Space) : A z = L (Q (J • z)) := by
    change J • L (Q z) = _
    rw [map_smul, map_smul]
  have hy : A ω = y := hA ω
  have hF : (fun z => f (L (Q (J • z)))) = f ∘ A :=
    funext fun z => congrArg f (hA z).symm
  have hsecond (v : Space) :
      iteratedFDeriv ℝ 2 (f ∘ A) ω ![v, v] =
        iteratedFDeriv ℝ 2 f y ![A v, A v] := by
    rw [A.iteratedFDeriv_comp_right hf ω (by simp), hy]
    change iteratedFDeriv ℝ 2 f y (fun i => A (![v, v] i)) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have hfirst : fderiv ℝ (f ∘ A) ω ω = fderiv ℝ f y y := by
    rw [fderiv_comp ω (hf.differentiable (by simp) _) A.differentiableAt, A.fderiv,
      ContinuousLinearMap.comp_apply, hy]
  have hP (i : Fin 3) : A (Q.symm (b i)) = J • L (b i) := by
    change J • L (Q (Q.symm (b i))) = _
    rw [Q.apply_symm_apply]
  have htrace : Laplacian.laplacian (f ∘ A) ω =
      J ^ 2 * (∑ i, iteratedFDeriv ℝ 2 f y ![L (b i), L (b i)]) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map Q.symm)]
    simp only [OrthonormalBasis.map_apply, hsecond, hP, hessian_diag_smul, Finset.mul_sum]
  have hradial : iteratedFDeriv ℝ 2 (f ∘ A) ω ![ω, ω] =
      fderiv ℝ (fderiv ℝ (f ∘ A)) ω ω ω :=
    iteratedFDeriv_two_apply (f ∘ A) ω ![ω, ω]
  rw [hF, sphericalLaplaceAt, htrace, ← hradial]
  rw [hsecond, hy, hfirst]
  field_simp [hJ]
  ring

private theorem hessian_diag_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (y : E) :
    iteratedFDeriv ℝ 2 f y ![0, 0] = 0 := by
  rw [show (![0, 0] : Fin 2 → E) = 0 by
    funext i
    fin_cases i <;> rfl]
  exact (iteratedFDeriv ℝ 2 f y).map_zero

/-- In orthogonal coordinates, the scaled spherical Laplacian equals the sum of the two
Cartesian second partials minus the radial Hessian and first derivative corrections. -/
theorem inv_sq_mul_sphericalLaplaceAt_planeProjection_isometry
    (Q : Space ≃ₗᵢ[ℝ] Space) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {J : ℝ} (hJ : J ≠ 0) (ω : Space) :
    let y := planeProjection (Q (J • ω))
    (J ^ 2)⁻¹ * sphericalLaplaceAt (fun z => f (planeProjection (Q (J • z)))) ω =
      iteratedFDeriv ℝ 2 f y ![(1, 0), (1, 0)] +
      iteratedFDeriv ℝ 2 f y ![(0, 1), (0, 1)] -
      (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 f y ![y, y] + 2 * fderiv ℝ f y y) := by
  intro y
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (i : Fin 3) :
      planeProjection (b i) = ((if i = 0 then 1 else 0), (if i = 1 then 1 else 0)) := by
    rw [planeProjection_apply, show b i = EuclideanSpace.single i 1 from
      EuclideanSpace.basisFun_apply (Fin 3) ℝ i]
    simp only [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  rw [inv_sq_mul_sphericalLaplaceAt_linear planeProjection Q hf hJ]
  change (∑ i, iteratedFDeriv ℝ 2 f y ![planeProjection (b i), planeProjection (b i)]) - _ = _
  have hflat :
      (∑ i, iteratedFDeriv ℝ 2 f y ![planeProjection (b i), planeProjection (b i)]) =
      iteratedFDeriv ℝ 2 f y ![(1, 0), (1, 0)] + iteratedFDeriv ℝ 2 f y ![(0, 1), (0, 1)] := by
    simp only [hb, Fin.sum_univ_three]
    norm_num [hessian_diag_zero, ← Prod.zero_eq_mk]
  rw [hflat]

/-- The scaled spherical Laplacian formula in the standard Cartesian projection chart. -/
theorem inv_sq_mul_sphericalLaplaceAt_planeProjection {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {J : ℝ} (hJ : J ≠ 0) (ω : Space) :
    let y := planeProjection (J • ω)
    (J ^ 2)⁻¹ * sphericalLaplaceAt (fun z => f (planeProjection (J • z))) ω =
      iteratedFDeriv ℝ 2 f y ![(1, 0), (1, 0)] +
      iteratedFDeriv ℝ 2 f y ![(0, 1), (0, 1)] -
      (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 f y ![y, y] + 2 * fderiv ℝ f y y) :=
  inv_sq_mul_sphericalLaplaceAt_planeProjection_isometry (LinearIsometryEquiv.refl ℝ Space) hf hJ ω

private theorem radial_correction_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} {D : ℝ} (hD : 1 ≤ D) (hy : ‖y‖ ≤ 6 * D)
    (h₁ : ‖fderiv ℝ f y‖ ≤ 1) (h₂ : ‖iteratedFDeriv ℝ 2 f y‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 f y ![y, y] + 2 * fderiv ℝ f y y| ≤ 48 * D ^ 2 := by
  have hnorm (i : Fin 2) : ‖(![y, y] : Fin 2 → E) i‖ ≤ ‖y‖ := by
    fin_cases i <;> exact le_rfl
  have hH : |iteratedFDeriv ℝ 2 f y ![y, y]| ≤ ‖y‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    exact ((iteratedFDeriv ℝ 2 f y).le_opNorm_mul_pow_of_le
      ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr hnorm)).trans
      (mul_le_of_le_one_left (sq_nonneg _) h₂)
  have hF : |fderiv ℝ f y y| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f y).le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg _) h₁)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  calc
    _ ≤ |iteratedFDeriv ℝ 2 f y ![y, y]| + |2 * fderiv ℝ f y y| := abs_add_le _ _
    _ ≤ ‖y‖ ^ 2 + 2 * ‖y‖ := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      exact add_le_add hH (mul_le_mul_of_nonneg_left hF (by norm_num))
    _ ≤ (6 * D) ^ 2 + 2 * (6 * D) := by
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hy 2)
        (mul_le_mul_of_nonneg_left hy (by norm_num))
    _ ≤ 48 * D ^ 2 := by nlinarith only [mul_nonneg hD₀ (sub_nonneg.mpr hD)]

private theorem scaled_radial_correction_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} {D J : ℝ} (hD : 1 ≤ D) (hy : ‖y‖ ≤ 6 * D)
    (h₁ : ‖fderiv ℝ f y‖ ≤ 1) (h₂ : ‖iteratedFDeriv ℝ 2 f y‖ ≤ 1) :
    |(J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 f y ![y, y] + 2 * fderiv ℝ f y y)| ≤
      48 * (D / J) ^ 2 := by
  have hJ₂ : 0 ≤ (J ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg J)
  rw [abs_mul, abs_of_nonneg hJ₂]
  calc
    _ ≤ (J ^ 2)⁻¹ * (48 * D ^ 2) :=
      mul_le_mul_of_nonneg_left (radial_correction_le hD hy h₁ h₂) hJ₂
    _ = 48 * (D / J) ^ 2 := by rw [div_pow, div_eq_mul_inv]; ring

/-- With both derivatives bounded by one at the projected point, the discrepancy between
the scaled spherical Laplacian and the flat trace is at most `48 * (D / J)^2`.
The bound holds in any orthogonal frame. -/
theorem abs_inv_sq_mul_sphericalLaplaceAt_planeProjection_isometry_sub_le
    (Q : Space ≃ₗᵢ[ℝ] Space) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {J D : ℝ} (hJ : J ≠ 0) (hD : 1 ≤ D) (ω : Space)
    (hy : ‖planeProjection (Q (J • ω))‖ ≤ 6 * D)
    (h₁ : ‖fderiv ℝ f (planeProjection (Q (J • ω)))‖ ≤ 1)
    (h₂ : ‖iteratedFDeriv ℝ 2 f (planeProjection (Q (J • ω)))‖ ≤ 1) :
    let y := planeProjection (Q (J • ω))
    |(J ^ 2)⁻¹ * sphericalLaplaceAt (fun z => f (planeProjection (Q (J • z)))) ω -
      (iteratedFDeriv ℝ 2 f y ![(1, 0), (1, 0)] +
       iteratedFDeriv ℝ 2 f y ![(0, 1), (0, 1)])| ≤ 48 * (D / J) ^ 2 := by
  intro y
  rw [inv_sq_mul_sphericalLaplaceAt_planeProjection_isometry Q hf hJ, sub_sub_cancel_left, abs_neg]
  exact scaled_radial_correction_le hD hy h₁ h₂

/-- The projection-chart Laplacian discrepancy bound in the standard frame. -/
theorem abs_inv_sq_mul_sphericalLaplaceAt_planeProjection_sub_le
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {J D : ℝ} (hJ : J ≠ 0) (hD : 1 ≤ D) (ω : Space)
    (hy : ‖planeProjection (J • ω)‖ ≤ 6 * D)
    (h₁ : ‖fderiv ℝ f (planeProjection (J • ω))‖ ≤ 1)
    (h₂ : ‖iteratedFDeriv ℝ 2 f (planeProjection (J • ω))‖ ≤ 1) :
    let y := planeProjection (J • ω)
    |(J ^ 2)⁻¹ * sphericalLaplaceAt (fun z => f (planeProjection (J • z))) ω -
      (iteratedFDeriv ℝ 2 f y ![(1, 0), (1, 0)] +
       iteratedFDeriv ℝ 2 f y ![(0, 1), (0, 1)])| ≤ 48 * (D / J) ^ 2 :=
  abs_inv_sq_mul_sphericalLaplaceAt_planeProjection_isometry_sub_le
    (LinearIsometryEquiv.refl ℝ Space) hf hJ hD ω hy h₁ h₂

/-- The first two Cartesian coordinates, equipped with the Euclidean plane norm. -/
@[expose] noncomputable def planeProjectionEuclidean : Space →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => PiLp.proj 2 (fun _ : Fin 3 => ℝ) i.castSucc)

/-- The Euclidean plane projection keeps coordinates zero and one. -/
theorem planeProjectionEuclidean_apply (x : Space) (i : Fin 2) :
    planeProjectionEuclidean x i = x i.castSucc :=
  rfl

/-- With the Euclidean norm on the projection plane, the leading term is its
Euclidean Laplacian. The identity holds in every orthogonal frame. -/
theorem inv_sq_mul_sphericalLaplaceAt_planeProjectionEuclidean
    (Q : Space ≃ₗᵢ[ℝ] Space) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    {J : ℝ} (hJ : J ≠ 0) (ω : Space) :
    let y := planeProjectionEuclidean (Q (J • ω))
    (J ^ 2)⁻¹ * sphericalLaplaceAt (fun z => f (planeProjectionEuclidean (Q (J • z)))) ω =
      Laplacian.laplacian f y -
      (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 f y ![y, y] + 2 * fderiv ℝ f y y) := by
  intro y
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb (i : Fin 2) : planeProjectionEuclidean (b i.castSucc) = e i := by
    apply PiLp.ext
    intro k
    rw [planeProjectionEuclidean_apply]
    simp only [b, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
      Fin.castSucc_inj]
  have hb₂ : planeProjectionEuclidean (b 2) = 0 := by
    apply PiLp.ext
    intro k
    rw [planeProjectionEuclidean_apply]
    change b 2 k.castSucc = (0 : ℝ)
    simp only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    fin_cases k <;> rfl
  rw [inv_sq_mul_sphericalLaplaceAt_linear planeProjectionEuclidean Q hf hJ,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  have hflat : (∑ i, iteratedFDeriv ℝ 2 f y
      ![planeProjectionEuclidean (b i), planeProjectionEuclidean (b i)]) =
      ∑ i, iteratedFDeriv ℝ 2 f y ![e i, e i] := by
    have hb₀ : planeProjectionEuclidean (b 0) = e 0 := hb 0
    have hb₁ : planeProjectionEuclidean (b 1) = e 1 := hb 1
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, hb₀, hb₁, hb₂, hessian_diag_zero, add_zero]
  change (∑ i, iteratedFDeriv ℝ 2 f y
    ![planeProjectionEuclidean (b i), planeProjectionEuclidean (b i)]) - _ = _
  rw [hflat]

/-- On the Euclidean projection disk of radius `6 * D`, the discrepancy is at most
`48 * (D / J)^2` given unit bounds on the Euclidean derivative and Hessian norms. -/
theorem abs_inv_sq_mul_sphericalLaplaceAt_planeProjectionEuclidean_sub_le
    (Q : Space ≃ₗᵢ[ℝ] Space) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    {J D : ℝ} (hJ : J ≠ 0) (hD : 1 ≤ D) (ω : Space)
    (hy : ‖planeProjectionEuclidean (Q (J • ω))‖ ≤ 6 * D)
    (h₁ : ‖fderiv ℝ f (planeProjectionEuclidean (Q (J • ω)))‖ ≤ 1)
    (h₂ : ‖iteratedFDeriv ℝ 2 f (planeProjectionEuclidean (Q (J • ω)))‖ ≤ 1) :
    let y := planeProjectionEuclidean (Q (J • ω))
    |(J ^ 2)⁻¹ * sphericalLaplaceAt (fun z => f (planeProjectionEuclidean (Q (J • z)))) ω -
      Laplacian.laplacian f y| ≤ 48 * (D / J) ^ 2 := by
  intro y
  rw [inv_sq_mul_sphericalLaplaceAt_planeProjectionEuclidean Q hf hJ, sub_sub_cancel_left, abs_neg]
  exact scaled_radial_correction_le hD hy h₁ h₂

end NLW
