module

public import NLW.Angular.InverseWords
public import NLW.Angular.RotationWords
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Intrinsic word bounds from ambient envelope bounds -/

public section

open scoped BigOperators ContDiff InnerProductSpace

namespace NLW

private noncomputable def angularGenerator (i j : Fin 3) : Space →L[ℝ] Space :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ j) -
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ i)

private theorem angularGenerator_apply (i j : Fin 3) (x : Space) :
    angularGenerator i j x = x i • EuclideanSpace.basisFun (Fin 3) ℝ j -
      x j • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  simp only [angularGenerator, sub_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply]

private theorem norm_angularGenerator_le_one (i j : Fin 3) : ‖angularGenerator i j‖ ≤ 1 := by
  refine (angularGenerator i j).opNorm_le_bound zero_le_one fun x => ?_
  rw [angularGenerator_apply, one_mul]
  by_cases hij : i = j
  · subst j
    simp
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : inner ℝ (e j) (e i) = 0 := e.orthonormal.inner_eq_zero (Ne.symm hij)
  have hnorm : ‖x i • e j - x j • e i‖ ^ 2 = x i ^ 2 + x j ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, he, mul_zero, mul_zero,
      mul_zero, sub_zero, norm_smul, norm_smul, e.norm_eq_one, e.norm_eq_one]
    simp only [mul_one, Real.norm_eq_abs, sq_abs]
  change ‖x i • e j - x j • e i‖ ≤ ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp
  rw [hnorm, EuclideanSpace.real_norm_sq_eq]
  classical
  rw [← Finset.sum_pair hij (f := fun k => x k ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)

private theorem scaledAngularWord_eq_rotationWord (J : ℝ) (w : List (Fin 3 × Fin 3))
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    scaledAngularWord J w f =
      fun x => (J⁻¹) ^ w.length * rotationWord 1 (w.map fun ij => angularGenerator ij.1 ij.2) f x := by
  induction w with
  | nil => simp only [scaledAngularWord, List.length_nil, pow_zero, List.map_nil, rotationWord_nil, one_mul]
  | cons ij w ih =>
    let g := rotationWord 1 (w.map fun ij => angularGenerator ij.1 ij.2) f
    have hg := contDiff_rotationWord 1 (w.map fun ij => angularGenerator ij.1 ij.2) hf
    funext x
    have hd : fderiv ℝ (fun z => (J⁻¹) ^ w.length * g z) x = (J⁻¹) ^ w.length • fderiv ℝ g x :=
      (((hg.differentiable (by simp) x).hasFDerivAt).const_mul ((J⁻¹) ^ w.length)).fderiv
    simp only [scaledAngularWord, ih, angularDerivative, List.length_cons, List.map_cons,
      rotationWord_cons, scaledRotationDeriv, inv_one, one_smul, angularGenerator_apply]
    change J⁻¹ * (fderiv ℝ (fun z => (J⁻¹) ^ w.length * g z) x) _ =
      (J⁻¹) ^ (w.length + 1) * (fderiv ℝ g x) _
    rw [hd, smul_apply, smul_eq_mul, pow_succ']
    ring

/-- Ambient derivative bounds on scale `d / J` give radius-independent
bounds on intrinsic angular words through order `n`. -/
theorem exists_bound_scaledSphereWord_of_iteratedFDeriv (B : ℕ → ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J d : ℝ}, 1 ≤ J → 1 ≤ d →
      ∀ {F : Space → ℝ}, ContDiff ℝ ∞ F →
        (∀ m ≤ n, ∀ y : UnitSphere,
          ‖iteratedFDeriv ℝ m F (y : Space)‖ ≤ B m * ((d / J)⁻¹) ^ m) →
        ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
          |scaledSphereWord J w (fun z => F (z : Space)) y| ≤ C := by
  let A := ∑ m ∈ Finset.range (n + 1), |B m|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨((n : ℝ) + 1) ^ n * A, by positivity, ?_⟩
  intro J d hJ hd F hF hFbounds w hw y
  have hJpos := zero_lt_one.trans_le hJ
  let v := w.map fun ij => angularGenerator ij.1 ij.2
  have hv : v.length = w.length := List.length_map _
  have hvNorm : ∀ L ∈ v, ‖L‖ ≤ 1 := by
    intro L hL
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hL
    exact norm_angularGenerator_le_one ij.1 ij.2
  have hr : 0 ≤ (d / J)⁻¹ := by positivity
  have hrJ : (d / J)⁻¹ ≤ J := by
    rw [inv_div]
    exact div_le_self hJpos.le hd
  have hbounds (m : ℕ) (hm : m ≤ w.length) :
      ‖iteratedFDeriv ℝ m F (y : Space)‖ ≤ A * J ^ w.length := by
    have hBA : B m ≤ A :=
      (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (B k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.trans hw))))
    calc
      _ ≤ B m * ((d / J)⁻¹) ^ m := hFbounds m (hm.trans hw) y
      _ ≤ A * ((d / J)⁻¹) ^ m := mul_le_mul_of_nonneg_right hBA (pow_nonneg hr _)
      _ ≤ A * J ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrJ _) hA
      _ ≤ A * J ^ w.length := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hm) hA
  have hy : ‖(y : Space)‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp y.property).le
  have hrot := norm_iteratedFDeriv_rotationWord_le_of_add_le (J := 1) le_rfl v hvNorm hF hy
    hbounds 0 (by rw [zero_add, hv])
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hv] at hrot
  rw [scaledSphereWord_restrict J w hF, scaledAngularWord_eq_rotationWord J w hF, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hJpos.le) _)]
  change (J⁻¹) ^ w.length * |rotationWord 1 v F (y : Space)| ≤ _
  calc
    _ ≤ (J⁻¹) ^ w.length * (((w.length : ℝ) + 1) ^ w.length * (A * J ^ w.length)) :=
      mul_le_mul_of_nonneg_left hrot (by positivity)
    _ = ((w.length : ℝ) + 1) ^ w.length * A := by
      rw [inv_pow]
      field_simp
    _ ≤ ((n : ℝ) + 1) ^ n * A := by
      have hlen : (w.length : ℝ) ≤ n := by exact_mod_cast hw
      apply mul_le_mul_of_nonneg_right _ hA
      exact (pow_le_pow_left₀ (by positivity) (add_le_add hlen (le_refl (1 : ℝ))) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hw)

/-- A bound on a scalar multiple of the ambient envelope gives the same
intrinsic word bound for the envelope when the scalar is at least one. -/
theorem exists_bound_scaledSphereWord_of_iteratedFDeriv_const_mul (B : ℕ → ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J d c : ℝ}, 1 ≤ J → 1 ≤ d → 1 ≤ c →
      ∀ {F : Space → ℝ}, ContDiff ℝ ∞ F →
        (∀ m ≤ n, ∀ y : UnitSphere,
          ‖iteratedFDeriv ℝ m (fun z => c * F z) (y : Space)‖ ≤ B m * ((d / J)⁻¹) ^ m) →
        ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
          |scaledSphereWord J w (fun z => F (z : Space)) y| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_scaledSphereWord_of_iteratedFDeriv B n
  refine ⟨C, hC, ?_⟩
  intro J d c hJ hd hc F hF hB w hw y
  have h := hbound hJ hd (contDiff_const.mul hF) hB w hw y
  rw [scaledSphereWord_const_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hc)] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) hc).trans h

end NLW
