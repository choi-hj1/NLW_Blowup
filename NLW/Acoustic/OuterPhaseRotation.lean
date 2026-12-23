module

public import NLW.Acoustic.OuterPhaseJet
public import NLW.Acoustic.OuterSlowModel
import all NLW.Acoustic.OuterSlowModel
import NLW.Acoustic.OuterSlowUnique
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gradient and covariant Hessian from the three rotations

Theorem 2 (Section 6.4). The estimates of the references are stated for the three rotations divided
by the radius `J`. They bound the gradient and the covariant Hessian of a profile on the sphere of
radius `J`, since the three rotations resolve every tangent vector, and the rotations of a tangent
vector are normal in the combination which occurs.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- The rotation field as a linear map. -/
private def rot (i : Fin 3) : Space →L[ℝ] Space := planeGenerator i (i + 1)

private theorem rot_apply (i : Fin 3) (y : Space) : rot i y = acousticOuterRotationVector y i := rfl

private theorem ne_succ (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide

variable {J : ℝ} {u : Space → ℝ} {y : UnitSphere}

/-- One rotation of a function which is differentiable at the point. -/
private theorem word_one_eq (hu : DifferentiableAt ℝ u y) (i : Fin 3) :
    scaledSphereWord J [(i, i + 1)] (fun z ↦ u (z : Space)) y = J⁻¹ * fderiv ℝ u y (rot i y) :=
  congrArg (J⁻¹ * ·) (angular_of_differentiableAt (ne_succ i) hu)

/-- Two rotations of a function which is twice differentiable at the point. -/
private theorem word_two_eq (hu : ContDiffAt ℝ 2 u y) (i j : Fin 3) :
    scaledSphereWord J [(j, j + 1), (i, i + 1)] (fun z ↦ u (z : Space)) y =
      J⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ u) y (rot j y) (rot i y) + fderiv ℝ u y (rot i (rot j y))) := by
  have hev : ∀ᶠ z : UnitSphere in 𝓝 y, DifferentiableAt ℝ u z :=
    (continuous_subtypeVal.tendsto y).eventually ((hu.eventually (by simp)).mono fun z hz ↦
      hz.differentiableAt (by simp))
  have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y) (y : Space) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hZ := hd.clm_apply (rot i).hasFDerivAt
  have h₁ : scaledSphereWord J [(i, i + 1)] (fun z ↦ u (z : Space)) =ᶠ[𝓝 y]
      fun z ↦ J⁻¹ * fderiv ℝ u z (rot i z) := hev.mono fun z hz ↦ word_one_eq hz i
  change J⁻¹ * sphereAngularDerivative j (j + 1)
    (scaledSphereWord J [(i, i + 1)] fun z ↦ u (z : Space)) y = _
  have hZ' := hZ.const_mul J⁻¹
  rw [(sphereAngularDerivative_congr_nhds h₁ j (j + 1)).eq_of_nhds,
    angular_of_differentiableAt (u := fun z ↦ J⁻¹ * fderiv ℝ u z (rot i z)) (ne_succ j)
      hZ'.differentiableAt, hZ'.fderiv]
  change J⁻¹ * (J⁻¹ * (fderiv ℝ u y (rot i (rot j y)) +
    fderiv ℝ (fderiv ℝ u) y (rot j y) (rot i y))) = _
  ring

/-- The rotations resolve a tangent vector, also at another point. -/
private theorem resolve (y y' v : Space) :
    ∑ k, ⟪rot k y, v⟫_ℝ • rot k y' = ⟪y, y'⟫_ℝ • v - ⟪v, y'⟫_ℝ • y := by
  ext i
  simp only [rot_apply, acousticOuterRotationVector, EuclideanSpace.basisFun_apply,
    PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
    Fin.sum_univ_three, smul_eq_mul, PiLp.add_apply, RCLike.inner_apply, conj_trivial]
  fin_cases i <;> simp <;> ring

private theorem norm_rot_inner_le (k : Fin 3) (v : Space) : |⟪rot k (y : Space), v⟫_ℝ| ≤ ‖v‖ := by
  have h₁ : ∑ k, ⟪rot k (y : Space), v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h := congrArg (fun z ↦ ⟪z, v⟫_ℝ) (resolve (y : Space) (y : Space) v)
    simp only [sum_inner, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, one_mul] at h
    calc _ = ∑ k, ⟪rot k (y : Space), v⟫_ℝ * ⟪rot k (y : Space), v⟫_ℝ := by simp only [pow_two]
      _ = ‖v‖ ^ 2 - ⟪v, (y : Space)⟫_ℝ * ⟪(y : Space), v⟫_ℝ := h
      _ ≤ _ := by
        rw [real_inner_comm]
        linarith only [mul_self_nonneg ⟪(y : Space), v⟫_ℝ]
  refine abs_le_of_sq_le_sq (le_trans ?_ h₁) (norm_nonneg v)
  exact Finset.single_le_sum (f := fun k ↦ ⟪rot k (y : Space), v⟫_ℝ ^ 2) (fun k _ ↦ sq_nonneg _)
    (Finset.mem_univ k)

variable {κ : ℝ} {G : Profile → ℝ} {n : UnitSphere}

private theorem slice_fderiv {G : Profile → ℝ} (hG : DifferentiableAt ℝ G (0, κ, (n : Space))) (v : Space) :
    fderiv ℝ (fun x ↦ G (0, κ, x)) (n : Space) v = fderiv ℝ G (0, κ, (n : Space)) (0, 0, v) := by
  have h : HasFDerivAt (fun x : Space ↦ ((0, κ, x) : Profile))
      ((0 : Space →L[ℝ] ℝ).prod ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)))
        (n : Space) := (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have h₁ := (hG.hasFDerivAt.comp (n : Space) h).fderiv
  exact congrFun (congrArg DFunLike.coe h₁) v

/-- The first derivative in a tangent direction of the sphere of radius `J`, for a profile which is
differentiable at the point, from bounds of its three rotations divided by `J`. -/
theorem abs_fderiv_outerPhase_tangent_le {B : ℝ} (hG : DifferentiableAt ℝ G (0, κ, (n : Space)))
    (h : ∀ i : Fin 3, |scaledSphereWord J [(i, i + 1)] (fun z ↦ G (0, κ, (z : Space))) n| ≤ B)
    {v : Space} (hv : ⟪(n : Space), v⟫_ℝ = 0) :
    |fderiv ℝ G (0, κ, (n : Space)) (0, 0, J⁻¹ • v)| ≤ 3 * B * ‖v‖ := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  have hu : DifferentiableAt ℝ (fun x ↦ G (0, κ, x)) (n : Space) :=
    hG.comp (n : Space) (by fun_prop : DifferentiableAt ℝ (fun x : Space ↦ ((0, κ, x) : Profile)) n)
  have h₁ := resolve (n : Space) (n : Space) v
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_smul, real_inner_comm, hv,
    zero_smul, sub_zero] at h₁
  have h₂ : fderiv ℝ G (0, κ, (n : Space)) (0, 0, J⁻¹ • v) =
      ∑ k, ⟪rot k (n : Space), v⟫_ℝ *
        scaledSphereWord J [(k, k + 1)] (fun z ↦ G (0, κ, (z : Space))) n := by
    rw [← slice_fderiv hG, map_smul]
    nth_rw 1 [← h₁]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [word_one_eq hu, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h₂]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
    (b := ∑ _k : Fin 3, ‖v‖ * B) ?_)
  · rw [abs_mul]
    exact mul_le_mul (norm_rot_inner_le k v) (h k) (abs_nonneg _) (norm_nonneg v)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

private theorem slice_second (hG : ContDiffAt ℝ 2 G (0, κ, (n : Space))) (v v' : Space) :
    fderiv ℝ (fderiv ℝ fun x ↦ G (0, κ, x)) (n : Space) v v' =
      outerPhaseSecond G (0, κ, (n : Space)) (0, 0, v) (0, 0, v') := by
  let ι : Space →L[ℝ] Profile :=
    (0 : Space →L[ℝ] ℝ).prod ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space))
  have hι (x : Space) : HasFDerivAt (fun x : Space ↦ ((0, κ, x) : Profile)) ι x :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hc : ContinuousAt (fun x : Space ↦ ((0, κ, x) : Profile)) (n : Space) := (hι _).continuousAt
  have hev : fderiv ℝ (fun x ↦ G (0, κ, x)) =ᶠ[𝓝 (n : Space)]
      fun x ↦ (fderiv ℝ G (0, κ, x)).comp ι := by
    filter_upwards [hc.eventually (hG.eventually (by simp))] with x hx
    exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp x (hι x)).fderiv
  have hd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, κ, (n : Space))) (0, κ, (n : Space)) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := ((hd.comp (n : Space) (hι _)).clm_comp (hasFDerivAt_const ι (n : Space)))
  rw [hev.fderiv_eq]
  have h₂ := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe h₁.fderiv) v)) v'
  refine h₂.trans ?_
  simp [outerPhaseSecond, ι]

/-- The covariant Hessian on the sphere of radius `J`, for a profile which is twice continuously
differentiable at the point, from bounds of all words of two rotations divided by `J`. -/
theorem abs_inner_outerPhase_hessian_le {B : ℝ} (hG : ContDiffAt ℝ 2 G (0, κ, (n : Space)))
    (h : ∀ i j : Fin 3,
      |scaledSphereWord J [(j, j + 1), (i, i + 1)] (fun z ↦ G (0, κ, (z : Space))) n| ≤ B)
    {Y e : Space} (hY : ⟪(n : Space), Y⟫_ℝ = 0) (he : ⟪(n : Space), e⟫_ℝ = 0) :
    |⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ| ≤ 9 * B * (‖Y‖ * ‖e‖) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 0)
  have hu : ContDiffAt ℝ 2 (fun x ↦ G (0, κ, x)) (n : Space) :=
    hG.comp (n : Space) (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have res {v : Space} (hv : ⟪(n : Space), v⟫_ℝ = 0) :
      ∑ k, ⟪rot k (n : Space), v⟫_ℝ • rot k (n : Space) = v := by
    rw [resolve, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_smul,
      real_inner_comm, hv, zero_smul, sub_zero]
  let D := fderiv ℝ (fun x ↦ G (0, κ, x)) (n : Space)
  let H := fderiv ℝ (fderiv ℝ fun x ↦ G (0, κ, x)) (n : Space)
  -- The words of two rotations, contracted with the coefficients of the two directions.
  have key : ⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ = ∑ j, ∑ i, ⟪rot j (n : Space), Y⟫_ℝ *
      (⟪rot i (n : Space), e⟫_ℝ *
        scaledSphereWord J [(j, j + 1), (i, i + 1)] (fun z ↦ G (0, κ, (z : Space))) n) := by
    have h₁ : ∑ j, ∑ i, ⟪rot j (n : Space), Y⟫_ℝ * (⟪rot i (n : Space), e⟫_ℝ *
        H (rot j (n : Space)) (rot i (n : Space))) = H Y e := by
      conv_rhs => rw [← res hY, ← res he]
      rw [Finset.sum_comm, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_sum, sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul]
      ring
    have h₂ : ∑ j, ∑ i, ⟪rot j (n : Space), Y⟫_ℝ * (⟪rot i (n : Space), e⟫_ℝ *
        D (rot i (rot j (n : Space)))) = -⟪Y, e⟫_ℝ * D (n : Space) := by
      have h₃ : ∑ i, ⟪rot i (n : Space), e⟫_ℝ • rot i Y = (-⟪Y, e⟫_ℝ) • (n : Space) := by
        rw [resolve, hY, zero_smul, zero_sub, real_inner_comm, neg_smul]
      have h₄ : ∑ j, ∑ i, ⟪rot j (n : Space), Y⟫_ℝ * (⟪rot i (n : Space), e⟫_ℝ *
          D (rot i (rot j (n : Space)))) = D (∑ i, ⟪rot i (n : Space), e⟫_ℝ • rot i Y) := by
        conv_rhs => rw [← res hY]
        rw [Finset.sum_comm, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_sum, map_sum, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul]
        ring
      rw [h₄, h₃, map_smul, smul_eq_mul]
    have hs (v : Space) : ((0, 0, J⁻¹ • v) : Profile) = J⁻¹ • ((0, 0, v) : Profile) := by simp
    have h₅ : ⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ = J⁻¹ ^ 2 * (H Y e + -⟪Y, e⟫_ℝ * D (n : Space)) := by
      rw [inner_outerPhase_hessian hG hY he]
      change _ = J⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ fun x ↦ G (0, κ, x)) (n : Space) Y e +
        -⟪Y, e⟫_ℝ * fderiv ℝ (fun x ↦ G (0, κ, x)) (n : Space) (n : Space))
      rw [slice_second hG, slice_fderiv (hG.differentiableAt (by simp)), outerPhaseSecond,
        outerPhaseSecond, hs, hs, map_smul, map_smul]
      simp only [smul_apply, smul_eq_mul]
      ring
    rw [h₅, ← h₁, ← h₂, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [word_two_eq hu]
    ring
  rw [key]
  have hterm (j i : Fin 3) : |⟪rot j (n : Space), Y⟫_ℝ * (⟪rot i (n : Space), e⟫_ℝ *
      scaledSphereWord J [(j, j + 1), (i, i + 1)] (fun z ↦ G (0, κ, (z : Space))) n)| ≤
        ‖Y‖ * (‖e‖ * B) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (norm_rot_inner_le j Y) (mul_le_mul (norm_rot_inner_le i e) (h i j)
      (abs_nonneg _) (norm_nonneg e)) (by positivity) (norm_nonneg Y)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm j i)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end NLW
