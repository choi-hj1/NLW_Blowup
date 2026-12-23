module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Smooth postcomposition on compact-domain continuous maps

A continuous field of linear maps acts pointwise on continuous maps. This action describes
the Fréchet derivative of postcomposition, with a uniform remainder in the supremum norm.
-/

public section

open Metric
open scoped ContDiff

namespace NLW

universe u v w

variable {K : Type w} {E : Type u} {F : Type v} [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private def pointwiseApply (A : C(K, E →L[ℝ] F)) (w : C(K, E)) : C(K, F) :=
  ⟨fun x ↦ A x (w x), A.continuous.clm_apply w.continuous⟩

private theorem pointwiseApply_apply (A : C(K, E →L[ℝ] F)) (w : C(K, E)) (x : K) :
    pointwiseApply A w x = A x (w x) := rfl

/-- A continuous field of linear maps acts as a bounded linear operator by pointwise application. -/
noncomputable def continuousMapPointwiseApply [CompactSpace K] :
    C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let B : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) :=
    LinearMap.mk₂ ℝ pointwiseApply
      (fun A D w ↦ by
        ext x
        simp only [pointwiseApply_apply, add_apply])
      (fun c A w ↦ by
        ext x
        simp only [pointwiseApply_apply, smul_apply])
      (fun A w z ↦ by
        ext x
        simp only [pointwiseApply_apply, add_apply, map_add])
      (fun c A w ↦ by
        ext x
        simp only [pointwiseApply_apply, smul_apply, map_smul])
  refine LinearMap.mkContinuous₂ (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) B 1 fun A w ↦ ?_
  rw [one_mul]
  change ‖pointwiseApply A w‖ ≤ ‖A‖ * ‖w‖
  refine (ContinuousMap.norm_le (pointwiseApply A w)
    (mul_nonneg (norm_nonneg A) (norm_nonneg w))).2 ?_
  intro x
  rw [pointwiseApply_apply]
  exact ((A x).le_opNorm (w x)).trans
    (mul_le_mul (A.norm_coe_le_norm x) (w.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

variable [CompactSpace K]

/-- The action of a field of linear maps evaluates to the action of the field at each point. -/
@[simp] theorem continuousMapPointwiseApply_apply
    (A : C(K, E →L[ℝ] F)) (w : C(K, E)) (x : K) :
    continuousMapPointwiseApply A w x = A x (w x) := by
  unfold continuousMapPointwiseApply
  rw [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply, pointwiseApply_apply]

variable [FiniteDimensional ℝ E]

/-- The derivative of postcomposition by a continuously differentiable map acts pointwise by
the derivative of that map at the value of the input. -/
theorem hasFDerivAt_continuousMap_postcomp {Z : E → F} (hZ : ContDiff ℝ 1 Z)
    (v : C(K, E)) :
    HasFDerivAt (fun u : C(K, E) ↦ (⟨Z, hZ.continuous⟩ : C(E, F)).comp u)
      (continuousMapPointwiseApply
        ((⟨fderiv ℝ Z, hZ.continuous_fderiv one_ne_zero⟩ : C(E, E →L[ℝ] F)).comp v)) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let S := closedBall (0 : E) (‖v‖ + 1)
  have huc : UniformContinuousOn (fderiv ℝ Z) S :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (hZ.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨δ, hδ, hbound⟩ := uniformContinuousOn_iff_le.mp huc ε hε
  refine eventually_nhds_iff_ball.mpr ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro w hw
  have hw' : ‖w‖ ≤ min δ 1 := (mem_ball_zero_iff.mp hw).le
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 ?_
  intro x
  have hsub : closedBall (v x) (min δ 1) ⊆ S := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right, add_comm]
    exact add_le_add (v.norm_coe_le_norm x) (min_le_right _ _)
  have hx : v x ∈ closedBall (v x) (min δ 1) :=
    mem_closedBall_self (le_min hδ.le zero_le_one)
  have hy : v x + w x ∈ closedBall (v x) (min δ 1) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (w.norm_coe_le_norm x).trans hw'
  have hrem := (convex_closedBall (v x) (min δ 1)).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ ↦ hZ.differentiable one_ne_zero y)
    (fun y hy ↦ by
      rw [← dist_eq_norm]
      exact hbound y (hsub hy) (v x) (hsub hx) ((mem_closedBall.mp hy).trans (min_le_left _ _)))
    hx hy
  simp only [add_sub_cancel_left] at hrem
  simpa only [sub_apply, ContinuousMap.comp_apply, add_apply,
    ContinuousMap.coe_mk, continuousMapPointwiseApply_apply] using
      hrem.trans (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm x) hε.le)

/-- The Fréchet derivative of postcomposition, as a continuous linear operator. -/
theorem fderiv_continuousMap_postcomp {Z : E → F} (hZ : ContDiff ℝ 1 Z) (v : C(K, E)) :
    fderiv ℝ (fun u : C(K, E) ↦ (⟨Z, hZ.continuous⟩ : C(E, F)).comp u) v =
      continuousMapPointwiseApply
        ((⟨fderiv ℝ Z, hZ.continuous_fderiv one_ne_zero⟩ : C(E, E →L[ℝ] F)).comp v) :=
  (hasFDerivAt_continuousMap_postcomp hZ v).fderiv

private theorem contDiff_nat_postcomp_aux {G : Type (max u v)} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {n : ℕ} {Z : E → G} (hZ : ContDiff ℝ n Z) :
    ContDiff ℝ n (fun u : C(K, E) ↦ (⟨Z, hZ.continuous⟩ : C(E, G)).comp u) := by
  induction n generalizing G with
  | zero =>
    exact contDiff_zero.2 (ContinuousMap.continuous_postcomp _)
  | succ n ih =>
    let Zc : C(E, G) := ⟨Z, hZ.continuous⟩
    change ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) (fun u : C(K, E) ↦ Zc.comp u)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at hZ
    obtain ⟨hZdiff, _, hZderiv⟩ := hZ
    have hZ₁ : ContDiff ℝ 1 Z := contDiff_one_iff_fderiv.2 ⟨hZdiff, hZderiv.continuous⟩
    refine ⟨fun v ↦ (hasFDerivAt_continuousMap_postcomp hZ₁ v).differentiableAt, ?_, ?_⟩
    · simp
    · have hderiv :
          fderiv ℝ (fun u : C(K, E) ↦ Zc.comp u) =
            fun v ↦ continuousMapPointwiseApply
              ((⟨fderiv ℝ Z, hZderiv.continuous⟩ : C(E, E →L[ℝ] G)).comp v) :=
        funext (fderiv_continuousMap_postcomp hZ₁)
      rw [hderiv]
      exact ContDiff.continuousLinearMap_comp
        (continuousMapPointwiseApply (K := K) (E := E) (F := G)) (ih hZderiv)

/-- Postcomposition preserves every finite order of continuous differentiability. -/
theorem contDiff_nat_continuousMap_postcomp {n : ℕ} {Z : E → F} (hZ : ContDiff ℝ n Z) :
    ContDiff ℝ n (fun u : C(K, E) ↦ (⟨Z, hZ.continuous⟩ : C(E, F)).comp u) := by
  -- Use a codomain universe closed under taking derivatives out of E.
  let e : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have hLift : ContDiff ℝ n (e.symm ∘ Z) :=
    hZ.continuousLinearMap_comp e.symm.toContinuousLinearMap
  let ZLift : C(E, ULift.{u} F) := ⟨e.symm ∘ Z, hLift.continuous⟩
  have hPost : ContDiff ℝ n (fun v : C(K, E) ↦ ZLift.comp v) :=
    contDiff_nat_postcomp_aux hLift
  let lower := ContinuousLinearMap.compLeftContinuous ℝ K e.toContinuousLinearMap
  have heq : (fun t : C(K, E) ↦ (⟨Z, hZ.continuous⟩ : C(E, F)).comp t) =
      lower ∘ (fun t ↦ ZLift.comp t) := by
    funext t
    ext x
    change Z (t x) = e (e.symm (Z (t x)))
    exact (e.apply_symm_apply _).symm
  rw [heq]
  exact hPost.continuousLinearMap_comp lower

/-- A smooth map out of a finite-dimensional real normed space induces a smooth postcomposition
map on continuous maps from a compact space. -/
theorem contDiff_continuousMap_postcomp {Z : E → F} (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (fun u : C(K, E) ↦ (⟨Z, hZ.continuous⟩ : C(E, F)).comp u) :=
  contDiff_infty.2 fun n ↦ contDiff_nat_continuousMap_postcomp (contDiff_infty.1 hZ n)

end NLW
