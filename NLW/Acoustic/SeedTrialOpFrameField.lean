module

public import NLW.Acoustic.SeedTrialOpBallGap
import NLW.Acoustic.SeedTrialOpChart
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The covariant jets in the global frame of the ball

Sections 5.1 and 6.1. The fields of the ball are `∂_τ = ε⁻¹ Ω · ∂_Θ` and the orthonormal frame `E_i
= ∂_i + Y_i (1 + T)⁻¹ Y · ∂_Y`. The connection of the frame is `∇_{E_i} E_j = y_j E_i - δ_{ij} ∑ y_k
E_k` with `y = Y / (1 + T)`. Hence the covariant second jet of a field is the array of the iterated
derivatives along the frame plus a combination of the first derivatives with the bounded
coefficients `y_k`.
-/

public section

open Finset Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The fields of the ball: `none` is `∂_τ = ε⁻¹ Ω · ∂_Θ` and `some i` is the frame vector of the
basis vector `b i`. -/
@[expose] noncomputable def seedTrialOpVector (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (k : Option (Fin 3)) (z : Slow) : Slow :=
  k.elim (ε⁻¹ • Ω, 0) fun i => (0, interiorHyperbolicFrameMap z.2 (b i))

/-- The derivative of a function on the ball along a field of the frame. -/
@[expose] noncomputable def seedTrialOpDeriv (ε : ℝ) (Ω : Angles)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (k : Option (Fin 3)) (u : Slow → ℝ) (z : Slow) : ℝ :=
  fderiv ℝ u z (seedTrialOpVector ε Ω b k z)

/-- The coordinate `y_k = Y_k / (1 + T)` in the coefficients of the frame. -/
@[expose] noncomputable def seedTrialOpCoordinate (b : OrthonormalBasis (Fin 3) ℝ Space)
    (k : Fin 3) (x : Space) : ℝ := ⟪x, b k⟫ / (1 + joinedHyperboloidTime x)

private theorem time_pos (x : Space) : 0 < joinedHyperboloidTime x := by
  unfold joinedHyperboloidTime
  positivity

private theorem time_sq (x : Space) : joinedHyperboloidTime x ^ 2 = 1 + ‖x‖ ^ 2 := by
  unfold joinedHyperboloidTime
  exact Real.sq_sqrt (by positivity)

private theorem frame_apply (x u : Space) : interiorHyperbolicFrameMap x u =
    u + (⟪x, u⟫ / (1 + joinedHyperboloidTime x)) • x := interiorHyperbolicFrameMap_apply x u

private theorem hasFDerivAt_time (x : Space) :
    HasFDerivAt joinedHyperboloidTime ((joinedHyperboloidTime x)⁻¹ • innerSL ℝ x) x := by
  have h := ((hasFDerivAt_id x).norm_sq.const_add 1).sqrt (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)
  refine h.congr_fderiv ?_
  ext q
  change 1 / (2 * joinedHyperboloidTime x) * _ = (joinedHyperboloidTime x)⁻¹ * ⟪x, q⟫
  simp
  field_simp

/-- The derivative of a frame vector along a frame vector. -/
theorem fderiv_interiorHyperbolicFrameMap (b : OrthonormalBasis (Fin 3) ℝ Space) (i j : Fin 3)
    (x : Space) :
    fderiv ℝ (fun y => interiorHyperbolicFrameMap y (b j)) x (interiorHyperbolicFrameMap x (b i)) =
      seedTrialOpCoordinate b j x • interiorHyperbolicFrameMap x (b i) +
        (if i = j then (1 + joinedHyperboloidTime x)⁻¹ else 0) • x := by
  have hT := time_pos x
  have hx : ‖x‖ ^ 2 = joinedHyperboloidTime x ^ 2 - 1 := by rw [time_sq]; ring
  have h₁ : HasFDerivAt (fun y : Space => ⟪y, b j⟫) ((innerSL ℝ).flip (b j)) x :=
    ((innerSL ℝ).flip (b j)).hasFDerivAt
  have h₂ := (hasDerivAt_inv (add_pos one_pos hT).ne').comp_hasFDerivAt x
    ((hasFDerivAt_time x).const_add 1)
  have h₃ := ((h₁.mul h₂).smul (hasFDerivAt_id x)).const_add (b j)
  have he : (fun y => interiorHyperbolicFrameMap y (b j)) = fun y =>
      b j + (⟪y, b j⟫ * (1 + joinedHyperboloidTime y)⁻¹) • y := funext fun y => by
    rw [frame_apply, div_eq_mul_inv]
  rw [he]
  have h₄ := congrArg (fun L => L (interiorHyperbolicFrameMap x (b i))) h₃.fderiv
  refine h₄.trans ?_
  have hij : ⟪b i, b j⟫ = if i = j then (1 : ℝ) else 0 := b.inner_eq_ite i j
  change (⟪x, b j⟫ * (1 + joinedHyperboloidTime x)⁻¹) • interiorHyperbolicFrameMap x (b i) +
    (⟪x, b j⟫ * (-((1 + joinedHyperboloidTime x) ^ 2)⁻¹ * ((joinedHyperboloidTime x)⁻¹ *
        ⟪x, interiorHyperbolicFrameMap x (b i)⟫)) +
      (1 + joinedHyperboloidTime x)⁻¹ * ⟪interiorHyperbolicFrameMap x (b i), b j⟫) • x = _
  rw [seedTrialOpCoordinate, div_eq_mul_inv, frame_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx, hij]
  congr 2
  split_ifs <;>
  · field_simp
    ring

/-- The position vector in terms of the frame. -/
theorem sum_seedTrialOpCoordinate_smul (b : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) :
    (1 + joinedHyperboloidTime x)⁻¹ • x +
      ∑ k, seedTrialOpCoordinate b k x • interiorHyperbolicFrameMap x (b k) = x := by
  have hT := time_pos x
  have hx : ‖x‖ ^ 2 = joinedHyperboloidTime x ^ 2 - 1 := by rw [time_sq]; ring
  have h : ∑ k, seedTrialOpCoordinate b k x • interiorHyperbolicFrameMap x (b k) =
      (1 + joinedHyperboloidTime x)⁻¹ • interiorHyperbolicFrameMap x x := by
    have h₁ := congrArg (interiorHyperbolicFrameMap x) (b.sum_repr' x)
    rw [map_sum] at h₁
    rw [← h₁, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_smul, seedTrialOpCoordinate, real_inner_comm, div_eq_inv_mul]
  rw [h, frame_apply, real_inner_self_eq_norm_sq, hx]
  match_scalars
  field_simp
  ring

/-- The fields of the frame are differentiable. -/
private theorem differentiableAt_vector (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (l : Option (Fin 3)) (z : Slow) : DifferentiableAt ℝ (seedTrialOpVector ε Ω b l) z := by
  cases l with
  | none => exact differentiableAt_const _
  | some j =>
    refine (differentiableAt_const (0 : Angles)).prodMk ?_
    have h : ContDiff ℝ 1 fun y => interiorHyperbolicFrameMap y (b j) :=
      contDiff_interiorHyperbolicFrameMap.clm_apply contDiff_const
    exact (h.differentiable one_ne_zero z.2).comp z differentiableAt_snd

/-- The iterated derivative along the frame. -/
private theorem deriv_deriv (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) (k l : Option (Fin 3)) (z : Slow) :
    seedTrialOpDeriv ε Ω b k (seedTrialOpDeriv ε Ω b l u) z =
      fderiv ℝ (fderiv ℝ u) z (seedTrialOpVector ε Ω b k z) (seedTrialOpVector ε Ω b l z) +
        fderiv ℝ u z (fderiv ℝ (seedTrialOpVector ε Ω b l) z (seedTrialOpVector ε Ω b k z)) := by
  have h : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  change fderiv ℝ (fun y => fderiv ℝ u y (seedTrialOpVector ε Ω b l y)) z _ = _
  rw [fderiv_clm_apply h (differentiableAt_vector ε Ω b l z)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

private theorem fderiv_vector_none (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (l : Option (Fin 3)) (z : Slow) : fderiv ℝ (seedTrialOpVector ε Ω b none) z
      (seedTrialOpVector ε Ω b l z) = 0 := by
  have h : seedTrialOpVector ε Ω b none = fun _ => (ε⁻¹ • Ω, 0) := rfl
  rw [h, fderiv_fun_const]
  rfl

private theorem fderiv_vector_some (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (j : Fin 3) (z d : Slow) : fderiv ℝ (seedTrialOpVector ε Ω b (some j)) z d =
      (0, fderiv ℝ (fun y => interiorHyperbolicFrameMap y (b j)) z.2 d.2) := by
  have h : ContDiff ℝ 1 fun y => interiorHyperbolicFrameMap y (b j) :=
    contDiff_interiorHyperbolicFrameMap.clm_apply contDiff_const
  have h₁ : HasFDerivAt (fun y : Slow => interiorHyperbolicFrameMap y.2 (b j)) _ z :=
    HasFDerivAt.comp (g := fun y => interiorHyperbolicFrameMap y (b j)) z
      (h.differentiable one_ne_zero z.2).hasFDerivAt hasFDerivAt_snd
  have h₂ : HasFDerivAt (seedTrialOpVector ε Ω b (some j)) _ z :=
    (hasFDerivAt_const (0 : Angles) z).prodMk h₁
  rw [h₂.fderiv]
  rfl

/-- The first jet of a field on the ball in the global frame. -/
theorem seedTrialOpBallFirst_eq (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    {u : Slow → ℝ} (hu : ContDiff ℝ 1 u) (z : Slow) : seedTrialOpBallFirst ε Ω b u z =
      (seedTrialOpDeriv ε Ω b none u z, fun i => seedTrialOpDeriv ε Ω b (some i) u z) :=
  acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω hu z

/-- The covariant second jet of a field on the ball in the global frame. -/
theorem seedTrialOpBallSecond_eq (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) (z : Slow) : seedTrialOpBallSecond ε Ω b u z =
      (fun i j => seedTrialOpDeriv ε Ω b (some i) (seedTrialOpDeriv ε Ω b (some j) u) z -
          seedTrialOpCoordinate b j z.2 * seedTrialOpDeriv ε Ω b (some i) u z +
          (if i = j then ∑ k, seedTrialOpCoordinate b k z.2 * seedTrialOpDeriv ε Ω b (some k) u z
            else 0),
        fun i => seedTrialOpDeriv ε Ω b none (seedTrialOpDeriv ε Ω b (some i) u) z,
        seedTrialOpDeriv ε Ω b none (seedTrialOpDeriv ε Ω b none u) z) := by
  have hpos : fderiv ℝ u z (0, z.2) = fderiv ℝ u z (0, (1 + joinedHyperboloidTime z.2)⁻¹ • z.2) +
      ∑ k, seedTrialOpCoordinate b k z.2 * seedTrialOpDeriv ε Ω b (some k) u z := by
    have h : ((0 : Angles), z.2) = (0, (1 + joinedHyperboloidTime z.2)⁻¹ • z.2) +
        ∑ k, seedTrialOpCoordinate b k z.2 • seedTrialOpVector ε Ω b (some k) z := by
      refine Prod.ext ?_ ?_
      · simp [seedTrialOpVector, Prod.fst_sum]
      · simpa [seedTrialOpVector, Prod.snd_sum] using
          (sum_seedTrialOpCoordinate_smul b z.2).symm
    rw [h, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  have h₁ (i j : Fin 3) : seedTrialOpDeriv ε Ω b (some i) (seedTrialOpDeriv ε Ω b (some j) u) z =
      fderiv ℝ (fderiv ℝ u) z (seedTrialOpVector ε Ω b (some i) z)
          (seedTrialOpVector ε Ω b (some j) z) +
        (seedTrialOpCoordinate b j z.2 * seedTrialOpDeriv ε Ω b (some i) u z +
          (if i = j then (1 : ℝ) else 0) *
            fderiv ℝ u z (0, (1 + joinedHyperboloidTime z.2)⁻¹ • z.2)) := by
    rw [deriv_deriv ε Ω b hu, fderiv_vector_some]
    have h : ((0 : Angles), seedTrialOpCoordinate b j z.2 • interiorHyperbolicFrameMap z.2 (b i) +
        (if i = j then (1 + joinedHyperboloidTime z.2)⁻¹ else 0) • z.2) =
        seedTrialOpCoordinate b j z.2 • seedTrialOpVector ε Ω b (some i) z +
          (if i = j then (1 : ℝ) else 0) • ((0 : Angles), (1 + joinedHyperboloidTime z.2)⁻¹ • z.2) := by
      split_ifs <;> exact Prod.ext (by simp [seedTrialOpVector]) (by simp [seedTrialOpVector])
    have h' : (seedTrialOpVector ε Ω b (some i) z).2 = interiorHyperbolicFrameMap z.2 (b i) := rfl
    rw [h', fderiv_interiorHyperbolicFrameMap, h, map_add, map_smul, map_smul]
    rfl
  refine (acousticInteriorCartesianSecond_seedInputsOrbit b ε Ω hu z).trans ?_
  refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · dsimp only
    rw [h₁ i j, hpos]
    change fderiv ℝ (fderiv ℝ u) z (seedTrialOpVector ε Ω b (some i) z)
      (seedTrialOpVector ε Ω b (some j) z) + _ = _
    split_ifs <;> ring
  · dsimp only
    rw [deriv_deriv ε Ω b hu none (some i), fderiv_vector_some]
    have h' : (seedTrialOpVector ε Ω b none z).2 = 0 := rfl
    rw [h', map_zero, Prod.mk_zero_zero, map_zero, add_zero]
    rfl
  · dsimp only
    rw [deriv_deriv ε Ω b hu none none, fderiv_vector_none, map_zero, add_zero]
    rfl

/-- The derivative along `∂_τ` commutes with the frame. -/
theorem seedTrialOpDeriv_none_comm (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    {u : Slow → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin 3) (z : Slow) :
    seedTrialOpDeriv ε Ω b none (seedTrialOpDeriv ε Ω b (some i) u) z =
      seedTrialOpDeriv ε Ω b (some i) (seedTrialOpDeriv ε Ω b none u) z := by
  have h' : (seedTrialOpVector ε Ω b none z).2 = 0 := rfl
  rw [deriv_deriv ε Ω b hu none (some i), deriv_deriv ε Ω b hu (some i) none, fderiv_vector_none,
    fderiv_vector_some, h', map_zero, Prod.mk_zero_zero, map_zero, add_zero, add_zero]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end NLW
