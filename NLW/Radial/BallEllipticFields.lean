module

public import NLW.Radial.BallEllipticInterior
public import NLW.Radial.JoinedHighOrderActualFields

import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedHighOrderActualFields
import NLW.Oscillator.LowTransferSmooth
import NLW.Radial.EvenAxis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Components of the ball operator on smooth fields

Section 5.1, (5.1), and Section 5.5, (5.42) for `l = 0`. For smooth functions of the two torus
variables on their cover and the hyperboloid coordinates of the ball, this module treats the
components of `L_b`: the slices at fixed torus variables, the constant and Euler fields, the time
derivative along `Ω`, multiplication by even radial functions and the flat Laplacian, with their
commutation with the torus derivatives and rotations. The full operator `L_b` and its commutation
are in `BallEllipticActual`.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The constant field in the direction `e` of the ball. -/
@[expose] noncomputable def ballConstantField (e : Space) : Derivation ℝ Ball Ball :=
  joinedAffineDerivation (0, e) 0

/-- The field `x · ∇` on the ball. -/
@[expose] noncomputable def ballEulerField : Derivation ℝ Ball Ball :=
  joinedAffineDerivation 0
    (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space)

/-- The time derivative `∂_τ = ε⁻¹ Ω · ∂_Θ` in the ball. -/
@[expose] noncomputable def ballTimeField (ε : ℝ) (Ω : ℝ × ℝ) : Derivation ℝ Ball Ball :=
  joinedAffineDerivation (ε⁻¹ • Ω, 0) 0

/-- An even smooth function of the hyperbolic radius as a function on the ball. -/
@[expose] noncomputable def ballRadialFunction (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (he : Function.Even a) : Ball :=
  ⟨fun y => a (acousticChartRadius 0 y.2), mem_joinedSmoothAlgebra
    ((contDiff_even_comp_acousticChartRadius ha he 0).comp contDiff_snd)⟩

section Slices

variable (f : Ball) (θ : ℝ × ℝ)

/-- A field at one value of the torus variables. -/
@[expose] noncomputable def ballSlice (f : Ball) (θ : ℝ × ℝ) (x : Space) : ℝ := (f : Cell → ℝ) (θ, x)

theorem contDiff_ballSlice : ContDiff ℝ ∞ (ballSlice f θ) :=
  (joinedSmoothAlgebra_contDiff f).comp (contDiff_const.prodMk contDiff_id)

private theorem fderiv_ballSlice (x e : Space) :
    fderiv ℝ (ballSlice f θ) x e = fderiv ℝ (f : Cell → ℝ) (θ, x) (0, e) := by
  have h₁ := ((joinedSmoothAlgebra_contDiff f).differentiable (by simp) (θ, x)).hasFDerivAt
  have h₂ : HasFDerivAt (fun x : Space => ((θ, x) : Cell)) (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space) x :=
    hasFDerivAt_prodMk_right θ x
  have h := (h₁.comp x h₂).fderiv
  exact congrArg (fun T : Space →L[ℝ] ℝ => T e) h

theorem ballSlice_constantField (e : Space) :
    ballSlice (ballConstantField e f) θ = fun x => fderiv ℝ (ballSlice f θ) x e := by
  funext x
  rw [fderiv_ballSlice]
  change fderiv ℝ (f : Cell → ℝ) (θ, x) ((0, e) + 0) = _
  rw [add_zero]

theorem ballSlice_eulerField :
    ballSlice (ballEulerField f) θ = fun x => fderiv ℝ (ballSlice f θ) x x := by
  funext x
  rw [fderiv_ballSlice]
  change fderiv ℝ (f : Cell → ℝ) (θ, x) (0 + (0, x)) = _
  rw [zero_add]

end Slices

section Letters

variable (S : ℝ) (j : Fin 2 ⊕ Fin 3)

private theorem rotation_zero (i : Fin 3) {y : Cell} (hy : y.2 = 0) : joinedBallRotation S i y = 0 := by
  rw [joinedBallRotation_apply, hy, map_zero, smul_zero]
  rfl

/-- The letters commute with the time derivative. -/
theorem joinedBallLetter_timeField (ε : ℝ) (Ω : ℝ × ℝ) (f : Ball) :
    joinedBallLetter S j (ballTimeField ε Ω f) = ballTimeField ε Ω (joinedBallLetter S j f) := by
  rw [← sub_eq_zero]
  cases j with
  | inl i =>
    exact (joinedAffineDerivation_comm _ _ _ _ f).trans
      (joinedAffineDerivation_eq_zero (sub_self 0) (by simp) f)
  | inr i =>
    refine (joinedAffineDerivation_comm _ _ _ _ f).trans
      (joinedAffineDerivation_eq_zero ?_ (by simp) f)
    rw [rotation_zero S i rfl]
    exact sub_self 0

/-- The letters commute with the field `x · ∇`. -/
theorem joinedBallLetter_eulerField (f : Ball) :
    joinedBallLetter S j (ballEulerField f) = ballEulerField (joinedBallLetter S j f) := by
  rw [← sub_eq_zero]
  cases j with
  | inl i =>
    refine (joinedAffineDerivation_comm _ _ _ _ f).trans
      (joinedAffineDerivation_eq_zero ?_ (by simp) f)
    change (0 : Cell) - ((0, (0 : Space)) : Cell) = 0
    exact sub_self 0
  | inr i =>
    refine (joinedAffineDerivation_comm _ _ _ _ f).trans
      (joinedAffineDerivation_eq_zero (by rw [map_zero, map_zero, sub_zero]) ?_ f)
    refine ContinuousLinearMap.ext fun y => ?_
    change ((0, (joinedBallRotation S i y).2) : Cell) - joinedBallRotation S i (0, y.2) = 0
    rw [joinedBallRotation_apply, joinedBallRotation_apply, sub_self]

private theorem fderiv_radialFunction {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (he : Function.Even a)
    (y v : Cell) : fderiv ℝ (fun y : Cell => a (acousticChartRadius 0 y.2)) y v =
      evenRadialFactor (a ∘ Real.arsinh) ‖y.2‖ * inner ℝ y.2 v.2 := by
  have hG : ContDiff ℝ 2 (a ∘ Real.arsinh) := (ha.comp Real.contDiff_arsinh).of_le (by simp)
  have hGe : Function.Even (a ∘ Real.arsinh) := fun s => by
    simp only [Function.comp_apply, Real.arsinh_neg, he.eq]
  have h₁ := (hasFDerivAt_even_comp_norm hG hGe y.2).comp y (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  have h₂ : (fun y : Cell => a (acousticChartRadius 0 y.2)) =
      (fun x : Space => (a ∘ Real.arsinh) ‖x‖) ∘ Prod.snd := by
    funext y
    simp only [acousticChartRadius, joinedHyperboloidBoost_zero, Function.comp_apply]
  rw [h₂, h₁.fderiv]
  rfl

private theorem inner_rotation (i : Fin 3) (x : Space) : inner ℝ x (joinedRotation i x) = 0 := by
  fin_cases i <;> simp [joinedRotation, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- The letters annihilate the radial functions. -/
theorem joinedBallLetter_radialFunction {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (he : Function.Even a) :
    joinedBallLetter S j (ballRadialFunction a ha he) = 0 := by
  refine Subtype.ext <| funext fun y => ?_
  cases j with
  | inl i =>
    change fderiv ℝ (fun y : Cell => a (acousticChartRadius 0 y.2)) y _ = 0
    rw [fderiv_radialFunction ha he]
    change _ * inner ℝ y.2 ((0 : Space) + 0) = 0
    rw [add_zero, inner_zero_right, mul_zero]
  | inr i =>
    change fderiv ℝ (fun y : Cell => a (acousticChartRadius 0 y.2)) y
      (0 + joinedBallRotation S i y) = 0
    rw [fderiv_radialFunction ha he, zero_add, joinedBallRotation_apply]
    change _ * inner ℝ y.2 (S⁻¹ • joinedRotation i y.2) = 0
    rw [inner_smul_right, inner_rotation, mul_zero, mul_zero]

/-- The letters commute with the multiplication by a radial function. -/
theorem joinedBallLetter_radial_mul {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (he : Function.Even a)
    (f : Ball) : joinedBallLetter S j (ballRadialFunction a ha he * f) =
      ballRadialFunction a ha he * joinedBallLetter S j f := by
  rw [Derivation.leibniz, joinedBallLetter_radialFunction, smul_zero, add_zero, smul_eq_mul]

/-- The flat Laplacian in the ball coordinates. -/
@[expose] noncomputable def ballFlatLaplacian : Ball →ₗ[ℝ] Ball :=
  ∑ i, (ballConstantField (ballFrame i)).toLinearMap ∘ₗ (ballConstantField (ballFrame i)).toLinearMap

theorem ballFlatLaplacian_apply (f : Ball) : ballFlatLaplacian f =
    ∑ i, ballConstantField (ballFrame i) (ballConstantField (ballFrame i) f) := by
  rw [ballFlatLaplacian, LinearMap.sum_apply]
  rfl

private theorem constantField_smul_add (a b : ℝ) (e e' : Space) (f : Ball) :
    ballConstantField (a • e + b • e') f =
      a • ballConstantField e f + b • ballConstantField e' f := by
  refine Subtype.ext <| funext fun y => ?_
  change fderiv ℝ (f : Cell → ℝ) y ((0, a • e + b • e') + 0) =
    a * fderiv ℝ (f : Cell → ℝ) y ((0, e) + 0) + b * fderiv ℝ (f : Cell → ℝ) y ((0, e') + 0)
  rw [add_zero, add_zero, add_zero, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul,
    ← map_add]
  congr 1
  refine Prod.ext ?_ rfl
  change (0 : ℝ × ℝ) = a • (0 : ℝ × ℝ) + b • (0 : ℝ × ℝ)
  rw [smul_zero, smul_zero, add_zero]

private theorem rotation_constantField (i : Fin 3) (e : Space) (f : Ball) :
    joinedBallLetter S (Sum.inr i) (ballConstantField e f) =
      ballConstantField e (joinedBallLetter S (Sum.inr i) f) -
        S⁻¹ • ballConstantField (joinedRotation i e) f := by
  have h := joinedAffineDerivation_comm 0 ((0, e) : Cell) (joinedBallRotation S i) 0 f
  have h₁ : joinedAffineDerivation ((0 : Cell →L[ℝ] Cell) 0 - joinedBallRotation S i (0, e))
      ((0 : Cell →L[ℝ] Cell) ∘L joinedBallRotation S i - joinedBallRotation S i ∘L 0) f =
      -(S⁻¹ • ballConstantField (joinedRotation i e) f) := by
    refine Subtype.ext <| funext fun y => ?_
    change fderiv ℝ (f : Cell → ℝ) y (((0 : Cell) - joinedBallRotation S i (0, e)) +
      ((0 : Cell) - joinedBallRotation S i 0)) =
        -(S⁻¹ * fderiv ℝ (f : Cell → ℝ) y ((0, joinedRotation i e) + 0))
    rw [map_zero, sub_zero, add_zero, add_zero, zero_sub, map_neg, joinedBallRotation_apply,
      ← smul_eq_mul, ← (fderiv ℝ (f : Cell → ℝ) y).map_smul]
    refine congrArg (fun z : Cell => -fderiv ℝ (f : Cell → ℝ) y z) ?_
    refine Prod.ext ?_ rfl
    change (0 : ℝ × ℝ) = S⁻¹ • (0 : ℝ × ℝ)
    rw [smul_zero]
  rw [h₁] at h
  change joinedBallLetter S (Sum.inr i) (ballConstantField e f) -
    ballConstantField e (joinedBallLetter S (Sum.inr i) f) = _ at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

private theorem rotation_frame (i j : Fin 3) : joinedRotation i (ballFrame j) =
    (if j = i then (1 : ℝ) else 0) • ballFrame (i + 1) -
      (if j = i + 1 then (1 : ℝ) else 0) • ballFrame i := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [joinedRotation, ballFrame]

/-- The letters commute with the flat Laplacian. -/
theorem joinedBallLetter_flatLaplacian (f : Ball) :
    joinedBallLetter S j (ballFlatLaplacian f) = ballFlatLaplacian (joinedBallLetter S j f) := by
  simp only [ballFlatLaplacian_apply, map_sum]
  cases j with
  | inl i =>
    refine Finset.sum_congr rfl fun k _ => ?_
    have h (g : Ball) : joinedBallLetter S (Sum.inl i) (ballConstantField (ballFrame k) g) =
        ballConstantField (ballFrame k) (joinedBallLetter S (Sum.inl i) g) := by
      rw [← sub_eq_zero]
      exact (joinedAffineDerivation_comm _ _ _ _ g).trans
        (joinedAffineDerivation_eq_zero (sub_self 0) (by simp) g)
    rw [h, h]
  | inr i =>
    have hr (k : Fin 3) (g : Ball) : ballConstantField (joinedRotation i (ballFrame k)) g =
        (if k = i then (1 : ℝ) else 0) • ballConstantField (ballFrame (i + 1)) g +
          (-(if k = i + 1 then (1 : ℝ) else 0)) • ballConstantField (ballFrame i) g := by
      rw [rotation_frame, sub_eq_add_neg, ← neg_smul, constantField_smul_add]
    have hc (e e' : Space) (g : Ball) : ballConstantField e (ballConstantField e' g) =
        ballConstantField e' (ballConstantField e g) := by
      rw [← sub_eq_zero]
      exact (joinedAffineDerivation_comm _ _ _ _ g).trans
        (joinedAffineDerivation_eq_zero (sub_self 0) (by simp) g)
    simp only [rotation_constantField, map_sub, Derivation.map_smul, hr, Derivation.map_add]
    simp only [Fin.sum_univ_three]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, zero_add, Fin.reduceEq, ite_true, ite_false,
        one_smul, zero_smul, neg_zero, add_zero, neg_smul, hc (ballFrame 1) (ballFrame 0)]
      module
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceAdd, Fin.reduceEq, ite_true, ite_false,
        one_smul, zero_smul, neg_zero, add_zero, zero_add, neg_smul,
        hc (ballFrame 2) (ballFrame 1)]
      module
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Fin.reduceEq, ite_true, ite_false,
        one_smul, zero_smul, neg_zero, add_zero, zero_add, neg_smul,
        hc (ballFrame 2) (ballFrame 0)]
      module

end Letters

end NLW
