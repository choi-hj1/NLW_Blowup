module

public import NLW.Radial.BallEllipticFrameJet
public import NLW.Radial.BallEllipticWord
public import NLW.Radial.JoinedLinearDefsMaps
public import NLW.Radial.SmallProductBallLetters

import all NLW.Radial.BallEllipticCovariance
import all NLW.Radial.BallEllipticFrame
import all NLW.Radial.BallEllipticFrameField
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Torus derivatives, frame derivatives and scaled rotations at a point of the ball

Section 5.5. The derivatives of a smooth field on the ball are read in two ways: by the words in the
torus derivatives and the frame `E_i`, which define the norms of the joined fields, and by the torus
derivatives of the derivatives in the centered hyperbolic charts, which appear in the elliptic
estimate. This module carries the frame derivatives, the torus derivatives and the rotations divided
by `S`, for `|x| ≤ S`, through the second reading.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

variable {T : Type*}

/-- The derivatives in the torus directions `t`. -/
@[expose] noncomputable def ballTorusLetter (t : T → ℝ × ℝ) (a : T) : Derivation ℝ Ball Ball :=
  smallTorusField (t a)

/-- The derivatives in the torus directions `t` and the frame of the ball. -/
@[expose] noncomputable def ballFrameLetter (t : T → ℝ × ℝ) : T ⊕ Fin 3 → Derivation ℝ Ball Ball :=
  Sum.elim (ballTorusLetter t) joinedLinearFrame

/-- With the two coordinate directions of the torus these are the letters of the norms of
the joined fields. -/
theorem ballFrameLetter_coordinate :
    ballFrameLetter (fun i : Fin 2 => if i = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) =
      joinedLinearBallLetter := by
  funext j
  rcases j with i | i <;> rfl

theorem ballFieldWord_append {J : Type*} (Y : J → Derivation ℝ Ball Ball) (a b : List J) (f : Ball) :
    ballFieldWord Y (a ++ b) f = ballFieldWord Y a (ballFieldWord Y b f) := by
  induction a with
  | nil => rfl
  | cons j a ih => exact congrArg (Y j) ih

section Slices

/-- The frame field at one value of the torus variables. -/
theorem ballSlice_frame (i : Fin 3) (f : Ball) (θ : ℝ × ℝ) :
    ballSlice (joinedLinearFrame i f) θ = ballFrameDerivative i (ballSlice f θ) := by
  funext x
  have h₁ := congrFun (ballSlice_constantField f θ (ballFrame i)) x
  have h₂ := congrFun (ballSlice_eulerField f θ) x
  change ballSlice (ballConstantField (ballFrame i) f) θ x +
    x i / (1 + joinedHyperboloidTime x) * ballSlice (ballEulerField f) θ x = _
  rw [h₁, h₂]
  rfl

private theorem torus_constant (t : ℝ × ℝ) (e : Space) (f : Ball) :
    smallTorusField t (ballConstantField e f) = ballConstantField e (smallTorusField t f) :=
  smallTorusField_space t e f

private theorem torus_euler (t : ℝ × ℝ) (f : Ball) :
    smallTorusField t (ballEulerField f) = ballEulerField (smallTorusField t f) := by
  rw [← sub_eq_zero]
  refine (joinedAffineDerivation_comm _ _ _ _ f).trans
    (joinedAffineDerivation_eq_zero ?_ (by simp) f)
  change ((0, (0 : Space)) : Cell) - 0 = 0
  exact sub_self 0

private theorem torus_function (t : ℝ × ℝ) (i : Fin 3) :
    smallTorusField t (joinedLinearFrameCoefficient i) = 0 := by
  have hr : ContDiff ℝ ∞ fun x : Space => x i / (1 + joinedHyperboloidTime x) :=
    (contDiff_component i).div (contDiff_const.add contDiff_frameTime) fun x => by
      have := frameTime_pos x
      positivity
  exact smallTorusField_spaceFunction t hr

/-- The frame commutes with the torus derivatives. -/
theorem smallTorusField_frame (t : ℝ × ℝ) (i : Fin 3) (f : Ball) :
    smallTorusField t (joinedLinearFrame i f) = joinedLinearFrame i (smallTorusField t f) := by
  change smallTorusField t (ballConstantField (ballFrame i) f +
      joinedLinearFrameCoefficient i * ballEulerField f) =
    ballConstantField (ballFrame i) (smallTorusField t f) +
      joinedLinearFrameCoefficient i * ballEulerField (smallTorusField t f)
  rw [map_add, Derivation.leibniz, torus_constant, torus_euler, torus_function, smul_zero, add_zero]
  rfl

/-- The scaled rotations commute with the torus derivatives. -/
theorem smallTorusField_rotation (t : ℝ × ℝ) (S : ℝ) (i : Fin 3) (f : Ball) :
    smallTorusField t (joinedAffineDerivation 0 (joinedBallRotation S i) f) =
      joinedAffineDerivation 0 (joinedBallRotation S i) (smallTorusField t f) := by
  rw [← sub_eq_zero]
  refine (joinedAffineDerivation_comm _ _ _ _ f).trans
    (joinedAffineDerivation_eq_zero ?_ (by simp) f)
  rw [joinedBallRotation_apply, map_zero, smul_zero]
  exact sub_self 0

/-- The torus words commute with a field which commutes with the torus derivatives. -/
theorem ballTorusWord_comm (t : T → ℝ × ℝ) {D : Derivation ℝ Ball Ball}
    (h : ∀ a f, ballTorusLetter t a (D f) = D (ballTorusLetter t a f)) (a : List T) (f : Ball) :
    ballFieldWord (ballTorusLetter t) a (D f) = D (ballFieldWord (ballTorusLetter t) a f) := by
  induction a with
  | nil => rfl
  | cons j a ih => exact (congrArg (ballTorusLetter t j) ih).trans (h j _)

/-- A scaled rotation in terms of the frame. -/
theorem ballSlice_rotation (S : ℝ) (i : Fin 3) (f : Ball) (θ : ℝ × ℝ) (x : Space) :
    ballSlice (joinedAffineDerivation 0 (joinedBallRotation S i) f) θ x =
      S⁻¹ * x i * ballFrameDerivative (i + 1) (ballSlice f θ) x -
        S⁻¹ * x (i + 1) * ballFrameDerivative i (ballSlice f θ) x := by
  have hr : joinedRotation i x = x i • ballFrame (i + 1) - x (i + 1) • ballFrame i := rfl
  have h : ballSlice (joinedAffineDerivation 0 (joinedBallRotation S i) f) θ x =
      fderiv ℝ (ballSlice f θ) x (S⁻¹ • joinedRotation i x) := by
    have h₁ := congrFun (ballSlice_constantField f θ (S⁻¹ • joinedRotation i x)) x
    refine Eq.trans ?_ h₁
    change fderiv ℝ (f : Cell → ℝ) (θ, x) (0 + joinedBallRotation S i (θ, x)) =
      fderiv ℝ (f : Cell → ℝ) (θ, x) ((0, S⁻¹ • joinedRotation i x) + 0)
    rw [joinedBallRotation_apply, zero_add, add_zero]
  rw [h, hr, map_smul, map_sub, map_smul, map_smul, ballFrameDerivative, ballFrameDerivative]
  simp only [smul_eq_mul]
  ring

end Slices

section Position

/-- The derivatives of a linear map at the origin. -/
private theorem jets_linear (n : ℕ) (A : Space →L[ℝ] ℝ) : BallPointJetLe n A 0 ‖A‖ := fun i _ => by
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero, map_zero, norm_zero]
    exact norm_nonneg A
  · rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ A = fun _ => A := funext fun x => A.fderiv
    rw [h]
    exact BallPointJetLe.const i 0 A i le_rfl

/-- The coordinates divided by `S` have bounded derivatives in the centered charts for
`|x| ≤ S` and `1 ≤ S`. -/
theorem exists_position_jets_le (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (S : ℝ) (x : Space), 1 ≤ S →
    ‖x‖ ≤ S → ∀ i : Fin 3, BallPointJetLe n (ballBoost x fun y => S⁻¹ * y i) 0 C := by
  let D : ℝ := ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j joinedHyperboloidTime (0 : Space)‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hT : BallPointJetLe n joinedHyperboloidTime (0 : Space) D := fun j hj =>
    Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j joinedHyperboloidTime (0 : Space)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  refine ⟨1 + (1 + D), by linarith only [hD], fun S x hS hx i => ?_⟩
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hi : |S⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hS₀)]
    exact inv_le_one_of_one_le₀ hS
  have hxi : |S⁻¹ * x i| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hS₀), inv_mul_le_iff₀ hS₀, mul_one, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hx
  let p : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hp : ‖p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]
    exact PiLp.norm_apply_le y i
  let u := innerSL ℝ (ballFrameParameter x)
  have hu : ‖u‖ ≤ 1 := by
    rw [innerSL_apply_norm]
    exact norm_ballFrameParameter_le x
  have he : (ballBoost x fun y => S⁻¹ * y i) =
      fun w => (S⁻¹ • p) w + ((S⁻¹ * x i) • ContinuousLinearMap.id ℝ ℝ)
        (u w + joinedHyperboloidTime w) := by
    funext w
    obtain ⟨-, -, h, -⟩ := parameter_relations x w
    change S⁻¹ * joinedHyperboloidBoost w (-x) i =
      S⁻¹ * w i + S⁻¹ * x i * (⟪ballFrameParameter x, w⟫_ℝ + joinedHyperboloidTime w)
    rw [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he]
  have h₁ : BallPointJetLe n (S⁻¹ • p) 0 1 := (jets_linear n _).mono le_rfl <| by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans hp
  have h₂ : BallPointJetLe n (fun w => u w + joinedHyperboloidTime w) 0 (1 + D) :=
    BallPointJetLe.add u.contDiff contDiff_frameTime ((jets_linear n u).mono le_rfl hu) hT
  have hc : ContDiff ℝ ∞ fun w => u w + joinedHyperboloidTime w := u.contDiff.add contDiff_frameTime
  refine BallPointJetLe.add (S⁻¹ • p).contDiff
    ((ContinuousLinearMap.contDiff _).comp hc) h₁ ((h₂.clm hc _).mono le_rfl ?_)
  refine mul_le_of_le_one_left (by linarith only [hD]) ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hxi).trans ContinuousLinearMap.norm_id_le

end Position

end NLW
