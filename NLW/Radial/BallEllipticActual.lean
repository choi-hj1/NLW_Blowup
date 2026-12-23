module

public import NLW.Radial.BallEllipticFields

import all NLW.Radial.BallEllipticFields
import all NLW.Radial.BallEllipticCoefficients
import all NLW.Radial.BallEllipticRegular
import NLW.Oscillator.LowTransferSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The operator `L_b` as a linear map on smooth ball fields

Section 5.1, (5.1), and Section 5.5, (5.42) for `l = 0`. The operator `Δ f - q V (V f) - (q v)' V f
- 2 k V (∂_τ f) - k (1 - v²) ∂_τ² f` maps smooth fields on the ball to smooth fields. At each value
of the torus variables it is the operator of the interior estimate, and it commutes with the torus
derivatives, the rotations and `∂_τ`.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The profile `v r cosh r / sinh r` of the velocity field `v ∂_ξ` in the
coordinates `sinh ξ ω`. -/
@[expose] noncomputable def ballVelocityFactor (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  dslope v 0 r / sinhc r * Real.cosh r

theorem contDiff_ballVelocityFactor {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (ballVelocityFactor v) := by
  unfold ballVelocityFactor
  exact ((contDiff_dslope_zero hv).div contDiff_sinhc fun r => (sinhc_pos r).ne').mul
    Real.contDiff_cosh

theorem even_ballVelocityFactor {v : ℝ → ℝ} (ho : Function.Odd v) :
    Function.Even (ballVelocityFactor v) := fun r => by
  simp only [ballVelocityFactor, even_dslope ho r, sinhc_even r, Real.cosh_neg]

theorem acousticChartVelocity_zero (v : ℝ → ℝ) (x : Space) :
    acousticChartVelocity v 0 x = ballVelocityFactor v (acousticChartRadius 0 x) • x := by
  simp only [acousticChartVelocity, ballVelocityFactor, sub_zero, smul_smul]

/-- The data of the radial solution used by the operator on the ball. -/
structure IsBallProfile (v : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  odd : Function.Odd v
  one_sub_ne : ∀ s, 1 - v s ^ 2 ≠ 0

theorem IsActualRadialSlope.isBallProfile {α : ℝ} {v : ℝ → ℝ} (h : IsActualRadialSlope α v)
    (hα : 0 < α) : IsBallProfile v := ⟨h.smooth, h.odd, fun s => (h.one_sub_sq_pos hα s).ne'⟩

section Operator

variable {v : ℝ → ℝ} (hv : IsBallProfile v)

/-- The derivative along the velocity field `v ∂_ξ`. -/
@[expose] noncomputable def ballVelocityMap : Ball →ₗ[ℝ] Ball :=
  LinearMap.mulLeft ℝ (ballRadialFunction (ballVelocityFactor v)
    (contDiff_ballVelocityFactor hv.smooth) (even_ballVelocityFactor hv.odd)) ∘ₗ
      ballEulerField.toLinearMap

/-- Section 5.1, (5.1): the operator `L_b` on smooth fields on the ball. -/
@[expose] noncomputable def ballActualOperator (α ε : ℝ) (Ω : ℝ × ℝ) : Ball →ₗ[ℝ] Ball :=
  (ballFlatLaplacian + ballEulerField.toLinearMap ∘ₗ ballEulerField.toLinearMap +
    (2 : ℝ) • ballEulerField.toLinearMap) -
  LinearMap.mulLeft ℝ (ballRadialFunction (ballRatio α v)
    (contDiff_ballRatio hv.smooth hv.one_sub_ne) (even_ballRatio hv.odd)) ∘ₗ
      ballVelocityMap hv ∘ₗ ballVelocityMap hv -
  LinearMap.mulLeft ℝ (ballRadialFunction (ballRatioSlope α v)
    (contDiff_ballRatioSlope hv.smooth hv.one_sub_ne) (even_ballRatioSlope hv.odd)) ∘ₗ
      ballVelocityMap hv -
  (2 * (1 + 2 * α)) • (ballVelocityMap hv ∘ₗ (ballTimeField ε Ω).toLinearMap) -
  (1 + 2 * α) • (LinearMap.mulLeft ℝ (ballRadialFunction (fun s => 1 - v s ^ 2)
    (contDiff_const.sub (hv.smooth.pow 2)) (fun s => by simp only [hv.odd s, neg_sq])) ∘ₗ
      (ballTimeField ε Ω).toLinearMap ∘ₗ (ballTimeField ε Ω).toLinearMap)

theorem ballActualOperator_apply (α ε : ℝ) (Ω : ℝ × ℝ) (f : Ball) : ballActualOperator hv α ε Ω f =
    (ballFlatLaplacian f + ballEulerField (ballEulerField f) + (2 : ℝ) • ballEulerField f) -
    ballRadialFunction (ballRatio α v) (contDiff_ballRatio hv.smooth hv.one_sub_ne)
      (even_ballRatio hv.odd) * ballVelocityMap hv (ballVelocityMap hv f) -
    ballRadialFunction (ballRatioSlope α v) (contDiff_ballRatioSlope hv.smooth hv.one_sub_ne)
      (even_ballRatioSlope hv.odd) * ballVelocityMap hv f -
    (2 * (1 + 2 * α)) • ballVelocityMap hv (ballTimeField ε Ω f) -
    (1 + 2 * α) • (ballRadialFunction (fun s => 1 - v s ^ 2)
      (contDiff_const.sub (hv.smooth.pow 2)) (fun s => by simp only [hv.odd s, neg_sq]) *
        ballTimeField ε Ω (ballTimeField ε Ω f)) := rfl

theorem ballSlice_velocityMap (f : Ball) (θ : ℝ × ℝ) :
    ballSlice (ballVelocityMap hv f) θ = ballVelocityDerivative v 0 (ballSlice f θ) := by
  funext x
  have h := congrFun (ballSlice_eulerField f θ) x
  change ballVelocityFactor v (acousticChartRadius 0 x) * ballSlice (ballEulerField f) θ x = _
  rw [h, ballVelocityDerivative, acousticChartVelocity_zero, map_smul, smul_eq_mul]

private theorem ballSlice_laplacian (f : Ball) (θ : ℝ × ℝ) (x : Space) :
    ballSlice (ballFlatLaplacian f) θ x + ballSlice (ballEulerField (ballEulerField f)) θ x +
      2 * ballSlice (ballEulerField f) θ x = ballLaplacian (ballSlice f θ) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (ballSlice f θ)) x :=
    ((contDiff_ballSlice f θ).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h₁ : ballSlice (ballFlatLaplacian f) θ x =
      ∑ i, fderiv ℝ (fderiv ℝ (ballSlice f θ)) x (ballFrame i) (ballFrame i) := by
    have h : ballSlice (ballFlatLaplacian f) θ x =
        ∑ i, ballSlice (ballConstantField (ballFrame i) (ballConstantField (ballFrame i) f)) θ x := by
      rw [ballFlatLaplacian_apply]
      simp only [ballSlice, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ballSlice_constantField, ballSlice_constantField]
    change fderiv ℝ (fun x => fderiv ℝ (ballSlice f θ) x (ballFrame i)) x (ballFrame i) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h₂ : ballSlice (ballEulerField (ballEulerField f)) θ x =
      fderiv ℝ (fderiv ℝ (ballSlice f θ)) x x x + fderiv ℝ (ballSlice f θ) x x := by
    rw [ballSlice_eulerField, ballSlice_eulerField]
    change fderiv ℝ (fun x => fderiv ℝ (ballSlice f θ) x x) x x = _
    rw [fderiv_clm_apply (u := fun x => x) hd differentiableAt_fun_id]
    simp [add_comm]
  rw [h₁, h₂, ballSlice_eulerField, ballLaplacian]
  ring

/-- At each value of the torus variables `L_b` is the operator of the interior
estimate. -/
theorem ballSlice_actualOperator (α ε : ℝ) (Ω : ℝ × ℝ) (f : Ball) (θ : ℝ × ℝ) (x : Space) :
    ballSlice (ballActualOperator hv α ε Ω f) θ x = ballChartOperator α v 0 (ballSlice f θ)
      (ballSlice (ballTimeField ε Ω f) θ)
      (ballSlice (ballTimeField ε Ω (ballTimeField ε Ω f)) θ) x := by
  have hV (g : Ball) := congrFun (ballSlice_velocityMap hv g θ) x
  have hVV : ballSlice (ballVelocityMap hv (ballVelocityMap hv f)) θ x =
      ballVelocityDerivative v 0 (ballVelocityDerivative v 0 (ballSlice f θ)) x := by
    rw [hV, ballSlice_velocityMap hv f]
  have hL := ballSlice_laplacian f θ x
  change (ballSlice (ballFlatLaplacian f) θ x + ballSlice (ballEulerField (ballEulerField f)) θ x +
      2 * ballSlice (ballEulerField f) θ x) -
    ballRatio α v (acousticChartRadius 0 x) *
      ballSlice (ballVelocityMap hv (ballVelocityMap hv f)) θ x -
    ballRatioSlope α v (acousticChartRadius 0 x) * ballSlice (ballVelocityMap hv f) θ x -
    (2 * (1 + 2 * α)) * ballSlice (ballVelocityMap hv (ballTimeField ε Ω f)) θ x -
    (1 + 2 * α) * ((1 - v (acousticChartRadius 0 x) ^ 2) *
      ballSlice (ballTimeField ε Ω (ballTimeField ε Ω f)) θ x) = _
  rw [hL, hVV, hV, hV, ballChartOperator, ballSpatialOperator]
  ring

private theorem letter_velocityMap (S : ℝ) (j : Fin 2 ⊕ Fin 3) (f : Ball) :
    joinedBallLetter S j (ballVelocityMap hv f) = ballVelocityMap hv (joinedBallLetter S j f) := by
  refine (joinedBallLetter_radial_mul S j _ _ _).trans ?_
  exact congrArg _ (joinedBallLetter_eulerField S j f)

/-- `L_b` commutes with the torus derivatives and the rotations. -/
theorem joinedBallLetter_actualOperator (α ε : ℝ) (Ω : ℝ × ℝ) (S : ℝ) (j : Fin 2 ⊕ Fin 3) (f : Ball) :
    joinedBallLetter S j (ballActualOperator hv α ε Ω f) =
      ballActualOperator hv α ε Ω (joinedBallLetter S j f) := by
  have h₁ (g : Ball) := joinedBallLetter_radial_mul S j (contDiff_ballRatio (α := α) hv.smooth
    hv.one_sub_ne) (even_ballRatio hv.odd) g
  have h₂ (g : Ball) := joinedBallLetter_radial_mul S j (contDiff_ballRatioSlope (α := α) hv.smooth
    hv.one_sub_ne) (even_ballRatioSlope hv.odd) g
  have h₃ (g : Ball) := joinedBallLetter_radial_mul S j (a := fun s => 1 - v s ^ 2)
    (contDiff_const.sub (hv.smooth.pow 2)) (fun s => by simp only [hv.odd s, neg_sq]) g
  simp only [ballActualOperator_apply, map_sub, map_add, Derivation.map_smul, h₁, h₂, h₃,
    letter_velocityMap, joinedBallLetter_eulerField, joinedBallLetter_flatLaplacian,
    joinedBallLetter_timeField]

end Operator

end NLW
