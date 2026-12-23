module

public import NLW.Radial.BallEllipticNorm

import all NLW.Radial.BallEllipticFrameField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first-order quantities of the ball in the frame

Section 5.5 and (5.20). The square of the hyperbolic gradient in the coordinates `x = sinh ξ ω` is
`∑ (E_i g)² = |∂ g|² + (x · ∂ g)²`. The square integral of `f, ∇ f, D f` which starts the elliptic
estimate is bounded by the square integrals of `f`, `E_i f` and `D f`, with a numerical constant.
-/

public section

open Finset MeasureTheory
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The square of the hyperbolic gradient in the coordinates `x = sinh ξ ω`. -/
theorem sum_ballFrameDerivative_sq (g : Space → ℝ) (x : Space) :
    ∑ i, ballFrameDerivative i g x ^ 2 =
      ∑ i, fderiv ℝ g x (ballFrame i) ^ 2 + fderiv ℝ g x x ^ 2 := by
  have hT := frameTime_pos x
  have hx : fderiv ℝ g x x = ∑ i, x i * fderiv ℝ g x (ballFrame i) := by
    have h : x = ∑ i, x i • ballFrame i := ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x).symm
    refine (congrArg (fderiv ℝ g x) h).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (fderiv ℝ g x).map_smul _ _
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = joinedHyperboloidTime x ^ 2 - 1 := by
    rw [frameTime_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  simp only [ballFrameDerivative, Fin.sum_univ_three] at hx ⊢
  set X := fderiv ℝ g x x
  set T := joinedHyperboloidTime x
  have hT₁ : 1 + T ≠ 0 := by positivity
  field_simp
  linear_combination (X ^ 2) * hn - 2 * (1 + T) * X * hx

/-- The square integral of `f`, `∇ f` and `D f` in terms of the frame. -/
theorem exists_ballEnergyIntegral_le : ∃ C ≥ (1 : ℝ), ∀ {σ : Measure (ℝ × ℝ)} {w : Space → ℝ},
    Measurable w → ∀ (R : ℝ) (D : Derivation ℝ Ball Ball) (f : Ball),
      ballEnergyIntegral σ w R D f ≤ ENNReal.ofReal C * (ballJetIntegral σ w R 0 f +
        ∑ i, ballJetIntegral σ w R 0 (joinedLinearFrame i f) + ballJetIntegral σ w R 0 (D f)) := by
  obtain ⟨C, hC, h⟩ := exists_ballMixedIntegral_le Empty 1
  refine ⟨C, hC, fun {σ w} hw R D f => ?_⟩
  have h₁ := h (σ := σ) hw R (fun a : Empty => a.elim) f
  have h₂ : ballJetIntegral σ w R 1 f ≤ ballMixedIntegral σ w R (fun a : Empty => a.elim) 1 0 f := by
    have h₃ := Finset.single_le_sum (f := fun k => ballWordSum (ballTorusLetter fun a : Empty => a.elim)
      (ballJetIntegral σ w R (1 - k + 0)) k f) (fun _ _ => zero_le) (mem_range.mpr (Nat.zero_lt_succ 1))
    rwa [ballWordSum_zero] at h₃
  have h₄ : ballFrameIntegral σ w R (fun a : Empty => a.elim) 1 f = ballJetIntegral σ w R 0 f +
      ∑ i, ballJetIntegral σ w R 0 (joinedLinearFrame i f) := by
    rw [ballFrameIntegral, Finset.sum_range_succ, Finset.sum_range_one, ballWordSum_zero,
      ballWordSum_succ, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ballWordSum_zero _ _ _)
  rw [h₄] at h₁
  rw [mul_add]
  exact add_le_add (h₂.trans h₁) (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hC))

/-- The tangential words of the first-order quantities in terms of the frame. -/
theorem exists_ballTangentialIntegral_le : ∃ C ≥ (1 : ℝ), ∀ {σ : Measure (ℝ × ℝ)} {w : Space → ℝ},
    Measurable w → ∀ (R : ℝ) (D : Derivation ℝ Ball Ball) {J : Type*} [Fintype J]
      (Y : J → Derivation ℝ Ball Ball) (m : ℕ) (f : Ball),
      ballTangentialIntegral σ w R D Y m f ≤ ENNReal.ofReal C * ∑ k ∈ range (m + 1),
        ballWordSum Y (fun u => ballJetIntegral σ w R 0 u +
          ∑ i, ballJetIntegral σ w R 0 (joinedLinearFrame i u) + ballJetIntegral σ w R 0 (D u)) k f := by
  obtain ⟨C, hC, h⟩ := exists_ballEnergyIntegral_le
  refine ⟨C, hC, fun {σ w} hw R D {J} _ Y m f => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← ballWordSum_const_mul]
  exact ballWordSum_mono Y (fun u => h hw R D u) k f

end NLW
