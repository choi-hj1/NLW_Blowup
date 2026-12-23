module

public import NLW.Radial.SmallProductBallPull
public import NLW.Radial.BallEllipticFrameField
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of functions of the space variable in a chart

Proposition 5.8, step 1 of the proof (local frames). The sums of the derivatives along the constant
fields of a chart are bounded by the norms of the iterated differentials at the point. In particular
the coefficients of the orthonormal frame of the ball in the hyperbolic charts have bounded
derivatives, uniformly in the center.
-/

public section

open Finset Metric Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

section Derivative

variable {g : Space → ℝ} {x : Space} {n : ℕ} {Λ : ℝ}

/-- A directional derivative costs one order. -/
theorem BallPointJetLe.fderiv_apply (hg : ContDiff ℝ ∞ g) (h : BallPointJetLe (n + 1) g x Λ)
    {v : Space} (hv : ‖v‖ ≤ 1) : BallPointJetLe n (fun y => fderiv ℝ g y v) x Λ := fun i hi => by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_clm_apply_const (c := v) hd.contDiffAt (n := i) (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (h (i + 1) (by omega))

theorem BallPointJetLe.congr {f : Space → ℝ} (h : BallPointJetLe n g x Λ)
    (hfg : f =ᶠ[nhds x] g) : BallPointJetLe n f x Λ := fun i hi => by
  rw [(hfg.iteratedFDeriv ℝ i).self_of_nhds]
  exact h i hi

end Derivative

section Functions

variable {T : Type*} [Fintype T]

/-- The derivatives of a function of the space variable along the fields of a chart are at most
`4 ^ n` times a bound of its iterated differentials. -/
theorem smallJet_spaceFunction_le (t : T → ℝ × ℝ) (n : ℕ) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {w : Space} {Λ : ℝ} (h : BallPointJetLe n φ w Λ) (θ : ℝ × ℝ) :
    smallJet (smallPoint (θ, w)) (smallBallField t) n (smallSpaceFunction φ hφ) ≤ 4 ^ n * Λ := by
  induction n generalizing φ with
  | zero =>
    have h₁ := h 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h₁
    rw [pow_zero, one_mul]
    exact h₁
  | succ n ih =>
    have hΛ := h.nonneg
    have h₀ : smallPoint (θ, w) (smallSpaceFunction φ hφ) ≤ 4 ^ n * Λ := by
      have h₁ := h 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at h₁
      exact (show |φ w| ≤ Λ from h₁).trans (le_mul_of_one_le_left hΛ (one_le_pow₀ (by norm_num)))
    have h₁ (i : T) : smallJet (smallPoint (θ, w)) (smallBallField t) n
        (smallBallField t (Sum.inl i) (smallSpaceFunction φ hφ)) = 0 := by
      change smallJet _ _ n (smallTorusField (t i) (smallSpaceFunction φ hφ)) = 0
      rw [smallTorusField_spaceFunction, smallJet_zero]
    have h₂ (l : Fin 3) : smallJet (smallPoint (θ, w)) (smallBallField t) n
        (smallBallField t (Sum.inr l) (smallSpaceFunction φ hφ)) ≤ 4 ^ n * Λ := by
      change smallJet _ _ n (smallSpaceField (smallAxis l) (smallSpaceFunction φ hφ)) ≤ _
      rw [smallSpaceField_spaceFunction]
      exact ih _ (h.fderiv_apply hφ (norm_smallAxis l).le)
    rw [smallJet, Fintype.sum_sum_type]
    simp only [h₁, sum_const_zero, zero_add]
    calc
      _ ≤ 4 ^ n * Λ + ∑ _l : Fin 3, 4 ^ n * Λ := add_le_add h₀ (sum_le_sum fun l _ => h₂ l)
      _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
        push_cast
        ring

end Functions

section Frame

/-- The coefficient of `∂_l` of the field `E_i` in the chart with center `c`. -/
@[expose] noncomputable def smallFrameCoefficient (c : Space) (i l : Fin 3) : Ball :=
  smallSpaceFunction (fun w => ⟪smallAxis l, ballFrameCoefficient i (ballFrameParameter c) w⟫)
    (contDiff_const.inner ℝ (contDiff_ballFrameCoefficient i c))

/-- Proposition 5.8, step 1 of the proof (local frames): the coefficients of the orthonormal frame
have bounded derivatives in the unit ball of the charts, uniformly in the center. -/
theorem exists_smallFrameCoefficient_le (n : ℕ) : ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ {T : Type*} [Fintype T] (t : T → ℝ × ℝ) (θ : ℝ × ℝ) (c w : Space), ‖w‖ ≤ 1 → ∀ i l,
      smallJet (smallPoint (θ, w)) (smallBallField t) n (smallFrameCoefficient c i l) ≤ Λ := by
  obtain ⟨Λ, hΛ, h⟩ := exists_ballFrameCoefficient_jets n
  have hp : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨4 ^ n * Λ, one_le_mul_of_one_le_of_one_le hp hΛ, fun {T} _ t θ c w hw i l => ?_⟩
  refine smallJet_spaceFunction_le t n _ ?_ θ
  refine ((h i c w hw).clm (contDiff_ballFrameCoefficient i c) (innerSL ℝ (smallAxis l))).mono
    le_rfl ?_
  rw [innerSL_apply_norm, norm_smallAxis, one_mul]

end Frame

end NLW
