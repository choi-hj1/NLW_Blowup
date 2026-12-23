module

public import NLW.Acoustic.SeedTrialOpLocalInt
import NLW.Radial.JoinedLinearDefsOuterField
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small operators which live on the outer interval only

Sections 5.1 and 6.1. A second-order operator on the outer interval whose coefficients vanish for `κ
≤ 0.85` and for `κ > 0.94 K`, completed by zero on the ball, satisfies the conditions on a small
operator of order `m` as soon as its coefficients are symmetric and periodic and their derivatives
of order at most `m` at the other points are bounded by a number plus the derivatives of a joined
field.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

private theorem ballLocalBound_zero (m : ℕ) (η : ℝ) :
    JoinedLinearBallLocalBound m η (0 : Ball) := fun c => by
  have h (y : Cell) : smallJetSq smallCoordinates m (smallChart c (0 : Ball)) y = 0 := by
    rw [smallJetSq, map_zero, smallJet_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  simp only [h, MeasureTheory.lintegral_zero]
  exact zero_le

/-- The value of a small operator at a point where all coefficients vanish. -/
theorem smallOuter_eq_zero_of_coefficients (q : JoinedParams) {E : JoinedSmallOperator} {w : Outer}
    (hE : E.OuterForall fun e => (e : Outer → ℝ) w = 0) (F : Smooth) :
    (q.smallOuter E F : Outer → ℝ) w = 0 := by
  let ev : Smooth →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) w).comp (joinedSmoothAlgebra Outer).val
  change ev (q.smallOuter E F) = 0
  have h₂ (k n) : ev (E.outer₂ k n) = 0 := hE.1 k n
  have h₁ (k) : ev (E.outer₁ k) = 0 := hE.2.1 k
  have h₀ : ev E.outer₀ = 0 := hE.2.2
  rw [q.smallOuter_apply]
  simp only [map_add, map_sum, map_mul, h₂, h₁, h₀, zero_mul, sum_const_zero, add_zero]

/-- Section 5.1: an operator on the outer interval whose coefficients vanish for `κ ≤ 0.85` and `κ >
0.94 K` and are bounded by the derivatives of a joined field is small in the uniformly local norm of
order `m`. -/
theorem small_of_outer {q : JoinedParams} (hq : JoinedLinearOrderRange q) {m : ℕ}
    {i₀ : Option UnitSphere} {z : q.fieldSpace} {r : ℝ}
    (hr : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) {a₀ Λ : ℝ} (ha₀ : 0 ≤ a₀)
    (hΛ : 0 ≤ Λ) {E : JoinedSmallOperator} (hsymm : ∀ k n, E.outer₂ k n = E.outer₂ n k)
    (hper : E.OuterForall (· ∈ smallPeriodic)) (hball : E.BallForall (· = 0))
    (hzero : ∀ w : Outer, 1 + q.ε * w.1 ≤ 17 / 20 ∨ 94 / 100 * q.K < 1 + q.ε * w.1 →
      E.OuterForall fun e => (e : Outer → ℝ) w = 0)
    (hjet : ∀ w : Outer, ‖w.2.2‖ = 1 → 17 / 20 ≤ 1 + q.ε * w.1 → 1 + q.ε * w.1 ≤ q.K →
      E.OuterForall fun e => q.orderJet w m e ≤
        Λ * (a₀ + seedTrialOpFieldJet q m (z : Ball × Smooth).2 w)) :
    E.Small q m (25 * (Λ * (a₀ + r))) := by
  have hε := q.eps_pos
  have hK := hq.four_le_K
  have hx₀ : q.left ≤ -(3 / 20) / q.ε := div_le_div_of_nonneg_right (by linarith only [hK]) hε.le
  have hx₁ : (q.K - 1) / q.ε ≤ q.right := le_rfl
  have hout (w : Outer) (hw : w.1 ∉ Ioo (-(3 / 20) / q.ε) ((q.K - 1) / q.ε)) :
      1 + q.ε * w.1 ≤ 17 / 20 ∨ 94 / 100 * q.K < 1 + q.ε * w.1 := by
    by_contra h
    rw [not_or, not_le, not_lt] at h
    refine hw ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hε, mul_comm]
      linarith only [h.1]
    · rw [lt_div_iff₀ hε, mul_comm]
      linarith only [h.2, hK]
  have hin (w : Outer) (hw : w.1 ∈ Ioo (-(3 / 20) / q.ε) ((q.K - 1) / q.ε)) :
      17 / 20 ≤ 1 + q.ε * w.1 ∧ 1 + q.ε * w.1 ≤ q.K := by
    have h₁ := (div_lt_iff₀ hε).1 hw.1
    have h₂ := (lt_div_iff₀ hε).1 hw.2
    rw [mul_comm] at h₁ h₂
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  have hbound (e : Smooth) (h₀ : ∀ w : Outer, w.1 ∉ Ioo (-(3 / 20) / q.ε) ((q.K - 1) / q.ε) →
      (e : Outer → ℝ) w = 0) (h₁ : ∀ w : Outer, w.1 ∈ Ioo (-(3 / 20) / q.ε) ((q.K - 1) / q.ε) →
        ‖w.2.2‖ = 1 → q.orderJet w m e ≤ Λ * (a₀ + seedTrialOpFieldJet q m (z : Ball × Smooth).2 w)) :
      SmallLocalBound q.S m (25 * (Λ * (a₀ + r))) e :=
    smallLocalBound_of_seedTrialOpFieldJet hq hr ha₀ hΛ hx₀ hx₁ h₀ h₁
  exact
    { outer_symm := hsymm
      ball_symm := fun k n => (hball.1 k n).trans (hball.1 n k).symm
      outer_periodic := hper
      ball_periodic := ⟨fun k n => (hball.1 k n).symm ▸ zero_mem _, fun k => (hball.2.1 k).symm ▸ zero_mem _,
        hball.2.2.symm ▸ zero_mem _⟩
      support := ⟨fun k n w hw => (hzero w (.inl (by linarith only [hw]))).1 k n,
        fun k w hw => (hzero w (.inl (by linarith only [hw]))).2.1 k,
        fun w hw => (hzero w (.inl (by linarith only [hw]))).2.2⟩
      transition := fun f w hw _ => by
        have h₁ : 94 / 100 * q.K < 1 + q.ε * w.1 := by
          have h₂ := (div_lt_iff₀ hε).1 hw.1
          rw [mul_comm] at h₂
          linarith only [h₂, hK]
        have h₂ : q.smallBall E f = 0 := by
          rw [q.smallBall_apply]
          simp only [hball.1 _ _, hball.2.1 _, hball.2.2, zero_mul, sum_const_zero, add_zero]
        rw [smallOuter_eq_zero_of_coefficients q (hzero w (.inr h₁)), h₂, map_zero]
        rfl
      outer_bound := ⟨fun k n => hbound _ (fun w hw => (hzero w (hout w hw)).1 k n) fun w hw hy =>
          (hjet w hy (hin w hw).1 (hin w hw).2).1 k n,
        fun k => hbound _ (fun w hw => (hzero w (hout w hw)).2.1 k) fun w hw hy =>
          (hjet w hy (hin w hw).1 (hin w hw).2).2.1 k,
        hbound _ (fun w hw => (hzero w (hout w hw)).2.2) fun w hw hy =>
          (hjet w hy (hin w hw).1 (hin w hw).2).2.2⟩
      ball_bound := ⟨fun k n => (hball.1 k n).symm ▸ ballLocalBound_zero _ _,
        fun k => (hball.2.1 k).symm ▸ ballLocalBound_zero _ _,
        hball.2.2.symm ▸ ballLocalBound_zero _ _⟩ }

end NLW
