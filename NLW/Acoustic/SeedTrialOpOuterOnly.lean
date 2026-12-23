module

public import NLW.Acoustic.SeedTrialOpAction
public import NLW.Acoustic.SeedTrialOpOuterSmall
import NLW.Acoustic.JoinedLinearSeedOperator
import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Operators which live on the outer interval only

Sections 5.1 and 6.1. An operator with zero coefficients on the ball, whose coefficients on the
outer interval vanish for `κ ≤ 0.85` and for `κ > 0.94 K`, is bounded in the norms of Proposition
5.3 by the derivatives of its coefficients at the points of the unit sphere with `0.85 ≤ κ ≤ K`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The algebraic conditions on an operator on the outer interval: symmetry, period one in the angles, no part on
the ball, and coefficients which vanish for `κ ≤ 0.85` and `κ > 0.94 K`. -/
structure SeedTrialOpOuterOnly (q : JoinedParams) (E : JoinedSmallOperator) : Prop where
  symm : ∀ k n, E.outer₂ k n = E.outer₂ n k
  periodic : E.OuterForall (· ∈ smallPeriodic)
  ball : E.BallForall (· = 0)
  zero : ∀ w : Outer, 1 + q.ε * w.1 ≤ 17 / 20 ∨ 94 / 100 * q.K < 1 + q.ε * w.1 →
    E.OuterForall fun e => (e : Outer → ℝ) w = 0

namespace SeedTrialOpOuterOnly

variable {q : JoinedParams} {E D : JoinedSmallOperator}

/-- The difference of two such operators. -/
theorem sub (h : SeedTrialOpOuterOnly q E) (h' : SeedTrialOpOuterOnly q D) :
    SeedTrialOpOuterOnly q (E + (-1 : ℝ) • D) := by
  have hp {e e' : Smooth} (he : e ∈ smallPeriodic) (he' : e' ∈ smallPeriodic) :
      e + (-1 : ℝ) • e' ∈ smallPeriodic := add_mem he (Subalgebra.smul_mem _ he' _)
  have hb {e e' : Ball} (he : e = 0) (he' : e' = 0) : e + (-1 : ℝ) • e' = 0 := by
    rw [he, he', smul_zero, add_zero]
  have hz {e e' : Smooth} {y : Outer} (he : (e : Outer → ℝ) y = 0) (he' : (e' : Outer → ℝ) y = 0) :
      ((e + (-1 : ℝ) • e' : Smooth) : Outer → ℝ) y = 0 := by
    change (e : Outer → ℝ) y + (-1 : ℝ) * (e' : Outer → ℝ) y = 0
    rw [he, he', mul_zero, add_zero]
  exact ⟨fun k n => congrArg₂ (fun u v => u + (-1 : ℝ) • v) (h.symm k n) (h'.symm k n),
    ⟨fun k n => hp (h.periodic.1 k n) (h'.periodic.1 k n), fun k => hp (h.periodic.2.1 k) (h'.periodic.2.1 k),
      hp h.periodic.2.2 h'.periodic.2.2⟩,
    ⟨fun k n => hb (h.ball.1 k n) (h'.ball.1 k n), fun k => hb (h.ball.2.1 k) (h'.ball.2.1 k),
      hb h.ball.2.2 h'.ball.2.2⟩,
    fun w hw => ⟨fun k n => hz ((h.zero w hw).1 k n) ((h'.zero w hw).1 k n),
      fun k => hz ((h.zero w hw).2.1 k) ((h'.zero w hw).2.1 k), hz (h.zero w hw).2.2 (h'.zero w hw).2.2⟩⟩

/-- Section 5.1: the operator is small in the uniformly local norm of order `m` if the derivatives
of its coefficients at a point are bounded by a constant plus those of a joined field.
-/
theorem small (h : SeedTrialOpOuterOnly q E) (hq : JoinedLinearOrderRange q) (h4 : 4 ≤ q.ε⁻¹) {m : ℕ}
    {i₀ : Option UnitSphere} {z : q.fieldSpace} {r : ℝ}
    (hr : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) (hr₀ : 0 ≤ r) {a₀ : ℝ}
    (ha₀ : 0 ≤ a₀) {c : ℕ} (hjet : ∀ w : Outer, ‖w.2.2‖ = 1 → 17 / 20 ≤ 1 + q.ε * w.1 → 1 + q.ε * w.1 ≤ q.K →
      E.OuterForall fun e => q.orderJet w m e ≤
        q.ε⁻¹ ^ c * (a₀ + seedTrialOpFieldJet q m (z : Ball × Smooth).2 w)) :
    E.Small q m (q.ε⁻¹ ^ (c + 3) * (a₀ + r)) := by
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  refine (small_of_outer hq hr ha₀ (pow_nonneg h0 c) h.symm h.periodic h.ball h.zero hjet).of_le
    (by positivity) ?_
  have h₅ : (25 : ℝ) ≤ q.ε⁻¹ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) h4 3
    linarith only [this]
  calc 25 * (q.ε⁻¹ ^ c * (a₀ + r)) ≤ q.ε⁻¹ ^ 3 * (q.ε⁻¹ ^ c * (a₀ + r)) :=
        mul_le_mul_of_nonneg_right h₅ (by positivity)
    _ = _ := by ring

/-- The derivatives of the coefficients at all points of the outer interval. -/
private theorem outer_le (h : SeedTrialOpOuterOnly q E) {k : ℕ} {φ : Outer → ℝ} (hφ : ∀ w, 0 ≤ φ w)
    (hjet : ∀ w : Outer, ‖w.2.2‖ = 1 → 17 / 20 ≤ 1 + q.ε * w.1 → 1 + q.ε * w.1 ≤ q.K →
      E.OuterForall fun e => q.orderJet w k e ≤ φ w) (w : Outer) (hw : w.1 ≤ q.right) (hy : ‖w.2.2‖ = 1) :
    E.OuterForall fun e => q.orderJet w k e ≤ φ w := by
  have hright : 1 + q.ε * w.1 ≤ q.K := by
    have h₁ : q.ε * q.right = q.K - 1 := mul_div_cancel₀ _ q.eps_pos.ne'
    linarith [mul_le_mul_of_nonneg_left hw q.eps_pos.le]
  rcases le_or_gt (17 / 20) (1 + q.ε * w.1) with hκ | hκ
  · exact hjet w hy hκ hright
  · have hc : Continuous fun v : Outer => 1 + q.ε * v.1 := by fun_prop
    have hnear : ∀ᶠ v in 𝓝 w, 1 + q.ε * v.1 < 17 / 20 := hc.continuousAt.eventually (gt_mem_nhds hκ)
    have hz {e : Smooth} (he : ∀ v : Outer, 1 + q.ε * v.1 < 17 / 20 → (e : Outer → ℝ) v = 0) :
        q.orderJet w k e ≤ φ w := by
      refine le_trans ?_ (hφ w)
      refine ((joinedLinearJet_congr (g := (0 : Smooth)) _ k ?_).trans (smallJet_zero _ _ _)).le
      filter_upwards [hnear] with v hv
      exact he v hv
    exact ⟨fun i l => hz fun v hv => (h.zero v (.inl hv.le)).1 i l, fun i => hz fun v hv =>
      (h.zero v (.inl hv.le)).2.1 i, hz fun v hv => (h.zero v (.inl hv.le)).2.2⟩

/-- Bounded coefficients. -/
theorem coeffSup (h : SeedTrialOpOuterOnly q E) {k : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hjet : ∀ w : Outer, ‖w.2.2‖ = 1 → 17 / 20 ≤ 1 + q.ε * w.1 → 1 + q.ε * w.1 ≤ q.K →
      E.OuterForall fun e => q.orderJet w k e ≤ Λ) : SeedTrialOpCoeffSup q k E Λ := by
  refine ⟨fun w _ hw hy => ?_, fun y _ => ?_⟩
  · rw [mul_one]
    exact h.outer_le (φ := fun _ => Λ) (fun _ => hΛ) hjet w hw hy
  · rw [mul_one]
    have hz {e : Ball} (he : e = 0) : smallJet (joinedLinearPoint y) joinedLinearBallLetter k e ≤ Λ := by
      rw [he, smallJet_zero]
      exact hΛ
    exact ⟨fun i l => hz (h.ball.1 i l), fun i => hz (h.ball.2.1 i), hz h.ball.2.2⟩

/-- Coefficients which are bounded by the derivatives of a pair of functions. -/
theorem coeffField (h : SeedTrialOpOuterOnly q E) {k : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) {F : Ball × Smooth}
    (hjet : ∀ w : Outer, ‖w.2.2‖ = 1 → 17 / 20 ≤ 1 + q.ε * w.1 → 1 + q.ε * w.1 ≤ q.K →
      E.OuterForall fun e => q.orderJet w k e ≤ Λ * seedTrialOpFieldJet q k F.2 w) :
    SeedTrialOpCoeffField q k E Λ F := by
  refine ⟨fun w _ hw hy => h.outer_le (fun w => mul_nonneg hΛ (seedTrialOpFieldJet_nonneg q k F.2 w)) hjet w hw hy,
    fun y _ => ?_⟩
  have hz {e : Ball} (he : e = 0) : smallJet (joinedLinearPoint y) joinedLinearBallLetter k e ≤
      Λ * smallCenterFrameJet smallCoordinates q.Ω k F.1 y := by
    rw [he, smallJet_zero]
    exact mul_nonneg hΛ (smallCenterFrameJet_nonneg _ _ _ _ _)
  exact ⟨fun i l => hz (h.ball.1 i l), fun i => hz (h.ball.2.1 i), hz h.ball.2.2⟩

end SeedTrialOpOuterOnly

end NLW
