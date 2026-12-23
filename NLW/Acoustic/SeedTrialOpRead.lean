module

public import NLW.Radial.JoinedLinearDefsScale
public import NLW.Radial.JoinedLinearDefsWave
import NLW.Radial.JoinedLinearDefsBound
import NLW.Radial.JoinedLinearDefsPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The small operator in the two representations

Section 5.4, (5.37). At width zero the source of the small operator applied to a smooth joined field
is, for `x ≤ x_c`, the outer part of the operator applied to the outer function, and, for `κ ≥ K`,
the part of the operator on the ball applied to the function on the ball. The partition of unity of
the definition and the change of representation do not appear.
-/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

variable (q : JoinedParams) (E : JoinedSmallOperator)

private theorem largeOperator_zero (F : Smooth) : q.largeOperator 0 0 0 F = 0 := by
  rw [JoinedParams.largeOperator, LinearMap.mulLeft_zero_eq_zero, LinearMap.zero_comp, LinearMap.comp_zero,
    LinearMap.comp_zero, zero_smul, add_zero, LinearMap.zero_apply]

/-- The values of the outer source in terms of the cutoffs. -/
private theorem outer_value (H : Smooth) (g : Ball) (v : Outer) :
    ((q.innerCutoff * H + q.sourceTransition (q.ballOuterCutoff * g) : Smooth) : Outer → ℝ) v =
      joinedShellErrorCutoff q.K (1 + q.ε * v.1) * (H : Outer → ℝ) v + q.sourceFactor v.1 *
        ((q.ballOuterCutoff : Cell → ℝ) (v.2.1 + q.phase v.1 • q.Ω, q.radius v.1 • v.2.2) *
          (g : Cell → ℝ) (v.2.1 + q.phase v.1 • q.Ω, q.radius v.1 • v.2.2)) := rfl

private theorem coefficientPart_zero_snd (u : Ball × Smooth) : (q.coefficientPart 0 E 0 0 u).2 =
    q.innerCutoff * q.smallOuter E u.2 + q.sourceTransition (q.ballOuterCutoff * q.smallBall E u.1) := by
  rw [q.coefficientPart_snd, largeOperator_zero, zero_add, q.averagedOuter_zero, q.averagedBall_zero]

/-- At a point with `κ < 1.1 K` in both representations the cutoffs do not appear. -/
private theorem outer_apply (u : Ball × Smooth) {v : Outer} (h₁ : 1 + q.ε * v.1 ≤ 11 / 10 * q.K)
    (h₂ : q.ballKappa (q.radius v.1 • v.2.2) ≤ 11 / 10 * q.K) :
    ((q.coefficientPart 0 E 0 0 u).2 : Outer → ℝ) v = (q.smallOuter E u.2 : Outer → ℝ) v := by
  have h₃ : (q.ballOuterCutoff : Cell → ℝ) (v.2.1 + q.phase v.1 • q.Ω, q.radius v.1 • v.2.2) = 0 :=
    q.ballOuterCutoff_eq_zero h₂
  rw [coefficientPart_zero_snd, outer_value, h₃, joinedShellErrorCutoff_eq_one q.K_pos (by linarith), zero_mul,
    mul_zero, add_zero, one_mul]

private theorem continuous_kappa : Continuous fun v : Outer => q.ballKappa (q.radius v.1 • v.2.2) := by
  have h₁ : Continuous fun v : Outer => q.radius v.1 := q.contDiff_radius.continuous.comp continuous_fst
  have h₂ : Continuous fun v : Outer => q.radius v.1 • v.2.2 := h₁.smul (continuous_snd.comp continuous_snd)
  exact q.continuous_ballKappa.comp h₂

private theorem eventually_kappa {w : Outer} (hw : w.1 ≤ q.right) (hy : ‖w.2.2‖ = 1) : ∀ᶠ v : Outer in 𝓝 w,
    1 + q.ε * v.1 ≤ 11 / 10 * q.K ∧ q.ballKappa (q.radius v.1 • v.2.2) ≤ 11 / 10 * q.K := by
  have hK := q.K_pos
  have h₁ : 1 + q.ε * w.1 < 11 / 10 * q.K := by
    have h := mul_le_mul_of_nonneg_left hw q.eps_pos.le
    rw [JoinedParams.right, mul_div_cancel₀ _ q.eps_pos.ne'] at h
    linarith
  have h₂ : q.ballKappa (q.radius w.1 • w.2.2) < 11 / 10 * q.K := by
    rw [q.ballKappa_radius_smul w.1 hy]
    linarith [q.kappa_le_K hw]
  have hc : Continuous fun v : Outer => 1 + q.ε * v.1 := by fun_prop
  exact ((hc.tendsto w).eventually_le_const h₁).and (((continuous_kappa q).tendsto w).eventually_le_const h₂)

/-- For `x ≤ x_c` the outer source is the outer part of the operator applied to the outer function. -/
theorem seedTrialOpRead_outer (u : Ball × Smooth) {w : Outer} (hw : w.1 ≤ q.right) (hy : ‖w.2.2‖ = 1) :
    ((q.coefficientPart 0 E 0 0 u).2 : Outer → ℝ) =ᶠ[𝓝 w] (q.smallOuter E u.2 : Outer → ℝ) :=
  (eventually_kappa q hw hy).mono fun _ h => outer_apply q E u h.1 h.2

/-- The values of the source on the ball in terms of the cutoffs. -/
private theorem ball_value (g : Ball) (H : Smooth) (y : Cell) :
    ((q.ballOuterCutoff * g + q.sourceToBall (q.innerCutoff * H) : Ball) : Cell → ℝ) y =
      (1 - joinedShellErrorCutoff q.K (q.ballKappa y.2)) * (g : Cell → ℝ) y +
        joinedLinearBand (4 / 5) (8 / 5) (q.ballKappa y.2 / q.K) * (q.sourceFactor (q.ballOuter y.2))⁻¹ *
          (joinedShellErrorCutoff q.K (1 + q.ε * q.ballOuter y.2) * (H : Outer → ℝ) (q.ballPoint y)) := rfl

private theorem coefficientPart_zero_fst (u : Ball × Smooth) : (q.coefficientPart 0 E 0 0 u).1 =
    q.ballOuterCutoff * q.smallBall E u.1 + q.sourceToBall (q.innerCutoff * q.smallOuter E u.2) := by
  rw [q.coefficientPart_fst, q.averagedOuter_zero, q.averagedBall_zero]

/-- For `κ > 0.95 K` the source on the ball is the part of the operator on the ball applied to the function
on the ball. -/
theorem seedTrialOpRead_ball (u : q.fieldSpace)
    (hE : ∀ (f : Ball) (z : Outer), z.1 ∈ q.innerOverlap → ‖z.2.2‖ = 1 →
      (q.smallOuter E (q.transition f) : Outer → ℝ) z =
        (q.sourceTransition (q.smallBall E f) : Outer → ℝ) z)
    {y : Cell} (hy : 19 / 20 * q.K < q.ballKappa y.2) :
    ((q.coefficientPart 0 E 0 0 (u : Ball × Smooth)).1 : Cell → ℝ) y =
      (q.smallBall E (u : Ball × Smooth).1 : Cell → ℝ) y := by
  have hK := q.K_pos
  set f := (u : Ball × Smooth).1 with hf
  set F := (u : Ball × Smooth).2 with hF
  have hκ := q.one_add_eps_ballOuter y.2
  rw [coefficientPart_zero_fst, ball_value, ← hf, ← hF, hκ]
  by_cases h : q.ballKappa y.2 < 7 / 5 * q.K
  · have hy₀ : y.2 ≠ 0 := q.ne_zero_of_ballKappa (h.trans (by linarith))
    have hn := q.norm_ballPoint hy₀
    have hin : (q.ballPoint y).1 ∈ q.innerOverlap := by
      change q.ballOuter y.2 ∈ q.innerOverlap
      rw [JoinedParams.innerOverlap, JoinedParams.ballOuter]
      exact ⟨div_lt_div_of_pos_right (by linarith) q.eps_pos,
        div_lt_div_of_pos_right (by linarith) q.eps_pos⟩
    have h₁ : (q.smallOuter E F : Outer → ℝ) (q.ballPoint y) =
        q.sourceFactor (q.ballOuter y.2) * (q.smallBall E f : Cell → ℝ) y := by
      have h₂ := (q.smallOuter_congr E
        (q.fieldSpace_eventuallyEq u (q.innerOverlap_subset hin))).self_of_nhds
      have h₃ := q.outerPoint_ballPoint (y := y) (by linarith) (by linarith)
      rw [h₂, hE f _ hin hn, q.sourceTransition_apply]
      exact congrArg (fun y' => q.sourceFactor (q.ballOuter y.2) * (q.smallBall E f : Cell → ℝ) y') h₃
    have hb : joinedLinearBand (4 / 5) (8 / 5) (q.ballKappa y.2 / q.K) = 1 := by
      refine joinedLinearBand_eq_one ?_ ?_
      · rw [le_div_iff₀ hK]
        linarith
      · rw [div_le_iff₀ hK]
        linarith
    have hs := (q.sourceFactor_pos (q.ballOuter y.2)).ne'
    rw [h₁, hb]
    field_simp
    ring
  · rw [joinedShellErrorCutoff_eq_zero hK (by linarith), zero_mul, mul_zero, add_zero, sub_zero, one_mul]

end NLW
