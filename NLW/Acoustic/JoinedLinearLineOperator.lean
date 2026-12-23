module

public import NLW.Acoustic.JoinedLinearLineOuter
public import NLW.Radial.JoinedLinearDefsBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The joined operator without averages in each region

Section 5.1, (5.8), and Section 5.4, (5.37). For `τ = 0` the two parts of the partition of the small
operator combine. On the ball `κ ≥ K`, for `E` which respects the change of representation, the
first component of the joined operator is `L_b f + E f`. On the outer interval `κ ≤ K` and on the
unit sphere the second component is `L_x F + ∂_x (P₁ ∂_x F) + E F`.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The condition that a small operator respects the change of representation near the
interface. It is the field `transition` of `JoinedSmallOperator.LineSmall`. -/
@[expose] def JoinedSmallOperator.LineTransition (E : JoinedSmallOperator) (q : JoinedParams) :
    Prop :=
  ∀ (f : Ball) (z : Outer), z.1 ∈ q.innerOverlap → ‖z.2.2‖ = 1 →
    (q.smallOuter E (q.transition f) : Outer → ℝ) z =
      (q.sourceTransition (q.smallBall E f) : Outer → ℝ) z

namespace JoinedParams

variable (q : JoinedParams)

/-- For `κ ≥ K` on the ball the joined operator without averages is `L_b f + E f`, if `E` respects
the change of representation near the interface. -/
theorem lineOperator_ball {E : JoinedSmallOperator} (hE : E.LineTransition q) (P₁ : Smooth)
    (z : q.fieldSpace) {y : Cell} (hκ : q.K ≤ q.ballKappa y.2) :
    ((q.smoothOperator P₁ E 0 0 z).1 : Cell → ℝ) y =
      ((q.ballOperator (z : Ball × Smooth).1 + q.smallBall E (z : Ball × Smooth).1 : Ball) :
        Cell → ℝ) y := by
  have hK := q.K_pos
  rw [smoothOperator_fst, averagedOuter_zero, averagedBall_zero]
  change (q.ballOperator (z : Ball × Smooth).1 : Cell → ℝ) y +
      (1 - joinedShellErrorCutoff q.K (q.ballKappa y.2)) *
        (q.smallBall E (z : Ball × Smooth).1 : Cell → ℝ) y +
      joinedLinearBand (4 / 5) (8 / 5) (q.ballKappa y.2 / q.K) *
        (q.sourceFactor (q.ballOuter y.2))⁻¹ * (joinedShellErrorCutoff q.K
          (1 + q.ε * q.ballOuter y.2) *
            (q.smallOuter E (z : Ball × Smooth).2 : Outer → ℝ) (q.ballPoint y)) =
    (q.ballOperator (z : Ball × Smooth).1 : Cell → ℝ) y +
      (q.smallBall E (z : Ball × Smooth).1 : Cell → ℝ) y
  rw [q.one_add_eps_ballOuter]
  by_cases h : q.ballKappa y.2 < 13 / 10 * q.K
  · have h₁ : 9 / 10 * q.K < q.ballKappa y.2 := by linarith
    have h₂ : q.ballKappa y.2 < 3 / 2 * q.K := by linarith
    have hy₀ := q.ne_zero_of_ballKappa (h₂.trans (by linarith))
    have ho := q.ballOuter_mem_overlap h₁ h₂
    have hband : joinedLinearBand (4 / 5) (8 / 5) (q.ballKappa y.2 / q.K) = 1 := by
      refine joinedLinearBand_eq_one ?_ ?_
      · rw [le_div_iff₀ hK]
        linarith
      · rw [div_le_iff₀ hK]
        linarith
    have hin : (q.ballPoint y).1 ∈ q.innerOverlap := by
      change q.ballOuter y.2 ∈ Ioo ((19 / 20 * q.K - 1) / q.ε) ((7 / 5 * q.K - 1) / q.ε)
      have h₃ := q.one_add_eps_ballOuter y.2
      rw [Set.mem_Ioo, div_lt_iff₀ q.eps_pos, lt_div_iff₀ q.eps_pos]
      constructor <;> linarith
    have hF := (q.smallOuter_congr E (q.fieldSpace_eventuallyEq z (w := q.ballPoint y) ho)).eq_of_nhds
    have hs : (q.smallOuter E (z : Ball × Smooth).2 : Outer → ℝ) (q.ballPoint y) =
        q.sourceFactor (q.ballOuter y.2) * (q.smallBall E (z : Ball × Smooth).1 : Cell → ℝ) y := by
      rw [hF, hE _ _ hin (q.norm_ballPoint hy₀)]
      change _ * (q.smallBall E (z : Ball × Smooth).1 : Cell → ℝ) (q.outerPoint (q.ballPoint y)) = _
      rw [q.outerPoint_ballPoint h₁ h₂]
      rfl
    have hsf := (q.sourceFactor_pos (q.ballOuter y.2)).ne'
    rw [hs, hband]
    field_simp
    ring
  · rw [joinedShellErrorCutoff_eq_zero hK (by linarith)]
    ring

/-- For `κ ≤ K` on the outer interval and on the unit sphere the joined operator without averages is
`L_x F + ∂_x (P₁ ∂_x F) + E F`. -/
theorem lineOperator_outer (E : JoinedSmallOperator) (P₁ : Smooth) (z : q.fieldSpace) {w : Outer}
    (hx : w.1 ≤ q.right) (hy : ‖w.2.2‖ = 1) : ((q.smoothOperator P₁ E 0 0 z).2 : Outer → ℝ) w =
      (((q.calculus P₁ 0).L (z : Ball × Smooth).2 +
        joinedSmoothRadial (P₁ * joinedSmoothRadial (z : Ball × Smooth).2) +
          q.smallOuter E (z : Ball × Smooth).2 : Smooth) : Outer → ℝ) w := by
  have hκ : 1 + q.ε * w.1 ≤ q.K := by
    have h₁ := mul_le_mul_of_nonneg_left hx q.eps_pos.le
    rw [right, mul_div_cancel₀ _ q.eps_pos.ne'] at h₁
    linarith
  have h₀ : (q.sourceTransition (q.averagedBall E 0 (z : Ball × Smooth).1) : Outer → ℝ) w = 0 := by
    have h₁ : q.ballKappa (q.outerPoint w).2 ≤ 11 / 10 * q.K := by
      change q.ballKappa (q.radius w.1 • w.2.2) ≤ _
      rw [q.ballKappa_radius_smul w.1 hy]
      linarith [q.kappa_le_K hx, q.K_pos]
    rw [averagedBall_zero]
    change q.sourceFactor w.1 * ((q.ballOuterCutoff : Cell → ℝ) (q.outerPoint w) * _) = 0
    rw [q.ballOuterCutoff_eq_zero h₁, zero_mul, mul_zero]
  have h₁ : (q.calculus P₁ 0).T 0 (z : Ball × Smooth).2 =
      joinedSmoothRadial (P₁ * joinedSmoothRadial (z : Ball × Smooth).2) := by
    have h (u : Smooth) : joinedLinearOuterAverage q.S 0 u = u :=
      congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T u) (joinedLinearOuterAverage_zero q.S)
    change joinedSmoothRadial (joinedLinearOuterAverage q.S 0 (P₁ * joinedLinearOuterAverage q.S 0
      (joinedSmoothRadial (z : Ball × Smooth).2))) + 0 • _ = _
    rw [h, h, zero_smul, add_zero]
  rw [smoothOperator_snd, averagedOuter_zero, h₁]
  change _ + joinedShellErrorCutoff q.K (1 + q.ε * w.1) * _ + _ = _
  rw [h₀, joinedShellErrorCutoff_eq_one q.K_pos (by linarith [q.K_pos]), one_mul, add_zero]
  rfl

end JoinedParams

end NLW
