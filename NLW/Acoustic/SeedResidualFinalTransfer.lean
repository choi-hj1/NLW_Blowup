module

public import NLW.Acoustic.SeedTrialOpTotal
public import NLW.Acoustic.JoinedLinearLineOperator
public import NLW.Acoustic.JoinedLinearShiftedRead
import all NLW.Radial.JoinedLinearDefsScale
import NLW.Acoustic.SeedTrialOpTransferOperator
import NLW.Acoustic.SeedTrialOpOuterSmall
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.JoinedLinearDefsOuterField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two formulas of the seed operator near the interface

Section 5.1, (5.2) and (5.8), and Section 6.5. An operator which is given on the ball, with
coefficients which vanish for `κ ≤ 0.9 K`, has an outer representation. For `0.85 < κ < K` this
representation, applied to the outer function of a smooth joined field, is the operator on the ball
applied to the function on the ball, times the factor `d_b ε² / (4 κ)` between the two
representations of a source.

An operator which lives on the outer interval and vanishes for `κ > 0.94 K` satisfies the condition
`JoinedSmallOperator.LineTransition`. So the outer formula and the ball formula of a sum of such
operators agree in the overlap `0.95 K < κ < 1.4 K` for every smooth field.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Slow" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow

variable {q : JoinedParams}

/-- In the overlap the two changes of variables and the two source factors agree. -/
theorem seedResidual_readPoint_eq {y : Slow} (h₁ : 9 / 10 * q.K < q.ballKappa y.2)
    (h₂ : q.ballKappa y.2 < 3 / 2 * q.K) :
    q.readPoint y = q.ballPoint y ∧ q.sourceFactorAt y.2 = q.sourceFactor (q.ballOuter y.2) := by
  have hK := q.K_pos
  have hx := q.xi_ballOuter (Y := y.2) (by linarith only [h₁, hK]) (by linarith only [h₂, hK])
  have hk : q.kappa (q.ballOuter y.2) = q.ballKappa y.2 := by
    rw [q.kappa_eq (by rw [q.one_add_eps_ballOuter]; linarith only [h₁, hK])
      (by rw [q.one_add_eps_ballOuter]; linarith only [h₂, hK]), q.one_add_eps_ballOuter]
  constructor
  · change (q.ballOuter y.2, y.1 - q.phaseAt (hyperbolicRadius y.2) • q.Ω, _) =
      (q.ballOuter y.2, y.1 - q.phaseAt (q.xi (q.ballOuter y.2)) • q.Ω, _)
    rw [hx]
  · change q.amplitudeAt (hyperbolicRadius y.2) * (q.ε ^ 2 / (4 * q.ballKappa y.2)) =
      q.amplitudeAt (q.xi (q.ballOuter y.2)) * (q.ε ^ 2 / (4 * q.kappa (q.ballOuter y.2)))
    rw [hx, hk]

/-- The value of the outer representation of a source at the outer variables of a point in the
overlap. -/
theorem seedResidual_sourceTransition_readPoint {y : Slow} (h₁ : 9 / 10 * q.K < q.ballKappa y.2)
    (h₂ : q.ballKappa y.2 < 3 / 2 * q.K) (f : Ball) :
    (q.sourceTransition f : Outer → ℝ) (q.readPoint y) = q.sourceFactorAt y.2 *
        (f : Slow → ℝ) y := by
  obtain ⟨hpt, hsf⟩ := seedResidual_readPoint_eq h₁ h₂
  change q.sourceFactor (q.readPoint y).1 * (f : Slow → ℝ) (q.outerPoint (q.readPoint y)) = _
  rw [hpt, q.outerPoint_ballPoint h₁ h₂, hsf]
  rfl

section Joined

variable {b₂ : Option (Fin 3) → Option (Fin 3) → Ball} {b₁ : Option (Fin 3) → Ball} {b₀ : Ball}

/-- The operator on the ball vanishes at a point at which its coefficients vanish. -/
theorem seedResidual_smallBall_eq_zero {y : Slow} (h₂ : ∀ k l, (b₂ k l : Slow → ℝ) y = 0)
    (h₁ : ∀ k, (b₁ k : Slow → ℝ) y = 0) (h₀ : (b₀ : Slow → ℝ) y = 0) (f : Ball) :
    (q.smallBall (seedTrialOpJoined q b₂ b₁ b₀) f : Slow → ℝ) y = 0 := by
  let ev : Ball →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Slow => ℝ) y).comp (joinedSmoothAlgebra Slow).val
  have e₂ (k l) : ev (b₂ k l) = 0 := h₂ k l
  have e₁ (k) : ev (b₁ k) = 0 := h₁ k
  have e₀ : ev b₀ = 0 := h₀
  rw [q.smallBall_apply]
  change ev (∑ k, ∑ n, b₂ k n * _ + ∑ k, b₁ k * _ + b₀ * _) = 0
  simp only [map_add, map_sum, map_mul, e₂, e₁, e₀, zero_mul, sum_const_zero, add_zero]

/-- The outer representation of an operator on the ball whose coefficients vanish for
`κ ≤ 0.9 K`, applied to a smooth joined field, at a point with `κ < K` off the axis. -/
theorem seedResidual_joined_outer
    (hb : ∀ y : Slow, q.ballKappa y.2 ≤ 9 / 10 * q.K → (∀ k l, (b₂ k l : Slow → ℝ) y = 0) ∧
      (∀ k, (b₁ k : Slow → ℝ) y = 0) ∧ (b₀ : Slow → ℝ) y = 0)
    (u : q.fieldSpace) {y : Slow} (hy : y.2 ≠ 0) (h : q.ballKappa y.2 < q.K) :
    (q.smallOuter (seedTrialOpJoined q b₂ b₁ b₀) (u : Ball × Smooth).2 : Outer →
        ℝ) (q.readPoint y) =
      q.sourceFactorAt y.2 *
        (q.smallBall (seedTrialOpJoined q b₂ b₁ b₀) (u : Ball × Smooth).1 : Slow → ℝ) y := by
  have hK := q.K_pos
  set w := q.readPoint y with hw
  have hn : ‖w.2.2‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy
  have hκ : 1 + q.ε * w.1 = q.ballKappa y.2 := q.one_add_eps_ballOuter y.2
  rcases le_or_gt (q.ballKappa y.2) (9 / 10 * q.K) with h₁ | h₁
  · -- all coefficients vanish
    obtain ⟨z₂, z₁, z₀⟩ := hb y h₁
    rw [seedResidual_smallBall_eq_zero z₂ z₁ z₀, mul_zero]
    refine smallOuter_eq_zero_of_coefficients q ?_ _
    by_cases hc : w.1 ∈ q.clampInterval
    · have hk : q.ballKappa (q.outerPoint w).2 = q.ballKappa y.2 := by
        change q.ballKappa (q.radius w.1 • w.2.2) = _
        rw [q.ballKappa_radius_smul w.1 hn]
        rw [q.mem_clampInterval] at hc
        rw [q.kappa_eq hc.1.le hc.2.le, hκ]
      obtain ⟨p₂, p₁, p₀⟩ := hb (q.outerPoint w) (by rw [hk]; exact h₁)
      let ev : Smooth →ₐ[ℝ] ℝ :=
        (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) w).comp (joinedSmoothAlgebra Outer).val
      have e₂ (k l) : ev (seedTrialOpPull q (b₂ k l)) = 0 := p₂ k l
      have e₁ (k) : ev (seedTrialOpPull q (b₁ k)) = 0 := p₁ k
      have e₀ : ev (seedTrialOpPull q b₀) = 0 := p₀
      refine ⟨fun n p => ?_, fun p => ?_, ?_⟩
      · change ev (seedTrialOpTransferC₂ q _ n p) = 0
        simp only [seedTrialOpTransferC₂, map_mul, map_sum, e₂, zero_mul, sum_const_zero, mul_zero]
      · change ev (seedTrialOpTransferC₁ q _ _ p) = 0
        simp only [seedTrialOpTransferC₁, map_mul, map_add, map_sum, e₂, e₁, zero_mul,
            sum_const_zero,
          add_zero, mul_zero]
      · change ev (seedTrialOpTransferC₀ q _ _ _) = 0
        simp only [seedTrialOpTransferC₀, map_mul, map_add, map_sum, e₂, e₁, e₀, zero_mul,
          sum_const_zero, add_zero, mul_zero]
    · have h₃ := seedTrialOpJoined_eq_zero (q := q) (b₂ := b₂) (b₁ := b₁) (b₀ := b₀)
      exact ⟨fun n p => h₃.1 n p w hc, fun p => h₃.2.1 p w hc, h₃.2.2 w hc⟩
  · -- the change of representation
    have h₃ : q.ballKappa y.2 < 3 / 2 * q.K := by linarith only [h, hK]
    have hov : w.1 ∈ q.overlap := q.mem_overlap.2 (by rw [hκ]; exact ⟨h₁, h₃⟩)
    have hcut : (seedTrialOpTransferCut q : Outer → ℝ) w = 1 := by
      refine joinedLinearBand_eq_one ?_ ?_
      · rw [le_div_iff₀ hK, hκ]
        linarith only [h₁]
      · rw [div_le_iff₀ hK, hκ]
        linarith only [h, hK]
    rw [(q.smallOuter_congr _ (q.fieldSpace_eventuallyEq u hov)).self_of_nhds,
      smallOuter_eq_seedTrialOpApply]
    refine (seedTrialOpTransfer_apply b₂ b₁ b₀ (u : Ball × Smooth).1
      (q.overlap_subset_clampInterval hov) hn).trans ?_
    rw [hcut, one_mul, seedResidual_sourceTransition_readPoint h₁ h₃, smallBall_eq_seedTrialOpApply]
    rfl

end Joined

section Transition

variable {E D : JoinedSmallOperator}

/-- The outer part of `E + D`. -/
theorem seedResidual_smallOuter_add (E D : JoinedSmallOperator) (F : Smooth) (w : Outer) :
    (q.smallOuter (E + D) F : Outer → ℝ) w =
      (q.smallOuter E F : Outer → ℝ) w + (q.smallOuter D F : Outer → ℝ) w := by
  rw [q.smallOuter_add]
  rfl

/-- The part on the ball of `E + D`. -/
theorem seedResidual_smallBall_add (E D : JoinedSmallOperator) (f : Ball) (y : Slow) :
    (q.smallBall (E + D) f : Slow → ℝ) y =
      (q.smallBall E f : Slow → ℝ) y + (q.smallBall D f : Slow → ℝ) y := by
  rw [q.smallBall_add]
  rfl

/-- The condition at the interface for `E + D`. -/
theorem seedResidual_transition_add (hE : E.LineTransition q) (hD : D.LineTransition q) :
    (E + D).LineTransition q := fun f z hz hy => by
  have h₁ := hE f z hz hy
  have h₂ := hD f z hz hy
  rw [q.sourceTransition_apply] at h₁ h₂
  rw [seedResidual_smallOuter_add, h₁, h₂, q.sourceTransition_apply, seedResidual_smallBall_add]
  ring

/-- The outer part of `E + δ D`. -/
theorem seedResidual_smallOuter_add_smul (δ : ℝ) (F : Smooth) (w : Outer) :
    (q.smallOuter (E + δ • D) F : Outer → ℝ) w =
      (q.smallOuter E F : Outer → ℝ) w + δ * (q.smallOuter D F : Outer → ℝ) w := by
  rw [q.smallOuter_add, q.smallOuter_smul]
  rfl

/-- The part on the ball of `E + δ D`. -/
theorem seedResidual_smallBall_add_smul (δ : ℝ) (f : Ball) (y : Slow) :
    (q.smallBall (E + δ • D) f : Slow → ℝ) y =
      (q.smallBall E f : Slow → ℝ) y + δ * (q.smallBall D f : Slow → ℝ) y := by
  rw [q.smallBall_add, q.smallBall_smul]
  rfl

/-- The condition at the interface for `E + δ D`. -/
theorem seedResidual_transition_add_smul (hE : E.LineTransition q) (hD : D.LineTransition q)
    (δ : ℝ) :
    (E + δ • D).LineTransition q := fun f z hz hy => by
  have h₁ := hE f z hz hy
  have h₂ := hD f z hz hy
  rw [q.sourceTransition_apply] at h₁ h₂
  rw [seedResidual_smallOuter_add_smul, h₁, h₂, q.sourceTransition_apply,
      seedResidual_smallBall_add_smul]
  ring

/-- An operator on the outer interval which vanishes for `κ > 0.94 K` satisfies the condition at the
interface. -/
theorem SeedTrialOpOuterOnly.seedResidual_transition (h : SeedTrialOpOuterOnly q E) :
    E.LineTransition q := fun f w hw _ => by
  have h₁ : 94 / 100 * q.K < 1 + q.ε * w.1 := by
    have h₂ := (div_lt_iff₀ q.eps_pos).1 hw.1
    rw [mul_comm] at h₂
    linarith only [h₂, q.K_pos]
  have h₂ : q.smallBall E f = 0 := by
    rw [q.smallBall_apply]
    simp only [h.ball.1 _ _, h.ball.2.1 _, h.ball.2.2, zero_mul, sum_const_zero, add_zero]
  rw [smallOuter_eq_zero_of_coefficients q (h.zero w (Or.inr h₁)), h₂, map_zero]
  rfl

end Transition

end NLW
