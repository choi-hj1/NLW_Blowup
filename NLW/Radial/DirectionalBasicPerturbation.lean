module

public import NLW.Radial.DirectionalBasicFrame
public import NLW.Radial.DirectionalLinearHypotheses

import NLW.Radial.DirectionalLinearProblem
import NLW.Radial.JoinedLinearOrderCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small perturbation in the directional norms

(5.43) for Proposition 5.3(ii), the product estimate with derivatives along `∂_x`, `∂_Ω = Ω · ∂_Θ`,
`D_a = ε⁻¹ Ω · ∂_Θ` and the space variables only. For a small operator whose coefficients are
bounded by `η` in supremum with their derivatives of order at most `m + 4` along these fields, the
small perturbation of a smooth joined field with the directional averages satisfies the bounds
`DirectionalLinearPerturbation` with `C ε ^ (-c) η` times the directional norm of order `m + 1` of
the field, for `m ≥ 1`, `|τ| ≤ 1/100`, `|Ω₁| + |Ω₂| ≤ 1` and parameters in the stated ranges.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Line" => Unit ⊕ Fin 3

/-- The conditions on the coefficients in the form of the product estimates. -/
private theorem exists_operator_of_lineSmall (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {q : JoinedParams} {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator}, E.LineSmall q (m + 4) η →
      E.OuterForall (SmallOuterSupBound q.directionalBasicCalculus m (C * η)) ∧
      E.BallForall (SmallBallSupBound (fun _ : Unit => q.Ω) m (C * η)) := by
  obtain ⟨C, hC, h⟩ := JoinedParams.exists_directionalBasic_ballSup m
  refine ⟨1 + C, le_add_of_nonneg_right hC, fun {q η} hη {E} hE => ?_⟩
  have h₁ : η ≤ (1 + C) * η := le_mul_of_one_le_left hη (le_add_of_nonneg_right hC)
  have h₂ : C * η ≤ (1 + C) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hη
  have houter {e : Smooth} (he : ∀ (w : LineOuterWord (m + 4)) (z : Outer), ‖z.2.2‖ = 1 →
      |(w.map q.outerField e : Outer → ℝ) z| ≤ η) :
      SmallOuterSupBound q.directionalBasicCalculus m ((1 + C) * η) e := fun n b hb z hz =>
    ((JoinedParams.directionalBasic_outerSup he) n b (hb.trans (Nat.le_add_right m 4)) z hz).trans
        h₁
  have hball {e : Ball} (he : ∀ (w : LineBallWord (m + 4)) (y : Cell),
      |(w.map q.ballField e : Cell → ℝ) y| ≤ η) :
      SmallBallSupBound (fun _ : Unit => q.Ω) m ((1 + C) * η) e := fun c z hz =>
    (h q (fun w y => he (w.lift (by omega)) y) c z hz).trans h₂
  exact ⟨⟨fun k n => houter (hE.outer_bound.1 k n), fun k => houter (hE.outer_bound.2.1 k),
    houter hE.outer_bound.2.2⟩, ⟨fun k n => hball (hE.ball_bound.1 k n),
      fun k => hball (hE.ball_bound.2.1 k), hball hE.ball_bound.2.2⟩⟩

/-- Proposition 5.3(ii): the words of length at most `m - 1` in `Ω · ∂_Θ` and the frame of the small
perturbation in the equation on the ball. The numbers `X` and `Y` bound the square root of the
energy of order `m` on the ball and the outer norm of order `m`. -/
private theorem exists_ball_words_le {m : ℕ} (hm : 1 ≤ m) : ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {q : JoinedParams}, SmallTransferRange m q → JoinedLinearOrderRange q → |q.Ω.1| + |q.Ω.2| ≤ 1
        →
      ∀ {η τ : ℝ}, 0 ≤ η → |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator}, E.LineSmall q (m + 4) η →
      ∀ {z : Ball × Smooth}, z ∈ q.fieldSpace → ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy (fun _ : Unit => q.Ω) q.Ω (q.ballWeight none) q.xiCut m z.1 ≤
          ENNReal.ofReal (X ^ 2) →
        ∀ b : List Line, b.length ≤ m - 1 → q.orderBall none
          (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b (q.lineBallPerturbation E τ z)) ≤
            C * q.ε⁻¹ ^ c * η *
              (q.directionalBasicCalculus.orderNorm (q.orderOuter none) m z.2 + X) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_operator_of_lineSmall m
  obtain ⟨C₁, hC₁, h₁⟩ := JoinedParams.exists_smallBallOperator_of_sup Unit m
  obtain ⟨C₂, hC₂, h₂⟩ := JoinedParams.exists_directionalBasic_ballPart_le Unit m zero_le_one
  obtain ⟨C₃, hC₃, h₃⟩ := exists_word_le_centerJet Unit (m - 1)
  obtain ⟨c₄, C₄, hC₄, h₄⟩ := exists_directionalBasic_outerPart_le Unit m zero_le_one
  obtain ⟨c₅, C₅, hC₅, h₅⟩ := exists_directionalBasic_sourceWord_le (m - 1)
  have hC₀₀ : 0 ≤ C₀ := zero_le_one.trans hC₀
  have hC₃₀ : 0 ≤ C₃ := zero_le_one.trans hC₃
  refine ⟨2 + c₄ + c₅, (C₃ * C₂ * C₁ + C₅ * C₄) * C₀, by positivity, ?_⟩
  intro q hq hrange hΩ η τ hη hτ E hE z hz X hX hen b hb
  obtain ⟨hEo, hEb⟩ := h₀ hη hE
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  have hη₀ : 0 ≤ C₀ * η := mul_nonneg hC₀₀ hη
  have hcalc := JoinedParams.smallJoinedCalculus_directionalBasic hrange
  set Y := q.directionalBasicCalculus.orderNorm (q.orderOuter none) m z.2 with hY
  have hY₀ : 0 ≤ Y := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  -- the part averaged on the ball
  have hA : q.orderBall none (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b
      (q.directionalBallPart E τ z.1)) ≤ C₃ * (C₂ * (C₁ * q.ε⁻¹ ^ 2 * (C₀ * η)) * X) := by
    refine JoinedParams.directionalBasic_orderBall_le_of_pointwise none hC₃₀ (by positivity)
      (fun y => h₃ (fun _ : Unit => q.Ω) (q.directionalBallPart E τ z.1) y b hb) ?_
    refine ((h₂ q hrange.one_le_S hcalc.directions (h₁ q hη₀ hE.ball_periodic hEb) hτ none hz.1).2
      (m - 1) (by omega)).trans ?_
    refine (mul_le_mul_right hen _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  -- the part averaged in the outer variables
  have houter {e : Smooth} (hper : e ∈ smallPeriodic)
      (hsupp : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
      (he : SmallOuterSupBound q.directionalBasicCalculus m (C₀ * η) e) (b : ℝ) :
      SmallOuterCoefficient q.directionalBasicCalculus.widen q.S (q.continuous_outerWeight none) m
        (C₀ * η) q.left b e :=
    smallOuterCoefficient_of_sup (q.continuous_outerWeight none) hm hη₀
      (he.widen hcalc.widening hη₀) hper (hrange.mem_smallRadialIdeal hsupp)
  have hB : q.orderBall none (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b
      (q.sourceToBall (q.directionalOuterPart E τ z.2))) ≤
        C₅ * q.ε⁻¹ ^ c₅ * (C₄ * q.ε⁻¹ ^ c₄ * (C₀ * η) * (Y + X)) := by
    have hq' : SmallTransferRange (m - 1) q := ⟨fun x hx =>
      have g := hq.good x hx
      ⟨g.range, g.mem, g.two_K_le, g.scale, fun j hj => g.P_le j (by omega), g.P_lower⟩,
      hq.two_le, hq.alpha_le, hq.L_le⟩
    refine h₅ hq' hrange hΩ (q.directionalOuterPart_periodic hE.outer_periodic τ hz.2.1)
      (fun w hw => JoinedParams.directionalBasic_outerPart_eq_zero hrange E (hτ.trans (by norm_num))
        z.2 hw) (by positivity) (fun k b hb => ?_) b hb
    refine (smallSeminorm_mono _ q.left_lt_right.le le_rfl _).trans ?_
    rw [← JoinedParams.directionalBasicCalculus_ordered]
    exact (h₄ hq hrange hcalc none hη₀ hτ
      ⟨fun k n => houter (hE.outer_periodic.1 k n) (hE.support.1 k n) (hEo.1 k n),
        fun k => houter (hE.outer_periodic.2.1 k) (hE.support.2.1 k) (hEo.2.1 k),
        houter hE.outer_periodic.2.2 hE.support.2.2 hEo.2.2⟩ hz.1 hz.2.1
      (JoinedParams.field_eq_transition hz) hX hen).1 k b (by omega)
  have hlin : ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b (q.lineBallPerturbation E τ z) =
      ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b (q.directionalBallPart E τ z.1) +
        ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b
          (q.sourceToBall (q.directionalOuterPart E τ z.2)) := map_add _ _ _
  rw [hlin]
  refine (map_add_le_add _ _ _).trans ((add_le_add hA hB).trans ?_)
  have hp : q.ε⁻¹ ^ 2 ≤ q.ε⁻¹ ^ (2 + c₄ + c₅) := pow_le_pow_right₀ ht (by omega)
  have hp' : q.ε⁻¹ ^ c₅ * q.ε⁻¹ ^ c₄ ≤ q.ε⁻¹ ^ (2 + c₄ + c₅) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ ht (by omega)
  have hXY : X ≤ Y + X := le_add_of_nonneg_left hY₀
  calc
    _ = C₃ * C₂ * C₁ * C₀ * η * (q.ε⁻¹ ^ 2 * X) +
        C₅ * C₄ * C₀ * η * ((q.ε⁻¹ ^ c₅ * q.ε⁻¹ ^ c₄) * (Y + X)) := by ring
    _ ≤ C₃ * C₂ * C₁ * C₀ * η * (q.ε⁻¹ ^ (2 + c₄ + c₅) * (Y + X)) +
        C₅ * C₄ * C₀ * η * (q.ε⁻¹ ^ (2 + c₄ + c₅) * (Y + X)) := by gcongr
    _ = _ := by ring

/-- (5.43) for Proposition 5.3(ii), the product estimate with directional derivatives. Let `m ≥ 1`.
There are numbers `c` and `C`, depending only on `m`, such that for parameters with the conditions
`SmallTransferRange m`, `JoinedLinearOrderRange` and `|Ω₁| + |Ω₂| ≤ 1`, for every operator `E` with
the properties `LineSmall`: a symmetric second order part, period one, zero for `κ < 1/4`, the same
operator in the two representations near the interface, and coefficients bounded by `η ≥ 0` with
their derivatives of order at most `m + 4` along `D_a`, `∂_Ω`, `∂_x`, the rotations and the frame,
for every width `|τ| ≤ 1 / 100` and every smooth joined field `z`, the small perturbation of `z`
with the directional averages satisfies the bounds `DirectionalLinearPerturbation` with `C ε ^ (-c)
η` times the norm of the directional jet of order `m + 1` of `z`. The size of the derivatives of the
coefficients transverse to `Ω` does not enter. -/
theorem exists_directionalLinearPerturbation {m : ℕ} (hm : 1 ≤ m) : ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {q : JoinedParams}, SmallTransferRange m q → JoinedLinearOrderRange q → |q.Ω.1| + |q.Ω.2| ≤ 1
        →
      ∀ {η τ : ℝ}, 0 ≤ η → |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator}, E.LineSmall q (m + 4) η →
      ∀ z : q.fieldSpace, DirectionalLinearPerturbation q E τ m z
        (C * q.ε⁻¹ ^ c * η * ‖q.lineFieldJet (m + 1) z‖) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_operator_of_lineSmall m
  obtain ⟨c₁, C₁, hC₁, h₁⟩ := exists_directionalBasicBound_sup Unit hm zero_le_one
  obtain ⟨c₂, C₂, hC₂, h₂⟩ := exists_ball_words_le hm
  obtain ⟨C₃, hC₃, h₃⟩ := JoinedParams.exists_directionalBasic_energy_le m
  set M : ℝ := ((m - 1 : ℕ) + 1) * 4 ^ (m - 1) with hM
  have hM₁ : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (one_le_pow₀ (by norm_num))
  have hM₀ : 0 ≤ M := zero_le_one.trans hM₁
  have hC₀₀ : 0 ≤ C₀ := zero_le_one.trans hC₀
  set D : ℝ := JoinedOuterCalculus.smallCount Line m * 7 + C₃ with hD
  have hcount := JoinedOuterCalculus.smallCount_nonneg Line m
  have hD₀ : 0 ≤ D := add_nonneg (mul_nonneg hcount (by norm_num)) hC₃
  set K : ℝ := Fintype.card (LineBallWord (m + 1)) + Fintype.card (LineOuterWord (m + 1)) with hK
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨c₁ + c₂, (C₁ * C₀ + M * C₂) * (D * K), by positivity, ?_⟩
  intro q hq hrange hΩ η τ hη hτ E hE z
  obtain ⟨hEo, hEb⟩ := h₀ hη hE
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  have hη₀ : 0 ≤ C₀ * η := mul_nonneg hC₀₀ hη
  set W := ‖q.lineFieldJet (m + 1) z‖ with hW
  have hW₀ : 0 ≤ W := norm_nonneg _
  have hb₀ := q.lineBallNorm_nonneg (m + 1) (z : Ball × Smooth).1
  have ho₀ := q.lineOuterNorm_nonneg (m + 1) (z : Ball × Smooth).2
  set X := C₃ * q.lineBallNorm (m + 1) (z : Ball × Smooth).1 with hX
  have hX₀ : 0 ≤ X := mul_nonneg hC₃ hb₀
  have hen := h₃ q (z : Ball × Smooth).1
  set Y := q.directionalBasicCalculus.orderNorm (q.orderOuter none) m (z : Ball × Smooth).2 with hY
  have hY₀ : 0 ≤ Y := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  have hsum : Y + X ≤ D * K * W := by
    have h₄ := q.directionalBasic_orderNorm_le m (z : Ball × Smooth).2
    have h₅ := q.lineNorm_le (m + 1) (z : Ball × Smooth)
    have h₆ : Y + X ≤ D * (q.lineBallNorm (m + 1) (z : Ball × Smooth).1 +
        q.lineOuterNorm (m + 1) (z : Ball × Smooth).2) := by
      have h₇ : 0 ≤ C₃ * q.lineOuterNorm (m + 1) (z : Ball × Smooth).2 := mul_nonneg hC₃ ho₀
      have h₈ : 0 ≤ JoinedOuterCalculus.smallCount Line m * 7 *
          q.lineBallNorm (m + 1) (z : Ball × Smooth).1 := by positivity
      rw [hD, hX]
      linarith only [h₄, h₇, h₈]
    rw [mul_assoc]
    exact h₆.trans (mul_le_mul_of_nonneg_left h₅ hD₀)
  have hR₁ : C₁ * q.ε⁻¹ ^ c₁ * (C₀ * η) * (Y + X) ≤
      (C₁ * C₀ + M * C₂) * (D * K) * q.ε⁻¹ ^ (c₁ + c₂) * η * W := by
    have h := pow_le_pow_right₀ ht (Nat.le_add_right c₁ c₂)
    have h' : C₁ * C₀ ≤ C₁ * C₀ + M * C₂ := le_add_of_nonneg_right (mul_nonneg hM₀ hC₂)
    calc
      _ = C₁ * C₀ * q.ε⁻¹ ^ c₁ * η * (Y + X) := by ring
      _ ≤ (C₁ * C₀ + M * C₂) * q.ε⁻¹ ^ (c₁ + c₂) * η * (D * K * W) := by gcongr
      _ = _ := by ring
  have hR₂ : M * (C₂ * q.ε⁻¹ ^ c₂ * η * (Y + X)) ≤
      (C₁ * C₀ + M * C₂) * (D * K) * q.ε⁻¹ ^ (c₁ + c₂) * η * W := by
    have h := pow_le_pow_right₀ ht (Nat.le_add_left c₂ c₁)
    have h' : M * C₂ ≤ C₁ * C₀ + M * C₂ := le_add_of_nonneg_left (mul_nonneg hC₁ hC₀₀)
    calc
      _ = M * C₂ * q.ε⁻¹ ^ c₂ * η * (Y + X) := by ring
      _ ≤ (C₁ * C₀ + M * C₂) * q.ε⁻¹ ^ (c₁ + c₂) * η * (D * K * W) := by gcongr
      _ = _ := by ring
  have hb := h₁ hq hrange (JoinedParams.smallJoinedCalculus_directionalBasic hrange) none hη₀ hτ
    hE.outer_periodic hE.ball_periodic hE.support hEo hEb z.2 hX₀ hen
  refine ⟨fun n b hnb => ?_, fun l b hlb => ?_, ?_, fun l b hlb => ?_⟩
  · have h := (hb.outer n b (by omega)).trans hR₁
    rw [JoinedParams.directionalBasicCalculus_ordered] at h
    exact h
  · have h := (hb.outer_comm l b hlb).trans hR₁
    rw [JoinedParams.directionalBasicCalculus_ordered,
        JoinedParams.directionalBasicCalculus_ordered]
      at h
    exact h
  · refine (JoinedParams.directionalBasic_ballFrameIntegral_le none (m - 1)
      (h₂ hq hrange hΩ hη hτ hE z.2 hX₀ hen)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_left₀ (by positivity) hR₂ 2
  · have h := (hb.ball_comm l b hlb).trans hR₁
    rw [JoinedParams.directionalBasicCalculus_ordered] at h
    exact h

end NLW
