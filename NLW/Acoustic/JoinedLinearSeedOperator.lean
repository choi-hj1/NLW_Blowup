module

public import NLW.Radial.JoinedLinearDefsScale
public import NLW.Radial.JoinedLinearMainAt

import all NLW.Radial.JoinedLinearDefsScale
import NLW.Radial.JoinedLinearMainOperator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sums of small operators

Lemma 6.2. The damping changes the operator of a trial field by a term `δ E_d`. The sum of two small
operators is small, a multiple of a small operator has a proportional size, and the bounded operator
on fields of order `32` is linear in the coefficients.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Bounds

private theorem two_mul_ofReal {a : ℝ} : 2 * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

private theorem ofReal_sq_le {a b c : ℝ} (hc : 0 ≤ c) (h : c ≤ a + b) :
    ENNReal.ofReal (c ^ 2) ≤ 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
  rw [two_mul_ofReal, two_mul_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hc h 2).trans ?_)
  nlinarith [sq_nonneg (a - b)]

private theorem enorm_rpow_two (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

private theorem enorm_add_sq_le (x y : ℝ) :
    ‖x + y‖ₑ ^ (2 : ℝ) ≤ 2 * ‖x‖ₑ ^ (2 : ℝ) + 2 * ‖y‖ₑ ^ (2 : ℝ) := by
  rw [enorm_rpow_two, enorm_rpow_two, enorm_rpow_two]
  exact ofReal_sq_le (norm_nonneg _) (norm_add_le x y)

private theorem two_two_mul {η : ℝ} (hη : 0 ≤ η) : 2 * ENNReal.ofReal η ^ (2 : ℝ) +
    2 * ENNReal.ofReal η ^ (2 : ℝ) = ENNReal.ofReal (2 * η) ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hη zero_le_two, ENNReal.ofReal_rpow_of_nonneg (by positivity)
    zero_le_two, two_mul_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [Real.rpow_two]
  ring

private theorem continuous_coe (f : Smooth) : Continuous (f : Outer → ℝ) :=
  (joinedSmoothAlgebra_contDiff f).continuous

/-- The uniformly local bound of a sum on the outer interval. -/
private theorem SmallLocalBound.add {S η : ℝ} {m : ℕ} {e e' : Smooth} (hη : 0 ≤ η)
    (h : SmallLocalBound S m η e) (h' : SmallLocalBound S m η e') :
    SmallLocalBound S m (2 * η) (e + e') := fun i b hb a y hy => by
  rw [map_add, map_add, ← two_two_mul hη]
  refine (lintegral_mono fun z => enorm_add_sq_le _ _).trans ?_
  have hm (f : Smooth) : Measurable fun z : Outer => 2 * ‖(f : Outer → ℝ) z‖ₑ ^ (2 : ℝ) :=
    ((continuous_coe f).measurable.eNorm.pow_const _).const_mul _
  refine (lintegral_add_left (hm _) _).trans_le ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact add_le_add (mul_le_mul_right (h i b hb a y hy) 2) (mul_le_mul_right (h' i b hb a y hy) 2)

/-- The uniformly local bound of a sum on the ball. -/
private theorem JoinedLinearBallLocalBound.add {η : ℝ} {m : ℕ} {e e' : Ball}
    (h : JoinedLinearBallLocalBound m η e) (h' : JoinedLinearBallLocalBound m η e') :
    JoinedLinearBallLocalBound m (2 * η) (e + e') := fun c => by
  have h₀ (z : Cell) : smallJetSq smallCoordinates m (smallChart c (e + e')) z ≤
      2 * smallJetSq smallCoordinates m (smallChart c e) z +
        2 * smallJetSq smallCoordinates m (smallChart c e') z := by
    unfold smallJetSq
    rw [map_add]
    exact ofReal_sq_le (smallJet_nonneg _ _ _ _) (smallJet_add_le _ _ _ _ _)
  have hm (f : Ball) : Measurable fun z : Cell => 2 * smallJetSq smallCoordinates m f z :=
    (measurable_smallJetSq smallCoordinates m f).const_mul _
  refine (lintegral_mono h₀).trans ((lintegral_add_left (hm _) _).trans_le ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine (add_le_add (mul_le_mul_right (h c) 2) (mul_le_mul_right (h' c) 2)).trans_eq ?_
  rw [two_mul_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem SmallLocalBound.smul {S η s : ℝ} {m : ℕ} {e : Smooth} (hs : 0 ≤ s)
    (h : SmallLocalBound S m η e) : SmallLocalBound S m (s * η) (s • e) := fun i b hb a y hy => by
  have hs₂ (x : ℝ) : ‖s * x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (s ^ 2) * ‖x‖ₑ ^ (2 : ℝ) := by
    rw [enorm_rpow_two, enorm_rpow_two, ← ENNReal.ofReal_mul (sq_nonneg s), norm_mul, mul_pow,
      Real.norm_of_nonneg hs]
  have hr : ENNReal.ofReal (s * η) ^ (2 : ℝ) =
      ENNReal.ofReal (s ^ 2) * ENNReal.ofReal η ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_mul hs, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg hs zero_le_two, Real.rpow_two]
  rw [map_smul, map_smul, hr]
  refine (lintegral_congr fun z => hs₂ _).trans_le ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (h i b hb a y hy) _

private theorem JoinedLinearBallLocalBound.smul {η s : ℝ} {m : ℕ} {e : Ball}
    (h : JoinedLinearBallLocalBound m η e) : JoinedLinearBallLocalBound m (s * η) (s • e) := fun c => by
  have hs₂ (z : Cell) : smallJetSq smallCoordinates m (smallChart c (s • e)) z =
      ENNReal.ofReal (s ^ 2) * smallJetSq smallCoordinates m (smallChart c e) z := by
    unfold smallJetSq
    rw [map_smul, smallJet_smul, mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg s)]
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg s)]
  refine (lintegral_congr fun z => hs₂ z).trans_le ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (h c) _

end Bounds

namespace JoinedSmallOperator.Small

variable {E E' : JoinedSmallOperator} {q : JoinedParams} {m : ℕ} {η η' : ℝ}

/-- Section 5: the sum of two small operators is small. -/
theorem add (hη : 0 ≤ η) (h : E.Small q m η) (h' : E'.Small q m η) : (E + E').Small q m (2 * η) := by
  refine ⟨fun k n => congrArg₂ (· + ·) (h.outer_symm k n) (h'.outer_symm k n),
    fun k n => congrArg₂ (· + ·) (h.ball_symm k n) (h'.ball_symm k n),
    ⟨fun k n => add_mem (h.outer_periodic.1 k n) (h'.outer_periodic.1 k n),
      fun k => add_mem (h.outer_periodic.2.1 k) (h'.outer_periodic.2.1 k),
        add_mem h.outer_periodic.2.2 h'.outer_periodic.2.2⟩,
    ⟨fun k n => add_mem (h.ball_periodic.1 k n) (h'.ball_periodic.1 k n),
      fun k => add_mem (h.ball_periodic.2.1 k) (h'.ball_periodic.2.1 k),
        add_mem h.ball_periodic.2.2 h'.ball_periodic.2.2⟩, ?_, ?_,
    ⟨fun k n => SmallLocalBound.add hη (h.outer_bound.1 k n) (h'.outer_bound.1 k n),
      fun k => SmallLocalBound.add hη (h.outer_bound.2.1 k) (h'.outer_bound.2.1 k),
        SmallLocalBound.add hη h.outer_bound.2.2 h'.outer_bound.2.2⟩,
    ⟨fun k n => JoinedLinearBallLocalBound.add (h.ball_bound.1 k n) (h'.ball_bound.1 k n),
      fun k => JoinedLinearBallLocalBound.add (h.ball_bound.2.1 k) (h'.ball_bound.2.1 k),
        JoinedLinearBallLocalBound.add h.ball_bound.2.2 h'.ball_bound.2.2⟩⟩
  · have key {e e' : Smooth} (he : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
        (he' : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e' : Outer → ℝ) z = 0) (z : Outer)
        (hz : 1 + q.ε * z.1 < 1 / 4) : ((e + e' : Smooth) : Outer → ℝ) z = 0 := by
      change (e : Outer → ℝ) z + (e' : Outer → ℝ) z = 0
      rw [he z hz, he' z hz, add_zero]
    exact ⟨fun k n => key (h.support.1 k n) (h'.support.1 k n),
      fun k => key (h.support.2.1 k) (h'.support.2.1 k), key h.support.2.2 h'.support.2.2⟩
  · intro f z hz hy
    have h₁ := h.transition f z hz hy
    have h₂ := h'.transition f z hz hy
    rw [q.smallOuter_add, q.smallBall_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
    exact congrArg₂ (· + ·) h₁ h₂

/-- A multiple `s E` of a small operator, `0 ≤ s ≤ 1`, has the size multiplied by `s`. -/
theorem smul_size {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (h : E.Small q m η) :
    (s • E).Small q m (s * η) :=
  { JoinedSmallOperator.Small.smul (by rwa [abs_of_nonneg hs]) h with
    outer_bound := ⟨fun k n => SmallLocalBound.smul hs (h.outer_bound.1 k n),
      fun k => SmallLocalBound.smul hs (h.outer_bound.2.1 k),
        SmallLocalBound.smul hs h.outer_bound.2.2⟩
    ball_bound := ⟨fun k n => JoinedLinearBallLocalBound.smul (h.ball_bound.1 k n),
      fun k => JoinedLinearBallLocalBound.smul (h.ball_bound.2.1 k),
        JoinedLinearBallLocalBound.smul h.ball_bound.2.2⟩ }

/-- Smallness with a larger number. -/
theorem of_le (hη : 0 ≤ η) (hη' : η ≤ η') (h : E.Small q m η) : E.Small q m η' :=
  { h with
    outer_bound := by
      have key {e : Smooth} (he : SmallLocalBound q.S m η e) : SmallLocalBound q.S m η' e :=
        fun i b hb a y hy => (he i b hb a y hy).trans
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hη') zero_le_two)
      exact ⟨fun k n => key (h.outer_bound.1 k n), fun k => key (h.outer_bound.2.1 k),
        key h.outer_bound.2.2⟩
    ball_bound := by
      have key {e : Ball} (he : JoinedLinearBallLocalBound m η e) :
          JoinedLinearBallLocalBound m η' e :=
        fun c => (he c).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hη hη' 2))
      exact ⟨fun k n => key (h.ball_bound.1 k n), fun k => key (h.ball_bound.2.1 k),
        key h.ball_bound.2.2⟩ }

end JoinedSmallOperator.Small

namespace JoinedParams

/-- The bounded operator on the fields of order `32` is linear in the small operator. -/
theorem smallField_add_smul (q : JoinedParams) (E D : JoinedSmallOperator) (δ : ℝ)
    (i₀ : Option UnitSphere) :
    q.smallField (E + δ • D) i₀ = q.smallField E i₀ + δ • q.smallField D i₀ :=
  field_clm_ext fun z => by
    have hb (E : JoinedSmallOperator) : q.smallField E i₀ (q.baseField 32 i₀ z) =
        q.sourceJet 0 i₀ (q.coefficientPart 0 E 0 0 z) := by
      refine closedOperator_baseField ?_ z
      have h := (q.isJetBounded_smoothOperator 0 E (j := 32) (by norm_num) i₀).sub
        (q.isJetBounded_smoothOperator 0 0 (j := 32) (by norm_num) i₀)
      have h₁ : q.smoothOperator 0 E 0 0 - q.smoothOperator 0 0 0 0 = q.coefficientPart 0 E 0 0 :=
        LinearMap.ext fun z => by
          rw [LinearMap.sub_apply, q.smoothOperator_eq_add 0 E, add_sub_cancel_left]
      rwa [h₁] at h
    change _ = q.smallField E i₀ _ + δ • q.smallField D i₀ _
    rw [hb, hb, hb, ← map_smul, ← map_add]
    refine congrArg (q.sourceJet 0 i₀) ?_
    have h₁ := q.coefficientPart_add 0 0 E (δ • D) 0 0 z
    have h₂ := q.coefficientPart_smul δ 0 D 0 0 z
    rw [add_zero] at h₁
    rw [smul_zero] at h₂
    rw [h₁, h₂]

end JoinedParams

end NLW
