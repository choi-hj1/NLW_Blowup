module

public import NLW.Radial.DirectionalBasicCell
public import NLW.Radial.PrincipalSmallBallForm

import all NLW.Radial.PrincipalSmallBallTrade
import NLW.Radial.DirectionalLinearNorm
import NLW.Radial.SmallProductBallActual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A derivative in the pairing with a directional average on the ball

Section 5.4 (in the ball, for step 4 of the proof of Proposition 5.7). A multiplier `W p`, with a
Lipschitz weight `W` which depends only on the point of the hyperbolic space, is paired with the
directional average of a derivative of a function `ψ` supported in a ball. Up to an error which
contains no derivative of `ψ` or `p`, the derivative is moved to the average of `p`, for `0 < |τ| ≤
1/100`. The derivative is a frame derivative or the derivative along the direction of the average.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

variable {ρ W : Space → ℝ} {M V R β X : ℝ} {p ψ : Ball} {G : Cell → ℝ}

/-- Section 5.4 (in the ball): the pairing of `W p` with the directional average of `ψ`, without a
derivative, for `p` and `ψ` as in `SmallBallTrade` and `0 < |τ| ≤ 1/100`. The multiplier `W` is
bounded and Lipschitz relative to the weight `ρ`, which changes at most by the factor `V`. -/
theorem abs_integral_mul_directionalBallAverage_le (hW : SmallBallTest ρ W M) (hM : 0 ≤ M)
    (hρ : SmallBallWeight ρ V) (h : SmallBallTrade ρ R β X p ψ G) (e : ℝ × ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (hτ₁ : |τ| ≤ 1 / 100) :
    |∫ z, W z.2 * (p : Cell → ℝ) z * (directionalBallAverage e τ ψ : Cell → ℝ) z ∂smallBallCell| ≤
      2 * M * V ^ 3 * (β * X) := by
  have hψp := boostAverage_periodic τ h.right_periodic
  have hP := directionalBasicAngle_periodic e τ h.left_periodic
  obtain ⟨hi, hb⟩ := majorant_le hρ h hP (σ := τ) (c := 1) (D := V ^ 2) (by linarith) zero_le_one
    (one_le_pow₀ hρ.one_le) (by
      rw [one_pow, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_mul (sq_nonneg V)]
      exact (smallCellSq_directionalBasicAngle_le hρ e τ h.left_periodic).trans
        (mul_le_mul_right h.left_square_le _))
  rw [directionalBallAverage_eq_angle, integral_smallBall_directionalAngle hW.continuous e τ
      h.left_periodic hψp
    (h.support.boost τ)]
  have h₀ : Integrable (fun _ : Cell => (0 : ℝ)) smallBallCell := integrable_zero _ _ _
  have h₁ := abs_integral_add_le (c := 2 * M)
    (integrable_smallBall_mul hW.continuous (directionalBasicAngle e τ p) (h.support.boost τ)) h₀
        hi fun θ => by
      simp only [integral_zero, add_zero]
      exact abs_integral_mul_smallBoostMean_le hW hM hρ.continuous hρ.nonneg hτ
        (hτ₁.trans (by norm_num)) (contDiff_ballSlice (directionalBasicAngle e τ p) θ).continuous
          (contDiff_ballSlice ψ θ).continuous (hasCompactSupport_slice h.support θ)
  simp only [integral_zero, add_zero] at h₁
  refine h₁.trans ?_
  rw [one_mul] at hb
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

/-- Section 5.4 (in the ball): for `p` and `ψ` as in `SmallBallTrade` and `0 < |τ| ≤ 1/100`, a frame
derivative in the directional average of `ψ` is moved to the average of `p`. The constant is
numerical. -/
theorem exists_abs_directional_frame_trade_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ W : Space → ℝ} {M V R β X :
    ℝ} {p ψ : Ball}
    {G : Cell → ℝ}, SmallBallTest ρ W M → 0 ≤ M → SmallBallWeight ρ V →
      SmallBallTrade ρ R β X p ψ G → ∀ (e : ℝ × ℝ) {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 → ∀ i : Fin 3,
      |(∫ z, W z.2 * (p : Cell → ℝ) z *
            (directionalBallAverage e τ (joinedLinearFrame i ψ) : Cell → ℝ) z ∂smallBallCell) +
          ∫ z, W z.2 * (joinedLinearFrame i (directionalBallAverage e τ p) : Cell → ℝ) z *
            (ψ : Cell → ℝ) z ∂smallBallCell| ≤ C * M * V ^ 3 * (β * X) := by
  obtain ⟨C, hC, h₀⟩ := exists_abs_frame_commutator_le
  refine ⟨C, hC, fun {ρ W M V R β X p ψ G} hW hM hρ h e {τ} hτ hτ₁ i => ?_⟩
  have hψp : joinedLinearFrame i ψ ∈ smallBallPeriodic :=
    smallFieldFrame_mem_smallBallPeriodic 1 0 (some (some i)) h.right_periodic
  have hP := directionalBasicAngle_periodic e τ h.left_periodic
  have hτ₂ : |2 * τ| ≤ 1 / 50 := by
    rw [abs_mul, abs_two]
    linarith
  obtain ⟨hi, hb⟩ := majorant_le hρ h hP (σ := 2 * τ) (c := 1) (D := V ^ 2) hτ₂ zero_le_one
    (one_le_pow₀ hρ.one_le) (by
      rw [one_pow, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_mul (sq_nonneg V)]
      exact (smallCellSq_directionalBasicAngle_le hρ e τ h.left_periodic).trans
        (mul_le_mul_right h.left_square_le _))
  rw [directionalBallAverage_eq_angle, integral_smallBall_directionalAngle hW.continuous e τ
      h.left_periodic
    (boostAverage_periodic τ hψp) ((h.support.frame i).boost τ), directionalBallAverage_eq_boost]
  have h₁ := abs_integral_add_le (c := C * M)
    (integrable_smallBall_mul hW.continuous (directionalBasicAngle e τ p) ((h.support.frame
        i).boost τ))
    (integrable_smallBall_mul hW.continuous
      (joinedLinearFrame i (joinedLinearBoostAverage τ (directionalBasicAngle e τ p))) h.support) hi
    fun θ => by
      have h₂ := h₀ hW hM hρ.continuous hρ.nonneg hτ (hτ₁.trans (by norm_num)) i
        (contDiff_ballSlice (directionalBasicAngle e τ p) θ) (contDiff_ballSlice ψ θ)
          (hasCompactSupport_slice h.support θ)
      refine le_trans (le_of_eq (congrArg abs (congrArg₂ (· + ·) ?_ ?_))) h₂
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have h₃ := congrArg (fun g => smallBoostMean τ g x) (ballSlice_frame i ψ θ)
        exact congrArg (W x * ballSlice (directionalBasicAngle e τ p) θ x * ·) h₃
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have h₃ := congrFun (ballSlice_frame i
          (joinedLinearBoostAverage τ (directionalBasicAngle e τ p)) θ) x
        exact (congrArg (W x * · * ballSlice ψ θ x) h₃).trans (mul_comm _ _)
  refine h₁.trans ?_
  rw [one_mul] at hb
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

/-- Section 5.4 (in the ball): for `p` and `ψ` as in `SmallBallTrade` and `0 < |τ| ≤ 1/100`, the
derivative along `e` in the directional average along `e` of `ψ` is moved to the average of `p`. The
constant is numerical. -/
theorem exists_abs_directional_torus_trade_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ W : Space → ℝ} {M V R β X :
    ℝ} {p ψ : Ball}
    {G : Cell → ℝ}, SmallBallTest ρ W M → 0 ≤ M → SmallBallWeight ρ V →
      SmallBallTrade ρ R β X p ψ G → ∀ (e : ℝ × ℝ) {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 →
      |(∫ z, W z.2 * (p : Cell → ℝ) z * (directionalBallAverage e τ
            (smallTorusField (e) ψ) : Cell → ℝ) z ∂smallBallCell) +
          ∫ z, W z.2 * (smallTorusField (e) (directionalBallAverage e τ p) :
            Cell → ℝ) z * (ψ : Cell → ℝ) z ∂smallBallCell| ≤ C * M * V ^ 3 * (β * X) := by
  obtain ⟨C, hC, h₀⟩ := exists_smallCellSq_directionalBasicAngle_deriv_le
  refine ⟨C ^ 2 + 1, by positivity, fun {ρ W M V R β X p ψ G} hW hM hρ h e {τ} hτ hτ₁ => ?_⟩
  have hV := zero_le_one.trans hρ.one_le
  have hτ₀ : |τ| ≠ 0 := abs_ne_zero.2 hτ
  have hψp := boostAverage_periodic τ h.right_periodic
  have hpp := smallTorusField_mem_periodic e h.left_periodic
  have hP := directionalBasicAngle_periodic e τ hpp
  have hAs := (h.support.boost τ).directionalBasic_angle e τ
  obtain ⟨hi, hb⟩ := majorant_le hρ h hP (σ := τ) (c := |τ|) (D := (C ^ 2 + 1) * V ^ 2)
    (by linarith) (abs_nonneg τ) (one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg C])
      (one_le_pow₀ hρ.one_le)) (by
      refine (mul_le_mul_right ((h₀ hρ hτ e _ h.left_periodic).trans
        (mul_le_mul_right h.left_square_le _)) _).trans ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ : |τ| ^ 2 * ((C * |τ|⁻¹ * V) ^ 2 * X) = C ^ 2 * V ^ 2 * X := by
        field_simp
      rw [h₁]
      refine mul_le_mul_of_nonneg_right ?_ h.square_nonneg
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg V))
  have e₁ : ∫ z, W z.2 * (p : Cell → ℝ) z * (directionalBallAverage e τ (smallTorusField e ψ) :
      Cell → ℝ) z ∂smallBallCell = -∫ z, W z.2 * (directionalBasicAngle e τ (smallTorusField e p) :
        Cell → ℝ) z * (joinedLinearBoostAverage τ ψ : Cell → ℝ) z ∂smallBallCell := by
    rw [← smallTorusField_directionalBallAverage, directionalBallAverage_eq_angle,
        integral_smallBall_torusField hW.continuous e
      h.left_periodic (directionalBasicAngle_periodic e τ hψp) hAs (hAs.torusField e)]
    rw [integral_smallBall_directionalAngle hW.continuous e τ hpp hψp (h.support.boost τ)]
  have e₂ : smallTorusField e (directionalBallAverage e τ p) =
      joinedLinearBoostAverage τ (directionalBasicAngle e τ (smallTorusField e p)) := by
    rw [smallTorusField_directionalBallAverage, directionalBallAverage_eq_boost]
  rw [e₁, e₂, ← abs_neg, neg_add, neg_neg, ← integral_neg]
  have h₁ := abs_integral_add_le (c := M * |τ|)
    (integrable_smallBall_mul hW.continuous (directionalBasicAngle e τ (smallTorusField e p))
      (h.support.boost τ))
    (integrable_smallBall_mul hW.continuous
      (joinedLinearBoostAverage τ (directionalBasicAngle e τ (smallTorusField e p))) h.support).neg
          hi
    fun θ => by
      have h₂ := abs_zero_commutator_le hW hM hρ.continuous hρ.nonneg hτ (hτ₁.trans (by norm_num))
        (contDiff_ballSlice (directionalBasicAngle e τ (smallTorusField e p)) θ).continuous
          (contDiff_ballSlice ψ θ).continuous (hasCompactSupport_slice h.support θ)
      refine le_trans (le_of_eq (congrArg abs ?_)) h₂
      rw [sub_eq_add_neg]
      refine congrArg (_ + ·) ((integral_neg _).trans (congrArg Neg.neg ?_))
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  refine h₁.trans ?_
  rw [mul_assoc M]
  exact (mul_le_mul_of_nonneg_left hb hM).trans_eq (by ring)

namespace JoinedParams

theorem directionalBasic_ballField_time (q : JoinedParams) (g : Ball) :
    q.ballField none g = q.ε⁻¹ • smallTorusField q.Ω g := by
  rw [q.smallTorusField_eq_time, smul_smul, inv_mul_cancel₀ q.eps_pos.ne', one_smul]
  rfl

/-- Section 5.4 (in the ball) for the directional average: a derivative `D_a` (the derivative in the
slow time) or `E_i` in the average of a function supported in a ball is moved to the average of the
other function in the weighted pairing. The error contains no derivative. The constant is numerical,
and the width satisfies `0 < |τ| ≤ 1/100`. -/
theorem exists_abs_directional_field_trade_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams) {ρ W : Space
    → ℝ}
    {M V R β X : ℝ} {p ψ : Ball} {G : Cell → ℝ}, SmallBallTest ρ W M → 0 ≤ M → SmallBallWeight ρ V →
      SmallBallTrade ρ R β X p ψ G → ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ 1 / 100 → ∀ k : Option (Fin 3),
      |smallBallPair W p (directionalBallAverage q.Ω τ (q.ballField k ψ)) +
          smallBallPair W (q.ballField k (directionalBallAverage q.Ω τ p)) ψ| ≤
        C * M * V ^ 3 * q.ε⁻¹ * (β * X) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_directional_frame_trade_le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_directional_torus_trade_le
  refine ⟨C₁ + C₂, by positivity, fun q {ρ W M V R β X p ψ G} hW hM hρ h {τ} hτ hτ₁ k => ?_⟩
  have hV := zero_le_one.trans hρ.one_le
  have hβX : 0 ≤ β * X := mul_nonneg h.factor_nonneg h.square_nonneg
  have hi₀ := inv_pos.2 q.eps_pos
  have hi : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hB : 0 ≤ M * V ^ 3 * (β * X) := by positivity
  cases k with
  | some i =>
    refine (h₁ hW hM hρ h q.Ω hτ hτ₁ i).trans ?_
    calc
      _ = C₁ * 1 * (M * V ^ 3 * (β * X)) := by ring
      _ ≤ (C₁ + C₂) * q.ε⁻¹ * (M * V ^ 3 * (β * X)) := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact mul_le_mul (by linarith) hi zero_le_one (by positivity)
      _ = _ := by ring
  | none =>
    have e₀ := h₂ hW hM hρ h q.Ω hτ hτ₁
    change |smallBallPair W p _ + smallBallPair W _ ψ| ≤ _ at e₀
    rw [directionalBasic_ballField_time, directionalBasic_ballField_time, map_smul,
      smallBallPair_smul_right, smallBallPair_smul_left, ← mul_add, abs_mul, abs_of_pos hi₀]
    refine (mul_le_mul_of_nonneg_left e₀ hi₀.le).trans ?_
    calc
      _ = C₂ * q.ε⁻¹ * (M * V ^ 3 * (β * X)) := by ring
      _ ≤ (C₁ + C₂) * q.ε⁻¹ * (M * V ^ 3 * (β * X)) := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact mul_le_mul_of_nonneg_right (by linarith) hi₀.le
      _ = _ := by ring

end JoinedParams

end NLW
