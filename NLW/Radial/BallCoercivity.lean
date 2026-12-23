module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Pointwise coercivity for the two ball multipliers

These estimates apply after dividing the bulk terms in Section 5.2 by the positive weight. The
angular vectors are scaled by the square root of the angular coefficient. The second weight's
angular vector also includes its ratio to the first weight.
-/

public section

namespace NLW

/-- The radial and time derivative form after removal of the ball weight. -/
@[expose] noncomputable def ballDerivativeForm (B k γ X Y : ℝ) : ℝ :=
  X ^ 2 + Real.sqrt k * γ * Y ^ 2 + (2 * B - 2 * Real.sqrt k - γ) * X * Y

private theorem ball_mixed_coeff_sq_le {B k γ : ℝ} (hγ : 0 < γ) (hγB : γ ≤ 2 * B)
    (hB : B ≤ 11 / 10) (hclose : (B - Real.sqrt k) ^ 2 ≤ γ / 1000) :
    (B - Real.sqrt k - γ / 2) ^ 2 ≤ 7 / 10 * γ := by
  have hγmax : γ ≤ 11 / 5 := by linarith only [hγB, hB]
  have hγsq : γ ^ 2 ≤ (11 / 5) * γ := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hγmax hγ.le
  nlinarith only [hγsq, hclose, hγ, sq_nonneg (2 * (B - Real.sqrt k) + γ / 4)]

/-- The determinant of the ball derivative form is at least one fifth of `γ`. -/
theorem ball_derivative_det_ge {B k γ : ℝ} (hγ : 0 < γ) (hγB : γ ≤ 2 * B)
    (hB : B ≤ 11 / 10) (hk : 9 / 10 ≤ Real.sqrt k)
    (hclose : (B - Real.sqrt k) ^ 2 ≤ γ / 1000) :
    γ / 5 ≤ Real.sqrt k * γ - (2 * B - 2 * Real.sqrt k - γ) ^ 2 / 4 := by
  have hdiag := mul_le_mul_of_nonneg_right hk hγ.le
  nlinarith only [hdiag, ball_mixed_coeff_sq_le hγ hγB hB hclose]

/-- Completing the square leaves at least one tenth of the weighted sum of the
squares of the radial and time derivatives. -/
theorem ball_derivative_form_coercive {B k γ : ℝ} (hγ : 0 < γ) (hγB : γ ≤ 2 * B)
    (hB : B ≤ 11 / 10) (hk : 9 / 10 ≤ Real.sqrt k)
    (hclose : (B - Real.sqrt k) ^ 2 ≤ γ / 1000) (X Y : ℝ) :
    (X ^ 2 + γ * Y ^ 2) / 10 ≤ ballDerivativeForm B k γ X Y := by
  let d := B - Real.sqrt k - γ / 2
  have hd : d ^ 2 ≤ 7 / 10 * γ := ball_mixed_coeff_sq_le hγ hγB hB hclose
  have hdiag := mul_le_mul_of_nonneg_right hk hγ.le
  have hrem : 0 ≤ (Real.sqrt k - 1 / 10) * γ - (10 / 9) * d ^ 2 := by
    linarith only [hd, hdiag, hγ]
  have hsquare :
      ballDerivativeForm B k γ X Y - (X ^ 2 + γ * Y ^ 2) / 10 =
        (10 / 9) * ((9 / 10) * X + d * Y) ^ 2 +
          ((Real.sqrt k - 1 / 10) * γ - (10 / 9) * d ^ 2) * Y ^ 2 := by
    unfold ballDerivativeForm d
    ring
  apply sub_nonneg.mp
  rw [hsquare]
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg hrem (sq_nonneg _))

open scoped InnerProductSpace

private theorem abs_real_inner_mul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W G : E) (z : ℝ) : |⟪W, G⟫_ℝ * z| ≤ ‖G‖ ^ 2 / 4 + ‖W‖ ^ 2 * z ^ 2 := by
  rw [abs_mul]
  calc
    _ ≤ (‖W‖ * ‖G‖) * |z| :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm W G) (abs_nonneg z)
    _ ≤ _ := by
      have h := two_mul_le_add_sq (‖G‖ / 2) (‖W‖ * |z|)
      rw [mul_pow, sq_abs] at h
      nlinarith only [h]

/-- The two angular errors cost at most half of the coercive derivative,
angular, and potential terms. Here `G` is the scaled angular field gradient,
and `W` and `Z` are the scaled first and second angular weight gradients. -/
theorem ball_angular_errors_absorb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ V : ℝ} {W Z : E} (hWγ : 40 * ‖W‖ ^ 2 ≤ γ) (hWV : 4 * ‖W‖ ^ 2 ≤ V)
    (hZ : ‖Z‖ ^ 2 ≤ 1 / 20) (G : E) (X Y F : ℝ) :
    |⟪W, G⟫_ℝ * (F - Y)| + |⟪Z, G⟫_ℝ * X| ≤
      (X ^ 2 + γ * Y ^ 2) / 20 + ‖G‖ ^ 2 / 2 + V * F ^ 2 / 2 := by
  have hdiff : (F - Y) ^ 2 ≤ 2 * F ^ 2 + 2 * Y ^ 2 := by
    nlinarith only [sq_nonneg (F + Y)]
  have hWdiff := mul_le_mul_of_nonneg_left hdiff (sq_nonneg ‖W‖)
  have hWY := mul_le_mul_of_nonneg_right hWγ (sq_nonneg Y)
  have hWF := mul_le_mul_of_nonneg_right hWV (sq_nonneg F)
  have hZX := mul_le_mul_of_nonneg_right hZ (sq_nonneg X)
  nlinarith only [abs_real_inner_mul_le W G (F - Y), abs_real_inner_mul_le Z G X,
    hWdiff, hWY, hWF, hZX]

/-- The signed ball bulk form retains one twentieth of the weighted derivative
squares and half of the angular and potential terms after both angular errors.
For zero weight gradients, the bounds on their norms reduce to nonnegativity
of the time coefficient and the potential. -/
theorem ball_bulk_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B k γ V : ℝ} {W Z : E}
    (hγ : 0 < γ) (hγB : γ ≤ 2 * B)
    (hB : B ≤ 11 / 10) (hk : 9 / 10 ≤ Real.sqrt k)
    (hclose : (B - Real.sqrt k) ^ 2 ≤ γ / 1000)
    (hWγ : 40 * ‖W‖ ^ 2 ≤ γ) (hWV : 4 * ‖W‖ ^ 2 ≤ V) (hZ : ‖Z‖ ^ 2 ≤ 1 / 20)
    (G : E) (X Y F : ℝ) :
    (X ^ 2 + γ * Y ^ 2) / 20 + ‖G‖ ^ 2 / 2 + V * F ^ 2 / 2 ≤
      ballDerivativeForm B k γ X Y + ‖G‖ ^ 2 + V * F ^ 2 +
        ⟪W, G⟫_ℝ * (F - Y) - ⟪Z, G⟫_ℝ * X := by
  linarith only [ball_derivative_form_coercive hγ hγB hB hk hclose X Y,
    ball_angular_errors_absorb hWγ hWV hZ G X Y F,
    neg_abs_le (⟪W, G⟫_ℝ * (F - Y)), le_abs_self (⟪Z, G⟫_ℝ * X)]

/-- On the angular support, the `ε^5` and `ε^8` bounds suffice to absorb both
angular errors while retaining one twentieth of the weighted derivative
squares and half of the angular and potential terms. -/
theorem ball_bulk_coercive_of_small_angular_weights
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B k γ V ε c : ℝ} {W Z : E}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 < c)
    (hγ : c * ε ^ 5 ≤ γ) (hV : c * ε ^ 8 ≤ V) (hγB : γ ≤ 2 * B)
    (hB : B ≤ 11 / 10) (hk : 9 / 10 ≤ Real.sqrt k)
    (hclose : (B - Real.sqrt k) ^ 2 ≤ γ / 1000)
    (hW : 40 * ‖W‖ ^ 2 ≤ c * ε ^ 8) (hZ : ‖Z‖ ^ 2 ≤ 1 / 20)
    (G : E) (X Y F : ℝ) :
    (X ^ 2 + γ * Y ^ 2) / 20 + ‖G‖ ^ 2 / 2 + V * F ^ 2 / 2 ≤
      ballDerivativeForm B k γ X Y + ‖G‖ ^ 2 + V * F ^ 2 +
        ⟪W, G⟫_ℝ * (F - Y) - ⟪Z, G⟫_ℝ * X := by
  have hγpos : 0 < γ := (mul_pos hc (pow_pos hε 5)).trans_le hγ
  have hpow : ε ^ 8 ≤ ε ^ 5 := by
    rw [show (8 : ℕ) = 5 + 3 by norm_num, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hε.le _) (pow_le_one₀ hε.le hε₁)
  have hWγ : 40 * ‖W‖ ^ 2 ≤ γ :=
    hW.trans ((mul_le_mul_of_nonneg_left hpow hc.le).trans hγ)
  have hWV : 4 * ‖W‖ ^ 2 ≤ V := by
    linarith only [hW.trans hV, sq_nonneg ‖W‖]
  exact ball_bulk_coercive hγpos hγB hB hk hclose hWγ hWV hZ G X Y F

end NLW
