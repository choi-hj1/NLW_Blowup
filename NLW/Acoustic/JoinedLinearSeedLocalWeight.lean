module

public import NLW.Radial.JoinedLinearDefsMeasure
public import NLW.Radial.HyperbolicBallCover
import NLW.Radial.PrincipalSmallBallKernel
import NLW.Radial.SmallProductBallEnergy
import NLW.Radial.BasicBCloseConnectBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The localized weight on a hyperbolic ball in the direction of its center

Lemma 5.2(i). Let `c` be a point of the ball and let the weight have its center in the direction of
`c`. On the hyperbolic ball of radius one about `c` both weights, the one on the ball and the one on
the outer interval (at the directions of the points with `ξ ≥ ξ(x_c)`), are bounded below by a
positive number which does not depend on `c` or on any parameter.
-/

public section

open scoped InnerProductSpace

namespace NLW

open Classical in
/-- The direction of the center `c`, and the point `y₀` for `c = 0`. -/
@[expose] noncomputable def seedPole (y₀ : UnitSphere) (c : Space) : UnitSphere :=
  if h : c = 0 then y₀ else ⟨‖c‖⁻¹ • c, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h)⟩

private theorem coe_seedPole (y₀ : UnitSphere) {c : Space} (h : c ≠ 0) :
    (seedPole y₀ c : Space) = ‖c‖⁻¹ • c := by
  rw [seedPole, dite_eq_right h]

/-- The angular distance of the direction `ω` of `Y` and the direction `ω_c` of the center `c`: `|Y|
|c| |ω - ω_c|² ≤ 2 (cosh d - 1)`, where `d` is the hyperbolic distance. -/
private theorem sinh_mul_le {Y c : Space} (hY : Y ≠ 0) (hc : c ≠ 0) :
    ‖Y‖ * ‖c‖ * ‖‖Y‖⁻¹ • Y - ‖c‖⁻¹ • c‖ ^ 2 ≤ 2 * (Real.cosh (hyperbolicChartDist Y c) - 1) := by
  have hY₀ := norm_pos_iff.2 hY
  have hc₀ := norm_pos_iff.2 hc
  have h₁ : Real.cosh (hyperbolicChartDist Y c) =
      joinedHyperboloidTime Y * joinedHyperboloidTime c - ⟪Y, c⟫_ℝ := by
    rw [← smallCosh, ← time_boost_eq_smallCosh, hyperbolicChartDist, Real.cosh_arsinh,
      joinedHyperboloidTime]
  have hu : ‖‖Y‖⁻¹ • Y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hY
  have hv : ‖‖c‖⁻¹ • c‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hc
  have h₂ : ‖Y‖ * ‖c‖ * ‖‖Y‖⁻¹ • Y - ‖c‖⁻¹ • c‖ ^ 2 = 2 * (‖Y‖ * ‖c‖) - 2 * ⟪Y, c⟫_ℝ := by
    rw [norm_sub_sq_real, hu, hv, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  have h₃ : 1 + ‖Y‖ * ‖c‖ ≤ joinedHyperboloidTime Y * joinedHyperboloidTime c := by
    unfold joinedHyperboloidTime
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [sq_nonneg (‖Y‖ - ‖c‖)]
  rw [h₂, h₁]
  linarith only [h₃]

private theorem exp_le_sinh {s : ℝ} (hs : 1 ≤ s) : Real.exp s ≤ 4 * Real.sinh s := by
  have h₁ : 2 ≤ Real.exp s := by linarith only [Real.add_one_le_exp s, hs]
  have h₂ : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hs])
  rw [Real.sinh_eq]
  linarith only [h₁, h₂]

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h₁ : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith only [Real.add_one_le_exp (-(1 / 2) : ℝ)]
  have h₂ : Real.exp 1 * (Real.exp (-(1 / 2)) * Real.exp (-(1 / 2))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    norm_num
  nlinarith only [h₁, h₂, Real.exp_pos 1, mul_self_le_mul_self (by norm_num) h₁]

/-- On the hyperbolic ball of radius one about `c` the direction is at distance at most a multiple
of `e^(-ξ)` from the direction of `c`. -/
theorem exp_mul_seedPole_le (y₀ : UnitSphere) {Y c : Space} (h : hyperbolicChartDist Y c ≤ 1) :
    Real.exp (2 * Real.arsinh ‖Y‖) * ‖‖Y‖⁻¹ • Y - (seedPole y₀ c : Space)‖ ^ 2 ≤ 3000 := by
  set s := Real.arsinh ‖Y‖ with hs
  have hsY : Real.sinh s = ‖Y‖ := Real.sinh_arsinh _
  have hexp : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [two_mul, Real.exp_add]
  have he := Real.exp_pos s
  rcases le_or_gt s 2 with hs₂ | hs₂
  · have h₁ : ‖‖Y‖⁻¹ • Y - (seedPole y₀ c : Space)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h₂ : ‖‖Y‖⁻¹ • Y‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_le_one
      have h₃ : ‖(seedPole y₀ c : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 (seedPole y₀ c).2
      linarith only [h₂, h₃]
    have h₂ : Real.exp s ≤ 16 := by
      have h₃ : Real.exp s ≤ Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith only [hs₂])
      nlinarith only [h₃, exp_one_le_four, Real.exp_pos 1]
    have h₃ : ‖‖Y‖⁻¹ • Y - (seedPole y₀ c : Space)‖ ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      linarith only [this]
    have h₄ : Real.exp (2 * s) ≤ 256 := by
      rw [hexp]
      nlinarith only [h₂, he]
    exact (mul_le_mul h₄ h₃ (sq_nonneg _) (by norm_num)).trans (by norm_num)
  · have hdist : s ≤ Real.arsinh ‖c‖ + 1 := by
      have h₁ := hyperbolicChartDist_triangle Y c 0
      rw [hyperbolicChartDist_zero, hyperbolicChartDist_zero] at h₁
      linarith only [h₁, h]
    set t := Real.arsinh ‖c‖ with ht
    have htc : Real.sinh t = ‖c‖ := Real.sinh_arsinh _
    have hY : Y ≠ 0 := by
      rintro rfl
      rw [hs, norm_zero, Real.arsinh_zero] at hs₂
      linarith only [hs₂]
    have hc : c ≠ 0 := by
      rintro rfl
      rw [ht, norm_zero, Real.arsinh_zero] at hdist
      linarith only [hs₂, hdist]
    have h₁ := sinh_mul_le hY hc
    rw [coe_seedPole y₀ hc]
    set A := ‖‖Y‖⁻¹ • Y - ‖c‖⁻¹ • c‖ ^ 2 with hA
    have hA₀ : 0 ≤ A := sq_nonneg _
    have h₂ : Real.exp s ≤ 4 * ‖Y‖ := by
      rw [← hsY]
      exact exp_le_sinh (by linarith only [hs₂])
    have h₃ : Real.exp s ≤ 16 * ‖c‖ := by
      have h₄ := exp_le_sinh (s := t) (by linarith only [hs₂, hdist])
      rw [htc] at h₄
      have h₅ : Real.exp s ≤ Real.exp t * Real.exp 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 hdist
      nlinarith only [h₄, h₅, exp_one_le_four, Real.exp_pos t]
    have h₄ : Real.cosh (hyperbolicChartDist Y c) ≤ 3 := by
      have h₅ : Real.cosh (hyperbolicChartDist Y c) ≤ Real.cosh 1 := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (hyperbolicChartDist_nonneg _ _), abs_one]
        exact h
      refine h₅.trans ?_
      rw [Real.cosh_eq]
      have h₇ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      linarith only [exp_one_le_four, h₇]
    have h₅ : Real.exp s * Real.exp s ≤ 64 * (‖Y‖ * ‖c‖) := by
      have := mul_le_mul h₂ h₃ he.le (by positivity)
      linarith only [this]
    rw [hexp]
    have h₆ := mul_le_mul_of_nonneg_right h₅ hA₀
    linarith only [h₁, h₄, h₆]

namespace JoinedParams

variable (q : JoinedParams)

private theorem one_le_mul_inv {a : ℝ} (ha : 0 ≤ a) (h : a ≤ 3000) : 1 ≤ 3001 * (1 + a)⁻¹ := by
  rw [← div_eq_mul_inv, one_le_div (by linarith)]
  linarith

/-- Lemma 5.2(i): the weight on the ball with center in the direction of `c` is bounded below on the
hyperbolic ball of radius one about `c`. -/
theorem one_le_mul_ballWeight_seedPole (y₀ : UnitSphere) {Y c : Space}
    (h : hyperbolicChartDist Y c ≤ 1) : 1 ≤ 3001 * q.ballWeight (some (seedPole y₀ c)) Y := by
  have hr₀ : 0 ≤ Real.arsinh ‖Y‖ := Real.arsinh_nonneg_iff.2 (norm_nonneg _)
  have hc := joinedBallCutoff_mem_Icc (Real.arsinh ‖Y‖)
  have he : 0 ≤ q.ε ^ (2 * q.N₀) := pow_nonneg q.eps_pos.le _
  have he₁ : q.ε ^ (2 * q.N₀) ≤ 1 := pow_le_one₀ q.eps_pos.le q.eps_lt_one.le
  have hexp : Real.exp ((2 - 2 * q.ε ^ 3) * Real.arsinh ‖Y‖) ≤ Real.exp (2 * Real.arsinh ‖Y‖) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith only [mul_nonneg (pow_pos q.eps_pos 3).le hr₀]
  refine one_le_mul_inv (mul_nonneg (mul_nonneg (mul_nonneg he hc.1) (Real.exp_pos _).le)
    (sq_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (exp_mul_seedPole_le y₀ h)
  refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans hexp
  exact (mul_le_of_le_one_left hc.1 he₁).trans hc.2

/-- Lemma 5.2(i): the weight on the outer interval with center in the direction of `c` is bounded
below at the directions of the points beyond the interface in the hyperbolic ball of radius one
about `c`. -/
theorem one_le_mul_outerWeight_seedPole (y₀ : UnitSphere) {Y c : Space} (θ : ℝ × ℝ)
    (h : hyperbolicChartDist Y c ≤ 1) (hY : q.xiCut ≤ Real.arsinh ‖Y‖) :
    1 ≤ 3001 * q.outerWeight (some (seedPole y₀ c)) (θ, ‖Y‖⁻¹ • Y) := by
  have he : 0 ≤ q.ε ^ q.N₀ := pow_nonneg q.eps_pos.le _
  have he₁ : q.ε ^ q.N₀ ≤ 1 := pow_le_one₀ q.eps_pos.le q.eps_lt_one.le
  refine one_le_mul_inv (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (exp_mul_seedPole_le y₀ h)
  rw [mul_pow, ← Real.exp_natCast_mul]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ he he₁)).trans
    (Real.exp_le_exp.2 ?_)
  have h₁ := mul_nonneg (pow_pos q.eps_pos 3).le q.xiCut_pos.le
  change ((2 : ℕ) : ℝ) * ((1 - q.ε ^ 3) * q.xiCut) ≤ _
  push_cast
  linarith only [h₁, hY]

end JoinedParams

end NLW
