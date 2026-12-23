module

public import NLW.Radial.BallEllipticOperator
public import NLW.Radial.HyperbolicBallCover
public import NLW.Radial.BasicBCloseConnectPairing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The localized weight at hyperbolic distance one

Section 5.1, (5.11). The weight `ρ = (1 + ε ^ (2 N₀) ψ(ξ) e ^ ((2 - 2 ε³) ξ) |ω - ω_*|²)⁻¹`, with
`ω` and `ω_*` on the unit sphere, changes at most by a numerical factor between points of hyperbolic
distance at most one. The factor does not depend on `ε`, on the localization exponent `N₀` or on the
direction `ω_*`.
-/

public section

open scoped ContDiff InnerProductSpace

namespace NLW

private theorem abs_radius_sub_le (x x' : Space) :
    |Real.arsinh ‖x‖ - Real.arsinh ‖x'‖| ≤ hyperbolicChartDist x x' := by
  have h (z : Space) : hyperbolicChartDist z 0 = Real.arsinh ‖z‖ := by
    rw [hyperbolicChartDist, joinedHyperboloidBoost_zero]
  have h₁ := hyperbolicChartDist_triangle x x' 0
  have h₂ := hyperbolicChartDist_triangle x' x 0
  rw [hyperbolicChartDist_comm x' x] at h₂
  rw [h, h] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

private theorem angle_sq_mul_le {x x' : Space} (hx : x ≠ 0) (hx' : x' ≠ 0)
    (h : hyperbolicChartDist x x' ≤ 1) :
    ‖x‖ * ‖x'‖ * ‖‖x‖⁻¹ • x - ‖x'‖⁻¹ • x'‖ ^ 2 ≤ 2 * Real.exp 1 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr' : 0 < ‖x'‖ := norm_pos_iff.mpr hx'
  have hc : Real.cosh (hyperbolicChartDist x x') ≤ Real.exp 1 + 1 := by
    have h₁ : Real.cosh (hyperbolicChartDist x x') ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (hyperbolicChartDist_nonneg x x'), abs_one]
      exact h
    refine h₁.trans ?_
    rw [Real.cosh_eq]
    have h₂ := Real.exp_pos 1
    have h₃ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith only [h₂, h₃]
  rw [hyperbolicChartDist, cosh_arsinh_norm_joinedHyperboloidBoost] at hc
  have ht : 1 + ‖x‖ * ‖x'‖ ≤ joinedHyperboloidTime x * joinedHyperboloidTime x' := by
    rw [joinedHyperboloidTime, joinedHyperboloidTime, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    linarith only [sq_nonneg (‖x‖ - ‖x'‖),
      show (1 + ‖x‖ ^ 2) * (1 + ‖x'‖ ^ 2) - (1 + ‖x‖ * ‖x'‖) ^ 2 = (‖x‖ - ‖x'‖) ^ 2 by ring]
  have he : ‖x‖ * ‖x'‖ * ‖‖x‖⁻¹ • x - ‖x'‖⁻¹ • x'‖ ^ 2 = 2 * (‖x‖ * ‖x'‖ - ⟪x, x'⟫_ℝ) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, norm_inv, norm_inv, norm_norm, norm_norm,
      inv_mul_cancel₀ hr.ne', inv_mul_cancel₀ hr'.ne', real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  rw [he]
  linarith only [hc, ht]

private theorem exp_le_four_mul_sinh {s : ℝ} (hs : 1 ≤ s) : Real.exp s ≤ 4 * Real.sinh s := by
  rw [Real.sinh_eq]
  have h₁ : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs])
  have h₂ := Real.add_one_le_exp s
  linarith only [h₁, h₂, hs]

private theorem unit_sub_sq_le {x ystar : Space} (hy : ‖ystar‖ = 1) :
    ‖‖x‖⁻¹ • x - ystar‖ ^ 2 ≤ 4 := by
  have h : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have h₁ := (norm_sub_le (‖x‖⁻¹ • x) ystar).trans (add_le_add h hy.le)
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans (by norm_num)

/-- The numerical factor between the values of the localized weight. -/
@[expose] noncomputable def ballWeightFactor : ℝ := 1 + 4 * Real.exp 6 + 66 * Real.exp 2

theorem one_le_ballWeightFactor : 1 ≤ ballWeightFactor := by
  unfold ballWeightFactor
  linarith only [Real.exp_pos 6, Real.exp_pos 2]

private theorem angular_term_le {ε c : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    {ψ : ℝ → ℝ} (hψ : IsBallAngularCutoff ψ) (hψ₁ : ∀ s, ψ s ≤ 1) {ystar : Space}
    (hy : ‖ystar‖ = 1) {x x' : Space} (h : hyperbolicChartDist x x' ≤ 1) :
    let a := fun x : Space => c * ψ (Real.arsinh ‖x‖) *
      Real.exp ((2 - 2 * ε ^ 3) * Real.arsinh ‖x‖) * ‖‖x‖⁻¹ • x - ystar‖ ^ 2
    1 + a x' ≤ ballWeightFactor * (1 + a x) := by
  intro a
  have ha : 0 ≤ a x :=
    mul_nonneg (mul_nonneg (mul_nonneg hc (hψ.nonneg _)) (Real.exp_pos _).le) (sq_nonneg _)
  have hk₀ : 0 ≤ 2 - 2 * ε ^ 3 := by linarith only [pow_le_one₀ (n := 3) hε hε₁]
  have hk₂ : 2 - 2 * ε ^ 3 ≤ 2 := by linarith only [pow_nonneg hε 3]
  have hs := abs_sub_le_iff.mp ((abs_radius_sub_le x x').trans h)
  have hs₀ : 0 ≤ Real.arsinh ‖x'‖ := Real.arsinh_nonneg_iff.mpr (norm_nonneg _)
  have hcψ (s : ℝ) : c * ψ s ≤ 1 :=
    (mul_le_mul hc₁ (hψ₁ s) (hψ.nonneg s) zero_le_one).trans_eq (one_mul 1)
  have he₆ := Real.exp_pos 6
  have he₂ := Real.exp_pos 2
  have he₁ := Real.exp_pos 1
  rcases le_total (Real.arsinh ‖x'‖) 3 with h₃ | h₃
  · have h₁ : a x' ≤ 1 * Real.exp 6 * 4 := by
      refine mul_le_mul (mul_le_mul (hcψ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le one_pos.le)
        (unit_sub_sq_le hy) (sq_nonneg _) (by positivity)
      exact (mul_le_mul hk₂ h₃ hs₀ zero_le_two).trans (by norm_num)
    refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans one_le_ballWeightFactor)
      (le_add_of_nonneg_right ha))
    unfold ballWeightFactor
    linarith only [h₁, he₂]
  · have h₂ : 2 ≤ Real.arsinh ‖x‖ := by linarith only [h₃, hs.2]
    have hx : x ≠ 0 := by
      rintro rfl
      rw [norm_zero, Real.arsinh_zero] at h₂
      norm_num at h₂
    have hx' : x' ≠ 0 := by
      rintro rfl
      rw [norm_zero, Real.arsinh_zero] at h₃
      norm_num at h₃
    set s := Real.arsinh ‖x‖ with hsdef
    set s' := Real.arsinh ‖x'‖ with hsdef'
    have hψx : ψ s = 1 := hψ.one _ h₂
    have hψx' : ψ s' = 1 := hψ.one _ (by linarith only [h₃])
    set d := ‖‖x‖⁻¹ • x - ystar‖
    set d' := ‖‖x'‖⁻¹ • x' - ystar‖
    set t := ‖‖x‖⁻¹ • x - ‖x'‖⁻¹ • x'‖
    have hd : d' ≤ d + t := by
      have h₄ := norm_sub_le_norm_sub_add_norm_sub (‖x'‖⁻¹ • x') (‖x‖⁻¹ • x) ystar
      rw [norm_sub_rev (‖x'‖⁻¹ • x') (‖x‖⁻¹ • x)] at h₄
      exact h₄.trans_eq (add_comm _ _)
    have hd₂ : d' ^ 2 ≤ 2 * d ^ 2 + 2 * t ^ 2 := by
      have h₄ := pow_le_pow_left₀ (norm_nonneg _) hd 2
      linarith only [h₄, sq_nonneg (d - t), show (d + t) ^ 2 + (d - t) ^ 2 = 2 * d ^ 2 + 2 * t ^ 2 by ring]
    have hE : Real.exp ((2 - 2 * ε ^ 3) * s') ≤ Real.exp 2 * Real.exp ((2 - 2 * ε ^ 3) * s) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h₄ := mul_le_mul_of_nonneg_left (show s' ≤ s + 1 by linarith only [hs.2]) hk₀
      linarith only [h₄, hk₂]
    have hT : Real.exp ((2 - 2 * ε ^ 3) * s') * t ^ 2 ≤ 32 * Real.exp 2 := by
      have he : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
      have h₄ : Real.exp ((2 - 2 * ε ^ 3) * s') ≤ Real.exp 1 * (Real.exp s * Real.exp s') := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h₅ := mul_le_mul_of_nonneg_right hk₂ hs₀
        linarith only [h₅, hs.2]
      have h₅ : Real.exp s * Real.exp s' ≤ 16 * (‖x‖ * ‖x'‖) := by
        have h₆ := exp_le_four_mul_sinh (show 1 ≤ s by linarith only [h₂])
        have h₇ := exp_le_four_mul_sinh (show 1 ≤ s' by linarith only [h₃])
        rw [hsdef, Real.sinh_arsinh] at h₆
        rw [hsdef', Real.sinh_arsinh] at h₇
        refine (mul_le_mul h₆ h₇ (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      have h₆ := angle_sq_mul_le hx hx' h
      calc
        _ ≤ Real.exp 1 * (16 * (‖x‖ * ‖x'‖)) * t ^ 2 := mul_le_mul_of_nonneg_right
          (h₄.trans (mul_le_mul_of_nonneg_left h₅ he₁.le)) (sq_nonneg _)
        _ = Real.exp 1 * 16 * (‖x‖ * ‖x'‖ * t ^ 2) := by ring
        _ ≤ Real.exp 1 * 16 * (2 * Real.exp 1) := mul_le_mul_of_nonneg_left h₆ (by positivity)
        _ = 32 * (Real.exp 1 * Real.exp 1) := by ring
        _ = _ := by rw [he]
    have hax : a x = c * (Real.exp ((2 - 2 * ε ^ 3) * s) * d ^ 2) := by
      change c * ψ s * _ * d ^ 2 = _
      rw [hψx]
      ring
    have hax' : a x' ≤ 2 * Real.exp 2 * a x + 64 * Real.exp 2 := by
      have h₄ : a x' = c * (Real.exp ((2 - 2 * ε ^ 3) * s') * d' ^ 2) := by
        change c * ψ s' * _ * d' ^ 2 = _
        rw [hψx']
        ring
      rw [h₄, hax]
      have h₅ := mul_le_mul_of_nonneg_left hd₂ (Real.exp_pos ((2 - 2 * ε ^ 3) * s')).le
      have h₆ := mul_le_mul_of_nonneg_right hE (sq_nonneg d)
      have h₇ : Real.exp ((2 - 2 * ε ^ 3) * s') * d' ^ 2 ≤
          2 * Real.exp 2 * (Real.exp ((2 - 2 * ε ^ 3) * s) * d ^ 2) + 64 * Real.exp 2 := by
        linarith only [h₅, h₆, hT]
      have h₈ := mul_le_mul_of_nonneg_left h₇ hc
      have h₉ := mul_le_mul_of_nonneg_right hc₁ (show 0 ≤ 64 * Real.exp 2 by positivity)
      linarith only [h₈, h₉]
    unfold ballWeightFactor
    have h₄ := mul_nonneg he₆.le ha
    have h₅ := mul_nonneg he₂.le ha
    linarith only [hax', ha, h₄, h₅, he₆, he₂]

/-- Section 5.1, (5.11), for the weight `ρ`: at hyperbolic distance at most one its values differ at
most by a numerical factor, for all `0 ≤ ε ≤ 1`, all localization exponents `N₀` and all directions
`ω_*`. -/
theorem hyperbolicBallRho_le_of_dist_le_one {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (N₀ : ℕ)
    {ψ : ℝ → ℝ} (hψ : IsBallAngularCutoff ψ) (hψ₁ : ∀ s, ψ s ≤ 1) {ystar : Space}
    (hy : ‖ystar‖ = 1) {x x' : Space} (h : hyperbolicChartDist x x' ≤ 1) :
    hyperbolicBallRho ε N₀ ψ ystar x ≤ ballWeightFactor * hyperbolicBallRho ε N₀ ψ ystar x' := by
  have h₁ := angular_term_le hε hε₁ (pow_nonneg hε (2 * N₀)) (pow_le_one₀ hε hε₁) hψ hψ₁ hy h
  have hp := hyperbolicBallRho_pos ε N₀ hψ.nonneg ystar x
  have hp' := hyperbolicBallRho_pos ε N₀ hψ.nonneg ystar x'
  unfold hyperbolicBallRho at hp hp' ⊢
  have hp₁ := inv_pos.mp hp
  have hp₂ := inv_pos.mp hp'
  rw [← div_eq_mul_inv, le_div_iff₀ hp₂, inv_mul_le_iff₀ hp₁]
  exact h₁.trans_eq (mul_comm _ _)

end NLW
