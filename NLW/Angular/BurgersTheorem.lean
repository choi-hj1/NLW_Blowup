module

public import NLW.Angular.BurgersWave
public import NLW.Angular.BurgersSmall
public import NLW.Angular.BurgersMean

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The smooth incoming Burgers solution and its damping estimate -/

public section

open scoped ContDiff Interval

namespace NLW

/-- The incoming wave has zero integral over a full period before characteristic crossing. -/
theorem integral_burgWave_eq_zero {b n κ : ℝ} {v y : ℝ × ℝ} {a : (ℝ × ℝ) → ℝ}
    (h : |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1) :
    (∫ z in (0 : ℝ)..(2 * Real.pi), burgWave b n v a (κ, y, z)) = 0 := by
  unfold burgWave
  dsimp only
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_cos_burg_inverse_eq_zero h, mul_zero, zero_mul]

/-- The angular derivative estimate for the inverse gives a bound on the sum
of the wave value and angular derivative, with its exact damping factor. -/
theorem abs_burgWave_add_abs_deriv_angle_le {b n κ : ℝ} {v y : ℝ × ℝ} {a : (ℝ × ℝ) → ℝ}
    (h : |n * a (y - (κ - 1) • v) * burgIntegral b κ| ≤ 1 / 4) (z : ℝ) :
    |burgWave b n v a (κ, y, z)| + |deriv (fun w => burgWave b n v a (κ, y, w)) z| ≤
      (7 / 3) * |a (y - (κ - 1) • v)| * Real.exp (-b * (κ - 1)) := by
  let A := a (y - (κ - 1) • v)
  let t := n * A * burgIntegral b κ
  let D := Real.exp (-b * (κ - 1))
  let f := fun w => Real.cos (burgInverse (t, w))
  have hD : 0 < D := Real.exp_pos _
  have hsmall : |t| < 1 := h.trans_lt (by norm_num)
  have hvalue : burgWave b n v a (κ, y, z) = A * f z * D := rfl
  have hfunc : (fun w => burgWave b n v a (κ, y, w)) = fun w => A * f w * D := rfl
  have hdiff : DifferentiableAt ℝ f z := (hasDerivAt_burg_inverse_angle hsmall z).cos.differentiableAt
  have hderiv := ((hdiff.hasDerivAt.const_mul A).mul_const D).deriv
  have hcos : |f z| ≤ 1 := Real.abs_cos_le_one _
  have hangle : |deriv f z| ≤ 4 / 3 := abs_deriv_cos_burg_inverse_angle_le h z
  rw [hvalue, hfunc, hderiv]
  calc
    _ = (|A| * |f z| + |A| * |deriv f z|) * D := by
      simp only [abs_mul, abs_of_pos hD, add_mul]
    _ ≤ (|A| * 1 + |A| * (4 / 3)) * D :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hcos (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hangle (abs_nonneg _))) hD.le
    _ = _ := by ring

/-- The characteristic solution is jointly smooth on a half-line beginning
strictly below one. It solves the damped Burgers equation, is periodic and has
zero angular mean, and its value and angular derivative decay at the stated
uniform rate from one onward. -/
theorem exists_incoming_burgWave {N : ℕ} {Λ b n : ℝ} (v : ℝ × ℝ)
    {a : (ℝ × ℝ) → ℝ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N) (hn₁ : 1 ≤ n) (hn₈ : n ≤ 8)
    (hb₁ : Λ ^ 2 / 256 ≤ b) (hb₂ : b ≤ 5 * Λ ^ 2)
    (ha : ContDiff ℝ ∞ a) (hamp : ∀ y, |a y| ≤ 245760 / (Λ ^ 2 * (N : ℝ))) :
    ∃ δ > (0 : ℝ),
      let Q := burgWave b n v a
      ContDiffOn ℝ ∞ Q {p | 1 - δ ≤ p.1} ∧
      (∀ p, 1 - δ ≤ p.1 →
        fderiv ℝ Q p (1, v, n * b ^ 2 * p.1 ^ 2 * Q p) = -b * Q p) ∧
      (∀ y z, Q (1, y, z) = a y * Real.cos z) ∧
      (∀ κ, 1 - δ ≤ κ → ∀ y, Function.Periodic (fun z => Q (κ, y, z)) (2 * Real.pi) ∧
        (∫ z in (0 : ℝ)..(2 * Real.pi), Q (κ, y, z)) = 0) ∧
      ∀ κ, 1 ≤ κ → ∀ y z,
        |Q (κ, y, z)| + |deriv (fun w => Q (κ, y, w)) z| ≤
          (573440 / (Λ ^ 2 * (N : ℝ))) * Real.exp (-(Λ ^ 2 / 256) * (κ - 1)) := by
  obtain ⟨δ, hδ, hquarter⟩ := exists_pos_abs_mul_burgIntegral_le_quarter hΛ hN hb₁ hb₂
  have hb : 0 < b :=
    (div_pos (pow_pos ((by norm_num : (0 : ℝ) < 4).trans_le hΛ) 2) (by norm_num)).trans_le hb₁
  have hsmall {κ : ℝ} (hκ : 1 - δ ≤ κ) (y : ℝ × ℝ) :
      |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1 :=
    (hquarter hn₁ hn₈ (hamp (y - (κ - 1) • v)) hκ).trans_lt (by norm_num)
  refine ⟨δ, hδ, ?_, ?_, burgWave_one b n v a, ?_, ?_⟩
  · intro p hp
    exact (contDiffAt_burgWave ha (hsmall hp p.2.1)).contDiffWithinAt
  · intro p hp
    exact fderiv_burgWave_apply_characteristic ha hb (hsmall hp p.2.1)
  · intro κ hκ y
    exact ⟨periodic_burgWave (hsmall hκ y), integral_burgWave_eq_zero (hsmall hκ y)⟩
  · intro κ hκ y z
    have hκδ := (sub_le_self (1 : ℝ) hδ.le).trans hκ
    have hA := hamp (y - (κ - 1) • v)
    have hv := abs_burgWave_add_abs_deriv_angle_le
      (hquarter hn₁ hn₈ hA hκδ) (v := v) (a := a) (y := y) (n := n) z
    have hexp : Real.exp (-b * (κ - 1)) ≤ Real.exp (-(Λ ^ 2 / 256) * (κ - 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb₁) (sub_nonneg.mpr hκ))
    apply hv.trans
    calc
      _ ≤ (7 / 3) * (245760 / (Λ ^ 2 * (N : ℝ))) * Real.exp (-(Λ ^ 2 / 256) * (κ - 1)) :=
        mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left hA (by norm_num)) hexp
          (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.exp_pos _).le
      _ = _ := by ring

end NLW
