module

public import NLW.Radial.JoinedLinearDefsWave
public import NLW.Radial.JoinedLinearOrderAverage

import all NLW.Radial.Asymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The charts are small compared to the sphere

Lemma 5.5, step 4 of the proof. The radius `J / ε` of the sphere of the outer variables is
exponentially large in `1 / ε`, and the charts have the radius `6 D / ε` with `D = ε ^ (-1/256)`.
Hence for small `ε`, with an absolute bound, the charts are contained in small parts of the sphere,
and the curvature of the sphere is negligible in the charts.
-/

public section

namespace NLW

namespace JoinedParams

variable {q : JoinedParams}

theorem one_le_chartRadius (q : JoinedParams) : 1 ≤ q.chartRadius :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos q.eps_pos q.eps_lt_one.le (by norm_num)

theorem chartRadius_le (q : JoinedParams) : q.chartRadius ≤ q.ε⁻¹ ^ 2 := by
  have h : q.ε⁻¹ ^ 2 = q.ε ^ (-2 : ℝ) := by
    rw [Real.rpow_neg q.eps_pos.le, Real.rpow_two, inv_pow]
  rw [h]
  exact Real.rpow_le_rpow_of_exponent_ge q.eps_pos q.eps_lt_one.le (by norm_num)

end JoinedParams

/-- The radius of the sphere is larger than a power of `1 / ε`. -/
theorem JoinedLinearOrderRange.inv_pow_le_S {q : JoinedParams} (h : JoinedLinearOrderRange q)
    (hε : q.ε ≤ 1 / 73728) : 12 * q.ε⁻¹ ^ 3 ≤ q.S := by
  have hε₀ := q.eps_pos
  have hy : 73728 ≤ q.ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε₀, ← one_div]
    exact hε
  have h₁ : q.ε⁻¹ / 4 ≤ radialXi q.α q.L 1 := by
    have h₂ := (abs_le.mp h.log_le).1
    have h₃ := q.alpha_lt
    change _ ≤ Real.log (1 / (q.α * (q.ε ^ 2 * q.ℓ) * 1)) / 2
    rw [mul_one]
    rw [one_div q.ε] at h₂
    linarith only [h₂, h₃, hy]
  have h₂ := Real.pow_div_factorial_le_exp (q.ε⁻¹ / 4) (by positivity) 4
  have h₃ : (q.ε⁻¹ / 4) ^ 4 / (Nat.factorial 4 : ℝ) = q.ε⁻¹ ^ 3 * (q.ε⁻¹ / 6144) := by
    norm_num [Nat.factorial]
    ring
  rw [h₃] at h₂
  have h₄ : 12 * q.ε⁻¹ ^ 3 ≤ q.ε⁻¹ ^ 3 * (q.ε⁻¹ / 6144) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hy]) (by positivity)
  exact h₄.trans (h₂.trans ((Real.exp_le_exp.2 h₁).trans (h.exp_radialXi_le le_rfl)))

/-- Twice the charts are contained in a hemisphere. -/
theorem JoinedLinearOrderRange.chart_le_S {q : JoinedParams} (h : JoinedLinearOrderRange q)
    (hε : q.ε ≤ 1 / 73728) : 12 * q.chartRadius ≤ q.S := by
  have h₁ : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  refine le_trans ?_ (h.inv_pow_le_S hε)
  exact mul_le_mul_of_nonneg_left (q.chartRadius_le.trans
    (pow_le_pow_right₀ h₁ (by norm_num))) (by norm_num)

/-- The change of the metric of the sphere in the charts is smaller than `ε ^ (7/8)`. -/
theorem JoinedLinearOrderRange.chart_metric_le {q : JoinedParams} (h : JoinedLinearOrderRange q)
    (hε : q.ε ≤ 1 / 73728) :
    (q.S ^ 2)⁻¹ * (1 + q.chartRadius) ^ 2 ≤ q.ε ^ (7 / 8 : ℝ) := by
  have hε₀ := q.eps_pos
  have hy : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε₀).2 q.eps_lt_one.le
  have hd := q.one_le_chartRadius
  have h₁ : 1 + q.chartRadius ≤ 2 * q.ε⁻¹ ^ 2 := by linarith only [hd, q.chartRadius_le]
  have h₂ : 0 < q.ε⁻¹ ^ 3 := by positivity
  have h₃ : (1 + q.chartRadius) * q.ε⁻¹ ≤ q.S := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans (le_trans ?_ (h.inv_pow_le_S hε))
    linarith only [h₂, show 2 * q.ε⁻¹ ^ 2 * q.ε⁻¹ = 2 * q.ε⁻¹ ^ 3 by ring]
  have h₄ : 1 + q.chartRadius ≤ q.S * q.ε := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hε₀] at h₃
  have hS : 0 < q.S := q.S_pos
  have h₅ : (q.S ^ 2)⁻¹ * (1 + q.chartRadius) ^ 2 ≤ q.ε ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by linarith only [hd]) h₄ 2
  refine h₅.trans ?_
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge hε₀ q.eps_lt_one.le (by norm_num)

end NLW
