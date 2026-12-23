module

public import NLW.Acoustic.VanishCloseReadoutPaths
public import NLW.Radial.Field
import NLW.Radial.Bounds
import NLW.Radial.Estimates
import NLW.Scalar.CoreReferenceGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic slope of the circumference of the radial core

(7.24). The radial core has the slope (`𝔥` in the paper) `Γ = (coth ξ - v v' / W) / W` with `W = 1 -
v²`. The radial equation bounds it below by `1 / 4`, by a quarter of `v' / W`, and by `2 e^{-2ξ} /
W²`. The last bound is the one that absorbs errors at the scale `1 / W²`.

* `radial_core_slope_bounds`: the three lower bounds.
* `coth_vanishCloseHyperbolic`, `exp_vanishCloseHyperbolic`: the hyperbolic
  radius of a similarity radius.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NLW

theorem exp_vanishCloseHyperbolic {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Real.exp (-2 * vanishCloseHyperbolic r) = (1 - r) / (1 + r) := by
  have hm : 0 < 1 - r := sub_pos.mpr hr₁
  have hp : 0 < 1 + r := by positivity
  rw [vanishCloseHyperbolic, show -2 * (Real.log ((1 + r) / (1 - r)) / 2) =
    -Real.log ((1 + r) / (1 - r)) by ring, ← Real.log_inv, inv_div, Real.exp_log (div_pos hm hp)]

theorem vanishCloseHyperbolic_pos {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    0 < vanishCloseHyperbolic r := by
  refine half_pos (Real.log_pos ?_)
  rw [one_lt_div (sub_pos.mpr hr₁)]
  linarith only [hr]

theorem coth_vanishCloseHyperbolic {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Real.coth (vanishCloseHyperbolic r) = r⁻¹ := by
  set x := vanishCloseHyperbolic r
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (vanishCloseHyperbolic_pos hr hr₁)
  have he := exp_vanishCloseHyperbolic hr.le hr₁
  change Real.exp (-2 * x) = _ at he
  have hp : (1 + r) ≠ 0 := by positivity
  have h₁ : Real.exp (-x) = Real.exp x * Real.exp (-2 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.coth_eq_cosh_div_sinh, div_eq_iff hs.ne', Real.cosh_eq, Real.sinh_eq, h₁, he]
  have := hr.ne'
  field_simp
  ring

/-- **Lower bounds for the slope of the radial core** (7.24). -/
theorem radial_core_slope_bounds {α s : ℝ} {v : ℝ → ℝ} (hα : 0 < α) (hα₁ : α ≤ 1 / 2)
    (hs : 0 < s) (hv : ContDiffOn ℝ ∞ v (Ioi (-s))) (hzero : deriv v 0 = 2 * (1 - α) / 3)
    (hfield : ∀ x > 0, 0 < v x ∧ v x < 1 - α ∧ HasDerivAt v (radialField α x (v x)) x)
    {x : ℝ} (hx : 0 < x) :
    let W := 1 - v x ^ 2
    let Γ := (Real.coth x - v x * deriv v x / W) / W
    α ≤ W ∧ 0 < v x ∧ 0 ≤ deriv v x ∧ deriv v x ≤ 2 * W ∧ v x * Real.coth x ≤ 1 ∧
      1 / 4 ≤ Γ ∧ deriv v x / W ≤ 4 * Γ ∧ 2 * Real.exp (-2 * x) / W ^ 2 ≤ Γ := by
  intro W Γ
  have hα' : α < 1 := by linarith only [hα₁]
  obtain ⟨hW, -, hr, hrle, -, ha, -, -⟩ :=
    core_radial_reference_bounds hα hα₁ hs hv hzero hfield hx
  change α ≤ W at hW
  change deriv v x ≤ 2 * W at hrle
  obtain ⟨heq, -⟩ := radial_solution_estimates hα hα' hs hv hzero hfield x hx
  obtain ⟨hvp, hvb, -⟩ := hfield x hx
  obtain ⟨hA, hA₁⟩ := radial_coefficient_bounds hα hα' hvp.le hvb.le
  rw [← Real.coth_eq_cosh_div_sinh] at heq
  let A := (1 - (1 + 2 * α) * v x ^ 2) / W
  let c := Real.coth x
  let u := v x
  let u' := deriv v x
  change A * u' = 2 * (1 - α) - 2 * u * c at heq
  change 0 < A at hA
  change A ≤ 1 at hA₁
  have hWp : 0 < W := hα.trans_le hW
  have hu₁ : u < 1 := hvb.trans (sub_lt_self 1 hα)
  have hsinh := Real.sinh_pos_iff.mpr hx
  -- the hyperbolic cotangent
  have hcoth : 2 * Real.exp (-2 * x) ≤ c - 1 := by
    have he : 2 * Real.sinh x ≤ Real.exp x := by
      rw [Real.sinh_eq]
      linarith only [Real.exp_nonneg (-x)]
    change _ ≤ Real.coth x - 1
    rw [Real.coth_eq_cosh_div_sinh, div_sub_one hsinh.ne', Real.cosh_sub_sinh]
    apply (le_div_iff₀ hsinh).2
    calc
      _ = Real.exp (-2 * x) * (2 * Real.sinh x) := by ring
      _ ≤ Real.exp (-2 * x) * Real.exp x := mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hc : 1 ≤ c := by linarith only [hcoth, Real.exp_nonneg (-2 * x)]
  let G := c - u * u' / W
  let N := (1 + (1 - 2 * α) * u ^ 2) * (c - 1) + (1 - u) * (1 - (1 - 2 * α) * u)
  have hid : A * (W * G) = N := by
    have hAW : A * W = 1 - (1 + 2 * α) * u ^ 2 := div_mul_cancel₀ _ hWp.ne'
    have hG : W * G = W * c - u * u' := by
      change W * (c - u * u' / W) = _
      have := hWp.ne'
      field_simp
    rw [hG]
    linear_combination c * hAW - u * heq
  have hαu : 0 ≤ (1 - 2 * α) * u ^ 2 :=
    mul_nonneg (by linarith only [hα₁]) (sq_nonneg _)
  have hN₁ : (1 - u) ^ 2 + (c - 1) ≤ N := by
    have h1 : 0 ≤ (1 - 2 * α) * u ^ 2 * (c - 1) := mul_nonneg hαu (sub_nonneg.mpr hc)
    have h2 : 0 ≤ (1 - u) * (2 * α * u) :=
      mul_nonneg (sub_pos.mpr hu₁).le (mul_nonneg (mul_nonneg zero_le_two hα.le) hvp.le)
    change _ ≤ (1 + (1 - 2 * α) * u ^ 2) * (c - 1) + (1 - u) * (1 - (1 - 2 * α) * u)
    linarith only [h1, h2]
  have hN₀ : 0 ≤ N := (add_nonneg (sq_nonneg _) (sub_nonneg.mpr hc)).trans hN₁
  have hWG : N ≤ W * G := by
    have h0 : 0 ≤ W * G := by
      by_contra h
      have := mul_neg_of_pos_of_neg hA (not_le.mp h)
      rw [hid] at this
      linarith only [this, hN₀]
    rw [← hid]
    exact mul_le_of_le_one_left h0 hA₁
  have hΓ (t : ℝ) (ht : t ≤ W * G) : t / W ^ 2 ≤ Γ := by
    change _ ≤ G / W
    rw [div_le_div_iff₀ (pow_pos hWp 2) hWp]
    nlinarith only [mul_le_mul_of_nonneg_right ht hWp.le]
  have hWu : W = (1 - u) * (1 + u) := by
    change 1 - v x ^ 2 = (1 - v x) * (1 + v x)
    ring
  have hW₂ : W ≤ 2 * (1 - u) := by
    rw [hWu]
    nlinarith only [mul_nonneg (sub_pos.mpr hu₁).le (sub_pos.mpr hu₁).le]
  refine ⟨hW, hvp, hr, hrle, ha, ?_, ?_, ?_⟩
  · refine le_trans ?_ (hΓ ((1 - u) ^ 2)
      ((le_add_of_nonneg_right (sub_nonneg.mpr hc)).trans (hN₁.trans hWG)))
    rw [le_div_iff₀ (pow_pos hWp 2)]
    have := pow_le_pow_left₀ hWp.le hW₂ 2
    linarith only [this]
  · have h₁ : u' * W ≤ 4 * (W * G) := by
      have h₂ : A * (u' * W) ≤ A * (4 * (W * G)) := by
        have e₁ : A * (u' * W) = (2 * (1 - α) - 2 * u * c) * W := by rw [← heq]; ring
        have e₂ : A * (4 * (W * G)) = 4 * N := by rw [← hid]; ring
        rw [e₁, e₂]
        have h₃ : 2 * (1 - α) - 2 * u * c ≤ 2 * (1 - u) := by
          have := mul_le_mul_of_nonneg_left hc hvp.le
          linarith only [this, hα]
        have h₄ := mul_le_mul h₃ hW₂ hWp.le (mul_nonneg zero_le_two (sub_pos.mpr hu₁).le)
        linarith only [h₄, hN₁, hc]
      exact le_of_mul_le_mul_left h₂ hA
    change u' / W ≤ 4 * (G / W)
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hWp]
    exact le_of_mul_le_mul_right (by linarith only [h₁]) hWp
  · exact hΓ _ ((hcoth.trans (le_add_of_nonneg_left (sq_nonneg (1 - u)))).trans (hN₁.trans hWG))

end NLW
