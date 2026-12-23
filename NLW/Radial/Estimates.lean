module

public import NLW.Radial.Comparison
public import NLW.Radial.Field
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import NLW.Radial.Bounds
import NLW.Radial.Increasing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Monotonicity and comparison bounds for the regular radial slope -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private theorem radial_equation_of_field {α x : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hv : 0 ≤ v x) (hvb : v x ≤ 1 - α)
    (hd : HasDerivAt v (radialField α x (v x)) x) :
    (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x =
      2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x) := by
  obtain ⟨hnumLower, hnumLe⟩ := radial_coefficient_numerator_bounds hα hα₁ hv hvb
  have hnum := hnumLower.trans_le hnumLe
  have hvalue : v x < 1 := hvb.trans_lt (sub_lt_self 1 hα)
  have hden : 0 < 1 - (v x) ^ 2 := sub_pos.mpr (by
    simpa only [one_pow] using (pow_lt_pow_left₀ hvalue hv (by decide : (2 : ℕ) ≠ 0)))
  rw [hd.deriv, radialField]
  field_simp [hnum.ne', hden.ne']

/-- A regular solution of the radial field equation in the open slope interval
has strictly positive derivative and lies between the two reference profiles
at every positive radius. -/
theorem radial_solution_estimates {α s : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hs : 0 < s) (hv : ContDiffOn ℝ ∞ v (Ioi (-s)))
    (hderiv0 : deriv v 0 = 2 * (1 - α) / 3)
    (hfield : ∀ x : ℝ, 0 < x → 0 < v x ∧ v x < 1 - α ∧ HasDerivAt v (radialField α x (v x)) x) :
    ∀ x : ℝ, 0 < x →
      ((1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x =
        2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x)) ∧
      0 < deriv v x ∧ deriv v x ≤ 2 * (1 - v x) ∧
      (1 - α) * radialReference x ≤ v x ∧ v x ≤ radialReference x := by
  have hEquation (x : ℝ) (hx : 0 < x) :
      (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x =
        2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x) := by
    obtain ⟨hv0, hvb, hd⟩ := hfield x hx
    exact radial_equation_of_field hα hα₁ hv0.le hvb.le hd
  have hcoeff (x : ℝ) (hx : 0 < x) :
      0 < (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) :=
    (radial_coefficient_bounds hα hα₁ (hfield x hx).1.le (hfield x hx).2.1.le).1
  have hderivAt0 : ContinuousAt (deriv v) 0 :=
    (hv.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).continuousAt
      (Ioi_mem_nhds (neg_lt_zero.mpr hs))
  have hpos0 : 0 < deriv v 0 := by
    rw [hderiv0]
    exact div_pos (mul_pos zero_lt_two (sub_pos.mpr hα₁)) (by norm_num)
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < deriv v x :=
    continuousAt_const.eventually_lt hderivAt0 hpos0
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hnear' (x : ℝ) (hx : 0 < x) (hxr : x ≤ r) : 0 < deriv v x :=
    hlocal (by rw [Real.dist_eq, sub_zero, abs_of_pos hx]; exact hxr.trans_lt (half_lt_self hδ))
  have hstart : 0 < (1 - α) - v r * Real.coth r := by
    have hm := mul_pos (hcoeff r hr) (hnear' r hr le_rfl)
    rw [hEquation r hr] at hm
    rw [Real.coth_eq_cosh_div_sinh]
    linarith only [hm]
  have hdiff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ v x := (hfield x hx).2.2.differentiableAt
  have hgap : ∀ x ≥ r, 0 < (1 - α) - v x * Real.coth x := by
    refine sub_mul_coth_pos_of_deriv_eq_zero_at_zeros hr
      (fun x hx => (hdiff x (hr.trans_le hx)).differentiableWithinAt)
      (fun x hx => (hfield x (hr.trans_le hx)).1) hstart ?_
    intro x hx hzero
    have hxpos : 0 < x := hr.trans_le hx
    rw [Real.coth_eq_cosh_div_sinh] at hzero
    have hprod : (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x = 0 := by
      rw [hEquation x hxpos]
      linarith only [hzero]
    exact (mul_eq_zero.mp hprod).resolve_left (hcoeff x hxpos).ne'
  have hpositive (x : ℝ) (hx : 0 < x) : 0 < deriv v x := by
    by_cases hxr : x ≤ r
    · exact hnear' x hx hxr
    · have h := hgap x (le_of_lt (lt_of_not_ge hxr))
      rw [Real.coth_eq_cosh_div_sinh] at h
      have hprod : 0 < (1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x := by
        rw [hEquation x hx]
        linarith only [h]
      exact (mul_pos_iff_of_pos_left (hcoeff x hx)).mp hprod
  have hbounds (x : ℝ) (hx : 0 < x) := radial_derivative_bounds hα hα₁
    (hfield x hx).1.le (hfield x hx).2.1.le (radial_cosh_div_sinh_mem_Icc hx le_rfl).1
    (hpositive x hx).le (hEquation x hx)
  have hcont : ContinuousOn v (Ici 0) := hv.continuousOn.mono fun _ hx =>
    (neg_lt_zero.mpr hs).trans_le (mem_Ici.mp hx)
  intro x hx
  obtain ⟨hlower, hupper⟩ := mul_radialReference_le_and_le_radialReference hcont hdiff
    (fun y hy => (hbounds y hy).1) (fun y hy => (hbounds y hy).2.1) hx
  exact ⟨hEquation x hx, hpositive x hx, (hbounds x hx).2.2, hlower, hupper⟩

end NLW

end
