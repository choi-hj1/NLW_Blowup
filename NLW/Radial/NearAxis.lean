module

public import NLW.Radial.Field
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import NLW.Radial.Axis
import NLW.Radial.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A strictly increasing radial slope near the origin -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- When `0 < α < 1`, the odd regular solution stays strictly inside the slope
interval and has positive derivative at every small positive radius. A single
radius `3 * s` leaves room to continue from the point `s`. -/
theorem exists_radial_solution_near_axis {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ s : ℝ, 0 < s ∧ ∃ v : ℝ → ℝ,
      ContDiffOn ℝ ∞ v (Ioo (-(3 * s)) (3 * s)) ∧
      v 0 = 0 ∧ deriv v 0 = 2 * (1 - α) / 3 ∧
      (∀ x, |x| < 3 * s → v (-x) = -v x) ∧
      ∀ x, 0 < x → x < 3 * s →
        HasDerivAt v (radialField α x (v x)) x ∧ 0 < v x ∧ v x < 1 - α ∧ 0 < deriv v x := by
  obtain ⟨r, hr, v, hv, hv0, hvderiv, hodd, _, hode⟩ := exists_local_regular_radial_solution α
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hvAt0 : ContinuousAt v 0 := hv.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hzero)
  have hderivAt0 : ContinuousAt (deriv v) 0 :=
    (hv.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt (isOpen_Ioo.mem_nhds hzero)
  have hmargin : 0 < 1 - α := sub_pos.mpr hα₁
  have hpositive0 : 0 < deriv v 0 := by
    rw [hvderiv]
    exact div_pos (mul_pos zero_lt_two hmargin) (by norm_num)
  have hnearDeriv : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < deriv v x :=
    continuousAt_const.eventually_lt hderivAt0 hpositive0
  have hnearValue : ∀ᶠ x in 𝓝 (0 : ℝ), v x < 1 - α :=
    hvAt0.eventually_lt continuousAt_const (by simpa only [hv0] using hmargin)
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp (hnearDeriv.and hnearValue)
  let s := min r δ / 3
  have hs : 0 < s := div_pos (lt_min hr hδ) (by norm_num)
  have h3s : 3 * s = min r δ := by dsimp only [s]; ring
  have hsr : 3 * s ≤ r := h3s.le.trans (min_le_left r δ)
  have hsδ : 3 * s ≤ δ := h3s.le.trans (min_le_right r δ)
  have hlocal' {x : ℝ} (hx : |x| < 3 * s) : 0 < deriv v x ∧ v x < 1 - α :=
    hlocal (by simpa only [Real.dist_eq, sub_zero] using hx.trans_le hsδ)
  let U := Ioo (-(3 * s)) (3 * s)
  have hU : IsOpen U := isOpen_Ioo
  have hvSmooth : ContDiffOn ℝ ∞ v U := hv.mono fun _ hx =>
    abs_lt.mp ((abs_lt.mpr hx).trans_le hsr)
  have hmono : StrictMonoOn v U := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hvSmooth.continuousOn ?_
    rw [hU.interior_eq]
    exact fun _ hx => (hlocal' (abs_lt.mpr hx)).1
  refine ⟨s, hs, v, hvSmooth, hv0, hvderiv, fun x hx => hodd x (hx.trans_le hsr), ?_⟩
  intro x hxpos hxlt
  have hxs : |x| < 3 * s := by rw [abs_of_pos hxpos]; exact hxlt
  have hxU : x ∈ U := abs_lt.mp hxs
  have h0U : (0 : ℝ) ∈ U := abs_lt.mp (by simpa only [abs_zero] using mul_pos (by norm_num : (0 : ℝ) < 3) hs)
  have hvpos : 0 < v x := by simpa only [hv0] using hmono h0U hxU hxpos
  obtain ⟨hdpos, hvUpper⟩ := hlocal' hxs
  have hcoeff := (radial_coefficient_bounds hα hα₁ hvpos.le hvUpper.le).1
  have heq := hode x (abs_pos.mpr hxpos.ne') (hxs.trans_le hsr)
  have hdField : deriv v x = radialField α x (v x) := by
    unfold radialField
    rw [← div_div_eq_mul_div]
    exact (eq_div_iff hcoeff.ne').mpr (by simpa only [mul_comm] using heq)
  have hd := ((hvSmooth.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasDerivAt
  exact ⟨by simpa only [hdField] using hd, hvpos, hvUpper, hdpos⟩

end NLW

end
