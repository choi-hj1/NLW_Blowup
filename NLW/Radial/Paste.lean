module

public import NLW.Radial.Field
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import NLW.Radial.Continuation
import NLW.Radial.NearAxis
import NLW.Radial.Smooth

/-! # Pasting the regular radial slope to its forward trajectory -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The regular radial slope at the origin continues smoothly at every positive
radius, while staying strictly between the two slope barriers. -/
theorem exists_pasted_radial_trajectory {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ s > (0 : ℝ), ∃ v : ℝ → ℝ,
      ContDiffOn ℝ ∞ v (Ioi (-s)) ∧
      v 0 = 0 ∧ deriv v 0 = 2 * (1 - α) / 3 ∧
      (∀ x : ℝ, |x| < s → v (-x) = -v x) ∧
      ∀ x : ℝ, 0 < x → 0 < v x ∧ v x < 1 - α ∧
        HasDerivAt v (radialField α x (v x)) x := by
  obtain ⟨s, hs, u, hu, hu₀, hud₀, huodd, hunear⟩ := exists_radial_solution_near_axis hα hα₁
  have hs₂ : s < 2 * s := by linarith only [hs]
  have h₂₃ : 2 * s < 3 * s := by linarith only [hs]
  have hs₃ : s < 3 * s := hs₂.trans h₂₃
  obtain ⟨w, hw₀, hw⟩ := exists_radial_trajectory hα hα₁ hs
    (hunear s hs hs₃).2.1 (hunear s hs hs₃).2.2.1
  have hI : Icc s (2 * s) ⊆ Ioo (-(3 * s)) (3 * s) := by
    intro x hx
    exact ⟨(by linarith only [hs, hx.1]), hx.2.trans_lt h₂₃⟩
  have hoverlap : EqOn u w (Icc s (2 * s)) := by
    refine radial_trajectory_eqOn hα hα₁ hs (hu.continuousOn.mono hI) ?_ ?_ ?_ hw₀.symm
    · intro x hx
      obtain ⟨hderiv, hpos, hupper, _⟩ := hunear x (hs.trans_le hx.1) (hx.2.trans h₂₃)
      exact ⟨⟨hpos, hupper⟩, hderiv.hasDerivWithinAt⟩
    · intro x hx
      exact (hw x hx.1).2.2.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨hpos, hupper, hderiv⟩ := hw x hx.1
      exact ⟨⟨hpos, hupper⟩, hderiv.hasDerivWithinAt⟩
  have hw_smooth : ContDiffOn ℝ ∞ w (Ioi s) := by
    refine contDiffOn_of_smooth_scalar_field isOpen_Ioi (fun x hx => (hw x hx.le).2.2) ?_
    intro x hx
    obtain ⟨hpos, hupper, _⟩ := hw x hx.le
    exact contDiffAt_uncurry_radialField hα hα₁ (hs.trans hx) ⟨hpos.le, hupper.le⟩
  let v : ℝ → ℝ := fun x => if x ≤ s then u x else w x
  have hv_local (x : ℝ) (hx : x < 2 * s) : v =ᶠ[𝓝 x] u := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    by_cases hys : y ≤ s
    · exact ite_eq_left hys
    · exact (ite_eq_right hys).trans (hoverlap ⟨le_of_not_ge hys, hy.le⟩).symm
  have hv_tail (x : ℝ) (hx : s < x) : v =ᶠ[𝓝 x] w := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_right (not_le_of_gt hy)
  have hzero_near := hv_local 0 (hs.trans hs₂)
  refine ⟨s, hs, v, ?_, (mem_of_mem_nhds hzero_near).trans hu₀,
    hzero_near.deriv_eq.trans hud₀, ?_, ?_⟩
  · intro x hx
    by_cases hxs : x ≤ s
    · have hlocal : x ∈ Ioo (-(3 * s)) (3 * s) :=
        ⟨(by linarith only [hs] : -(3 * s) < -s).trans hx, hxs.trans_lt hs₃⟩
      exact ((hu.contDiffAt (isOpen_Ioo.mem_nhds hlocal)).congr_of_eventuallyEq
        (hv_local x (hxs.trans_lt hs₂))).contDiffWithinAt
    · have htail : s < x := lt_of_not_ge hxs
      exact ((hw_smooth.contDiffAt (Ioi_mem_nhds htail)).congr_of_eventuallyEq
        (hv_tail x htail)).contDiffWithinAt
  · intro x hx
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
    have hnx : -x ≤ s := by simpa only [neg_neg] using (neg_lt_neg hlo).le
    change (if -x ≤ s then u (-x) else w (-x)) = -(if x ≤ s then u x else w x)
    rw [ite_eq_left hnx, ite_eq_left hhi.le, huodd x (hx.trans hs₃)]
  · intro x hx
    by_cases hxs : x ≤ s
    · obtain ⟨hderiv, hpos, hupper, _⟩ := hunear x hx (hxs.trans_lt hs₃)
      have hagree : v x = u x := ite_eq_left hxs
      rw [hagree]
      exact ⟨hpos, hupper, hderiv.congr_of_eventuallyEq (hv_local x (hxs.trans_lt hs₂))⟩
    · have htail : s < x := lt_of_not_ge hxs
      obtain ⟨hpos, hupper, hderiv⟩ := hw x htail.le
      have hagree : v x = w x := ite_eq_right hxs
      rw [hagree]
      exact ⟨hpos, hupper, hderiv.congr_of_eventuallyEq (hv_tail x htail)⟩

private theorem radialField_reflect (α x y : ℝ) :
    radialField α (-x) (-y) = radialField α x y := by
  simp only [radialField, Real.cosh_neg, Real.sinh_neg, div_neg, neg_sq, mul_neg, neg_mul,
    neg_neg]

/-- The pasted forward radial trajectory has a smooth odd extension to the
whole real line. The extension obeys the radial ODE at every nonzero radius. -/
theorem exists_smooth_odd_radial_trajectory {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Odd v ∧
      v 0 = 0 ∧ deriv v 0 = 2 * (1 - α) / 3 ∧
      (∀ x : ℝ, 0 < x → 0 < v x ∧ v x < 1 - α) ∧
      ∀ x : ℝ, x ≠ 0 → HasDerivAt v (radialField α x (v x)) x := by
  obtain ⟨s, hs, v, hv, hv₀, hvderiv₀, hodd, hpositive⟩ :=
    exists_pasted_radial_trajectory hα hα₁
  let w : ℝ → ℝ := fun x => if 0 ≤ x then v x else -v (-x)
  have hw_pos (x : ℝ) (hx : 0 < x) : w =ᶠ[𝓝 x] v := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_left hy.le
  have hw_neg (x : ℝ) (hx : x < 0) : w =ᶠ[𝓝 x] fun y => -v (-y) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ite_eq_right (not_le_of_gt hy)
  have hw_zero : w =ᶠ[𝓝 (0 : ℝ)] v := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hs] with x hx
    have hxs : |x| < s := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
    by_cases hpos : 0 ≤ x
    · exact ite_eq_left hpos
    · exact (ite_eq_right hpos).trans (by rw [hodd x hxs, neg_neg])
  have hv_at (x : ℝ) (hx : -s < x) : ContDiffAt ℝ ∞ v x :=
    hv.contDiffAt (Ioi_mem_nhds hx)
  refine ⟨w, contDiff_iff_contDiffAt.mpr ?_, ?_,
    (mem_of_mem_nhds hw_zero).trans hv₀, hw_zero.deriv_eq.trans hvderiv₀, ?_, ?_⟩
  · intro x
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have hnear : -s < -x := (neg_lt_zero.mpr hs).trans (neg_pos.mpr hneg)
      have hreflect : ContDiffAt ℝ ∞ (fun y => -v (-y)) x :=
        ((hv_at (-x) hnear).comp x contDiffAt_id.neg).neg
      exact hreflect.congr_of_eventuallyEq (hw_neg x hneg)
    · exact (hv_at 0 (neg_lt_zero.mpr hs)).congr_of_eventuallyEq hw_zero
    · exact (hv_at x ((neg_lt_zero.mpr hs).trans hpos)).congr_of_eventuallyEq (hw_pos x hpos)
  · intro x
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · simp only [w, ite_eq_left (neg_pos.mpr hneg).le, ite_eq_right (not_le_of_gt hneg), neg_neg]
    · simp only [w, neg_zero, ite_eq_left (le_refl (0 : ℝ)), hv₀, neg_zero]
    · simp only [w, ite_eq_right (not_le_of_gt (neg_lt_zero.mpr hpos)), ite_eq_left hpos.le,
        neg_neg]
  · intro x hx
    have heq : w x = v x := mem_of_mem_nhds (hw_pos x hx)
    rw [heq]
    exact ⟨(hpositive x hx).1, (hpositive x hx).2.1⟩
  · intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hsource : HasDerivAt v (radialField α (-x) (v (-x))) (0 - x) := by
        rw [zero_sub]
        exact (hpositive (-x) (neg_pos.mpr hneg)).2.2
      have hreflect : HasDerivAt (fun y => -v (-y)) (radialField α (-x) (v (-x))) x := by
        simpa only [zero_sub, neg_neg] using (hsource.comp_const_sub 0 x).fun_neg
      have hval : w x = -v (-x) := mem_of_mem_nhds (hw_neg x hneg)
      have hfield : radialField α x (-v (-x)) = radialField α (-x) (v (-x)) := by
        simpa only [neg_neg] using radialField_reflect α (-x) (v (-x))
      rw [hval, hfield]
      exact hreflect.congr_of_eventuallyEq (hw_neg x hneg)
    · have hval : w x = v x := mem_of_mem_nhds (hw_pos x hpos)
      rw [hval]
      exact (hpositive x hpos).2.2.congr_of_eventuallyEq (hw_pos x hpos)

end NLW
