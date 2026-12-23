module

public import NLW.Radial.Comparison
public import NLW.Radial.Field
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Radial.Estimates
import NLW.Radial.Paste
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The regular radial solution and its primitive (Section 3.2) -/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

/-- The regular radial slope is smooth and odd on the full line. It attains the
axis data, solves the radial equation, and satisfies the comparison and derivative
bounds on the positive half-line. -/
theorem exists_regular_radial_slope {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Odd v ∧ v 0 = 0 ∧
      deriv v 0 = 2 * (1 - α) / 3 ∧
      (∀ x, x ≠ 0 → HasDerivAt v (radialField α x (v x)) x) ∧
      ∀ x : ℝ, 0 < x → 0 < v x ∧ v x < 1 - α ∧
        ((1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2) * deriv v x =
          2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x)) ∧
        0 < deriv v x ∧ deriv v x ≤ 2 * (1 - v x) ∧
        (1 - α) * radialReference x ≤ v x ∧ v x ≤ radialReference x := by
  obtain ⟨v, hv, hodd, hzero, hderiv0, hrange, hfield⟩ := exists_smooth_odd_radial_trajectory hα hα₁
  have hest := radial_solution_estimates (s := 1) hα hα₁ zero_lt_one hv.contDiffOn hderiv0
    (fun x hx => ⟨(hrange x hx).1, (hrange x hx).2, hfield x hx.ne'⟩)
  exact ⟨v, hv, hodd, hzero, hderiv0, hfield, fun x hx =>
    ⟨(hrange x hx).1, (hrange x hx).2, hest x hx⟩⟩

/-- An odd smooth function has a smooth even primitive with prescribed value
at the chosen normalization point `ξ₀`. -/
theorem exists_normalized_even_primitive {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hodd : Function.Odd v) (ξ₀ : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Even g ∧ deriv g = v ∧ g ξ₀ = ξ₀ ∧
      ∀ x, g x = ξ₀ + ∫ t in ξ₀..x, v t := by
  let g := fun x => ξ₀ + ∫ t in ξ₀..x, v t
  have hD (x : ℝ) : HasDerivAt g (v x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hv.continuous.intervalIntegrable ξ₀ x)
      hv.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuous.continuousAt).const_add ξ₀
  have hgDeriv : deriv g = v := funext fun x => (hD x).deriv
  have hEvenIntegral (x : ℝ) : (∫ t in (0 : ℝ)..(-x), v t) = ∫ t in (0 : ℝ)..x, v t := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) v
    have hodd' (t : ℝ) : v (-t) = -v t := hodd t
    simp only [hodd', intervalIntegral.integral_neg, neg_zero,
      intervalIntegral.integral_symm (0 : ℝ) (-x)] at h
    exact (neg_injective h).symm
  have hsplit (x : ℝ) : (∫ t in ξ₀..x, v t) =
      (∫ t in ξ₀..(0 : ℝ), v t) + ∫ t in (0 : ℝ)..x, v t :=
    (intervalIntegral.integral_add_adjacent_intervals (hv.continuous.intervalIntegrable ξ₀ 0)
      (hv.continuous.intervalIntegrable 0 x)).symm
  refine ⟨g, contDiff_infty_iff_deriv.mpr ⟨fun x => (hD x).differentiableAt, hgDeriv.symm ▸ hv⟩,
    ?_, hgDeriv, ?_, fun _ => rfl⟩
  · intro x
    dsimp only [g]
    rw [hsplit (-x), hsplit x, hEvenIntegral]
  · simp only [g, intervalIntegral.integral_same, add_zero]

end NLW

end
