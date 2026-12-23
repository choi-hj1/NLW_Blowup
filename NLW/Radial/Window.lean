module

public import NLW.Radial.Range
public import NLW.Radial.CutScale

/-! # Radial window bounds

The exponential radial coordinate and its scaled value on a rightward window.
-/

public section

namespace NLW

/-- On a rightward window of width `t`, the radial coordinate lies between its
initial value times `exp (-2 * t)` and its initial value. -/
theorem radial_kappa_bounds_on_window {α L x s t : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hs : s ∈ Set.Icc x (x + t)) :
    radialKappa α L x * Real.exp (-2 * t) ≤ radialKappa α L s ∧
      radialKappa α L s ≤ radialKappa α L x := by
  have hanti := antitone_radial_kappa hα hL
  refine ⟨?_, hanti hs.1⟩
  calc
    radialKappa α L x * Real.exp (-2 * t) = radialKappa α L (x + t) := by
      simp only [radialKappa, mul_add, Real.exp_add, mul_div_right_comm]
    _ ≤ radialKappa α L s := hanti hs.2

/-- The cutoff bound persists on a rightward window, with the lower endpoint
multiplied by the exponential of minus twice the width. -/
theorem radial_kappa_mem_Icc_on_window {α L c ε x s : ℝ} {m : ℕ}
    (hα : 0 < α) (hL : 0 < L)
    (hx : radialKappa α L x ∈ Set.Icc c (8 * radialCut ε))
    (hs : s ∈ Set.Icc x (x + (m : ℝ))) :
    radialKappa α L s ∈ Set.Icc (c * Real.exp (-2 * (m : ℝ))) (8 * radialCut ε) := by
  obtain ⟨hlower, hupper⟩ := radial_kappa_bounds_on_window hα hL hs
  exact ⟨(mul_le_mul_of_nonneg_right hx.1 (Real.exp_pos _).le).trans hlower,
    hupper.trans hx.2⟩

/-- The scaled radial coordinate obeys the same two-sided window estimate. -/
theorem mul_radial_kappa_bounds_on_window {α L x s : ℝ} {m : ℕ}
    (hα : 0 < α) (hL : 0 < L) (hs : s ∈ Set.Icc x (x + (m : ℝ))) :
    (L * radialKappa α L x) * Real.exp (-2 * (m : ℝ)) ≤ L * radialKappa α L s ∧
      L * radialKappa α L s ≤ L * radialKappa α L x := by
  obtain ⟨hlower, hupper⟩ := radial_kappa_bounds_on_window hα hL hs
  refine ⟨?_, mul_le_mul_of_nonneg_left hupper hL.le⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hlower hL.le

/-- The scaled radial coordinate is positive at every radius for positive parameters. -/
theorem mul_radial_kappa_pos {α L s : ℝ} (hα : 0 < α) (hL : 0 < L) :
    0 < L * radialKappa α L s :=
  mul_pos hL (radial_kappa_pos hα hL)

end NLW
