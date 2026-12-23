module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Least positive period from a first zero and antiperiodicity -/

public section

namespace NLW

/-- An even function that is positive on `[0, a)`, vanishes at `a`, and is
antiperiodic with shift `2 * a` has least positive period `4 * a`. -/
theorem least_period_of_first_zero (P : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (h0 : P a = 0)
    (hpos : ∀ t ∈ Set.Ico 0 a, 0 < P t) (heven : Function.Even P)
    (hanti : Function.Antiperiodic P (2 * a)) :
    IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (4 * a) := by
  have hperiod : Function.Periodic P (4 * a) := by
    rw [show 4 * a = 2 * (2 * a) by ring]
    exact hanti.periodic_two_mul
  have hneg (s : ℝ) (hs : 0 < s) (hs' : s < 2 * a) : P (a + s) < 0 := by
    have hfold : 0 < P (s - a) := by
      by_cases hsa : a ≤ s
      · exact hpos (s - a) ⟨sub_nonneg.mpr hsa, by linarith only [hs']⟩
      · rw [← heven (s - a), neg_sub]
        exact hpos (a - s) ⟨sub_nonneg.mpr (le_of_lt (lt_of_not_ge hsa)),
          sub_lt_self a hs⟩
    rw [show a + s = (s - a) + 2 * a by ring, hanti (s - a)]
    exact neg_neg_of_pos hfold
  refine ⟨⟨by linarith only [ha], hperiod⟩, ?_⟩
  intro r hr
  rcases (show 0 < r ∧ Function.Periodic P r from hr) with ⟨hrpos, hrperiod⟩
  show 4 * a ≤ r
  apply le_of_not_gt
  intro hrlt
  have hzero : P (a + r) = 0 := (hrperiod a).trans h0
  rcases lt_trichotomy r (2 * a) with hrs | rfl | hrs
  · exact (ne_of_lt (hneg r hrpos hrs)) hzero
  · have hP0 : 0 < P 0 := hpos 0 ⟨le_rfl, ha⟩
    have hflip : P 0 = -P 0 := hrperiod.eq.symm.trans hanti.eq
    linarith only [hP0, hflip]
  · have hshift : a + r = (a + (r - 2 * a)) + 2 * a := by ring
    have hpositive : 0 < P (a + r) := by
      rw [hshift, hanti (a + (r - 2 * a))]
      exact neg_pos.mpr (hneg (r - 2 * a) (sub_pos.mpr hrs) (by linarith only [hrlt]))
    exact (ne_of_gt hpositive) hzero

end NLW
