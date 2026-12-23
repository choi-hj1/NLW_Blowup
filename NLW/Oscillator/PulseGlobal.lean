module

public import NLW.Oscillator.PulseCompare
import NLW.Oscillator.PulseError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Global pointwise comparison of the real oscillator pulse with its limit -/

public section

namespace NLW

private theorem twelve_le_pulse_error_coefficient {s t : ℝ}
    (hs : 0 ≤ s) (hst : 1 ≤ 4 * s * t) :
    12 ≤ 200 * s * (1 + t) ^ 2 := by
  have ht : t ≤ (1 + t) ^ 2 := by nlinarith only [sq_nonneg (t + 1 / 2)]
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ 200 * s by positivity)
  nlinarith only [h, hst]

private theorem abs_pulse_sub_limiting_at_pulseMap_le_of_nonneg {s x : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 4) (hx : 0 ≤ x) :
    |2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s) - 2 / Real.cosh (pulseMap s x) ^ 2| ≤
      200 * s * (1 + pulseMap s x) ^ 2 * Real.exp (-pulseMap s x) := by
  let t := pulseMap s x
  change |2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s) - 2 / Real.cosh t ^ 2| ≤
    200 * s * (1 + t) ^ 2 * Real.exp (-t)
  have ht : 0 ≤ t := pulseMap_nonneg hx
  have htx : t ≤ x := by
    have h := abs_pulseMap_le_abs hs x
    change |t| ≤ |x| at h
    simpa only [abs_of_nonneg ht, abs_of_nonneg hx] using h
  have hex : Real.exp (-x) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (neg_le_neg htx)
  have het : Real.exp (-2 * t) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (by linarith only [ht])
  by_cases hsmall : 4 * s * t ≤ 1
  · have hx' : x ≤ 2 * t := le_two_mul_pulseMap hs hx hsmall
    have herror : x - t ≤ 4 * s * t ^ 2 := by
      have h := abs_sub_pulseMap_le_of_four_mul_le_one hs hx hsmall
      change |x - t| ≤ 4 * s * t ^ 2 at h
      simpa only [abs_of_nonneg (sub_nonneg.mpr htx)] using h
    have hprofile :
        |2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s) - 2 / Real.cosh x ^ 2| ≤
          16 * s * (1 + 2 * t) * Real.exp (-t) := by
      apply (abs_pulse_potential_sub_limiting_le hs.le hs' hx).trans
      apply mul_le_mul _ hex (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hx' 1) (by positivity)
    have hshift : |2 / Real.cosh x ^ 2 - 2 / Real.cosh t ^ 2| ≤
        64 * s * t ^ 2 * Real.exp (-t) := by
      rw [abs_sub_comm]
      apply (abs_limiting_pulse_sub_le htx).trans
      apply mul_le_mul _ het (Real.exp_pos _).le (by positivity)
      linarith only [herror]
    refine (abs_sub_le _ (2 / Real.cosh x ^ 2) _).trans ((add_le_add hprofile hshift).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hpoly : 16 * (1 + 2 * t) + 64 * t ^ 2 ≤ 200 * (1 + t) ^ 2 := by
      nlinarith only [ht, sq_nonneg t]
    calc
      _ = s * (16 * (1 + 2 * t) + 64 * t ^ 2) := by ring
      _ ≤ s * (200 * (1 + t) ^ 2) := mul_le_mul_of_nonneg_left hpoly hs.le
      _ = _ := by ring
  · have hprofile := (abs_pulse_potential_le hs.le hs' x).trans
      (mul_le_mul_of_nonneg_left hex (by norm_num))
    have hlimit := (abs_limiting_pulse_le t).trans
      (mul_le_mul_of_nonneg_left het (by norm_num))
    calc
      _ ≤ |2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s)| + |2 / Real.cosh t ^ 2| := abs_sub _ _
      _ ≤ 4 * Real.exp (-t) + 8 * Real.exp (-t) := add_le_add hprofile hlimit
      _ = 12 * Real.exp (-t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (twelve_le_pulse_error_coefficient hs.le (le_of_not_ge hsmall)) (Real.exp_pos _).le

/-- The pulse potential at each finite pulse coordinate differs from the limiting pulse
by at most `200 * s * (1 + |T|)^2 * exp (-|T|)`, where `T = pulseMap s x`. -/
theorem abs_pulse_sub_limiting_at_pulseMap_le {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 4) (x : ℝ) :
    |2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s) - 2 / Real.cosh (pulseMap s x) ^ 2| ≤
      200 * s * (1 + |pulseMap s x|) ^ 2 * Real.exp (-|pulseMap s x|) := by
  simpa only [pulseMap_abs, Real.cosh_abs] using
    abs_pulse_sub_limiting_at_pulseMap_le_of_nonneg hs hs' (abs_nonneg x)

/-- At or beyond either pulse endpoint the limiting pulse alone obeys the error bound. -/
theorem limiting_pulse_le_of_pulseEnd_le_abs {s T : ℝ} (hs : 0 < s)
    (hT : pulseEnd s ≤ |T|) :
    2 / Real.cosh T ^ 2 ≤ 200 * s * (1 + |T|) ^ 2 * Real.exp (-|T|) := by
  have hlarge := (div_le_iff₀ (mul_pos zero_lt_two hs)).mp ((inv_two_mul_le_pulseEnd hs).trans hT)
  have hst : 1 ≤ 4 * s * |T| := by linarith only [hlarge]
  have hlimit := abs_limiting_pulse_le |T|
  rw [Real.cosh_abs, abs_of_nonneg (show 0 ≤ 2 / Real.cosh T ^ 2 by positivity)] at hlimit
  have he : Real.exp (-2 * |T|) ≤ Real.exp (-|T|) :=
    Real.exp_le_exp.mpr (by linarith only [abs_nonneg T])
  calc
    _ ≤ 8 * Real.exp (-2 * |T|) := hlimit
    _ ≤ 8 * Real.exp (-|T|) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 12 * Real.exp (-|T|) := mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (twelve_le_pulse_error_coefficient hs.le hst) (Real.exp_pos _).le

/-- Any function with the prescribed pulse profile and zero values at and beyond the endpoints
obeys the pointwise error bound on the whole line. -/
theorem abs_sub_limiting_pulse_le_of_eq_profile {s : ℝ} {W : ℝ → ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 4)
    (hprofile : ∀ x, W (pulseMap s x) = 2 * (1 - s) * Real.cosh x ^ (-2 + 4 * s))
    (hzero : ∀ T, pulseEnd s ≤ |T| → W T = 0) (T : ℝ) :
    |W T - 2 / Real.cosh T ^ 2| ≤ 200 * s * (1 + |T|) ^ 2 * Real.exp (-|T|) := by
  by_cases hT : |T| < pulseEnd s
  · obtain ⟨x, rfl, _⟩ := existsUnique_pulseMap_eq hs hT
    rw [hprofile]
    exact abs_pulse_sub_limiting_at_pulseMap_le hs hs' x
  · rw [hzero T (le_of_not_gt hT), zero_sub, abs_neg,
      abs_of_nonneg (show 0 ≤ 2 / Real.cosh T ^ 2 by positivity)]
    exact limiting_pulse_le_of_pulseEnd_le_abs hs (le_of_not_gt hT)

end NLW
