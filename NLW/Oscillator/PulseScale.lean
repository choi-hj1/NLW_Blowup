module

public import NLW.Oscillator.Pulse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The pulse scale and its small-parameter limit -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The time scale `η` for which the pulse endpoint corresponds to angle `π / 2`. -/
@[expose] noncomputable def pulseScale (s : ℝ) : ℝ :=
  (2 / Real.pi) * pulseEnd s

private theorem two_rpow_le_one_add {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (2 : ℝ) ^ x ≤ 1 + x := by
  have h := (convexOn_rpow_left (b := 2) (zero_lt_two : (0 : ℝ) < 2)).2
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (sub_nonneg.mpr hx₁) hx₀ (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.rpow_zero, Real.rpow_one] at h
  linarith only [h]

/-- The leading reciprocal term is a lower bound for the pulse scale at every positive parameter. -/
theorem inv_pi_mul_le_pulseScale {s : ℝ} (hs : 0 < s) :
    1 / (Real.pi * s) ≤ pulseScale s := by
  calc
    1 / (Real.pi * s) = (2 / Real.pi) * (1 / (2 * s)) := by
      field_simp [Real.pi_ne_zero, hs.ne']
    _ ≤ pulseScale s :=
      mul_le_mul_of_nonneg_left (inv_two_mul_le_pulseEnd hs) (div_nonneg zero_le_two Real.pi_pos.le)

/-- For `0 < s ≤ 1/2`, the excess over the leading reciprocal term is at most `2 / π`. -/
theorem pulseScale_le_inv_pi_mul_add {s : ℝ} (hs : 0 < s) (hhalf : s ≤ 1 / 2) :
    pulseScale s ≤ 1 / (Real.pi * s) + 2 / Real.pi := by
  have htwo : 0 < 2 * s := mul_pos zero_lt_two hs
  have hrpow := two_rpow_le_one_add htwo.le (by linarith only [hhalf])
  calc
    pulseScale s ≤ (2 / Real.pi) * ((2 : ℝ) ^ (2 * s) / (2 * s)) :=
      mul_le_mul_of_nonneg_left (pulseEnd_le_rpow_div hs) (div_nonneg zero_le_two Real.pi_pos.le)
    _ ≤ (2 / Real.pi) * ((1 + 2 * s) / (2 * s)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrpow htwo.le)
        (div_nonneg zero_le_two Real.pi_pos.le)
    _ = 1 / (Real.pi * s) + 2 / Real.pi := by
      field_simp [Real.pi_ne_zero, hs.ne']

/-- The pulse scale has a uniform absolute error bound relative to `1 / (π * s)`. -/
theorem abs_pulseScale_sub_inv_pi_mul_le {s : ℝ} (hs : 0 < s) (hhalf : s ≤ 1 / 2) :
    |pulseScale s - 1 / (Real.pi * s)| ≤ 2 / Real.pi := by
  rw [abs_of_nonneg (sub_nonneg.mpr (inv_pi_mul_le_pulseScale hs))]
  exact sub_le_iff_le_add'.mpr (pulseScale_le_inv_pi_mul_add hs hhalf)

/-- The pulse scale is between one and two times `1 / (π * s)` for `0 < s ≤ 1/2`. -/
theorem pulseScale_comparison {s : ℝ} (hs : 0 < s) (hhalf : s ≤ 1 / 2) :
    1 / (Real.pi * s) ≤ pulseScale s ∧ pulseScale s ≤ 2 / (Real.pi * s) := by
  refine ⟨inv_pi_mul_le_pulseScale hs, (pulseScale_le_inv_pi_mul_add hs hhalf).trans ?_⟩
  apply (le_div_iff₀ (mul_pos Real.pi_pos hs)).2
  calc
    (1 / (Real.pi * s) + 2 / Real.pi) * (Real.pi * s) = 1 + 2 * s := by
      field_simp [Real.pi_ne_zero, hs.ne']
    _ ≤ 2 := by linarith only [hhalf]

/-- The rescaled pulse scale approaches `1 / π` with error at most `s * (2 / π)`. -/
theorem mul_pulseScale_comparison {s : ℝ} (hs : 0 < s) (hhalf : s ≤ 1 / 2) :
    1 / Real.pi ≤ s * pulseScale s ∧ s * pulseScale s ≤ 1 / Real.pi + s * (2 / Real.pi) := by
  have hcancel : s * (1 / (Real.pi * s)) = 1 / Real.pi := by
    field_simp [Real.pi_ne_zero, hs.ne']
  constructor
  · rw [← hcancel]
    exact mul_le_mul_of_nonneg_left (inv_pi_mul_le_pulseScale hs) hs.le
  · calc
      s * pulseScale s ≤ s * (1 / (Real.pi * s) + 2 / Real.pi) :=
        mul_le_mul_of_nonneg_left (pulseScale_le_inv_pi_mul_add hs hhalf) hs.le
      _ = 1 / Real.pi + s * (2 / Real.pi) := by rw [mul_add, hcancel]

/-- The pulse scale multiplied by its parameter tends to `1 / π` from the right at zero. -/
theorem tendsto_mul_pulseScale_nhdsWithin_zero :
    Tendsto (fun s : ℝ => s * pulseScale s) (𝓝[Ioi 0] 0) (𝓝 (1 / Real.pi)) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[Ioi 0] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hupper : Tendsto (fun s : ℝ => 1 / Real.pi + s * (2 / Real.pi)) (𝓝[Ioi 0] 0)
      (𝓝 (1 / Real.pi)) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hid.mul_const (2 / Real.pi))
  have hsmall : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0, s ≤ 1 / 2 :=
    (eventually_le_nhds (half_pos zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0, 0 < s := self_mem_nhdsWithin
  have hbounds : ∀ᶠ s : ℝ in 𝓝[Ioi 0] 0,
      1 / Real.pi ≤ s * pulseScale s ∧ s * pulseScale s ≤ 1 / Real.pi + s * (2 / Real.pi) := by
    filter_upwards [hpos, hsmall] with s hs hhalf using mul_pulseScale_comparison hs hhalf
  exact tendsto_const_nhds.squeeze' hupper (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

end NLW
