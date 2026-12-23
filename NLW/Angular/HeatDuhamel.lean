module

public import NLW.Angular.SpectralCutoff
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scalar Duhamel inverse for a heat mode

The fixed cutoff tail selects the homogeneous term in the integrating-factor formula. Splitting this
tail at the observation time gives two integrals like those of `U` in Appendix B.3, with a spectral
cutoff in the place of the averages `E_a`.
-/

public section

open MeasureTheory Set

namespace NLW

/-- The scalar heat inverse with a fixed low-frequency tail subtracted from
the integrating-factor primitive. -/
@[expose] noncomputable def heatModeInverse (μ b a : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-μ * x) *
    ((∫ t in a..x, Real.exp (μ * t) * g t) -
      ∫ t in Ioi a, Real.exp (μ * t) * spectralCutoff ((b + t) * μ) * g t)

private theorem continuous_mode_cutoff (μ b : ℝ) :
    Continuous (fun t : ℝ => spectralCutoff ((b + t) * μ)) :=
  contDiff_spectralCutoff.continuous.comp ((continuous_const.add continuous_id).mul_const μ)

private theorem continuous_heat_mode_cutoff_source (μ b : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    Continuous (fun t => Real.exp (μ * t) * spectralCutoff ((b + t) * μ) * g t) :=
  ((continuous_const.mul continuous_id).rexp.mul (continuous_mode_cutoff μ b)).mul hg

/-- The integrating-factor source is integrable on every finite interval. -/
theorem intervalIntegrable_heat_mode_source {μ a x : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) :
    IntervalIntegrable (fun t => Real.exp (μ * t) * g t) volume a x :=
  ((continuous_const.mul continuous_id).rexp.mul hg).intervalIntegrable a x

/-- The low-mode multiplier offsets the growing exponential on the tail.
Its norm is bounded by `exp (2 - μ * b)` for all times. -/
theorem integrableOn_heat_mode_cutoff_source {μ b a : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hgi : IntegrableOn g (Ioi a)) :
    IntegrableOn (fun t => Real.exp (μ * t) * spectralCutoff ((b + t) * μ) * g t)
      (Ioi a) := by
  have hc := continuous_heat_mode_cutoff_source μ b hg
  refine (hgi.const_mul (Real.exp (2 - μ * b))).mono hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : 2 ≤ |(b + t) * μ|
  · rw [spectralCutoff_eq_zero ht, mul_zero, zero_mul, norm_zero]
    exact norm_nonneg _
  · have hbound : μ * t ≤ 2 - μ * b := by
      have hupper := (le_abs_self ((b + t) * μ)).trans (lt_of_not_ge ht).le
      linarith only [hupper]
    have hcut := spectralCutoff_mem_Icc ((b + t) * μ)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg hcut.1]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (Real.exp_pos _).le hcut.2).trans
        (Real.exp_le_exp_of_le hbound)) (abs_nonneg _)

/-- The heat inverse solves the scalar forced heat equation at every time.
The fixed tail is constant in the differentiation variable. -/
theorem hasDerivAt_heat_mode_inverse {μ b a x : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) :
    HasDerivAt (heatModeInverse μ b a g) (g x - μ * heatModeInverse μ b a g x) x := by
  have hc : Continuous (fun t => Real.exp (μ * t) * g t) :=
    (continuous_const.mul continuous_id).rexp.mul hg
  have hprimitive := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_heat_mode_source (μ := μ) (a := a) (x := x) hg)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hexp := ((hasDerivAt_id x).const_mul (-μ)).exp
  have hderiv := hexp.mul (hprimitive.sub_const
    (∫ t in Ioi a, Real.exp (μ * t) * spectralCutoff ((b + t) * μ) * g t))
  have hcancel : Real.exp (-μ * x) * Real.exp (μ * x) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  convert hderiv using 1
  · rfl
  · unfold heatModeInverse
    simp only [id_eq, mul_one]
    rw [← mul_assoc (Real.exp (-μ * x)), hcancel, one_mul]
    ring

/-- The high-pass source with the forward heat kernel is integrable over
the finite time interval. -/
theorem intervalIntegrable_heat_mode_forward {μ b a x : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) :
    IntervalIntegrable
      (fun t => Real.exp (-μ * (x - t)) * (1 - spectralCutoff ((b + t) * μ)) * g t)
      volume a x :=
  (((continuous_const.mul (continuous_const.sub continuous_id)).rexp.mul
    (continuous_const.sub (continuous_mode_cutoff μ b))).mul hg).intervalIntegrable a x

private theorem exp_heat_mode_shift (μ x t : ℝ) :
    Real.exp (μ * (t - x)) = Real.exp (-μ * x) * Real.exp (μ * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The low-pass source with the backward heat kernel is integrable on the
future half-line. -/
theorem integrableOn_heat_mode_backward {μ b a x : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hgi : IntegrableOn g (Ioi a)) (hax : a ≤ x) :
    IntegrableOn
      (fun t => Real.exp (μ * (t - x)) * spectralCutoff ((b + t) * μ) * g t)
      (Ioi x) := by
  simp_rw [exp_heat_mode_shift, mul_assoc]
  have hcut := integrableOn_heat_mode_cutoff_source (μ := μ) (b := b) hg hgi
  simpa only [IntegrableOn, mul_assoc] using
    (hcut.mono_set (Ioi_subset_Ioi hax)).const_mul (Real.exp (-μ * x))

/-- At and after the base time, the heat inverse is a forward high-pass integral minus a backward
low-pass integral. The function `U` in Appendix B.3 has the same form, with the averages `E_a` in
the place of the spectral cutoff. -/
theorem heat_mode_inverse_eq_forward_sub_backward {μ b a x : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hgi : IntegrableOn g (Ioi a)) (hax : a ≤ x) :
    heatModeInverse μ b a g x =
      (∫ t in a..x, Real.exp (-μ * (x - t)) * (1 - spectralCutoff ((b + t) * μ)) * g t) -
      ∫ t in Ioi x, Real.exp (μ * (t - x)) * spectralCutoff ((b + t) * μ) * g t := by
  have hcut := integrableOn_heat_mode_cutoff_source (μ := μ) (b := b) hg hgi
  have hsplit := intervalIntegral.integral_interval_add_Ioi hcut
    (hcut.mono_set (Ioi_subset_Ioi hax))
  have hlocal := (continuous_heat_mode_cutoff_source μ b hg).intervalIntegrable (μ := volume) a x
  have hforward (t : ℝ) :
      Real.exp (-μ * (x - t)) * (1 - spectralCutoff ((b + t) * μ)) * g t =
        Real.exp (-μ * x) *
          (Real.exp (μ * t) * g t - Real.exp (μ * t) * spectralCutoff ((b + t) * μ) * g t) := by
    rw [show -μ * (x - t) = μ * (t - x) by ring, exp_heat_mode_shift]
    ring
  unfold heatModeInverse
  rw [← hsplit]
  simp_rw [hforward, exp_heat_mode_shift, mul_assoc (Real.exp (-μ * x))]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_heat_mode_source hg) hlocal,
    MeasureTheory.integral_const_mul]
  ring

end NLW
