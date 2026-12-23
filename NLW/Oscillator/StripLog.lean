module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Logarithmic bounds along horizontal lines near a pole -/

public section

open MeasureTheory Set

namespace NLW

private theorem norm_sub_imaginary_pos (t : ℝ) {h : ℝ} (hh : 0 < h) :
    0 < ‖(t : ℂ) - Complex.I * (h : ℂ)‖ := by
  have him : |((t : ℂ) - Complex.I * (h : ℂ)).im| = h := by
    simp [Complex.sub_im, Complex.mul_im, abs_of_pos hh]
  have hle := Complex.abs_im_le_norm ((t : ℂ) - Complex.I * (h : ℂ))
  rw [him] at hle
  exact hh.trans_le hle

/-- The logarithmic pole majorant is continuous on each positively offset horizontal line. -/
theorem continuous_one_add_abs_log_norm_sub_imaginary {h : ℝ} (hh : 0 < h) :
    Continuous (fun t : ℝ => 1 + |Real.log ‖(t : ℂ) - Complex.I * (h : ℂ)‖|) := by
  have hn : Continuous (fun t : ℝ => ‖(t : ℂ) - Complex.I * (h : ℂ)‖) := by
    fun_prop
  have hl : Continuous (fun t : ℝ => Real.log ‖(t : ℂ) - Complex.I * (h : ℂ)‖) :=
    hn.log fun t => (norm_sub_imaginary_pos t hh).ne'
  exact continuous_const.add hl.abs

/-- The logarithmic pole majorant has integral at most six, uniformly for
positive offsets at most one and radii between zero and one. -/
theorem integral_one_add_abs_log_norm_sub_imaginary_le {h r : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (∫ t in -r..r, (1 + |Real.log ‖(t : ℂ) - Complex.I * (h : ℂ)‖|)) ≤ 6 := by
  have hle : -(1 : ℝ) ≤ 1 := by norm_num
  have hcont := continuous_one_add_abs_log_norm_sub_imaginary hh
  have hlog : IntervalIntegrable Real.log volume (-1) 1 := intervalIntegral.intervalIntegrable_log'
  calc
    (∫ t in -r..r, (1 + |Real.log ‖(t : ℂ) - Complex.I * (h : ℂ)‖|)) ≤
        ∫ t in (-1 : ℝ)..1, (1 + |Real.log ‖(t : ℂ) - Complex.I * (h : ℂ)‖|) :=
      intervalIntegral.integral_mono_interval (neg_le_neg hr₁) (by linarith) hr₁
        (ae_of_all _ fun _ => add_nonneg zero_le_one (abs_nonneg _))
        (hcont.intervalIntegrable _ _)
    _ ≤ ∫ t in (-1 : ℝ)..1, (2 - Real.log t) := by
      apply intervalIntegral.integral_mono_ae_restrict hle (hcont.intervalIntegrable _ _)
        (intervalIntegrable_const.sub hlog)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)),
        ae_mono Measure.restrict_le_self (volume.ae_ne (0 : ℝ))] with t ht ht₀
      have ht₁ : |t| ≤ 1 := abs_le.mpr ht
      have hbelow : |t| ≤ ‖(t : ℂ) - Complex.I * (h : ℂ)‖ := by
        simpa [Complex.sub_re, Complex.mul_re] using
          Complex.abs_re_le_norm ((t : ℂ) - Complex.I * (h : ℂ))
      have habove : ‖(t : ℂ) - Complex.I * (h : ℂ)‖ ≤ 2 := by
        calc
          ‖(t : ℂ) - Complex.I * (h : ℂ)‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I * (h : ℂ)‖ :=
            norm_sub_le _ _
          _ = |t| + h := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
          _ ≤ 2 := by linarith
      have hlower : Real.log t ≤ Real.log ‖(t : ℂ) - Complex.I * (h : ℂ)‖ := by
        rw [← Real.log_abs t]
        exact Real.log_le_log (abs_pos.mpr ht₀) hbelow
      have hupper := Real.log_le_sub_one_of_pos (norm_sub_imaginary_pos t hh)
      have hlogt : Real.log t ≤ 0 := by
        rw [← Real.log_abs t]
        exact Real.log_nonpos (abs_nonneg _) ht₁
      change 1 + |Real.log ‖(t : ℂ) - Complex.I * (h : ℂ)‖| ≤ 2 - Real.log t
      have habs : |Real.log ‖(t : ℂ) - Complex.I * (h : ℂ)‖| ≤ 1 - Real.log t :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    _ = 6 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hlog,
        intervalIntegral.integral_const, integral_log]
      norm_num [smul_eq_mul, Real.log_neg_eq_log]

/-- Scaling the near-pole logarithmic integral by x = u * t gives an
upper bound of 6 / u on the closed interval [-u * r, u * r]. -/
theorem setIntegral_scaled_one_add_abs_log_norm_sub_I_le {u r : ℝ}
    (hu : 0 < u) (hur : 1 / u ≤ r) (hr : r ≤ 1) :
    (∫ x in Icc (-(u * r)) (u * r),
      (u ^ 2)⁻¹ * (1 + |Real.log ‖((x : ℂ) - Complex.I) / (u : ℂ)‖|)) ≤ 6 / u := by
  have hh : 0 < 1 / u := one_div_pos.mpr hu
  have hr₀ : 0 ≤ r := hh.le.trans hur
  have hchange (x : ℝ) :
      ((x : ℂ) - Complex.I) / (u : ℂ) =
        ((x / u : ℝ) : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ) := by
    push_cast
    rw [sub_div, div_eq_mul_inv Complex.I, one_div]
  have hendpoint : u * r / u = r := by
    rw [mul_comm, mul_div_cancel_right₀ _ hu.ne']
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self (mul_nonneg hu.le hr₀)),
    intervalIntegral.integral_const_mul]
  simp_rw [hchange]
  rw [intervalIntegral.integral_comp_div
    (f := fun t : ℝ => 1 + |Real.log ‖(t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)‖|)
    hu.ne', neg_div, hendpoint, smul_eq_mul, ← mul_assoc]
  have hfactor : (u ^ 2)⁻¹ * u = u⁻¹ := by
    field_simp
  rw [hfactor, show 6 / u = u⁻¹ * 6 by rw [div_eq_mul_inv, mul_comm]]
  exact mul_le_mul_of_nonneg_left
    (integral_one_add_abs_log_norm_sub_imaginary_le hh (hur.trans hr) hr₀ hr)
    (inv_nonneg.mpr hu.le)

/-- The rational coefficient of the double pole in the translated potential. -/
@[expose] noncomputable def stripPoleCoefficient (s : ℝ) : ℝ :=
  2 * (1 - s) / (1 - 2 * s) ^ 2

/-- The double-pole coefficient at parameter zero. -/
@[simp] theorem stripPoleCoefficient_zero : stripPoleCoefficient 0 = 2 := by
  norm_num [stripPoleCoefficient]

/-- The error of the pole-coefficient difference quotient from its value
six at zero is linear in the parameter on 0 < s ≤ 1/4. -/
theorem abs_stripPoleCoefficient_sub_two_div_sub_six_le {s : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1 / 4) :
    |(stripPoleCoefficient s - 2) / s - 6| ≤ 64 * s := by
  have hd : (1 / 2 : ℝ) ≤ 1 - 2 * s := by linarith
  have hd₀ : 0 < 1 - 2 * s := by linarith
  have heq : (stripPoleCoefficient s - 2) / s - 6 =
      (16 - 24 * s) * s / (1 - 2 * s) ^ 2 := by
    unfold stripPoleCoefficient
    field_simp [hs.ne', hd₀.ne']
    ring
  have hnum : 0 ≤ 16 - 24 * s := by linarith
  rw [heq, abs_of_nonneg (div_nonneg (mul_nonneg hnum hs.le) (sq_nonneg _))]
  apply (div_le_iff₀ (pow_pos hd₀ 2)).mpr
  have hsq : (1 / 4 : ℝ) ≤ (1 - 2 * s) ^ 2 := by nlinarith [sq_nonneg (1 / 2 - 2 * s)]
  calc
    (16 - 24 * s) * s ≤ 16 * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    _ = (64 * s) * (1 / 4) := by ring
    _ ≤ (64 * s) * (1 - 2 * s) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)

end NLW
