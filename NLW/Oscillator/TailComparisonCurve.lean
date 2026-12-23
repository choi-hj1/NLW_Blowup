module

public import NLW.Oscillator.VerticalTailFlow
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The comparison curve for the vertical oscillator tail

The principal logarithm of the hyperbolic cosine is regular on the tail strip.
Its exponential at inverse-degree scaling gives a comparison for the tail flow.
-/

public section

namespace NLW

/-- The logarithm of the hyperbolic cosine on the vertical line through `t`. -/
@[expose] noncomputable def tailComparisonLog (t y : ℝ) : ℂ :=
  Complex.log (Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I))

/-- The exponential comparison amplitude on the vertical line through `t`. -/
@[expose] noncomputable def tailComparisonCurve (s t y : ℝ) : ℂ :=
  Complex.exp ((-2 * (s : ℂ)) * tailComparisonLog t y)

private theorem tailPoint_re (t y : ℝ) :
    ((t : ℂ) + (y : ℂ) * Complex.I).re = t := by
  simp [Complex.add_re, Complex.mul_re]

/-- The hyperbolic cosine stays in the domain of the principal logarithm on the tail strip. -/
theorem tail_cosh_mem_slitPlane {t y : ℝ} (ht : 0 < t) (hy : |y| ≤ 2) :
    Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  by_cases h : y = 0
  · subst y
    simpa using Complex.ofReal_mem_slitPlane.mpr (Real.cosh_pos t)
  have hy' := abs_le.mp hy
  have hsin : Real.sin y ≠ 0 := by
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have hpos := Real.sin_pos_of_pos_of_le_two (neg_pos.mpr hneg) (by linarith only [hy'.1])
      rw [Real.sin_neg] at hpos
      exact (neg_pos.mp hpos).ne
    · exact (Real.sin_pos_of_pos_of_le_two hpos hy'.2).ne'
  apply Complex.mem_slitPlane_iff.mpr
  right
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  simpa [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.add_im, Complex.mul_im, Complex.mul_re] using
    mul_ne_zero (Real.sinh_pos_iff.mpr ht).ne' hsin

private theorem exp_neg_two_mul_le_eighth {t : ℝ} (ht : 64 ≤ t) :
    Real.exp (-2 * t) ≤ 1 / 8 := by
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀
    (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (2 * t)]

private theorem tail_exp_norms {z : ℂ} {t : ℝ} (hz : z.re = t) :
    ‖Complex.exp z‖ = Real.exp t ∧ ‖Complex.exp (-z)‖ = Real.exp (-t) ∧
      ‖Complex.exp (-2 * z)‖ = Real.exp (-2 * t) := by
  simp [Complex.norm_exp, hz, Complex.mul_re, Complex.neg_re]

/-- The real part of the logarithm lies between `t - 1` and `t`. -/
theorem tailComparisonLog_re_bounds {t y : ℝ} (ht : 64 ≤ t) :
    t - 1 ≤ (tailComparisonLog t y).re ∧ (tailComparisonLog t y).re ≤ t := by
  let z : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
  obtain ⟨he, hen, _⟩ := tail_exp_norms (show z.re = t from tailPoint_re t y)
  have hratio : Real.exp (-t) ≤ Real.exp t * (1 / 8) := by
    have h := mul_le_mul_of_nonneg_left (exp_neg_two_mul_le_eighth ht) (Real.exp_pos t).le
    rwa [← Real.exp_add, show t + -2 * t = -t by ring] at h
  have hunit : Real.exp (-1) ≤ 7 / 16 := by
    have he1 : (64 / 27 : ℝ) ≤ Real.exp 1 := calc
      _ = (1 + (3 : ℝ)⁻¹) ^ 3 := by norm_num
      _ ≤ _ := Real.one_add_inv_pow_le_exp (n := 3)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hlo : Real.exp (t - 1) ≤ ‖Complex.cosh z‖ := by
    rw [sub_eq_add_neg, Real.exp_add]
    calc
      _ ≤ Real.exp t * (7 / 16) := mul_le_mul_of_nonneg_left hunit (Real.exp_pos _).le
      _ ≤ (Real.exp t - Real.exp (-t)) / 2 := by linarith only [hratio]
      _ ≤ _ := by
        have h := norm_sub_norm_le (Complex.exp z) (-Complex.exp (-z))
        rw [he, norm_neg, hen, sub_neg_eq_add] at h
        rw [Complex.cosh, norm_div, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right h (by norm_num)
  have hhi : ‖Complex.cosh z‖ ≤ Real.exp t := by
    rw [Complex.cosh, norm_div, Complex.norm_ofNat]
    have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
    rw [he, hen] at h
    have hn : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  change t - 1 ≤ (Complex.log (Complex.cosh z)).re ∧
    (Complex.log (Complex.cosh z)).re ≤ t
  rw [Complex.log_re]
  exact ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlo,
    by simpa only [Real.log_exp] using Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi⟩

/-- The logarithm has norm at most `t + 3` on the tail. -/
theorem norm_tailComparisonLog_le {t y : ℝ} (ht : 64 ≤ t) :
    ‖tailComparisonLog t y‖ ≤ t + 3 := by
  let L := tailComparisonLog t y
  obtain ⟨hlo, hhi⟩ := tailComparisonLog_re_bounds (y := y) ht
  have hre : 0 ≤ L.re := by change t - 1 ≤ L.re at hlo; linarith only [hlo, ht]
  have him : |L.im| ≤ 4 := by
    have h₁ := Complex.neg_pi_lt_log_im (Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I))
    have h₂ := Complex.log_im_le_pi (Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I))
    change -Real.pi < L.im at h₁
    change L.im ≤ Real.pi at h₂
    exact abs_le.mpr ⟨by linarith [Real.pi_le_four], by linarith [Real.pi_le_four]⟩
  have hsq₁ : L.re ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hre hhi 2
  have hsq₂ : L.im ^ 2 ≤ 4 ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2
  have hn : ‖L‖ ^ 2 = L.re ^ 2 + L.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  change ‖L‖ ≤ t + 3
  nlinarith only [hn, hsq₁, hsq₂, ht, norm_nonneg L]

private theorem tail_tanh_sub_one_bound {z : ℂ} (ht : 64 ≤ z.re) :
    ‖Complex.tanh z - 1‖ ≤ 1 / 2 := by
  let q := Complex.exp (-2 * z)
  have hq : ‖q‖ ≤ 1 / 8 :=
    (tail_exp_norms (rfl : z.re = z.re)).2.2.trans_le (exp_neg_two_mul_le_eighth ht)
  have hden : 7 / 8 ≤ ‖1 + q‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-q)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith only [h, hq]
  have hne : 1 + q ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 7 / 8).trans_le hden)
  have he : Complex.exp z * q = Complex.exp (-z) := by
    rw [show q = Complex.exp (-2 * z) from rfl, ← Complex.exp_add]
    congr 1
    ring
  have heq : Complex.tanh z - 1 = -2 * q / (1 + q) := by
    rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh, ← he]
    have hsum : Complex.exp z + Complex.exp z * q ≠ 0 := by
      rw [← mul_one_add]
      exact mul_ne_zero (Complex.exp_ne_zero z) hne
    field_simp [Complex.exp_ne_zero z, hsum, hne]
    ring
  rw [heq, norm_div, norm_mul, norm_neg, Complex.norm_ofNat]
  apply (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr
  linarith only [hq, hden]

/-- The hyperbolic tangent has positive real part and norm at most two on the tail. -/
theorem tail_tanh_bounds {z : ℂ} (ht : 64 ≤ z.re) :
    0 < (Complex.tanh z).re ∧ ‖Complex.tanh z‖ ≤ 2 := by
  have h := tail_tanh_sub_one_bound ht
  have hre := Complex.abs_re_le_norm (Complex.tanh z - 1)
  rw [Complex.sub_re, Complex.one_re] at hre
  have hn := norm_le_norm_add_norm_sub' (Complex.tanh z) (1 : ℂ)
  rw [norm_one] at hn
  exact ⟨by linarith only [h, (abs_le.mp (hre.trans h)).1], by linarith only [h, hn]⟩

private theorem tailComparisonCurve_norm_eq (s t y : ℝ) :
    ‖tailComparisonCurve s t y‖ = Real.exp (-2 * s * (tailComparisonLog t y).re) := by
  rw [tailComparisonCurve, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- The comparison amplitude is bounded by the real exponential `exp (-s*t)`. -/
theorem norm_tailComparisonCurve_le_exp {s t y : ℝ} (hs : 0 ≤ s) (ht : 64 ≤ t) :
    ‖tailComparisonCurve s t y‖ ≤ Real.exp (-s * t) := by
  rw [tailComparisonCurve_norm_eq, Real.exp_le_exp]
  have h : t ≤ 2 * (tailComparisonLog t y).re :=
    by linarith only [(tailComparisonLog_re_bounds (y := y) ht).1, ht]
  linarith only [mul_le_mul_of_nonneg_left h hs]

/-- Up to `s*t = 1` the comparison amplitude stays inside the prescribed state disk. -/
theorem norm_tailComparisonCurve_le_radius {s t y : ℝ} (hs : 0 ≤ s) (ht : 64 ≤ t)
    (hst : s * t ≤ 1) : ‖tailComparisonCurve s t y‖ ≤ 1 - s * t / 4 := by
  have hst₀ : 0 ≤ s * t := mul_nonneg hs (by linarith only [ht])
  have hpos : 0 < 1 + s * t := by linarith only [hst₀]
  calc
    _ ≤ Real.exp (-s * t) := norm_tailComparisonCurve_le_exp hs ht
    _ = (Real.exp (s * t))⁻¹ := by rw [neg_mul, Real.exp_neg]
    _ ≤ (1 + s * t)⁻¹ := inv_anti₀ hpos (by simpa only [add_comm] using Real.add_one_le_exp (s * t))
    _ ≤ 1 - s * t / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith only [hst₀, mul_nonneg hst₀ (sub_nonneg.mpr hst)]

/-- At inverse-degree scaling the degree-th power is the inverse square of the hyperbolic cosine. -/
theorem tailComparisonCurve_pow {d : ℕ} (hd : 0 < d) {s t y : ℝ}
    (hs : s = (d : ℝ)⁻¹) (ht : 0 < t) (hy : |y| ≤ 2) :
    tailComparisonCurve s t y ^ d =
      (Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹ := by
  have hcosh := Complex.slitPlane_ne_zero (tail_cosh_mem_slitPlane ht hy)
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [tailComparisonCurve, ← Complex.exp_natCast_mul, hs, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  rw [show (d : ℂ) * (-2 * (d : ℂ)⁻¹ * tailComparisonLog t y) =
      -(tailComparisonLog t y * 2) by field_simp,
    Complex.exp_neg, Complex.exp_mul_ofNat, tailComparisonLog, Complex.exp_log hcosh]

private theorem cpow_half_sq_eq_self_of_pos_re {z : ℂ} (hz : 0 < z.re) :
    (z ^ (2 : ℕ)) ^ ((2 : ℂ)⁻¹) = z := by
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have him : (Complex.log z * 2).im = 2 * z.arg := by
    simp [Complex.mul_im, Complex.log_im, mul_comm]
  calc
    _ = (z ^ (2 : ℂ)) ^ ((2 : ℂ)⁻¹) := by rw [Complex.cpow_two]
    _ = z ^ ((2 : ℂ) * (2 : ℂ)⁻¹) := by
      symm
      apply Complex.cpow_mul
      · rw [him]; linarith only [harg.1]
      · rw [him]; linarith only [harg.2]
    _ = z := by rw [mul_inv_cancel₀ (by norm_num), Complex.cpow_one]

/-- The principal square root in the tail vector field is the hyperbolic tangent
along the comparison amplitude. -/
theorem tailComparisonCurve_cpow_half {d : ℕ} (hd : 0 < d) {s t y : ℝ}
    (hs : s = (d : ℝ)⁻¹) (ht : 64 ≤ t) (hy : |y| ≤ 2) :
    (1 - tailComparisonCurve s t y ^ d) ^ ((2 : ℂ)⁻¹) =
      Complex.tanh ((t : ℂ) + (y : ℂ) * Complex.I) := by
  let z : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
  have ht₀ : 0 < t := by linarith only [ht]
  have hcosh : Complex.cosh z ≠ 0 :=
    Complex.slitPlane_ne_zero (tail_cosh_mem_slitPlane ht₀ hy)
  have hsq : 1 - (Complex.cosh z ^ 2)⁻¹ = Complex.tanh z ^ 2 := by
    rw [Complex.tanh_eq_sinh_div_cosh, div_pow]
    apply (eq_div_iff (pow_ne_zero 2 hcosh)).mpr
    rw [sub_mul, one_mul, inv_mul_cancel₀ (pow_ne_zero 2 hcosh)]
    exact sub_eq_iff_eq_add.mpr (Complex.cosh_sq (x := z))
  rw [tailComparisonCurve_pow hd hs ht₀ hy, hsq]
  exact cpow_half_sq_eq_self_of_pos_re (tail_tanh_bounds ((tailPoint_re t y).symm ▸ ht)).1

/-- The comparison curve solves the vertical equation with one extra amplitude factor. -/
theorem hasDerivAt_tailComparisonCurve {s t y : ℝ} (ht : 0 < t) (hy : |y| ≤ 2) :
    HasDerivAt (tailComparisonCurve s t)
      (Complex.I * (-2 * (s : ℂ)) * Complex.tanh ((t : ℂ) + (y : ℂ) * Complex.I) *
        tailComparisonCurve s t y) y := by
  let z : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
  have hline : HasDerivAt (fun w : ℂ => (t : ℂ) + w * Complex.I) Complex.I (y : ℂ) := by
    simpa only [id, one_mul] using
      (((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (t : ℂ))
  have hlog : HasDerivAt (fun w => Complex.log (Complex.cosh w)) (Complex.tanh z) z := by
    rw [Complex.tanh_eq_sinh_div_cosh]
    exact (Complex.hasDerivAt_cosh _).clog (tail_cosh_mem_slitPlane ht hy)
  have h := ((((hlog.comp (y : ℂ) hline).const_mul (-2 * (s : ℂ))).cexp).comp_ofReal)
  convert h using 1
  · rfl
  change Complex.I * (-2 * (s : ℂ)) * Complex.tanh z * tailComparisonCurve s t y =
    Complex.exp ((-2 * (s : ℂ)) * Complex.log (Complex.cosh z)) *
      (-2 * (s : ℂ) * (Complex.tanh z * Complex.I))
  rw [tailComparisonCurve, tailComparisonLog]
  ring

private theorem norm_exp_sub_one_le_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ := by
  have hderiv (u : ℝ) :
      HasDerivAt (fun v : ℝ => Complex.exp ((v : ℂ) * z))
        (Complex.exp ((u : ℂ) * z) * z) u := by
    simpa only [id, one_mul] using (((hasDerivAt_id (u : ℂ)).mul_const z).cexp.comp_ofReal)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun u _ => (hderiv u).hasDerivWithinAt)
    (fun u hu => show ‖Complex.exp ((u : ℂ) * z) * z‖ ≤ ‖z‖ by
      rw [norm_mul, Complex.norm_exp]
      apply mul_le_of_le_one_left (norm_nonneg z)
      apply Real.exp_le_one_iff.mpr
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
        mul_nonpos_of_nonneg_of_nonpos hu.1 hz)
  simpa only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, one_mul, Complex.exp_zero] using h

/-- The comparison curve has residual at most `8*s²*(t+3)` in the actual vertical tail ODE. -/
theorem norm_tailComparisonCurve_residual_le {d : ℕ} (hd : 0 < d) {s t y : ℝ}
    (hs : s = (d : ℝ)⁻¹) (ht : 64 ≤ t) (hy : |y| ≤ 2) :
    ‖deriv (tailComparisonCurve s t) y -
      Complex.I * verticalTailRhs d s (tailComparisonCurve s t y)‖ ≤ 8 * s ^ 2 * (t + 3) := by
  let z : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
  have hs₀ : 0 ≤ s := hs ▸ inv_nonneg.mpr (Nat.cast_nonneg d)
  have ht₀ : 0 < t := by linarith only [ht]
  have hcoef : ‖(-2 * (s : ℂ))‖ = 2 * s := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hs₀]
  have hclose : ‖tailComparisonCurve s t y - 1‖ ≤ 2 * s * (t + 3) := by
    rw [tailComparisonCurve]
    have hlog : 0 ≤ (tailComparisonLog t y).re :=
      by linarith only [(tailComparisonLog_re_bounds (y := y) ht).1, ht]
    have harg : ((-2 * (s : ℂ)) * tailComparisonLog t y).re ≤ 0 := by
      simpa [Complex.mul_re, Complex.mul_im, neg_mul] using
        (mul_nonpos_of_nonpos_of_nonneg (show -2 * s ≤ 0 by linarith only [hs₀]) hlog)
    apply (norm_exp_sub_one_le_of_re_nonpos harg).trans
    rw [norm_mul, hcoef]
    exact mul_le_mul_of_nonneg_left (norm_tailComparisonLog_le ht) (by positivity)
  rw [(hasDerivAt_tailComparisonCurve ht₀ hy).deriv, verticalTailRhs,
    tailComparisonCurve_cpow_half hd hs ht hy]
  change ‖Complex.I * (-2 * (s : ℂ)) * Complex.tanh z * tailComparisonCurve s t y -
    Complex.I * (-2 * (s : ℂ) * Complex.tanh z)‖ ≤ _
  rw [show Complex.I * (-2 * (s : ℂ)) * Complex.tanh z * tailComparisonCurve s t y -
      Complex.I * (-2 * (s : ℂ) * Complex.tanh z) =
      Complex.I * (-2 * (s : ℂ)) * Complex.tanh z * (tailComparisonCurve s t y - 1) by ring,
    norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hcoef]
  calc
    _ ≤ (2 * s * 2) * (2 * s * (t + 3)) := by
      gcongr
      exact (tail_tanh_bounds ((tailPoint_re t y).symm ▸ ht)).2
    _ = _ := by ring

end NLW
