module

public import NLW.Oscillator.TailComparisonCurve
public import NLW.Oscillator.StripWidth

import NLW.Oscillator.TailRadius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison with the translated limiting tail potential

Factoring the decaying exponential isolates a parameter difference with
nonpositive real exponent. A derivative bound controls the vertical shift.
-/

public section

namespace NLW

private theorem tailComparisonCurve_one {t y : ℝ} (ht : 64 ≤ t) :
    tailComparisonCurve 1 t y =
      (Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹ := by
  have hne : Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hlo := (tailComparisonLog_re_bounds (y := y) ht).1
    rw [tailComparisonLog, h, Complex.log_zero, Complex.zero_re] at hlo
    linarith only [ht, hlo]
  rw [tailComparisonCurve, Complex.ofReal_one, mul_one,
    show -2 * tailComparisonLog t y = -(2 * tailComparisonLog t y) by ring,
    Complex.exp_neg, Complex.exp_ofNat_mul, tailComparisonLog, Complex.exp_log hne]

private theorem norm_tailComparisonCurve_one_le {t y : ℝ} (ht : 64 ≤ t) :
    ‖tailComparisonCurve 1 t y‖ ≤ Real.exp (-2 * (t - 1)) := by
  rw [tailComparisonCurve, Complex.norm_exp, Real.exp_le_exp]
  have hlo := (tailComparisonLog_re_bounds (y := y) ht).1
  norm_num [Complex.neg_re, Complex.mul_re, neg_mul]
  linarith only [hlo]

/-- The limiting potential decays exponentially, uniformly at every real height. -/
theorem norm_tail_limiting_potential_le {t y : ℝ} (ht : 64 ≤ t) :
    ‖(2 : ℂ) / Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2‖ ≤
      2 * Real.exp (-2 * (t - 1)) := by
  rw [div_eq_mul_inv, ← tailComparisonCurve_one ht, norm_mul, Complex.norm_ofNat]
  gcongr
  exact norm_tailComparisonCurve_one_le ht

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

/-- On the tail strip the limiting potential is Lipschitz in height with an
exponentially decaying constant. -/
theorem norm_tail_limiting_potential_sub_le {t y v : ℝ} (ht : 64 ≤ t)
    (hy : |y| ≤ 2) (hv : |v| ≤ 2) :
    ‖(2 : ℂ) / Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 -
      2 / Complex.cosh ((t : ℂ) + (v : ℂ) * Complex.I) ^ 2‖ ≤
      8 * Real.exp (-2 * (t - 1)) * |y - v| := by
  have hd (u : ℝ) (hu : u ∈ Set.Icc (-2 : ℝ) 2) :
      HasDerivAt (fun w => (2 : ℂ) * tailComparisonCurve 1 t w)
        (2 * (Complex.I * (-2) * Complex.tanh ((t : ℂ) + (u : ℂ) * Complex.I) *
          tailComparisonCurve 1 t u)) u := by
    simpa only [Complex.ofReal_one, mul_one] using
      (hasDerivAt_tailComparisonCurve (s := 1) (by linarith only [ht]) (abs_le.mpr hu)).const_mul
        (2 : ℂ)
  have hb (u : ℝ) (hu : u ∈ Set.Icc (-2 : ℝ) 2) :
      ‖deriv (fun w => (2 : ℂ) * tailComparisonCurve 1 t w) u‖ ≤
        8 * Real.exp (-2 * (t - 1)) := by
    have hre : ((t : ℂ) + (u : ℂ) * Complex.I).re = t := by
      simp [Complex.add_re, Complex.mul_re]
    have htan := (tail_tanh_bounds (hre.symm ▸ ht)).2
    rw [(hd u hu).deriv]
    simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_ofNat, one_mul]
    calc
      _ ≤ 2 * (2 * 2 * Real.exp (-2 * (t - 1))) := by
        gcongr
        exact norm_tailComparisonCurve_one_le ht
      _ = _ := by ring
  have h := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) hb (abs_le.mp hv) (abs_le.mp hy)
  simpa only [tailComparisonCurve_one ht, ← div_eq_mul_inv, Real.norm_eq_abs] using h

private theorem tailComparisonCurve_pow_sub_two {d : ℕ} {s t y : ℝ}
    (hd : 2 ≤ d) (hs : s = (d : ℝ)⁻¹) :
    tailComparisonCurve s t y ^ (d - 2) =
      Complex.exp (((-2 : ℂ) + 4 * (s : ℂ)) * tailComparisonLog t y) := by
  have hd₀ : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsd : (d : ℂ) * (s : ℂ) = 1 := by
    exact_mod_cast (show (d : ℝ) * s = 1 from by rw [hs, mul_inv_cancel₀ hd₀])
  rw [tailComparisonCurve, ← Complex.exp_natCast_mul, Nat.cast_sub hd]
  congr 1
  rw [show ((d : ℂ) - (2 : ℕ)) * (-2 * (s : ℂ) * tailComparisonLog t y) =
      (-2 * ((d : ℂ) * (s : ℂ)) + 4 * (s : ℂ)) * tailComparisonLog t y by push_cast; ring,
    hsd, mul_one]

/-- The comparison amplitude gives the unshifted limiting potential to first
order in the inverse degree, with exponential decay in the tail. -/
theorem norm_tail_comparison_potential_sub_le {d : ℕ} {s t y : ℝ}
    (hd : 2 ≤ d) (hs : s = (d : ℝ)⁻¹) (hsmax : s ≤ 1 / 16) (ht : 64 ≤ t) :
    ‖(2 * (1 - (s : ℂ))) * tailComparisonCurve s t y ^ (d - 2) -
      2 / Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2‖ ≤
      2 * (s + 4 * s * (t + 3)) * Real.exp (-t / 8) := by
  let L := tailComparisonLog t y
  let E := Complex.exp (((-2 : ℂ) + 4 * (s : ℂ)) * L)
  let F := Complex.exp ((-4 : ℂ) * (s : ℂ) * L)
  have hs₀ : 0 ≤ s := hs ▸ inv_nonneg.mpr (Nat.cast_nonneg d)
  have hL := (tailComparisonLog_re_bounds (y := y) ht).1
  change t - 1 ≤ L.re at hL
  have hL₀ : 0 ≤ L.re := by linarith only [ht, hL]
  have hE : ‖E‖ ≤ Real.exp (-t / 8) := by
    change ‖Complex.exp (((-2 : ℂ) + 4 * (s : ℂ)) * L)‖ ≤ _
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hcoef : -2 + 4 * s ≤ -1 := by linarith only [hsmax]
    have hprod := mul_le_mul_of_nonneg_right hcoef hL₀
    norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im]
    linarith only [hprod, hL, ht]
  have hF : ‖F - 1‖ ≤ 4 * s * (t + 3) := by
    have hre : ((-4 : ℂ) * (s : ℂ) * L).re ≤ 0 := by
      norm_num [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]
      nlinarith only [mul_nonneg hs₀ hL₀]
    apply (norm_exp_sub_one_le_of_re_nonpos hre).trans
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hs₀]
    exact mul_le_mul_of_nonneg_left (norm_tailComparisonLog_le ht) (by positivity)
  have hEF : E * F = tailComparisonCurve 1 t y := by
    change Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add, tailComparisonCurve, Complex.ofReal_one]
    congr 1
    ring
  have hsub : ‖1 - (s : ℂ) - F‖ ≤ s + 4 * s * (t + 3) := by
    rw [show 1 - (s : ℂ) - F = -(s : ℂ) + -(F - 1) by ring]
    calc
      _ ≤ ‖-(s : ℂ)‖ + ‖-(F - 1)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs₀]
        exact add_le_add (le_refl s) hF
  rw [tailComparisonCurve_pow_sub_two hd hs, div_eq_mul_inv, ← tailComparisonCurve_one ht, ← hEF]
  change ‖2 * (1 - (s : ℂ)) * E - 2 * (E * F)‖ ≤ _
  rw [show 2 * (1 - (s : ℂ)) * E - 2 * (E * F) = 2 * (1 - (s : ℂ) - F) * E by ring,
    norm_mul, norm_mul, Complex.norm_ofNat]
  gcongr

/-- The strip-width translation changes the limiting tail potential by at
most an inverse-degree sized multiple of its exponential decay. -/
theorem norm_tail_limiting_potential_shift_sub_le {s t y : ℝ} (hs : 0 ≤ s)
    (hsmax : s ≤ 1 / 16) (ht : 64 ≤ t) (hy₀ : 0 ≤ y) (hy₂ : y ≤ 2) :
    ‖(2 : ℂ) / Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2 -
      2 / Complex.cosh ((t : ℂ) + ((y - (stripWidth s - Real.pi / 2) : ℝ) : ℂ) *
        Complex.I) ^ 2‖ ≤ 48 * s * Real.exp (-2 * (t - 1)) := by
  obtain ⟨hδ₀, hδ₁, _⟩ := stripWidth_tail_bounds hs hsmax
  have hv : |y - (stripWidth s - Real.pi / 2)| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [hy₀, hδ₁, hsmax], by linarith only [hy₂, hδ₀]⟩
  have h := norm_tail_limiting_potential_sub_le ht (abs_le.mpr ⟨by linarith, hy₂⟩) hv
  rw [show y - (y - (stripWidth s - Real.pi / 2)) = stripWidth s - Real.pi / 2 by ring,
    abs_of_nonneg hδ₀] at h
  exact h.trans (calc
    _ ≤ 8 * Real.exp (-2 * (t - 1)) * (6 * s) :=
      mul_le_mul_of_nonneg_left hδ₁ (by positivity)
    _ = _ := by ring)

/-- The inverse-degree comparison potential approximates the translated
limiting potential uniformly on the tail. -/
theorem norm_tail_comparison_potential_sub_shift_le {d : ℕ} {s t y : ℝ}
    (hd : 2 ≤ d) (hs : s = (d : ℝ)⁻¹) (hsmax : s ≤ 1 / 16) (ht : 64 ≤ t)
    (hy₀ : 0 ≤ y) (hy₂ : y ≤ 2) :
    ‖(2 * (1 - (s : ℂ))) * tailComparisonCurve s t y ^ (d - 2) -
      2 / Complex.cosh ((t : ℂ) + ((y - (stripWidth s - Real.pi / 2) : ℝ) : ℂ) *
        Complex.I) ^ 2‖ ≤ s * (1 + t) ^ 2 * Real.exp (-t / 8) := by
  have hs₀ : 0 ≤ s := hs ▸ inv_nonneg.mpr (Nat.cast_nonneg d)
  have he : Real.exp (-2 * (t - 1)) ≤ Real.exp (-t / 8) :=
    Real.exp_le_exp.mpr (by linarith only [ht])
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((2 : ℂ) / Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2) _).trans ?_
  calc
    _ ≤ 2 * (s + 4 * s * (t + 3)) * Real.exp (-t / 8) +
        48 * s * Real.exp (-2 * (t - 1)) :=
      add_le_add (norm_tail_comparison_potential_sub_le hd hs hsmax ht)
        (norm_tail_limiting_potential_shift_sub_le hs₀ hsmax ht hy₀ hy₂)
    _ ≤ (8 * t + 74) * s * Real.exp (-t / 8) := by
      calc
        _ ≤ 2 * (s + 4 * s * (t + 3)) * Real.exp (-t / 8) +
            48 * s * Real.exp (-t / 8) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left he (by positivity))
        _ = _ := by ring
    _ ≤ _ := by
      have hcoef : 8 * t + 74 ≤ (1 + t) ^ 2 := by
        nlinarith only [ht, sq_nonneg (t - 64)]
      calc
        _ ≤ (1 + t) ^ 2 * s * Real.exp (-t / 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hs₀) (by positivity)
        _ = _ := by ring

end NLW
