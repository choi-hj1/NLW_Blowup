module

public import NLW.Oscillator.PeriodicAnalytic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fourier decay from holomorphy in a horizontal strip

Cauchy's rectangle theorem shifts the Fourier integral while periodicity cancels
the two vertical integrals. Compactness bounds the potential on the two shifted
segments, giving exponential decay and absolute weighted summability.
-/

public section

open Complex Set

namespace NLW

/-- The Fourier coefficient of the real trace at frequency (2j), normalized by
the period (pi). -/
@[expose] noncomputable def stripFourierCoeff (V : ℂ → ℂ) (j : ℤ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ x : ℝ in 0..Real.pi, V x * Complex.exp (-2 * (j : ℂ) * I * x)

/-- A horizontal contour shift preserves the integral of a holomorphic periodic
function over one period, for either sign of the shift. -/
theorem integral_periodic_horizontal_shift {a T h : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => F (z + (T : ℂ))) F (horizontalStrip a))
    (hh : |h| < a) :
    (∫ x : ℝ in 0..T, F x) = ∫ x : ℝ in 0..T, F ((x : ℂ) + (h : ℂ) * I) := by
  have ha : 0 < a := (abs_nonneg h).trans_lt hh
  have hy (y : ℝ) (hy : y ∈ uIcc 0 h) : |y| < a := by
    have hhi := hy.2.trans_lt (max_lt ha (abs_lt.mp hh).2)
    have hlo' := (lt_min (show -a < 0 by linarith) (abs_lt.mp hh).1).trans_le hy.1
    exact abs_lt.mpr ⟨hlo', hhi⟩
  have hrect : (uIcc 0 T ×ℂ uIcc 0 h) ⊆ horizontalStrip a := by
    intro z hz
    exact hy z.im (mem_reProdIm.mp hz).2
  have hside :
      (∫ y : ℝ in 0..h, F ((T : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in 0..h, F ((y : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro y hymem
    have hz : (y : ℂ) * I ∈ horizontalStrip a := by
      simpa [horizontalStrip, Complex.mul_im] using hy y hymem
    simpa only [add_comm ((y : ℂ) * I) (T : ℂ)] using hper hz
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn F
    (⟨0, 0⟩ : ℂ) (⟨T, h⟩ : ℂ) (hF.mono hrect)
  change (∫ x : ℝ in 0..T, F ((x : ℂ) + (↑(0 : ℝ) : ℂ) * I)) -
    (∫ x : ℝ in 0..T, F ((x : ℂ) + (h : ℂ) * I)) +
    I • (∫ y : ℝ in 0..h, F ((T : ℂ) + (y : ℂ) * I)) -
    I • (∫ y : ℝ in 0..h, F ((↑(0 : ℝ) : ℂ) + (y : ℂ) * I)) = 0 at hc
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, hside, add_sub_cancel_right] at hc
  exact sub_eq_zero.mp hc

/-- The normalized Fourier integral can be evaluated at any height strictly
inside the holomorphic strip. -/
theorem stripFourierCoeff_eq_shifted_integral {a h : ℝ} {V : ℂ → ℂ}
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hh : |h| < a) (j : ℤ) :
    stripFourierCoeff V j = (Real.pi : ℂ)⁻¹ * ∫ x : ℝ in 0..Real.pi,
      V ((x : ℂ) + (h : ℂ) * I) *
        Complex.exp (-2 * (j : ℂ) * I * ((x : ℂ) + (h : ℂ) * I)) := by
  let F : ℂ → ℂ := fun z => V z * Complex.exp (-2 * (j : ℂ) * I * z)
  have hF : DifferentiableOn ℂ F (horizontalStrip a) :=
    hV.mul (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
  have hmode : Complex.exp (-2 * (j : ℂ) * I * (Real.pi : ℂ)) = 1 := by
    rw [show -2 * (j : ℂ) * I * (Real.pi : ℂ) = ((-j : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast
      ring, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hFper : EqOn (fun z : ℂ => F (z + (Real.pi : ℂ))) F (horizontalStrip a) := by
    intro z hz
    dsimp only [F]
    have hVperiod : V (z + (Real.pi : ℂ)) = V z := hper hz
    rw [hVperiod, mul_add, Complex.exp_add, hmode, mul_one]
  exact congrArg ((Real.pi : ℂ)⁻¹ * ·) (integral_periodic_horizontal_shift hF hFper hh)

/-- Shifting the contour to height (3a/4) or (-3a/4), according to the sign
of the frequency, gives uniform exponential decay of the coefficients. -/
theorem norm_stripFourierCoeff_le {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℤ,
      ‖stripFourierCoeff V j‖ ≤ C * Real.exp (-(3 * a * |(j : ℝ)| / 2)) := by
  have hshift (h : ℝ) (hh : |h| < a) :
      ∃ C : ℝ, ∀ x ∈ Icc 0 Real.pi, ‖V ((x : ℂ) + (h : ℂ) * I)‖ ≤ C := by
    apply isCompact_Icc.exists_bound_of_continuousOn
    apply hV.continuousOn.comp (by fun_prop)
    intro x _
    simpa [horizontalStrip, Complex.add_im, Complex.mul_im] using hh
  have hheight : 0 < 3 * a / 4 := by linarith
  have hb : |3 * a / 4| < a := by rw [abs_of_pos hheight]; linarith
  have hbneg : |-(3 * a / 4)| < a := by rwa [abs_neg]
  obtain ⟨Cpos, hpos⟩ := hshift (3 * a / 4) hb
  obtain ⟨Cneg, hneg⟩ := hshift (-(3 * a / 4)) hbneg
  have hCpos : 0 ≤ Cpos := (norm_nonneg _).trans (hpos 0 ⟨le_rfl, Real.pi_pos.le⟩)
  refine ⟨max Cpos Cneg, hCpos.trans (le_max_left _ _), ?_⟩
  intro j
  let h : ℝ := if 0 ≤ (j : ℝ) then -(3 * a / 4) else 3 * a / 4
  have hh : |h| < a := by
    dsimp only [h]
    split
    · exact hbneg
    · exact hb
  have hbound (x : ℝ) (hx : x ∈ Icc 0 Real.pi) :
      ‖V ((x : ℂ) + (h : ℂ) * I)‖ ≤ max Cpos Cneg := by
    dsimp only [h]
    split
    · exact (hneg x hx).trans (le_max_right _ _)
    · exact (hpos x hx).trans (le_max_left _ _)
  have hexponent (x : ℝ) :
      (-2 * (j : ℂ) * I * ((x : ℂ) + (h : ℂ) * I)).re =
        -(3 * a * |(j : ℝ)| / 2) := by
    have hre : (2 : ℂ).re = 2 := Complex.natCast_re 2
    have him : (2 : ℂ).im = 0 := Complex.natCast_im 2
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, hre, him, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only [h]
    split_ifs with hj
    · rw [abs_of_nonneg hj]
      ring
    · rw [abs_of_neg (lt_of_not_ge hj)]
      ring
  rw [stripFourierCoeff_eq_shifted_integral hV hper hh j, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ Real.pi⁻¹ * ((max Cpos Cneg * Real.exp (-(3 * a * |(j : ℝ)| / 2))) * Real.pi) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
      have hnorm (x : ℝ) (hx : x ∈ uIoc 0 Real.pi) :
          ‖V ((x : ℂ) + (h : ℂ) * I) *
            Complex.exp (-2 * (j : ℂ) * I * ((x : ℂ) + (h : ℂ) * I))‖ ≤
            max Cpos Cneg * Real.exp (-(3 * a * |(j : ℝ)| / 2)) := by
        rw [norm_mul, Complex.norm_exp, hexponent]
        rw [uIoc_of_le Real.pi_pos.le] at hx
        exact mul_le_mul_of_nonneg_right (hbound x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
      simpa only [sub_zero, abs_of_pos Real.pi_pos] using
        intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    _ = _ := by field_simp

/-- The real-trace Fourier coefficients are absolutely summable with the
exponential weight of half the strip width per unit of frequency. -/
theorem summable_weighted_stripFourierCoeff {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => V (z + (Real.pi : ℂ))) V (horizontalStrip a)) :
    Summable (fun j : ℤ => Real.exp (a * |(j : ℝ)|) * ‖stripFourierCoeff V j‖) := by
  obtain ⟨C, _, hC⟩ := norm_stripFourierCoeff_le ha hV hper
  have hgeo : Summable (fun n : ℕ => Real.exp (-(a / 2)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ => Real.exp (-(a / 2) * (n : ℝ))) := by
    simpa only [mul_comm (-(a / 2)), Real.exp_natCast_mul] using hgeo
  have hint : Summable (fun j : ℤ => Real.exp (-(a / 2) * |(j : ℝ)|)) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;>
      simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        using hnat
  refine (hint.mul_left C).of_nonneg_of_le (fun j => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun j => ?_)
  calc
    _ ≤ Real.exp (a * |(j : ℝ)|) * (C * Real.exp (-(3 * a * |(j : ℝ)| / 2))) :=
      mul_le_mul_of_nonneg_left (hC j) (Real.exp_pos _).le
    _ = C * Real.exp (-(a / 2) * |(j : ℝ)|) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

end NLW
