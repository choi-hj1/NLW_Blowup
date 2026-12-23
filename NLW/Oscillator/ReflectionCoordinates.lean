module

public import NLW.Oscillator.HighScatter
public import NLW.Oscillator.Reflectionless

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Free coordinates of the reflectionless oscillator

The forward coordinate has a correction with no oscillatory factor.
The backward coordinate has the same correction in modulus and tends to zero
at both ends of the real line.
-/

public section

open Filter
open scoped Topology

namespace NLW

/-- The reflectionless mode and its velocity solve the free-coordinate system. -/
theorem hasDerivAt_freeCoeffPair_reflectionlessMode {u : ℝ} (hu : 0 < u) (t : ℝ) :
    HasDerivAt (freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)))
      (freeCoeffGenerator reflectionlessPotential u t
        (freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)) t)) t := by
  have h := hasDerivAt_reflectionlessMode u t
  exact hasDerivAt_freeCoeff_pair hu (h.deriv.symm ▸ h)
    (by simpa only [neg_mul] using hasDerivAt_deriv_reflectionlessMode u t)

/-- The free coordinates of the traveling mode at any nonzero frequency. -/
theorem freeCoeffPair_reflectionlessMode {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)) t =
      ((u : ℂ) * Complex.I - Real.tanh t -
          (1 - (Real.tanh t : ℂ) ^ 2) / (2 * ((u : ℂ) * Complex.I)),
        Complex.exp (2 * ((u : ℂ) * Complex.I * t)) *
          ((1 - (Real.tanh t : ℂ) ^ 2) / (2 * ((u : ℂ) * Complex.I)))) := by
  have ha : (u : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  have hcancel : Complex.exp ((u : ℂ) * Complex.I * t) *
      Complex.exp (-((u : ℂ) * Complex.I * t)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hdouble : Complex.exp (2 * ((u : ℂ) * Complex.I * t)) =
      Complex.exp ((u : ℂ) * Complex.I * t) * Complex.exp ((u : ℂ) * Complex.I * t) := by
    rw [two_mul, Complex.exp_add]
  rw [freeCoeffPair, freeCoeffA, freeCoeffB, (hasDerivAt_reflectionlessMode u t).deriv,
    reflectionlessMode]
  apply Prod.ext
  · change (_ + _) / 2 * _ = _
    calc
      _ = ((u : ℂ) * Complex.I - Real.tanh t -
          (1 - (Real.tanh t : ℂ) ^ 2) / (2 * ((u : ℂ) * Complex.I))) *
          (Complex.exp ((u : ℂ) * Complex.I * t) *
            Complex.exp (-((u : ℂ) * Complex.I * t))) := by
        field_simp [ha]
        ring
      _ = _ := by rw [hcancel, mul_one]
  · change (_ - _) / 2 * _ = _
    rw [hdouble]
    field_simp [ha]
    ring

private theorem tendsto_freeCoeffA_reflectionlessMode {u : ℝ} (hu : u ≠ 0)
    {l : Filter ℝ} {a : ℂ}
    (hx : Tendsto (fun t : ℝ => Complex.exp (-((u : ℂ) * Complex.I * t)) *
      reflectionlessMode u t) l (𝓝 a))
    (hv : Tendsto (fun t : ℝ => Complex.exp (-((u : ℂ) * Complex.I * t)) *
      deriv (reflectionlessMode u) t) l (𝓝 ((u : ℂ) * Complex.I * a))) :
    Tendsto (freeCoeffA u (reflectionlessMode u) (deriv (reflectionlessMode u))) l (𝓝 a) := by
  have ha : (u : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  have h := (hx.add (hv.div_const ((u : ℂ) * Complex.I))).div_const (2 : ℂ)
  rw [mul_comm ((u : ℂ) * Complex.I) a, mul_div_cancel_right₀ _ ha, ← two_mul,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at h
  refine h.congr fun t => ?_
  unfold freeCoeffA
  ring

private theorem freeCoeffB_reflectionlessMode_eq {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    freeCoeffB u (reflectionlessMode u) (deriv (reflectionlessMode u)) t =
      Complex.exp ((u : ℂ) * Complex.I * t) *
        ((u : ℂ) * Complex.I * reflectionlessMode u t - deriv (reflectionlessMode u) t) /
          (2 * (u : ℂ) * Complex.I) := by
  unfold freeCoeffB
  have ha : (u : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  field_simp [ha]

/-- The incoming forward coordinate tends to iu + 1 and the backward coordinate to zero. -/
theorem tendsto_freeCoeffPair_reflectionlessMode_atBot {u : ℝ} (hu : u ≠ 0) :
    Tendsto (freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)))
      atBot (𝓝 ((u : ℂ) * Complex.I + 1, 0)) := by
  have hb := (tendsto_reflectionlessMode_backward u hu).1
  refine (tendsto_freeCoeffA_reflectionlessMode hu (tendsto_reflectionlessMode_atBot u)
    (tendsto_deriv_reflectionlessMode_atBot u)).prodMk_nhds ?_
  exact hb.congr fun t => (freeCoeffB_reflectionlessMode_eq hu t).symm

/-- The outgoing forward coordinate tends to iu - 1 and the backward coordinate to zero. -/
theorem tendsto_freeCoeffPair_reflectionlessMode_atTop {u : ℝ} (hu : u ≠ 0) :
    Tendsto (freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)))
      atTop (𝓝 ((u : ℂ) * Complex.I - 1, 0)) := by
  have hb := (tendsto_reflectionlessMode_backward u hu).2
  refine (tendsto_freeCoeffA_reflectionlessMode hu (tendsto_reflectionlessMode_atTop u)
    (tendsto_deriv_reflectionlessMode_atTop u)).prodMk_nhds ?_
  exact hb.congr fun t => (freeCoeffB_reflectionlessMode_eq hu t).symm

/-- The incoming coefficient has norm at least the frequency. -/
theorem le_norm_reflectionlessMode_incoming (u : ℝ) : u ≤ ‖(u : ℂ) * Complex.I + 1‖ := by
  simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, zero_mul, add_zero, Complex.one_im] using
    Complex.im_le_norm ((u : ℂ) * Complex.I + 1)

/-- The incoming coefficient is nonzero at positive frequency. -/
theorem reflectionlessMode_incoming_ne_zero {u : ℝ} (hu : 0 < u) :
    (u : ℂ) * Complex.I + 1 ≠ 0 :=
  norm_pos_iff.mp (hu.trans_le (le_norm_reflectionlessMode_incoming u))

/-- Division by the incoming coefficient gives unit incoming forward amplitude. -/
theorem tendsto_normalized_freeCoeffPair_reflectionlessMode_atBot {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t => ((u : ℂ) * Complex.I + 1)⁻¹ •
      freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)) t)
      atBot (𝓝 (1, 0)) := by
  simpa only [Prod.smul_mk, smul_eq_mul, mul_zero,
    inv_mul_cancel₀ (reflectionlessMode_incoming_ne_zero hu)] using
    (tendsto_freeCoeffPair_reflectionlessMode_atBot hu.ne').const_smul
      (((u : ℂ) * Complex.I + 1)⁻¹)

/-- The normalized outgoing forward amplitude is the ratio of the two diagonal limits. -/
theorem tendsto_normalized_freeCoeffPair_reflectionlessMode_atTop {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t => ((u : ℂ) * Complex.I + 1)⁻¹ •
      freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)) t)
      atTop (𝓝 (((u : ℂ) * Complex.I - 1) / ((u : ℂ) * Complex.I + 1), 0)) := by
  simpa only [Prod.smul_mk, smul_eq_mul, mul_zero, div_eq_inv_mul] using
    (tendsto_freeCoeffPair_reflectionlessMode_atTop hu.ne').const_smul
      (((u : ℂ) * Complex.I + 1)⁻¹)

/-- The transmission coefficient of the wave with unit incoming amplitude has unit norm. -/
theorem norm_reflectionlessMode_transmission {u : ℝ} (hu : 0 < u) :
    ‖((u : ℂ) * Complex.I - 1) / ((u : ℂ) * Complex.I + 1)‖ = 1 := by
  have hconj : (u : ℂ) * Complex.I - 1 = -star ((u : ℂ) * Complex.I + 1) := by
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      map_one]
    ring
  rw [hconj, norm_div, norm_neg, Complex.star_def, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (reflectionlessMode_incoming_ne_zero hu))]

private theorem norm_reflectionless_correction_le {u : ℝ} (hu : 1 ≤ u) (t : ℝ) :
    ‖(1 - (Real.tanh t : ℂ) ^ 2) / (2 * ((u : ℂ) * Complex.I))‖ ≤ 1 / 2 := by
  have hpos := zero_lt_one.trans_le hu
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.tanh_sq_lt_one t).le), norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos]
  apply (div_le_iff₀ (mul_pos two_pos hpos)).2
  nlinarith only [hu, sq_nonneg (Real.tanh t)]

/-- Before normalization, the pair has norm bounded by 5u/2 uniformly in time. -/
theorem norm_freeCoeffPair_reflectionlessMode_le {u : ℝ} (hu : 1 ≤ u) (t : ℝ) :
    ‖freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)) t‖ ≤ 5 / 2 * u := by
  have hpos := zero_lt_one.trans_le hu
  have hphase : ‖Complex.exp (2 * ((u : ℂ) * Complex.I * t))‖ = 1 := by
    rw [show (2 : ℂ) * ((u : ℂ) * Complex.I * t) = ((2 * u * t : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hbase : ‖(u : ℂ) * Complex.I - Real.tanh t‖ ≤ u + 1 := by
    calc
      _ ≤ ‖(u : ℂ) * Complex.I‖ + ‖(Real.tanh t : ℂ)‖ := norm_sub_le _ _
      _ ≤ u + 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
        exact add_le_add_right (Real.abs_tanh_lt_one t).le u
  rw [freeCoeffPair_reflectionlessMode hpos.ne', Prod.norm_def]
  apply max_le
  · exact (norm_sub_le _ _).trans
      ((add_le_add hbase (norm_reflectionless_correction_le hu t)).trans (by linarith))
  · rw [norm_mul, hphase, one_mul]
    exact (norm_reflectionless_correction_le hu t).trans (by linarith)

/-- After division by the incoming coefficient, the pair is uniformly bounded. -/
theorem norm_normalized_freeCoeffPair_reflectionlessMode_le {u : ℝ} (hu : 1 ≤ u) (t : ℝ) :
    ‖((u : ℂ) * Complex.I + 1)⁻¹ •
      freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)) t‖ ≤ 5 / 2 := by
  have hle := le_norm_reflectionlessMode_incoming u
  have hpos := (zero_lt_one.trans_le hu).trans_le hle
  rw [norm_smul, norm_inv, ← div_eq_inv_mul]
  apply (div_le_iff₀ hpos).2
  exact (norm_freeCoeffPair_reflectionlessMode_le hu t).trans
    (mul_le_mul_of_nonneg_left hle (by norm_num))

end NLW
