module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reflectionless limiting oscillator potential

The explicit traveling mode for the potential `2 / cosh(t)^2` solves the equation
on the whole real line. Removing its plane-wave factor gives the asymptotic
amplitude and velocity at both ends.
-/

public section

open Filter
open scoped Topology

namespace NLW

/-- The full-line limiting potential for the normalized oscillator. -/
@[expose] noncomputable def reflectionlessPotential (t : ℝ) : ℝ :=
  2 / Real.cosh t ^ 2

/-- The exact traveling mode for the limiting potential at frequency `u`. -/
@[expose] noncomputable def reflectionlessMode (u t : ℝ) : ℂ :=
  Complex.exp ((u : ℂ) * Complex.I * t) * ((u : ℂ) * Complex.I - Real.tanh t)

private theorem inv_cosh_sq_eq_one_sub_tanh_sq (t : ℝ) :
    (1 : ℝ) / Real.cosh t ^ 2 = 1 - Real.tanh t ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']
  nlinarith only [Real.cosh_sq_sub_sinh_sq t]

private theorem hasDerivAt_tanh_complex (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.tanh s : ℂ)) (1 - (Real.tanh t : ℂ) ^ 2) t := by
  have h : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
    rw [← inv_cosh_sq_eq_one_sub_tanh_sq]
    rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
    simpa only [← pow_two, Real.cosh_sq_sub_sinh_sq] using
      (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using h.ofReal_comp

private theorem hasDerivAt_exp_mul_ofReal (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (a * s)) (Complex.exp (a * t) * a) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
  simpa only [mul_one] using (h.const_mul a).cexp

/-- The real-time derivative of the complex traveling mode. -/
theorem hasDerivAt_reflectionlessMode (u t : ℝ) :
    HasDerivAt (reflectionlessMode u)
      (Complex.exp ((u : ℂ) * Complex.I * t) *
        ((u : ℂ) * Complex.I * ((u : ℂ) * Complex.I - Real.tanh t) -
          (1 - (Real.tanh t : ℂ) ^ 2))) t := by
  have h := (hasDerivAt_exp_mul_ofReal ((u : ℂ) * Complex.I) t).mul
    ((hasDerivAt_tanh_complex t).const_sub ((u : ℂ) * Complex.I))
  unfold reflectionlessMode
  convert h using 1
  ring

/-- The real-time derivative of the velocity is the negative potential term. -/
theorem hasDerivAt_deriv_reflectionlessMode (u t : ℝ) :
    HasDerivAt (deriv (reflectionlessMode u))
      (-((u : ℂ) ^ 2 + (reflectionlessPotential t : ℂ)) * reflectionlessMode u t) t := by
  have hvel : deriv (reflectionlessMode u) = fun s : ℝ =>
      Complex.exp ((u : ℂ) * Complex.I * s) *
        ((u : ℂ) * Complex.I * ((u : ℂ) * Complex.I - Real.tanh s) -
          (1 - (Real.tanh s : ℂ) ^ 2)) :=
    funext fun s => (hasDerivAt_reflectionlessMode u s).deriv
  have h := (hasDerivAt_exp_mul_ofReal ((u : ℂ) * Complex.I) t).mul
    ((((hasDerivAt_tanh_complex t).const_sub ((u : ℂ) * Complex.I)).const_mul
      ((u : ℂ) * Complex.I)).sub (((hasDerivAt_tanh_complex t).fun_pow 2).const_sub 1))
  have hpot : (reflectionlessPotential t : ℂ) = 2 * (1 - (Real.tanh t : ℂ) ^ 2) := by
    rw [reflectionlessPotential, div_eq_mul_one_div, inv_cosh_sq_eq_one_sub_tanh_sq]
    push_cast
    rfl
  rw [hvel, hpot, reflectionlessMode]
  convert h using 1
  simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination
    -(Complex.exp ((u : ℂ) * Complex.I * t) * (u : ℂ) ^ 2 *
      ((u : ℂ) * Complex.I - Real.tanh t)) * Complex.I_sq

/-- The traveling mode solves the limiting oscillator equation at every real time. -/
theorem reflectionlessMode_ode (u t : ℝ) :
    deriv (deriv (reflectionlessMode u)) t +
      ((u : ℂ) ^ 2 + (reflectionlessPotential t : ℂ)) * reflectionlessMode u t = 0 := by
  rw [(hasDerivAt_deriv_reflectionlessMode u t).deriv, neg_mul, neg_add_cancel]

private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).add h
  have hquot : Tendsto (fun t : ℝ => (1 - Real.exp (-t) ^ 2) / (1 + Real.exp (-t) ^ 2))
      atTop (𝓝 1) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, add_zero, div_one, Pi.div_def] using
      hnum.div hden (by norm_num)
  refine hquot.congr fun t => ?_
  rw [Real.tanh_eq]
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  symm
  calc
    _ = ((Real.exp t - Real.exp (-t)) * Real.exp (-t)) /
          ((Real.exp t + Real.exp (-t)) * Real.exp (-t)) :=
      (mul_div_mul_right _ _ (Real.exp_ne_zero (-t))).symm
    _ = _ := by rw [sub_mul, add_mul, hexp, pow_two]

private theorem tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  exact (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg.congr fun t => by
    simp only [Function.comp_apply, Real.tanh_neg, neg_neg]

private theorem remove_plane_wave (u t : ℝ) (z : ℂ) :
    Complex.exp (-((u : ℂ) * Complex.I * t)) * (Complex.exp ((u : ℂ) * Complex.I * t) * z) =
      z := by
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem tendsto_reflectionlessMode_demodulated (u : ℝ) {l : Filter ℝ} {a : ℝ}
    (ha : Tendsto Real.tanh l (𝓝 a)) :
    Tendsto (fun t : ℝ => Complex.exp (-((u : ℂ) * Complex.I * t)) * reflectionlessMode u t)
      l (𝓝 ((u : ℂ) * Complex.I - a)) := by
  have hc := Complex.continuous_ofReal.tendsto a |>.comp ha
  exact (tendsto_const_nhds.sub hc).congr fun t => by
    rw [reflectionlessMode, remove_plane_wave]
    rfl

private theorem tendsto_deriv_reflectionlessMode_demodulated (u : ℝ) {l : Filter ℝ} {a : ℝ}
    (ha : Tendsto Real.tanh l (𝓝 a)) (ha_sq : (a : ℂ) ^ 2 = 1) :
    Tendsto (fun t : ℝ =>
      Complex.exp (-((u : ℂ) * Complex.I * t)) * deriv (reflectionlessMode u) t)
      l (𝓝 ((u : ℂ) * Complex.I * ((u : ℂ) * Complex.I - a))) := by
  have hc := Complex.continuous_ofReal.tendsto a |>.comp ha
  have h := ((tendsto_const_nhds (x := (u : ℂ) * Complex.I)).sub hc).const_mul
    ((u : ℂ) * Complex.I)
  have h := h.sub ((tendsto_const_nhds (x := (1 : ℂ))).sub (hc.pow 2))
  simp only [ha_sq, sub_self, sub_zero] at h
  exact h.congr fun t => by
    rw [(hasDerivAt_reflectionlessMode u t).deriv, remove_plane_wave]
    rfl

/-- The amplitude after removing the plane wave tends to `iu - 1` at positive infinity. -/
theorem tendsto_reflectionlessMode_atTop (u : ℝ) :
    Tendsto (fun t : ℝ => Complex.exp (-((u : ℂ) * Complex.I * t)) * reflectionlessMode u t)
      atTop (𝓝 ((u : ℂ) * Complex.I - 1)) := by
  simpa only [Complex.ofReal_one] using tendsto_reflectionlessMode_demodulated u tendsto_tanh_atTop

/-- The amplitude after removing the plane wave tends to `iu + 1` at negative infinity. -/
theorem tendsto_reflectionlessMode_atBot (u : ℝ) :
    Tendsto (fun t : ℝ => Complex.exp (-((u : ℂ) * Complex.I * t)) * reflectionlessMode u t)
      atBot (𝓝 ((u : ℂ) * Complex.I + 1)) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] using
    tendsto_reflectionlessMode_demodulated u tendsto_tanh_atBot

/-- At positive infinity the demodulated velocity tends to `iu` times the limiting amplitude. -/
theorem tendsto_deriv_reflectionlessMode_atTop (u : ℝ) :
    Tendsto (fun t : ℝ =>
      Complex.exp (-((u : ℂ) * Complex.I * t)) * deriv (reflectionlessMode u) t)
      atTop (𝓝 ((u : ℂ) * Complex.I * ((u : ℂ) * Complex.I - 1))) := by
  simpa only [Complex.ofReal_one] using
    tendsto_deriv_reflectionlessMode_demodulated u tendsto_tanh_atTop (by norm_num)

/-- At negative infinity the demodulated velocity tends to `iu` times the limiting amplitude. -/
theorem tendsto_deriv_reflectionlessMode_atBot (u : ℝ) :
    Tendsto (fun t : ℝ =>
      Complex.exp (-((u : ℂ) * Complex.I * t)) * deriv (reflectionlessMode u) t)
      atBot (𝓝 ((u : ℂ) * Complex.I * ((u : ℂ) * Complex.I + 1))) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] using
    tendsto_deriv_reflectionlessMode_demodulated u tendsto_tanh_atBot (by norm_num)

/-- The backward plane-wave coefficient tends to zero at both ends for nonzero frequency. -/
theorem tendsto_reflectionlessMode_backward (u : ℝ) (hu : u ≠ 0) :
    let backward : ℝ → ℂ := fun t =>
      Complex.exp ((u : ℂ) * Complex.I * t) *
        ((u : ℂ) * Complex.I * reflectionlessMode u t - deriv (reflectionlessMode u) t) /
          (2 * (u : ℂ) * Complex.I)
    Tendsto backward atBot (𝓝 0) ∧ Tendsto backward atTop (𝓝 0) := by
  dsimp only
  have hden : (2 * (u : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hu)) Complex.I_ne_zero
  have hlimit {l : Filter ℝ} {a : ℂ}
      (hx : Tendsto (fun t : ℝ =>
        Complex.exp (-((u : ℂ) * Complex.I * t)) * reflectionlessMode u t) l (𝓝 a))
      (hv : Tendsto (fun t : ℝ =>
        Complex.exp (-((u : ℂ) * Complex.I * t)) * deriv (reflectionlessMode u) t)
        l (𝓝 ((u : ℂ) * Complex.I * a))) :
      Tendsto (fun t : ℝ =>
        Complex.exp ((u : ℂ) * Complex.I * t) *
          ((u : ℂ) * Complex.I * reflectionlessMode u t - deriv (reflectionlessMode u) t) /
            (2 * (u : ℂ) * Complex.I)) l (𝓝 0) := by
    have hzero := (hx.const_mul ((u : ℂ) * Complex.I)).sub hv
    rw [sub_self] at hzero
    have hres : Tendsto (fun t : ℝ =>
        Complex.exp ((u : ℂ) * Complex.I * t) *
          ((u : ℂ) * Complex.I * reflectionlessMode u t - deriv (reflectionlessMode u) t))
        l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at hzero ⊢
      refine hzero.congr fun t => ?_
      have hphase : (u : ℂ) * Complex.I * t = ((u * t : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_mul, mul_right_comm]
      have hfactor :
          (u : ℂ) * Complex.I *
              (Complex.exp (-((u : ℂ) * Complex.I * t)) * reflectionlessMode u t) -
            Complex.exp (-((u : ℂ) * Complex.I * t)) * deriv (reflectionlessMode u) t =
          Complex.exp (-((u : ℂ) * Complex.I * t)) *
            ((u : ℂ) * Complex.I * reflectionlessMode u t - deriv (reflectionlessMode u) t) := by
        ring
      rw [hfactor, hphase, ← neg_mul, ← Complex.ofReal_neg]
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simpa only [zero_div, Pi.div_def] using hres.div tendsto_const_nhds hden
  exact ⟨hlimit (tendsto_reflectionlessMode_atBot u) (tendsto_deriv_reflectionlessMode_atBot u),
    hlimit (tendsto_reflectionlessMode_atTop u) (tendsto_deriv_reflectionlessMode_atTop u)⟩

end NLW
