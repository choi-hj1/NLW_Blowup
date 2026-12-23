module

public import NLW.Oscillator.HillStability

import NLW.Oscillator.HighScatter
import NLW.Oscillator.HillComplex
import NLW.Oscillator.PulseError
import NLW.Oscillator.PulseUniform
import NLW.Oscillator.ReflectionCoordinates
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reflection of the limiting pulse

The transfer through the centered interval for the limiting pulse has
vanishing reflected amplitude at fixed nonzero frequency as the interval
grows. At zero frequency its regular lower-left entry tends to zero.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace NLW

local notation "W₀" => (fun t : ℝ => 2 / Real.cosh t ^ 2)
local notation "M" => (fun (u T : ℝ) => hillTransfer u continuous_limiting_pulse (-T) T)

private theorem intervalIntegral_le_integral_of_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t) :
    (∫ t in a..b, f t) ≤ ∫ t, f t := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hf (ae_of_all _ hn)

private theorem tendsto_transferB_limiting_pulse_of_pos {u : ℝ} (hu : 0 < u) :
    Tendsto (fun T => transferB u (M u T)) atTop (𝓝 0) := by
  let c : ℂ := ((u : ℂ) * Complex.I + 1)⁻¹
  let R (t : ℝ) := c • freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)) t
  have hRin : Tendsto (fun T => R (-T)) atTop (𝓝 (1, 0)) :=
    (tendsto_normalized_freeCoeffPair_reflectionlessMode_atBot hu).comp tendsto_neg_atTop_atBot
  have hRout : Tendsto R atTop
      (𝓝 (((u : ℂ) * Complex.I - 1) / ((u : ℂ) * Complex.I + 1), 0)) :=
    tendsto_normalized_freeCoeffPair_reflectionlessMode_atTop hu
  have hR' (t : ℝ) : HasDerivAt R (freeCoeffGenerator W₀ u t (R t)) t := by
    change HasDerivAt (fun s => c • freeCoeffPair u (reflectionlessMode u)
      (deriv (reflectionlessMode u)) s) _ t
    convert (hasDerivAt_freeCoeffPair_reflectionlessMode hu t).const_smul c using 1
    simp only [R, reflectionlessPotential, freeCoeffGenerator_apply]
    generalize freeCoeffPair u (reflectionlessMode u) (deriv (reflectionlessMode u)) t = z
    rcases z with ⟨a, b⟩
    simp only [Prod.smul_mk, smul_eq_mul]
    exact Prod.ext (by ring) (by ring)
  obtain ⟨C, _, hW, hC, _⟩ := exists_integral_weighted_abs_limiting_pulse_le 0
  simp only [pow_zero, one_mul] at hW hC
  have hbound : ∀ᶠ T in atTop,
      ‖transferB u (M u T) - (R T).2‖ ≤ ‖((1, 0) : ℂ × ℂ) - R (-T)‖ * Real.exp (C / u) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hab : -T ≤ T := (neg_nonpos.mpr hT).trans hT
    let Y := hillComplexCoeffs u continuous_limiting_pulse (-T)
    have hY' (t : ℝ) : HasDerivAt Y (freeCoeffGenerator W₀ u t (Y t)) t :=
      hasDerivAt_freeCoeff_pair hu (hasDerivAt_hillComplexPosition continuous_limiting_pulse)
        (hasDerivAt_hillComplexVelocity continuous_limiting_pulse)
    have h := norm_sub_le_mul_exp_integral_of_hasDerivAt_freeCoeffGenerator hu
      continuous_limiting_pulse.continuousOn continuous_limiting_pulse.continuousOn
      (fun t _ => (hY' t).continuousAt.continuousWithinAt)
      (fun t _ => (hR' t).continuousAt.continuousWithinAt)
      (fun t _ => hY' t) (fun t _ => hR' t) (show T ∈ Icc (-T) T from ⟨hab, le_rfl⟩)
    have hinit : Y (-T) = (1, 0) :=
      hill_complex_coeffs_initial continuous_limiting_pulse hu.ne'
    have hout : (Y T).2 = transferB u (M u T) :=
      congrArg Prod.snd (hill_complex_coeffs_eq_transfer continuous_limiting_pulse hu.ne')
    simp only [hinit, sub_self, abs_zero, intervalIntegral.integral_zero,
      zero_div, mul_zero, add_zero] at h
    have hm : (∫ t in -T..T, |W₀ t|) ≤ C :=
      (intervalIntegral_le_integral_of_nonneg hab hW (fun t => abs_nonneg (W₀ t))).trans hC
    rw [← hout]
    exact (norm_snd_le (Y T - R T)).trans (h.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hm hu.le))
        (norm_nonneg _)))
  have herr : Tendsto (fun T => transferB u (M u T) - (R T).2) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound (by
      simpa only [sub_self, norm_zero, zero_mul] using
        ((tendsto_const_nhds (x := ((1, 0) : ℂ × ℂ))).sub hRin).norm.mul_const (Real.exp (C / u)))
  simpa only [sub_add_cancel, zero_add] using herr.add hRout.snd_nhds

private theorem transferB_neg_freq (u : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) :
    transferB (-u) N = conj (transferB u N) := by
  simp [transferB, map_div₀, map_ofNat, neg_mul, mul_neg]

/-- The reflected amplitude of the limiting pulse tends to zero at every fixed nonzero frequency. -/
theorem tendsto_transferB_limiting_pulse {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun T => transferB u (M u T)) atTop (𝓝 0) := by
  rcases lt_or_gt_of_ne hu with hn | hp
  · have h : Tendsto (fun T => conj (transferB (-u) (M (-u) T))) atTop (𝓝 (conj 0)) :=
      Complex.continuous_conj.continuousAt.tendsto.comp
        (tendsto_transferB_limiting_pulse_of_pos (neg_pos.mpr hn))
    rw [map_zero] at h
    refine h.congr fun T => ?_
    have hM : M (-u) T = M u T := hill_transfer_even continuous_limiting_pulse u
    rw [transferB_neg_freq, starRingEnd_self_apply, hM]
  · exact tendsto_transferB_limiting_pulse_of_pos hp

/-- The regular off-diagonal combination corresponding to reflection tends to zero
at every fixed positive frequency. -/
theorem tendsto_limiting_pulse_lower_left_add_sq_mul_upper_right {u : ℝ} (hu : 0 < u) :
    Tendsto (fun T => M u T 1 0 + u ^ 2 * M u T 0 1) atTop (𝓝 0) := by
  have h : Tendsto (fun T => (2 * transferB u (M u T)).im * u) atTop (𝓝 0) := by
    have hz : Tendsto (fun T => 2 * transferB u (M u T)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [mul_zero] using (tendsto_transferB_limiting_pulse hu.ne').const_mul (2 : ℂ)
    have hi : Tendsto (fun T => (2 * transferB u (M u T)).im) atTop (𝓝 0) :=
      Complex.continuous_im.continuousAt.tendsto.comp hz
    simpa only [zero_mul] using hi.mul_const u
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hd := hill_transfer_diagonal_eq (u := u) continuous_limiting_pulse hT
    (fun t _ => by simp only [Real.cosh_neg])
  rw [two_mul_transfer_b u hd, ← Complex.ofReal_div]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, one_mul]
  field_simp [hu.ne']
  ring

private theorem reflectionlessMode_zero (t : ℝ) :
    reflectionlessMode 0 t = ((-Real.tanh t : ℝ) : ℂ) := by
  simp [reflectionlessMode]

private theorem one_div_cosh_sq (t : ℝ) : 1 / Real.cosh t ^ 2 = 1 - Real.tanh t ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']
  linarith only [Real.cosh_sq_sub_sinh_sq t]

private theorem deriv_reflectionlessMode_zero (t : ℝ) :
    deriv (reflectionlessMode 0) t = ((-(1 / Real.cosh t ^ 2) : ℝ) : ℂ) := by
  rw [(hasDerivAt_reflectionlessMode 0 t).deriv, one_div_cosh_sq]
  simp

private theorem abs_zero_mode_velocity_le {T : ℝ} (hT : 0 ≤ T) :
    ‖-(1 / Real.cosh T ^ 2)‖ ≤ 8 * Real.exp (-T) := by
  have hnonneg : 0 ≤ 1 / Real.cosh T ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnonneg]
  calc
    _ ≤ |W₀ T| := by
      change 1 / Real.cosh T ^ 2 ≤ |2 / Real.cosh T ^ 2|
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right one_le_two (sq_nonneg _)
    _ ≤ 8 * Real.exp (-2 * T) := abs_limiting_pulse_le T
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private theorem tendsto_zero_mode_velocity :
    Tendsto (fun T : ℝ => -(1 / Real.cosh T ^ 2)) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (8 : ℝ)
  rw [mul_zero] at h
  exact squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono
    fun _ hT => abs_zero_mode_velocity_le hT) h

private theorem tendsto_mul_zero_mode_velocity :
    Tendsto (fun T : ℝ => T * -(1 / Real.cosh T ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => 8 * (T * Real.exp (-T))) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (8 : ℝ)
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [norm_mul, Real.norm_of_nonneg hT]
  calc
    _ ≤ T * (8 * Real.exp (-T)) := mul_le_mul_of_nonneg_left (abs_zero_mode_velocity_le hT) hT
    _ = _ := by ring

/-- At zero frequency the regular lower-left transfer entry vanishes in the
large-interval limit, by comparison with the translation mode `-tanh`. -/
theorem tendsto_limiting_pulse_lower_left_zero :
    Tendsto (fun T => M 0 T 1 0) atTop (𝓝 0) := by
  let X (t : ℝ) := -Real.tanh t
  let V (t : ℝ) := -(1 / Real.cosh t ^ 2)
  let R (t : ℝ) := realTransferCoords 0 t (X t, V t)
  have hX (t : ℝ) : HasDerivAt X (V t) t := by
    have h := hasDerivAt_reflectionlessMode 0 t
    have hd : HasDerivAt (reflectionlessMode 0) (deriv (reflectionlessMode 0) t) t :=
      h.deriv.symm ▸ h
    have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt (fun s => (reflectionlessMode 0 s).re)
      (deriv (reflectionlessMode 0) t).re t at hreal
    simpa only [reflectionlessMode_zero, deriv_reflectionlessMode_zero, Complex.ofReal_re, X, V]
      using hreal
  have hV (t : ℝ) : HasDerivAt V (-((0 ^ 2 + W₀ t) * X t)) t := by
    have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_deriv_reflectionlessMode 0 t)
    change HasDerivAt (fun s => (deriv (reflectionlessMode 0) s).re)
      (-((↑(0 : ℝ) : ℂ) ^ 2 + (reflectionlessPotential t : ℂ)) * reflectionlessMode 0 t).re t at hreal
    simpa only [deriv_reflectionlessMode_zero, reflectionlessMode_zero, reflectionlessPotential,
      Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, neg_mul,
      Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, X, V]
      using hreal
  have hR (t : ℝ) : R t = (X t - t * V t, V t) := by
    simp [R, realTransferCoords]
  have hXin : Tendsto (fun T => X (-T)) atTop (𝓝 1) := by
    have h := tendsto_reflectionlessMode_atBot 0
    have hd : Tendsto (fun t => (reflectionlessMode 0 t).re) atBot (𝓝 1) := by
      have hr := Complex.continuous_re.continuousAt.tendsto.comp h
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
        one_mul, zero_add, Complex.one_re] using hr
    simpa only [Function.comp_def, reflectionlessMode_zero, Complex.ofReal_re, X] using
      hd.comp tendsto_neg_atTop_atBot
  have hVin (T : ℝ) : V (-T) = V T := by simp only [V, Real.cosh_neg]
  have hVel : Tendsto V atTop (𝓝 0) := tendsto_zero_mode_velocity
  have hRin : Tendsto (fun T => R (-T)) atTop (𝓝 (1, 0)) := by
    have h := ((hXin.add tendsto_mul_zero_mode_velocity).prodMk_nhds hVel)
    rw [add_zero] at h
    refine h.congr fun T => ?_
    rw [hR, hVin, neg_mul, sub_neg_eq_add]
  obtain ⟨C, _, hW, hC, _⟩ := exists_integral_weighted_abs_limiting_pulse_le 2
  have hbound : ∀ᶠ T in atTop,
      ‖M 0 T 1 0 - V T‖ ≤ ‖((1, 0) : ℝ × ℝ) - R (-T)‖ * Real.exp (2 * C) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hab : -T ≤ T := (neg_nonpos.mpr hT).trans hT
    let p := realTransferPhase 0 (-T) (1, 0)
    let Y := hillPosition 0 continuous_limiting_pulse (-T) p
    let U := hillVelocity 0 continuous_limiting_pulse (-T) p
    have hY (t : ℝ) : HasDerivAt Y (U t) t := hasDerivAt_hillPosition continuous_limiting_pulse p t
    have hU (t : ℝ) : HasDerivAt U (-((0 ^ 2 + W₀ t) * Y t)) t :=
      hasDerivAt_hillVelocity continuous_limiting_pulse p t
    have h := norm_sub_realTransferCoords_le continuous_limiting_pulse.continuousOn
      continuous_limiting_pulse.continuousOn
      ((fun t _ => ((hY t).continuousAt.prodMk (hU t).continuousAt).continuousWithinAt) :
        ContinuousOn (fun t => (Y t, U t)) (Icc (-T) T))
      (fun t _ => ((hX t).continuousAt.prodMk (hV t).continuousAt).continuousWithinAt)
      (fun t _ => ⟨hY t, hU t⟩) (fun t _ => ⟨hX t, hV t⟩) T ⟨hab, le_rfl⟩
    have hin : realTransferCoords 0 (-T) (Y (-T), U (-T)) = (1, 0) := by
      dsimp only [Y, U]
      rw [hill_position_initial, hill_velocity_initial]
      exact real_transfer_coords_phase 0 (-T) (1, 0)
    have hout : (realTransferCoords 0 T (Y T, U T)).2 = M 0 T 1 0 := rfl
    have hzero : regularPotentialMoment (W₀ - W₀) (-T) T = 0 := by
      simp only [regularPotentialMoment, Pi.sub_apply, sub_self, abs_zero, mul_zero,
        intervalIntegral.integral_zero]
    have hm : regularPotentialMoment W₀ (-T) T ≤ C :=
      (intervalIntegral_le_integral_of_nonneg hab hW
        (fun t => mul_nonneg (sq_nonneg _) (abs_nonneg _))).trans hC
    change ‖realTransferCoords 0 T (Y T, U T) - R T‖ ≤ _ at h
    rw [hin, hzero, mul_zero, mul_zero, add_zero] at h
    have hsnd := norm_snd_le (realTransferCoords 0 T (Y T, U T) - R T)
    change ‖(realTransferCoords 0 T (Y T, U T)).2 - (R T).2‖ ≤ _ at hsnd
    have hRV : (R T).2 = V T := congrArg Prod.snd (hR T)
    rw [hout, hRV] at hsnd
    exact hsnd.trans (h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm zero_le_two)) (norm_nonneg _)))
  have herr : Tendsto (fun T => M 0 T 1 0 - V T) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound (by
      simpa only [sub_self, norm_zero, zero_mul] using
        ((tendsto_const_nhds (x := ((1, 0) : ℝ × ℝ))).sub hRin).norm.mul_const (Real.exp (2 * C)))
  simpa only [sub_add_cancel, zero_add] using herr.add hVel

end NLW
