module

public import NLW.Oscillator.HighScatter

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Comparison for complex potentials at unit frequency

The free amplitudes solve a linear system with operator norm bounded by the
pointwise norm of the complex potential. Finite-interval comparison and a
common left incoming limit give uniform bounds on the real line.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- The unit-frequency generator for a complex potential in the free-mode basis. -/
noncomputable def complexFreeCoeffGenerator (P : ℝ → ℂ) (t : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  P t • freeCoeffGenerator (fun _ => 1) 1 t

/-- The complex generator applies the unit-potential generator and scales its output by `P t`. -/
theorem complexFreeCoeffGenerator_apply (P : ℝ → ℂ) (t : ℝ) (z : ℂ × ℂ) :
    complexFreeCoeffGenerator P t z = P t • freeCoeffGenerator (fun _ => 1) 1 t z := by
  rw [complexFreeCoeffGenerator, smul_apply]

/-- The generator is continuous on any set where the complex potential is continuous. -/
theorem continuousOn_complexFreeCoeffGenerator {P : ℝ → ℂ} {s : Set ℝ}
    (hP : ContinuousOn P s) : ContinuousOn (complexFreeCoeffGenerator P) s :=
  hP.smul (continuousOn_freeCoeffGenerator continuousOn_const 1)

/-- At unit frequency, the generator norm is bounded by the norm of the potential. -/
theorem norm_complexFreeCoeffGenerator_le (P : ℝ → ℂ) (t : ℝ) :
    ‖complexFreeCoeffGenerator P t‖ ≤ ‖P t‖ := by
  have h := norm_freeCoeffGenerator_le (fun _ => 1) zero_lt_one t
  simp only [abs_one, div_one] at h
  rw [complexFreeCoeffGenerator, norm_smul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg (P t))

/-- The difference of the generators is the generator of the difference potential. -/
theorem complexFreeCoeffGenerator_sub (P Q : ℝ → ℂ) (t : ℝ) :
    complexFreeCoeffGenerator P t - complexFreeCoeffGenerator Q t =
      complexFreeCoeffGenerator (P - Q) t := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [sub_apply, complexFreeCoeffGenerator_apply, Pi.sub_apply, _root_.sub_smul]

private theorem hasDerivAt_freeCoeffPair_one {P X U : ℝ → ℂ} {t : ℝ}
    (hX : HasDerivAt X (U t) t) (hU : HasDerivAt U (-((1 + P t) * X t)) t) :
    HasDerivAt (freeCoeffPair 1 X U)
      ((Complex.I * (P t * X t) / 2 * Complex.exp (-(Complex.I * t))),
        (-Complex.I * (P t * X t) / 2 * Complex.exp (Complex.I * t))) t := by
  have hI : Complex.I * Complex.I = -1 := by rw [← pow_two, Complex.I_sq]
  have hphase : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa only [mul_one] using hc.const_mul Complex.I
  have hA := ((hX.add (hU.div_const Complex.I)).div_const 2).mul hphase.neg.cexp
  have hB := ((hX.sub (hU.div_const Complex.I)).div_const 2).mul hphase.cexp
  unfold freeCoeffPair freeCoeffA freeCoeffB
  simp only [Complex.ofReal_one, one_mul]
  refine HasDerivAt.prodMk ?_ ?_
  · convert hA using 1
    simp only [Pi.add_apply, Complex.div_I]
    linear_combination -(U t * Complex.exp (-(Complex.I * (t : ℂ))) / 2) * hI
  · convert hB using 1
    simp only [Pi.sub_apply, Complex.div_I]
    linear_combination -(U t * Complex.exp (Complex.I * (t : ℂ)) / 2) * hI

/-- The free amplitudes of a complex oscillator solve the first-order generator equation. -/
theorem hasDerivAt_freeCoeffPair_complex {P X U : ℝ → ℂ} {t : ℝ}
    (hX : HasDerivAt X (U t) t) (hU : HasDerivAt U (-((1 + P t) * X t)) t) :
    HasDerivAt (freeCoeffPair 1 X U)
      (complexFreeCoeffGenerator P t (freeCoeffPair 1 X U t)) t := by
  have hpos := (freeCoeff_reconstruct one_ne_zero X U t).1
  simp only [Complex.ofReal_one, one_mul] at hpos
  have hA : X t * Complex.exp (-(Complex.I * t)) =
      freeCoeffA 1 X U t + freeCoeffB 1 X U t *
        Complex.exp (-(2 * (Complex.I * t))) := by
    rw [← hpos, add_mul]
    simp only [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [show -(Complex.I * (t : ℂ)) + -(Complex.I * (t : ℂ)) =
      -(2 * (Complex.I * (t : ℂ))) by ring]
  have hB : X t * Complex.exp (Complex.I * t) =
      freeCoeffA 1 X U t * Complex.exp (2 * (Complex.I * t)) + freeCoeffB 1 X U t := by
    rw [← hpos, add_mul]
    simp only [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [← two_mul]
  convert hasDerivAt_freeCoeffPair_one hX hU using 1
  rw [complexFreeCoeffGenerator_apply, freeCoeffGenerator_apply]
  simp only [freeCoeffPair, Prod.smul_mk, smul_eq_mul, Complex.ofReal_one, mul_one, one_mul]
  apply Prod.ext
  · change P t * (1 / 2 * Complex.I * _) = Complex.I * (P t * X t) / 2 * _
    rw [← hA]
    ring
  · change P t * (-(1 / 2) * Complex.I * _) = -Complex.I * (P t * X t) / 2 * _
    rw [← hB]
    ring

private theorem intervalIntegral_norm_le {L : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)} {P : ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (hL : ContinuousOn L (Icc a b))
    (hP : ContinuousOn P (Icc a b)) (h : ∀ s ∈ Icc a b, ‖L s‖ ≤ ‖P s‖) :
    (∫ s in a..b, ‖L s‖) ≤ ∫ s in a..b, ‖P s‖ :=
  intervalIntegral.integral_mono_on hab (hL.norm.intervalIntegrable_of_Icc hab)
    (hP.norm.intervalIntegrable_of_Icc hab) h

/-- Finite-interval comparison of free amplitudes for two complex potentials. The initial
data are measured at the left endpoint, and each potential enters through its integrated norm. -/
theorem norm_freeCoeffPair_sub_le_of_complex_potentials
    {P Q X U Y S : ℝ → ℂ} {a b t : ℝ}
    (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hX : ContinuousOn X (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hY : ContinuousOn Y (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hX' : ∀ s ∈ Ioo a b, HasDerivAt X (U s) s)
    (hU' : ∀ s ∈ Ioo a b, HasDerivAt U (-((1 + P s) * X s)) s)
    (hY' : ∀ s ∈ Ioo a b, HasDerivAt Y (S s) s)
    (hS' : ∀ s ∈ Ioo a b, HasDerivAt S (-((1 + Q s) * Y s)) s)
    (ht : t ∈ Icc a b) :
    ‖freeCoeffPair 1 X U t - freeCoeffPair 1 Y S t‖ ≤
      (‖freeCoeffPair 1 X U a - freeCoeffPair 1 Y S a‖ +
        ‖freeCoeffPair 1 Y S a‖ * Real.exp (∫ s in a..b, ‖Q s‖) *
          (∫ s in a..b, ‖P s - Q s‖)) * Real.exp (∫ s in a..b, ‖P s‖) := by
  have hab := ht.1.trans ht.2
  have hL := continuousOn_complexFreeCoeffGenerator hP
  have hK := continuousOn_complexFreeCoeffGenerator hQ
  have hexp {R : ℝ → ℂ} (hR : ContinuousOn R (Icc a b)) :
      Real.exp (∫ s in a..b, ‖complexFreeCoeffGenerator R s‖) ≤
        Real.exp (∫ s in a..b, ‖R s‖) :=
    Real.exp_le_exp.mpr (intervalIntegral_norm_le hab (continuousOn_complexFreeCoeffGenerator hR)
      hR (fun s _ => norm_complexFreeCoeffGenerator_le R s))
  have hd := intervalIntegral_norm_le hab (hL.sub hK) (hP.sub hQ) (fun s _ => by
    rw [Pi.sub_apply, complexFreeCoeffGenerator_sub]
    exact norm_complexFreeCoeffGenerator_le (P - Q) s)
  have hb := norm_sub_le_mul_exp_integral_of_hasDerivAt_linear
    (continuousOn_freeCoeffPair hX hU 1) (continuousOn_freeCoeffPair hY hS 1) hL hK
    (fun s hs => hasDerivAt_freeCoeffPair_complex (hX' s hs) (hU' s hs))
    (fun s hs => hasDerivAt_freeCoeffPair_complex (hY' s hs) (hS' s hs)) t ht
  refine hb.trans (mul_le_mul ?_ (hexp hP) (Real.exp_pos _).le ?_)
  · apply add_le_add_right
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp hQ) (norm_nonneg _)) hd
      (intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  · exact add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)))

private theorem intervalIntegral_norm_le_integral_norm {P : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hP : Integrable P) :
    (∫ s in a..b, ‖P s‖) ≤ ∫ s, ‖P s‖ := by
  rw [intervalIntegral.integral_of_le hab]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall (fun _ => norm_nonneg _)) hP.norm

/-- A unit-frequency solution with left incoming amplitude `(1,0)` has free amplitudes
bounded everywhere by the exponential of the integrated norm of the complex potential. -/
theorem norm_freeCoeffPair_le_of_complex_potential_tendsto_atBot
    {P X U : ℝ → ℂ} (hP : Continuous P) (hiP : Integrable P)
    (hX : ∀ s, HasDerivAt X (U s) s) (hU : ∀ s, HasDerivAt U (-((1 + P s) * X s)) s)
    (hin : Tendsto (freeCoeffPair 1 X U) atBot (𝓝 (1, 0))) (t : ℝ) :
    ‖freeCoeffPair 1 X U t‖ ≤ Real.exp (∫ s, ‖P s‖) := by
  have hlim : Tendsto (fun a => ‖freeCoeffPair 1 X U a‖ * Real.exp (∫ s, ‖P s‖))
      atBot (𝓝 (Real.exp (∫ s, ‖P s‖))) := by
    simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, one_mul] using
      hin.norm.mul_const (Real.exp (∫ s, ‖P s‖))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_le_atBot t] with a ha
  have hL := continuousOn_complexFreeCoeffGenerator (s := Icc a t) hP.continuousOn
  have hcont := continuousOn_freeCoeffPair (s := Icc a t)
    (fun s _ => (hX s).continuousAt.continuousWithinAt)
    (fun s _ => (hU s).continuousAt.continuousWithinAt) 1
  have hbound := norm_le_mul_exp_integral_of_hasDerivAt_linear hcont hL
    (g := fun _ => 0) continuousOn_const
    (fun s _ => by
      rw [add_zero]
      exact hasDerivAt_freeCoeffPair_complex (hX s) (hU s)) t ⟨ha, le_rfl⟩
  simp only [norm_zero, intervalIntegral.integral_zero, add_zero] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  exact (intervalIntegral_norm_le ha hL hP.continuousOn
    (fun s _ => norm_complexFreeCoeffGenerator_le P s)).trans
    (intervalIntegral_norm_le_integral_norm ha hiP)

/-- For continuous integrable complex potentials, solutions with common left incoming
amplitude `(1,0)` have a uniform free-amplitude discrepancy bounded by the integrated
norm of the potential difference times the exponential of the two integrated norms. -/
theorem norm_freeCoeffPair_sub_le_of_complex_potentials_tendsto_atBot
    {P Q X U Y S : ℝ → ℂ} (hP : Continuous P) (hQ : Continuous Q)
    (hiP : Integrable P) (hiQ : Integrable Q)
    (hX : ∀ s, HasDerivAt X (U s) s) (hU : ∀ s, HasDerivAt U (-((1 + P s) * X s)) s)
    (hY : ∀ s, HasDerivAt Y (S s) s) (hS : ∀ s, HasDerivAt S (-((1 + Q s) * Y s)) s)
    (hinX : Tendsto (freeCoeffPair 1 X U) atBot (𝓝 (1, 0)))
    (hinY : Tendsto (freeCoeffPair 1 Y S) atBot (𝓝 (1, 0))) (t : ℝ) :
    ‖freeCoeffPair 1 X U t - freeCoeffPair 1 Y S t‖ ≤
      Real.exp ((∫ s, ‖P s‖) + (∫ s, ‖Q s‖)) * (∫ s, ‖P s - Q s‖) := by
  have hlimX := (hinX.sub hinY).norm
  simp only [sub_self, norm_zero] at hlimX
  have hlimY : Tendsto (fun a => ‖freeCoeffPair 1 Y S a‖) atBot (𝓝 1) := by
    simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one] using hinY.norm
  have hlim := (hlimX.add ((hlimY.mul_const (Real.exp (∫ s, ‖Q s‖))).mul_const
    (∫ s, ‖P s - Q s‖))).mul_const (Real.exp (∫ s, ‖P s‖))
  simp only [one_mul, zero_add] at hlim
  calc
    _ ≤ (Real.exp (∫ s, ‖Q s‖) * (∫ s, ‖P s - Q s‖)) * Real.exp (∫ s, ‖P s‖) := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_le_atBot t] with a ha
      have hb := norm_freeCoeffPair_sub_le_of_complex_potentials hP.continuousOn hQ.continuousOn
        (fun s _ => (hX s).continuousAt.continuousWithinAt)
        (fun s _ => (hU s).continuousAt.continuousWithinAt)
        (fun s _ => (hY s).continuousAt.continuousWithinAt)
        (fun s _ => (hS s).continuousAt.continuousWithinAt)
        (fun s _ => hX s) (fun s _ => hU s) (fun s _ => hY s) (fun s _ => hS s)
        (show t ∈ Icc a t from ⟨ha, le_rfl⟩)
      have hdiff := intervalIntegral_norm_le_integral_norm ha (hiP.sub hiQ)
      refine hb.trans (mul_le_mul ?_
        (Real.exp_le_exp.mpr (intervalIntegral_norm_le_integral_norm ha hiP)) (Real.exp_pos _).le ?_)
      · apply add_le_add_right
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (intervalIntegral_norm_le_integral_norm ha hiQ)) (norm_nonneg _))
          hdiff (intervalIntegral.integral_nonneg_of_forall ha (fun _ => norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      · exact add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
          (integral_nonneg (fun _ => norm_nonneg _)))
    _ = _ := by rw [Real.exp_add]; ring

/-- At unit frequency, reconstructing the position from free amplitudes has norm at most two
for the product maximum norm. -/
theorem norm_position_sub_le_two_mul_norm_freeCoeffPair_sub (X U Y S : ℝ → ℂ) (t : ℝ) :
    ‖X t - Y t‖ ≤ 2 * ‖freeCoeffPair 1 X U t - freeCoeffPair 1 Y S t‖ := by
  have he : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I t
  have hn : ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
    rw [Complex.exp_neg, norm_inv, he, inv_one]
  have hx := (freeCoeff_reconstruct one_ne_zero X U t).1
  have hy := (freeCoeff_reconstruct one_ne_zero Y S t).1
  simp only [Complex.ofReal_one, one_mul] at hx hy
  rw [← hx, ← hy]
  have hsub :
      freeCoeffA 1 X U t * Complex.exp (Complex.I * t) +
        freeCoeffB 1 X U t * Complex.exp (-(Complex.I * t)) -
        (freeCoeffA 1 Y S t * Complex.exp (Complex.I * t) +
          freeCoeffB 1 Y S t * Complex.exp (-(Complex.I * t))) =
      (freeCoeffA 1 X U t - freeCoeffA 1 Y S t) * Complex.exp (Complex.I * t) +
        (freeCoeffB 1 X U t - freeCoeffB 1 Y S t) * Complex.exp (-(Complex.I * t)) := by ring
  rw [hsub]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, he, hn, mul_one, two_mul]
  exact add_le_add (norm_fst_le (freeCoeffPair 1 X U t - freeCoeffPair 1 Y S t))
    (norm_snd_le (freeCoeffPair 1 X U t - freeCoeffPair 1 Y S t))

/-- A unit-frequency position with left incoming amplitude `(1,0)` is bounded by twice the
exponential of the integrated norm of its complex potential. -/
theorem norm_position_le_of_complex_potential_tendsto_atBot
    {P X U : ℝ → ℂ} (hP : Continuous P) (hiP : Integrable P)
    (hX : ∀ s, HasDerivAt X (U s) s) (hU : ∀ s, HasDerivAt U (-((1 + P s) * X s)) s)
    (hin : Tendsto (freeCoeffPair 1 X U) atBot (𝓝 (1, 0))) (t : ℝ) :
    ‖X t‖ ≤ 2 * Real.exp (∫ s, ‖P s‖) := by
  have hz : freeCoeffPair 1 0 0 t = 0 := by
    simp [freeCoeffPair, freeCoeffA, freeCoeffB]
  have h := norm_position_sub_le_two_mul_norm_freeCoeffPair_sub X U 0 0 t
  simp only [hz, Pi.zero_apply, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (norm_freeCoeffPair_le_of_complex_potential_tendsto_atBot hP hiP hX hU hin t) zero_le_two)

/-- Unit-frequency positions with common left incoming amplitude `(1,0)` differ uniformly
by at most twice the free-amplitude comparison bound. -/
theorem norm_position_sub_le_of_complex_potentials_tendsto_atBot
    {P Q X U Y S : ℝ → ℂ} (hP : Continuous P) (hQ : Continuous Q)
    (hiP : Integrable P) (hiQ : Integrable Q)
    (hX : ∀ s, HasDerivAt X (U s) s) (hU : ∀ s, HasDerivAt U (-((1 + P s) * X s)) s)
    (hY : ∀ s, HasDerivAt Y (S s) s) (hS : ∀ s, HasDerivAt S (-((1 + Q s) * Y s)) s)
    (hinX : Tendsto (freeCoeffPair 1 X U) atBot (𝓝 (1, 0)))
    (hinY : Tendsto (freeCoeffPair 1 Y S) atBot (𝓝 (1, 0))) (t : ℝ) :
    ‖X t - Y t‖ ≤ 2 * (Real.exp ((∫ s, ‖P s‖) + (∫ s, ‖Q s‖)) * (∫ s, ‖P s - Q s‖)) :=
  (norm_position_sub_le_two_mul_norm_freeCoeffPair_sub X U Y S t).trans
    (mul_le_mul_of_nonneg_left
      (norm_freeCoeffPair_sub_le_of_complex_potentials_tendsto_atBot
        hP hQ hiP hiQ hX hU hY hS hinX hinY t) zero_le_two)

end NLW
