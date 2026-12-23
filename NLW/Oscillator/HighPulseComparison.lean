module

public import NLW.Oscillator.HighScatter
public import NLW.Oscillator.PulseUniform
public import NLW.Oscillator.Reflectionless

import NLW.Oscillator.Symmetry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-frequency comparison of the real pulses

The complex free amplitudes of the truncated and limiting pulses are compared using
initial data at finite times. Only the zeroth absolute moments of the potentials
and their difference enter the estimate.
-/

public section

open MeasureTheory Set

namespace NLW

private theorem interval_abs_le_integral_abs {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : Integrable (fun t => |f t|)) :
    (∫ t in a..b, |f t|) ≤ ∫ t : ℝ, |f t| := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hf (ae_of_all _ fun t => abs_nonneg (f t))

/-- For frequencies at least one, the actual free amplitudes of the truncated pulse
and the limiting pulse differ on any ordered finite interval by at most a uniform
constant times the initial discrepancy plus the size of the limiting initial
amplitudes times `pulseExponent p / u`. -/
theorem exists_norm_freeCoeffPair_sub_pulse_le_of_ordered :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      ∀ {u a b : ℝ} {X V X₀ V₀ : ℝ → ℂ}, 1 ≤ u →
      ContinuousOn X (Icc a b) → ContinuousOn V (Icc a b) →
      ContinuousOn X₀ (Icc a b) → ContinuousOn V₀ (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt X (V t) t) →
      (∀ t ∈ Ioo a b, HasDerivAt V
        (-(((u : ℂ) ^ 2 + truncatedScaledPotential p P η t) * X t)) t) →
      (∀ t ∈ Ioo a b, HasDerivAt X₀ (V₀ t) t) →
      (∀ t ∈ Ioo a b, HasDerivAt V₀ (-(((u : ℂ) ^ 2 + reflectionlessPotential t) * X₀ t)) t) →
      ∀ {t : ℝ}, t ∈ Icc a b →
      ‖freeCoeffPair u X V t - freeCoeffPair u X₀ V₀ t‖ ≤
        C * (‖freeCoeffPair u X V a - freeCoeffPair u X₀ V₀ a‖ +
          ‖freeCoeffPair u X₀ V₀ a‖ * (pulseExponent p / u)) := by
  obtain ⟨CW, hCW, hW⟩ := exists_integral_weighted_abs_truncatedScaledPotential_le 0
  obtain ⟨CZ, hCZ, hZint, hZbound, _⟩ := exists_integral_weighted_abs_limiting_pulse_le 0
  obtain ⟨CD, hCD, hD⟩ := exists_weighted_abs_pulse_difference_tail_and_interval_le 0
  let E := Real.exp (max CW CZ)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨E + E ^ 2 * CD, by positivity, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u a b X V X₀ V₀ hu
    hX hV hX₀ hV₀ hX' hV' hX₀' hV₀' t ht
  let W := truncatedScaledPotential p P η
  let Z := fun t : ℝ => 2 / Real.cosh t ^ 2
  have hab := ht.1.trans ht.2
  obtain ⟨hWint, hWbound, _⟩ := hW hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hWab : (∫ t in a..b, |W t|) ≤ max CW CZ :=
    (interval_abs_le_integral_abs hab (by simpa only [pow_zero, one_mul] using hWint)).trans
      ((by simpa only [pow_zero, one_mul] using hWbound :
          (∫ t : ℝ, |W t|) ≤ CW).trans (le_max_left _ _))
  have hZab : (∫ t in a..b, |Z t|) ≤ max CW CZ :=
    (interval_abs_le_integral_abs hab (by simpa only [pow_zero, one_mul] using hZint)).trans
      ((by simpa only [pow_zero, one_mul] using hZbound :
          (∫ t : ℝ, |Z t|) ≤ CZ).trans (le_max_right _ _))
  have hDab : (∫ t in a..b, |W t - Z t|) ≤ CD * pulseExponent p := by
    simpa only [pow_zero, one_mul] using
      ((hD hp hp₃ hη hscale hP hv hP₀ hv₀ hleast).2.2 a b hab).2
  have hWc : Continuous W :=
    continuous_truncatedScaledPotential hp (lt_of_lt_of_le (by decide : 1 < 3) hp₃)
      hη hscale hP hv hP₀ hv₀ hleast
  have hZc : Continuous Z :=
    continuous_const.div (Real.continuous_cosh.pow 2)
      (fun t => pow_ne_zero 2 (Real.cosh_pos t).ne')
  have h := norm_freeCoeffPair_sub_le hu hWc.continuousOn hZc.continuousOn
    hX hV hX₀ hV₀ hX' hV' hX₀' hV₀' hWab hZab ht
  let d := ‖freeCoeffPair u X V a - freeCoeffPair u X₀ V₀ a‖
  let A := ‖freeCoeffPair u X₀ V₀ a‖
  have hd : 0 ≤ d := norm_nonneg _
  have hA : 0 ≤ A := norm_nonneg _
  have hu₀ := (zero_lt_one : (0 : ℝ) < 1).trans_le hu
  have hs : 0 ≤ pulseExponent p / u := by unfold pulseExponent; positivity
  calc
    _ ≤ (d + E * A * ((∫ t in a..b, |W t - Z t|) / u)) * E := h
    _ ≤ (d + E * A * (CD * pulseExponent p / u)) * E :=
      mul_le_mul_of_nonneg_right
        (add_le_add_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDab hu₀.le)
            (mul_nonneg hE.le hA)) d) hE.le
    _ = E * d + (E ^ 2 * CD) * (A * (pulseExponent p / u)) := by ring
    _ ≤ (E + E ^ 2 * CD) * (d + A * (pulseExponent p / u)) := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE.le) (mul_nonneg hA hs))

private theorem hasDerivAt_neg_arg {f : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (h : HasDerivAt f d (-t)) : HasDerivAt (fun s => f (-s)) (-d) t := by
  simpa only [Function.comp_def, neg_smul, one_smul] using h.scomp t (hasDerivAt_neg t)

private theorem freeCoeffPair_neg_arg (u : ℝ) (X V : ℝ → ℂ) (t : ℝ) :
    freeCoeffPair u (fun s => X (-s)) (-(fun s => V (-s))) t =
      (freeCoeffPair u X V (-t)).swap := by
  simp only [freeCoeffPair, freeCoeffA, freeCoeffB, Prod.swap, Complex.ofReal_neg, mul_neg,
    neg_neg, Pi.neg_apply, neg_div, sub_eq_add_neg]

/-- The uniform finite-time comparison holds with initial data at either endpoint.
In particular the bound is independent of the direction and length of the interval. -/
theorem exists_norm_freeCoeffPair_sub_pulse_le :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      ∀ {u a b : ℝ} {X V X₀ V₀ : ℝ → ℂ}, 1 ≤ u →
      ContinuousOn X (uIcc a b) → ContinuousOn V (uIcc a b) →
      ContinuousOn X₀ (uIcc a b) → ContinuousOn V₀ (uIcc a b) →
      (∀ t ∈ Ioo (min a b) (max a b), HasDerivAt X (V t) t) →
      (∀ t ∈ Ioo (min a b) (max a b), HasDerivAt V
        (-(((u : ℂ) ^ 2 + truncatedScaledPotential p P η t) * X t)) t) →
      (∀ t ∈ Ioo (min a b) (max a b), HasDerivAt X₀ (V₀ t) t) →
      (∀ t ∈ Ioo (min a b) (max a b),
        HasDerivAt V₀ (-(((u : ℂ) ^ 2 + reflectionlessPotential t) * X₀ t)) t) →
      ∀ {t : ℝ}, t ∈ uIcc a b →
      ‖freeCoeffPair u X V t - freeCoeffPair u X₀ V₀ t‖ ≤
        C * (‖freeCoeffPair u X V a - freeCoeffPair u X₀ V₀ a‖ +
          ‖freeCoeffPair u X₀ V₀ a‖ * (pulseExponent p / u)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_freeCoeffPair_sub_pulse_le_of_ordered
  refine ⟨C, hC, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u a b X V X₀ V₀ hu
    hX hV hX₀ hV₀ hX' hV' hX₀' hV₀' t ht
  rcases le_total a b with hab | hba
  · simp only [uIcc_of_le hab, min_eq_left hab, max_eq_right hab] at *
    exact h hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu hX hV hX₀ hV₀ hX' hV' hX₀' hV₀' ht
  · simp only [uIcc_of_ge hba, min_eq_right hba, max_eq_left hba] at *
    have hW : Function.Even (truncatedScaledPotential p P η) := by
      intro s
      simp only [truncatedScaledPotential, abs_neg, neg_div, oscillator_even hP hv hv₀ (s / η)]
    have hZ : Function.Even reflectionlessPotential := by
      intro s
      simp only [reflectionlessPotential, Real.cosh_neg]
    have hclosed : MapsTo (fun s : ℝ => -s) (Icc (-a) (-b)) (Icc b a) :=
      fun s hs => ⟨by simpa only [neg_neg] using neg_le_neg hs.2,
        by simpa only [neg_neg] using neg_le_neg hs.1⟩
    have hopen : MapsTo (fun s : ℝ => -s) (Ioo (-a) (-b)) (Ioo b a) :=
      fun s hs => ⟨by simpa only [neg_neg] using neg_lt_neg hs.2,
        by simpa only [neg_neg] using neg_lt_neg hs.1⟩
    have hc {f : ℝ → ℂ} (hf : ContinuousOn f (Icc b a)) :
        ContinuousOn (fun s => f (-s)) (Icc (-a) (-b)) :=
      hf.comp continuous_neg.continuousOn hclosed
    have hpos {f g : ℝ → ℂ} (hf : ∀ s ∈ Ioo b a, HasDerivAt f (g s) s) :
        ∀ s ∈ Ioo (-a) (-b), HasDerivAt (fun q => f (-q)) (-g (-s)) s :=
      fun s hs => hasDerivAt_neg_arg (hf (-s) (hopen hs : -s ∈ Ioo b a))
    have hvel {f g : ℝ → ℂ} {W : ℝ → ℝ} (he : Function.Even W)
        (hg : ∀ s ∈ Ioo b a, HasDerivAt g (-(((u : ℂ) ^ 2 + W s) * f s)) s) :
        ∀ s ∈ Ioo (-a) (-b),
          HasDerivAt (fun q => -g (-q)) (-(((u : ℂ) ^ 2 + W s) * f (-s))) s := by
      intro s hs
      simpa only [neg_neg, he s] using
        HasDerivAt.fun_neg (hasDerivAt_neg_arg (hg (-s) (hopen hs : -s ∈ Ioo b a)))
    have hrev : -t ∈ Icc (-a) (-b) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    have h' := h hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu (hc hX) (hc hV).neg (hc hX₀) (hc hV₀).neg
      (hpos hX') (hvel hW hV') (hpos hX₀') (hvel hZ hV₀') hrev
    simpa only [freeCoeffPair_neg_arg, neg_neg, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_swap, Prod.snd_swap, max_comm] using h'

/-- The free-amplitude norm is bounded by the average of the position norm and
the velocity norm divided by frequency. -/
theorem norm_freeCoeffPair_le_phase_norm {u : ℝ} (hu : 0 < u) (X V : ℝ → ℂ) (t : ℝ) :
    ‖freeCoeffPair u X V t‖ ≤ (‖X t‖ + ‖V t‖ / u) / 2 := by
  have hp : ‖Complex.exp ((u : ℂ) * Complex.I * t)‖ = 1 := by
    rw [show (u : ℂ) * Complex.I * t = ((u * t : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_mul, mul_right_comm]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hn : ‖Complex.exp (-((u : ℂ) * Complex.I * t))‖ = 1 := by
    rw [Complex.exp_neg, norm_inv, hp, inv_one]
  have hq : ‖V t / ((u : ℂ) * Complex.I)‖ = ‖V t‖ / u := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu]
  simp only [freeCoeffPair, Prod.norm_def, freeCoeffA, freeCoeffB, norm_mul,
    norm_div, Complex.norm_two, hp, hn, mul_one]
  refine max_le (div_le_div_of_nonneg_right ?_ zero_le_two)
    (div_le_div_of_nonneg_right ?_ zero_le_two)
  · simpa only [hq] using norm_add_le (X t) (V t / ((u : ℂ) * Complex.I))
  · simpa only [hq] using norm_sub_le (X t) (V t / ((u : ℂ) * Complex.I))


/-- Equal position and velocity at the left pulse endpoint give an amplitude error
bounded by `C * B * (pulseExponent p / u)` throughout the closed pulse interval,
where `B` bounds the initial position and the initial velocity divided by frequency. -/
theorem exists_norm_freeCoeffPair_sub_pulse_le_of_equal_initial :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      let Tₛ := Real.pi * η / 2
      ∀ {u B : ℝ} {X V X₀ V₀ : ℝ → ℂ}, 1 ≤ u →
      ContinuousOn X (Icc (-Tₛ) Tₛ) → ContinuousOn V (Icc (-Tₛ) Tₛ) →
      ContinuousOn X₀ (Icc (-Tₛ) Tₛ) → ContinuousOn V₀ (Icc (-Tₛ) Tₛ) →
      (∀ t ∈ Ioo (-Tₛ) Tₛ, HasDerivAt X (V t) t) →
      (∀ t ∈ Ioo (-Tₛ) Tₛ, HasDerivAt V
        (-(((u : ℂ) ^ 2 + truncatedScaledPotential p P η t) * X t)) t) →
      (∀ t ∈ Ioo (-Tₛ) Tₛ, HasDerivAt X₀ (V₀ t) t) →
      (∀ t ∈ Ioo (-Tₛ) Tₛ, HasDerivAt V₀
        (-(((u : ℂ) ^ 2 + reflectionlessPotential t) * X₀ t)) t) →
      X (-Tₛ) = X₀ (-Tₛ) → V (-Tₛ) = V₀ (-Tₛ) →
      ‖X₀ (-Tₛ)‖ ≤ B → ‖V₀ (-Tₛ)‖ / u ≤ B →
      ∀ {t : ℝ}, t ∈ Icc (-Tₛ) Tₛ →
      ‖freeCoeffPair u X V t - freeCoeffPair u X₀ V₀ t‖ ≤
        C * B * (pulseExponent p / u) := by
  obtain ⟨C, hC, h⟩ := exists_norm_freeCoeffPair_sub_pulse_le_of_ordered
  refine ⟨C, hC, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast Tₛ u B X V X₀ V₀ hu
    hX hV hX₀ hV₀ hX' hV' hX₀' hV₀' hXeq hVeq hBX hBV t ht
  have heq : freeCoeffPair u X V (-Tₛ) = freeCoeffPair u X₀ V₀ (-Tₛ) := by
    simp only [freeCoeffPair, freeCoeffA, freeCoeffB, hXeq, hVeq]
  have hu₀ := (zero_lt_one : (0 : ℝ) < 1).trans_le hu
  have hs : 0 ≤ pulseExponent p / u := by unfold pulseExponent; positivity
  have hB : ‖freeCoeffPair u X₀ V₀ (-Tₛ)‖ ≤ B := by
    calc
      _ ≤ (‖X₀ (-Tₛ)‖ + ‖V₀ (-Tₛ)‖ / u) / 2 :=
        norm_freeCoeffPair_le_phase_norm hu₀ X₀ V₀ (-Tₛ)
      _ ≤ (B + B) / 2 := div_le_div_of_nonneg_right (add_le_add hBX hBV) zero_le_two
      _ = B := by ring
  have hbound := h hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu
    hX hV hX₀ hV₀ hX' hV' hX₀' hV₀' ht
  rw [heq, sub_self, norm_zero, zero_add] at hbound
  rw [mul_assoc]
  exact hbound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hs) hC.le)

end NLW
