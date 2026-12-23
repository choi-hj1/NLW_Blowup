module

public import NLW.Oscillator.PulseTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Oscillator.PulseCompare
import NLW.Oscillator.PulseError
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform moments and tails for the real oscillator pulse -/

public section

open MeasureTheory Set

namespace NLW

private theorem integrable_weighted_exp_neg_half_abs (n : ℕ) :
    Integrable (fun T : ℝ => (1 + |T|) ^ n * Real.exp (-|T| / 2)) := by
  have h := ((integrable_one_add_abs_pow_mul_exp_neg_abs n).comp_mul_left'
    (R := 1 / 2) (by norm_num)).const_mul ((2 : ℝ) ^ n)
  have hcont : Continuous (fun T : ℝ => (1 + |T|) ^ n * Real.exp (-|T| / 2)) := by
    fun_prop
  apply h.mono' hcont.aestronglyMeasurable
  refine ae_of_all _ fun T => ?_
  have hhalf : |(1 / 2 : ℝ) * T| = |T| / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    ring
  change ‖(1 + |T|) ^ n * Real.exp (-|T| / 2)‖ ≤
    (2 : ℝ) ^ n * ((1 + |(1 / 2 : ℝ) * T|) ^ n * Real.exp (-|(1 / 2 : ℝ) * T|))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hhalf, neg_div, ← mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply pow_le_pow_left₀ (by positivity)
  linarith only

private theorem exists_weighted_abs_bounds_of_exp (j m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {A : ℝ} {g : ℝ → ℝ}, 0 ≤ A → Measurable g →
      (∀ T, |g T| ≤ A * (1 + |T|) ^ m * Real.exp (-|T|)) →
      Integrable (fun T : ℝ => (1 + |T|) ^ j * |g T|) ∧
      (∫ T : ℝ, (1 + |T|) ^ j * |g T|) ≤ C * A ∧
      ∀ (R : ℝ) (S : Set ℝ), MeasurableSet S → (∀ T ∈ S, R ≤ |T|) →
        IntegrableOn (fun T : ℝ => (1 + |T|) ^ j * |g T|) S ∧
        (∫ T in S, (1 + |T|) ^ j * |g T|) ≤ C * A * Real.exp (-R / 2) := by
  let G (T : ℝ) := (1 + |T|) ^ (j + m) * Real.exp (-|T| / 2)
  have hG : Integrable G := integrable_weighted_exp_neg_half_abs (j + m)
  have hG₀ (T : ℝ) : 0 ≤ G T := by dsimp [G]; positivity
  refine ⟨(∫ T, G T) + 1, add_pos_of_nonneg_of_pos (integral_nonneg hG₀) zero_lt_one, ?_⟩
  intro A g hA hg hbound
  have hint := (integrable_and_integral_weighted_abs_le j m hg hbound).1
  have htail (R : ℝ) (S : Set ℝ) (hS : MeasurableSet S) (hR : ∀ T ∈ S, R ≤ |T|) :
      (∫ T in S, (1 + |T|) ^ j * |g T|) ≤ ((∫ T, G T) + 1) * A * Real.exp (-R / 2) := by
    have hcoef : 0 ≤ A * Real.exp (-R / 2) := mul_nonneg hA (Real.exp_pos _).le
    calc
      _ ≤ ∫ T in S, (A * Real.exp (-R / 2)) * G T := by
        apply setIntegral_mono_on hint.integrableOn (hG.const_mul _).integrableOn hS
        intro T hT
        have heq : Real.exp (-|T|) = Real.exp (-|T| / 2) * Real.exp (-|T| / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hexp := Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg (hR T hT)) (by norm_num : 0 ≤ (2 : ℝ)))
        calc
          _ ≤ (1 + |T|) ^ j * (A * (1 + |T|) ^ m * Real.exp (-|T|)) :=
            mul_le_mul_of_nonneg_left (hbound T) (by positivity)
          _ = (A * Real.exp (-|T| / 2)) * G T := by
            dsimp only [G]
            rw [pow_add, heq]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hA) (hG₀ T)
      _ ≤ ∫ T, (A * Real.exp (-R / 2)) * G T :=
        setIntegral_le_integral (hG.const_mul _) (ae_of_all _ fun T => mul_nonneg hcoef (hG₀ T))
      _ = (∫ T, G T) * A * Real.exp (-R / 2) := by rw [integral_const_mul]; ring
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hcoef
  refine ⟨hint, ?_, fun R S hS hR => ⟨hint.integrableOn, htail R S hS hR⟩⟩
  simpa only [setIntegral_univ, neg_zero, zero_div, Real.exp_zero, mul_one] using
    htail 0 univ MeasurableSet.univ (fun T _ => abs_nonneg T)

private theorem continuous_limiting_pulse_for_moments :
    Continuous (fun T : ℝ => 2 / Real.cosh T ^ 2) :=
  continuous_const.div (Real.continuous_cosh.pow 2)
    (fun T => pow_ne_zero 2 (Real.cosh_pos T).ne')

/-- The limiting pulse has finite absolute moments and exponentially small weighted tails
on every measurable subset of the region where R ≤ |T|. -/
theorem exists_integral_weighted_abs_limiting_pulse_le (j : ℕ) :
    ∃ C > (0 : ℝ),
      Integrable (fun T : ℝ => (1 + |T|) ^ j * |2 / Real.cosh T ^ 2|) ∧
      (∫ T : ℝ, (1 + |T|) ^ j * |2 / Real.cosh T ^ 2|) ≤ C ∧
      ∀ (R : ℝ) (S : Set ℝ), MeasurableSet S → (∀ T ∈ S, R ≤ |T|) →
        IntegrableOn (fun T : ℝ => (1 + |T|) ^ j * |2 / Real.cosh T ^ 2|) S ∧
        (∫ T in S, (1 + |T|) ^ j * |2 / Real.cosh T ^ 2|) ≤ C * Real.exp (-R / 2) := by
  obtain ⟨C, hC, h⟩ := exists_weighted_abs_bounds_of_exp j 0
  refine ⟨C * 8, by positivity, h (A := 8) (by norm_num)
    continuous_limiting_pulse_for_moments.measurable ?_⟩
  intro T
  rw [pow_zero, mul_one]
  have hdecay := abs_limiting_pulse_le |T|
  rw [Real.cosh_abs] at hdecay
  exact hdecay.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [abs_nonneg T])) (by norm_num))

private theorem pulse_exponent_bounds {p : ℕ} (hp₃ : 3 ≤ p) :
    0 < pulseExponent p ∧ pulseExponent p ≤ 1 / 4 := by
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hp₃
  unfold pulseExponent
  refine ⟨by positivity, (div_le_iff₀ (show 0 < (p : ℝ) + 1 by positivity)).2 ?_⟩
  linarith only [hp]

/-- The truncated oscillator pulse has uniform exponential decay in scaled time. -/
theorem abs_truncatedScaledPotential_le_exp {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) (T : ℝ) :
    |truncatedScaledPotential p P η T| ≤ 4 * Real.exp (-|T|) := by
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  obtain ⟨hs, hs'⟩ := pulse_exponent_bounds hp₃
  by_cases hT : |T| < Real.pi * η / 2
  · rw [← pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast] at hT
    obtain ⟨x, rfl, _⟩ := existsUnique_pulseMap_eq hs hT
    rw [truncatedScaledPotential_at_pulseMap hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    have hdecay := abs_pulse_potential_le hs.le hs' |x|
    rw [Real.cosh_abs] at hdecay
    exact hdecay.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (abs_pulseMap_le_abs hs x))) (by norm_num))
  · rw [truncatedScaledPotential_eq_zero (le_of_not_gt hT), abs_zero]
    positivity

/-- For each moment order a single constant bounds the absolute moment of every
normalized odd-degree truncated pulse and its exponentially decaying weighted tails. -/
theorem exists_integral_weighted_abs_truncatedScaledPotential_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      Integrable (fun T : ℝ => (1 + |T|) ^ j * |truncatedScaledPotential p P η T|) ∧
      (∫ T : ℝ, (1 + |T|) ^ j * |truncatedScaledPotential p P η T|) ≤ C ∧
      ∀ (R : ℝ) (S : Set ℝ), MeasurableSet S → (∀ T ∈ S, R ≤ |T|) →
        IntegrableOn (fun T : ℝ => (1 + |T|) ^ j * |truncatedScaledPotential p P η T|) S ∧
        (∫ T in S, (1 + |T|) ^ j * |truncatedScaledPotential p P η T|) ≤
          C * Real.exp (-R / 2) := by
  obtain ⟨C, hC, h⟩ := exists_weighted_abs_bounds_of_exp j 0
  refine ⟨C * 4, by positivity, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  have hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  apply h (A := 4) (by norm_num) hW.measurable
  simpa only [pow_zero, mul_one] using
    abs_truncatedScaledPotential_le_exp hp hp₃ hη hscale hP hv hP₀ hv₀ hleast

/-- The weighted difference of the pulses is integrable. A constant depending only on
the moment order bounds its tails by C * pulseExponent p * exp (-R/2) and its integral
on any interval with ordered endpoints by C * pulseExponent p. -/
theorem exists_weighted_abs_pulse_difference_tail_and_interval_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      Integrable (fun T : ℝ => (1 + |T|) ^ j *
        |truncatedScaledPotential p P η T - 2 / Real.cosh T ^ 2|) ∧
      (∀ (R : ℝ) (S : Set ℝ), MeasurableSet S → (∀ T ∈ S, R ≤ |T|) →
        IntegrableOn (fun T : ℝ => (1 + |T|) ^ j *
          |truncatedScaledPotential p P η T - 2 / Real.cosh T ^ 2|) S ∧
        (∫ T in S, (1 + |T|) ^ j *
          |truncatedScaledPotential p P η T - 2 / Real.cosh T ^ 2|) ≤
          C * pulseExponent p * Real.exp (-R / 2)) ∧
      (∀ a b : ℝ, a ≤ b →
        IntervalIntegrable (fun T : ℝ => (1 + |T|) ^ j *
          |truncatedScaledPotential p P η T - 2 / Real.cosh T ^ 2|) volume a b ∧
        (∫ T in a..b, (1 + |T|) ^ j *
          |truncatedScaledPotential p P η T - 2 / Real.cosh T ^ 2|) ≤ C * pulseExponent p) := by
  obtain ⟨C, hC, h⟩ := exists_weighted_abs_bounds_of_exp j 2
  refine ⟨C * 200, by positivity, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  have hs := (pulse_exponent_bounds hp₃).1
  have hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨hint, _, htail⟩ := h (A := 200 * pulseExponent p) (by positivity)
    (hW.sub continuous_limiting_pulse_for_moments).measurable
    (abs_truncatedScaledPotential_sub_limiting_le hp hη hscale hP hv hP₀ hv₀ hleast hp₃)
  refine ⟨hint, ?_, ?_⟩
  · intro R S hS hR
    simpa only [Pi.sub_apply, mul_assoc] using htail R S hS hR
  · intro a b hab
    refine ⟨hint.intervalIntegrable, ?_⟩
    rw [intervalIntegral.integral_of_le hab]
    simpa only [Pi.sub_apply, neg_zero, zero_div, Real.exp_zero, mul_one, mul_assoc] using
      (htail 0 (Ioc a b) measurableSet_Ioc (fun T _ => abs_nonneg T)).2

end NLW
