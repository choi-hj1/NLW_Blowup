module

public import NLW.Oscillator.Normalized
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Oscillator.OscillatorCurrent
import NLW.Oscillator.PulseTheorem
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Period-normalized oscillator data for the angle variable -/

public section

open scoped ContDiff

namespace NLW

/-- A smooth periodic real function has a common bound for all its derivatives
through any prescribed finite order, uniformly on the real line. -/
theorem exists_abs_iteratedDeriv_le_of_periodic {f : ℝ → ℝ} {T : ℝ}
    (hf : ContDiff ℝ ∞ f) (hT : T ≠ 0) (hper : Function.Periodic f T) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ j ≤ m, ∀ t, |iteratedDeriv j f t| ≤ C := by
  have hbound (j : ℕ) : ∃ C : ℝ, ∀ t, |iteratedDeriv j f t| ≤ C := by
    have hj : Function.Periodic (iteratedDeriv j f) T := by
      intro t
      have hshift := congrFun (iteratedDeriv_comp_add_const j f T) t
      rw [funext hper] at hshift
      exact hshift.symm
    obtain ⟨C, hC⟩ := (hj.isBounded_of_continuous hT
      (hf.continuous_iteratedDeriv j (by simp))).exists_norm_le
    exact ⟨C, fun t => by
      simpa only [Real.norm_eq_abs] using hC _ (Set.mem_range_self t)⟩
  induction m with
  | zero =>
      obtain ⟨C, hC⟩ := hbound 0
      exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _),
        fun j hj t => (Nat.eq_zero_of_le_zero hj ▸ hC t).trans (le_max_right _ _)⟩
  | succ m ih =>
      obtain ⟨C, hC, hsmall⟩ := ih
      obtain ⟨D, hD⟩ := hbound (m + 1)
      refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
      intro j hj t
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact (hsmall j (Nat.le_of_lt_succ hlt) t).trans (le_max_left _ _)
      · exact (hD t).trans (le_max_right _ _)

/-- The least angle period fixes the scale up to an additive error of at most
`2 / π`, with the leading term as a lower bound. -/
theorem oscillator_angle_scale_bounds {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) :
    ((p : ℝ) + 1) / Real.pi ≤ η ∧ η ≤ ((p : ℝ) + 3) / Real.pi := by
  constructor
  · rw [oscillator_scale_eq_pulseScale hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    have h := inv_pi_mul_le_pulseScale (s := pulseExponent p) (by
      unfold pulseExponent
      positivity)
    rwa [pulseExponent, mul_one_div, one_div_div] at h
  · have h := (abs_le.mp
      (abs_oscillator_scale_sub_le hp hp₁ hη hscale hP hv hP₀ hv₀ hleast)).2
    rw [show (p : ℝ) + 3 = ((p : ℝ) + 1) + 2 by ring, add_div]
    linarith only [h]

/-- Bounds on the angle scale give two-sided bounds on the scaled
frequency `k / η` for every nonnegative angle frequency. -/
theorem oscillator_scaled_frequency_bounds {p : ℕ} {η k : ℝ} (hη : 0 < η)
    (hlower : ((p : ℝ) + 1) / Real.pi ≤ η) (hupper : η ≤ ((p : ℝ) + 3) / Real.pi)
    (hk : 0 ≤ k) :
    Real.pi * k / ((p : ℝ) + 3) ≤ k / η ∧ k / η ≤ Real.pi * k / ((p : ℝ) + 1) := by
  have hpos : 0 < ((p : ℝ) + 1) / Real.pi := by positivity
  simpa only [div_div_eq_mul_div, mul_comm k Real.pi] using
    And.intro (div_le_div_of_nonneg_left hk hη hupper) (div_le_div_of_nonneg_left hk hpos hlower)

private theorem amplitude_bounds {p : ℕ} {A η : ℝ} (hp : 3 ≤ p) (hA : 0 < A) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * A ^ (p - 1))
    (hlower : ((p : ℝ) + 1) / Real.pi ≤ η) (hupper : η ≤ ((p : ℝ) + 3) / Real.pi) :
    1 / 2 ≤ A ∧ A ≤ 4 := by
  let N : ℝ := (p : ℝ) + 1
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hN₀ : 0 < N := by dsimp [N]; positivity
  have hN : 4 ≤ N := by dsimp [N]; linarith only [hpR]
  have hη₀ : N / 4 ≤ η :=
    (div_le_div_of_nonneg_left hN₀.le Real.pi_pos Real.pi_le_four).trans hlower
  have hη₁ : η ≤ N := calc
    η ≤ ((p : ℝ) + 3) / Real.pi := hupper
    _ ≤ ((p : ℝ) + 3) / 2 := div_le_div_of_nonneg_left (by positivity) two_pos Real.two_le_pi
    _ ≤ N := by dsimp [N]; linarith only [hpR]
  have hpow₀ : 1 / 2 ≤ A ^ (p - 1) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ N / 4) hη₀ 2
    rw [hscale] at hsq
    change (N / 4) ^ 2 ≤ N / 2 * A ^ (p - 1) at hsq
    apply le_of_mul_le_mul_left _ (half_pos hN₀)
    calc
      N / 2 * (1 / 2) ≤ (N / 4) ^ 2 :=
        by nlinarith only [mul_nonneg hN₀.le (sub_nonneg.mpr hN)]
      _ ≤ N / 2 * A ^ (p - 1) := hsq
  have hpow₁ : A ^ (p - 1) ≤ 2 * N := by
    have hsq := pow_le_pow_left₀ hη.le hη₁ 2
    rw [hscale] at hsq
    apply le_of_mul_le_mul_left _ (half_pos hN₀)
    calc
      N / 2 * A ^ (p - 1) ≤ N ^ 2 := hsq
      _ = N / 2 * (2 * N) := by ring
  constructor
  · by_contra! h
    have hpow : A ^ (p - 1) ≤ A := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hA.le (h.le.trans (by norm_num)) (show 1 ≤ p - 1 by omega)
    exact (not_lt_of_ge (hpow₀.trans hpow)) h
  · apply (pow_le_pow_iff_left₀ hA.le (by norm_num : (0 : ℝ) ≤ 4)
      (show p - 1 ≠ 0 by omega)).mp
    have hp₂ : (p : ℝ) ≤ 2 ^ (p - 1) := by
      exact_mod_cast (show p ≤ 2 ^ (p - 1) by have h := (p - 1).lt_two_pow_self; omega)
    calc
      A ^ (p - 1) ≤ 2 * N := hpow₁
      _ ≤ (p : ℝ) ^ 2 := by
        dsimp [N]
        nlinarith only [hpR, mul_nonneg (sub_nonneg.mpr hpR)
          (show 0 ≤ (p : ℝ) + 1 by positivity)]
      _ ≤ ((2 : ℝ) ^ (p - 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp₂ 2
      _ = 4 ^ (p - 1) := by rw [← pow_mul, mul_comm (p - 1), pow_mul]; norm_num

/-- At each odd power at least three, the normalized oscillator supplies the
ODE, initial data, period and positive scale used in the gap sequence. Its
amplitude and speed are bounded independently of the power, and at a fixed
power all angle derivatives through any finite order have a common bound. -/
theorem exists_normalized_oscillator_angle_data {p : ℕ} (hp : Odd p) (hp₃ : 3 ≤ p) :
    ∃ (P v : ℝ → ℝ) (η : ℝ), 0 < η ∧
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) ∧
      ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧
      (∀ t, HasDerivAt P (v t) t) ∧ (∀ t, HasDerivAt v (-(P t ^ p)) t) ∧
      0 < P 0 ∧ v 0 = 0 ∧
      Function.Even P ∧ Function.Antiperiodic P Real.pi ∧
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) ∧
      ((p : ℝ) + 1) / Real.pi ≤ η ∧ η ≤ ((p : ℝ) + 3) / Real.pi ∧
      1 / 2 ≤ P 0 ∧ P 0 ≤ 4 ∧ (∀ t, |P t| ≤ P 0) ∧ (∀ t, |v t| ≤ 8) ∧
      ∀ m : ℕ, ∃ C > (0 : ℝ), ∀ j ≤ m, ∀ t, |iteratedDeriv j P t| ≤ C := by
  have hp₁ : 1 < p := by omega
  obtain ⟨P, v, hPs, hvs, hP₀, hv₀, hP, hv, heven, hanti, hleast, habs⟩ :=
    exists_normalized_oscillator hp hp₁
  let η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
  have hη : 0 < η := Real.sqrt_pos_of_pos (by positivity)
  have hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) :=
    Real.sq_sqrt (by positivity)
  obtain ⟨hlo, hhi⟩ := oscillator_angle_scale_bounds hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨hAlo, hAhi⟩ := amplitude_bounds hp₃ hP₀ hη hscale hlo hhi
  exact ⟨P, v, η, hη, hscale, hPs, hvs, hP, hv, hP₀, hv₀, heven, hanti, hleast,
    hlo, hhi, hAlo, hAhi, habs,
    (oscillator_quarter_zero_and_velocity_bound hp hp₃ hP hv hP₀ hv₀ hleast).2,
    exists_abs_iteratedDeriv_le_of_periodic hPs hleast.1.1.ne' hleast.1.2⟩

end NLW
