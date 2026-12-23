module

public import NLW.Oscillator.CurrentBound

import NLW.Oscillator.Energy
import NLW.Oscillator.PulseTheorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform current control for the normalized power oscillator

The period determines the pulse scale. Conservation of energy then gives a
uniform velocity bound and a fixed interval around the quarter-period zero
where the Hill potential is bounded.
-/

public section

open Set
open scoped ComplexConjugate

namespace NLW

private theorem cast_le_two_pow_pred (p : ℕ) (hp : 1 ≤ p) :
    (p : ℝ) ≤ 2 ^ (p - 1) := by
  exact_mod_cast (show p ≤ 2 ^ (p - 1) by
    have h := (p - 1).lt_two_pow_self
    omega)

variable {p : ℕ} {P v : ℝ → ℝ}
  (hp : Odd p) (hp₃ : 3 ≤ p)
  (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
  (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
  (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))

include hp hp₃ hP hv hP₀ hv₀ hleast in
/-- A centered oscillator of least period (2pi) vanishes at the positive
quarter period and has speed at most eight at every time. -/
theorem oscillator_quarter_zero_and_velocity_bound :
    P (Real.pi / 2) = 0 ∧ ∀ t, |v t| ≤ 8 := by
  have hp₁ : 1 < p := by omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp₃
  let N : ℝ := (p : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let η := Real.sqrt (N / 2 * P 0 ^ (p - 1))
  have hη : 0 < η := Real.sqrt_pos_of_pos (by positivity)
  have hscale : η ^ 2 = N / 2 * P 0 ^ (p - 1) := Real.sq_sqrt (by positivity)
  have hzero := (oscillator_first_zero_at_pulseEnd hp₁.le hη hscale hP hv hP₀ hv₀).2.1
  rw [pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast,
    show Real.pi * η / 2 / η = Real.pi / 2 by field_simp [hη.ne']] at hzero
  refine ⟨hzero, ?_⟩
  have hηabs : |η - N / Real.pi| ≤ 2 / Real.pi :=
    abs_oscillator_scale_sub_le hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hηle : η ≤ N := calc
    η ≤ (N + 2) / Real.pi := by
      rw [add_div]
      linarith only [(abs_le.mp hηabs).2]
    _ ≤ (N + 2) / 2 := div_le_div_of_nonneg_left (by positivity) two_pos Real.two_le_pi
    _ ≤ N := by dsimp [N]; linarith only [hpR]
  have hpow : P 0 ^ (p - 1) ≤ 2 * N := by
    have hsq := pow_le_pow_left₀ hη.le hηle 2
    rw [hscale] at hsq
    have hdiv : P 0 ^ (p - 1) ≤ N ^ 2 / (N / 2) :=
      (le_div_iff₀ (half_pos hN)).2 (by simpa only [mul_comm] using hsq)
    rwa [show N ^ 2 / (N / 2) = 2 * N by field_simp [hN.ne']] at hdiv
  have hamp : P 0 ≤ 4 := by
    apply (pow_le_pow_iff_left₀ hP₀.le (by norm_num : (0 : ℝ) ≤ 4)
      (Nat.sub_ne_zero_of_lt hp₁)).mp
    calc
      P 0 ^ (p - 1) ≤ 2 * N := hpow
      _ ≤ (p : ℝ) ^ 2 := by
        dsimp [N]
        nlinarith only [hpR, mul_nonneg (sub_nonneg.mpr hpR)
          (show 0 ≤ (p : ℝ) + 1 by positivity)]
      _ ≤ ((2 : ℝ) ^ (p - 1)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_le_two_pow_pred p (by omega)) 2
      _ = 4 ^ (p - 1) := by rw [← pow_mul, mul_comm (p - 1), pow_mul]; norm_num
  have he₀ : oscillatorEnergy p (P 0) (v 0) ≤ 8 ^ 2 := by
    rw [oscillatorEnergy, hv₀, zero_pow two_ne_zero, zero_add,
      show p + 1 = p - 1 + 2 by omega, pow_add]
    change 2 / N * (P 0 ^ (p - 1) * P 0 ^ 2) ≤ 8 ^ 2
    calc
      _ ≤ (2 / N) * ((2 * N) * 4 ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hpow (pow_le_pow_left₀ hP₀.le hamp 2) (sq_nonneg _) (by positivity))
          (by positivity)
      _ = _ := by field_simp [hN.ne']; ring
  intro t
  apply abs_le_of_sq_le_sq _ (by norm_num)
  calc
    v t ^ 2 ≤ oscillatorEnergy p (P t) (v t) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (hp.add_one.pow_nonneg _))
    _ = oscillatorEnergy p (P 0) (v 0) := oscillatorEnergy_conserved hP hv 0 t
    _ ≤ _ := he₀

include hp hp₃ hP hv hP₀ hv₀ hleast in
/-- The oscillator has magnitude at most one half on the fixed interval
of radius (1/16) around the quarter period. -/
theorem oscillator_abs_le_half_near_quarter {t : ℝ}
    (ht : t ∈ Icc (Real.pi / 2 - 1 / 16) (Real.pi / 2 + 1 / 16)) : |P t| ≤ 1 / 2 := by
  obtain ⟨hzero, hvel⟩ := oscillator_quarter_zero_and_velocity_bound hp hp₃ hP hv hP₀ hv₀ hleast
  have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := univ) (fun x _ => (hP x).hasDerivWithinAt)
    (fun x _ => by simpa only [Real.norm_eq_abs] using hvel x)
    (convex_univ (𝕜 := ℝ) (E := ℝ)) (mem_univ (Real.pi / 2)) (mem_univ t)
  rw [hzero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hdiff
  have hradius : |t - Real.pi / 2| ≤ 1 / 16 :=
    abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  linarith only [hdiff, hradius]

include hp hp₃ hP hv hP₀ hv₀ hleast in
/-- The unscaled Hill potential of every centered normalized odd-power
oscillator is bounded by one on the same interval around the quarter period. -/
theorem oscillator_hill_potential_abs_le_one_near_quarter {t : ℝ}
    (ht : t ∈ Icc (Real.pi / 2 - 1 / 16) (Real.pi / 2 + 1 / 16)) :
    |(p : ℝ) * P t ^ (p - 1)| ≤ 1 := by
  have hsmall := oscillator_abs_le_half_near_quarter hp hp₃ hP hv hP₀ hv₀ hleast ht
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p), abs_pow]
  calc
    _ ≤ (2 : ℝ) ^ (p - 1) * (1 / 2) ^ (p - 1) :=
      mul_le_mul (cast_le_two_pow_pred p (by omega))
        (pow_le_pow_left₀ (abs_nonneg _) hsmall _) (pow_nonneg (abs_nonneg _) _) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- A numerical constant bounds the current of every scaled Hill solution
by its position mass over one oscillator period, uniformly for all odd
powers at least three and all frequencies at least (1/8). -/
theorem exists_oscillator_hill_current_bound_period :
    ∃ M : ℝ, 0 < M ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → 3 ≤ p →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      ∀ {k : ℝ} {X Y : ℝ → ℂ}, (1 / 8 : ℝ) ≤ k →
      (∀ x, HasDerivAt X ((k : ℂ) * Y x) x) →
      (∀ x, HasDerivAt Y (-(↑(k + (p : ℝ) * P x ^ (p - 1) / k) : ℂ) * X x) x) →
      ∀ t, |(conj (X t) * Y t).im| ≤ M * (∫ x in 0..(2 * Real.pi), ‖X x‖ ^ 2) := by
  obtain ⟨M, hM, hbound⟩ := exists_hill_current_bound_period
    (a := Real.pi / 2 - 1 / 16) (b := Real.pi / 2 + 1 / 16) (C := 1)
    (by linarith only [Real.one_le_pi_div_two]) (by linarith)
    (by linarith only [Real.one_le_pi_div_two]) zero_le_one
  refine ⟨M, hM, ?_⟩
  intro p P v hp hp₃ hP hv hP₀ hv₀ hleast k X Y hk hX hY t
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun x => (hP x).continuousAt
  exact hbound (V := fun x => (p : ℝ) * P x ^ (p - 1)) hk
    ((hPc.pow (p - 1)).const_mul (p : ℝ)).continuousOn
    (fun _ hx => oscillator_hill_potential_abs_le_one_near_quarter hp hp₃ hP hv hP₀ hv₀ hleast hx)
    hX hY t

end NLW
