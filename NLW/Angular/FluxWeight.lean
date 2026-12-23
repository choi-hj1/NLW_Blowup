module

public import NLW.Angular.Weights

import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular flux weights

The normalized vector bounds control the coordinate sums in the linear flux
term. The amplitude and cutoff derivative then give the required scaling.
-/

public section

open scoped BigOperators

namespace NLW

private theorem abs_scaled_div_le_five_mul {Λ x t : ℝ} (hΛ : 0 ≤ Λ)
    (hx : x ^ 2 ≤ 20) (ht : 1 ≤ t) : |Λ * x / t| ≤ 5 * Λ := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hx₅ : |x| ≤ 5 := abs_le_of_sq_le_sq (by linarith only [hx]) (by norm_num)
  rw [abs_div, abs_mul, abs_of_nonneg hΛ, abs_of_pos ht₀]
  calc
    Λ * |x| / t ≤ Λ * |x| / 1 :=
      div_le_div_of_nonneg_left (mul_nonneg hΛ (abs_nonneg x)) zero_lt_one ht
    _ = Λ * |x| := div_one _
    _ ≤ Λ * 5 := mul_le_mul_of_nonneg_left hx₅ hΛ
    _ = 5 * Λ := mul_comm _ _

private theorem abs_sum_angular_le_twenty_mul {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (f : AngularIndex N → ℝ) (hf : ∀ i, |f i| ≤ 5 * Λ) :
    |∑ i, f i| ≤ 20 * Λ * (N : ℝ) := by
  have hcard : (Fintype.card (AngularIndex N) : ℝ) ≤ 4 * (N : ℝ) := by
    exact_mod_cast (show Fintype.card (AngularIndex N) ≤ 4 * N by
      rw [card_angular_index hN]
      exact Nat.sub_le _ _)
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs f Finset.univ
    _ ≤ ∑ _ : AngularIndex N, 5 * Λ := Finset.sum_le_sum fun i _ => hf i
    _ = (Fintype.card (AngularIndex N) : ℝ) * (5 * Λ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (4 * (N : ℝ)) * (5 * Λ) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 20 * Λ * (N : ℝ) := by ring

/-- The sum of the first wave-vector coordinates divided by their temporal frequencies
has absolute value at most `20 * Λ * N`. -/
theorem abs_sum_angular_wave_vector_fst_div_temporal_le {N : ℕ} (hN : 1 ≤ N)
    {Λ : ℝ} (hΛ : 4 ≤ Λ) :
    |∑ i : AngularIndex N, (angularWaveVector N Λ i).1 / angularTemporal N i| ≤
      20 * Λ * (N : ℝ) := by
  have hΛ₀ : 0 ≤ Λ := (by norm_num : (0 : ℝ) ≤ 4).trans hΛ
  apply abs_sum_angular_le_twenty_mul hN hΛ₀
  intro i
  have hz := (angular_vector_bounds hN i).2.2
  rw [planarNormSq] at hz
  simp only [angularWaveVector, Prod.smul_fst, smul_eq_mul]
  exact abs_scaled_div_le_five_mul hΛ₀ (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hz)
    (angular_temporal_bounds hN i).1

/-- The sum of the second wave-vector coordinates divided by their temporal frequencies
has absolute value at most `20 * Λ * N`. -/
theorem abs_sum_angular_wave_vector_snd_div_temporal_le {N : ℕ} (hN : 1 ≤ N)
    {Λ : ℝ} (hΛ : 4 ≤ Λ) :
    |∑ i : AngularIndex N, (angularWaveVector N Λ i).2 / angularTemporal N i| ≤
      20 * Λ * (N : ℝ) := by
  have hΛ₀ : 0 ≤ Λ := (by norm_num : (0 : ℝ) ≤ 4).trans hΛ
  apply abs_sum_angular_le_twenty_mul hN hΛ₀
  intro i
  have hz := (angular_vector_bounds hN i).2.2
  rw [planarNormSq] at hz
  simp only [angularWaveVector, Prod.smul_snd, smul_eq_mul]
  exact abs_scaled_div_le_five_mul hΛ₀ (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hz)
    (angular_temporal_bounds hN i).1

/-- The squared amplitude, cutoff derivative and flux sum give a bound of order
`B / (Λ ^ 3 * N)` for the derivative contribution. -/
theorem abs_angular_flux_derivative_le {N : ℕ} (hN : 1 ≤ N) {Λ B lam dlam S : ℝ}
    (hΛ : 4 ≤ Λ) (hB : 0 < B) (hlam : |lam| ≤ 1) (hdlam : |dlam| ≤ B)
    (hS : |S| ≤ 20 * Λ * (N : ℝ)) :
    |(245760 / (Λ ^ 2 * (N : ℝ))) ^ 2 * lam * dlam * S| ≤
      20 * 245760 ^ 2 * B / (Λ ^ 3 * (N : ℝ)) := by
  have hΛ₀ : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcutoff : |lam| * |dlam| ≤ B := by
    calc
      |lam| * |dlam| ≤ 1 * |dlam| := mul_le_mul_of_nonneg_right hlam (abs_nonneg dlam)
      _ ≤ B := by simpa only [one_mul] using hdlam
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc _ |lam| |dlam|]
  calc
    _ ≤ (245760 / (Λ ^ 2 * (N : ℝ))) ^ 2 * B * (20 * Λ * (N : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcutoff (sq_nonneg _)) hS (abs_nonneg S)
        (mul_nonneg (sq_nonneg _) hB.le)
    _ = _ := by
      field_simp [hΛ₀.ne', hN₀.ne']

end NLW
