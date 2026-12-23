module

public import NLW.Radial.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rescaling and comparison for the finite radial series -/

public section

open Set
open scoped BigOperators

namespace NLW

/-- The finite radial series in the variables `t = L * κ` and `z = κ * R`. -/
@[expose] noncomputable def radialSeries (n : ℕ) (t z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) * (2 * t / z) ^ i

/-- Multiplying the radial expansion by the radius gives the rescaled series. -/
theorem mul_radialExpansion_eq_radialSeries (n : ℕ) (L : ℝ) {κ R : ℝ}
    (hκ : 0 < κ) (hR : 0 < R) :
    R * radialExpansion (2 * L) n R = radialSeries n (L * κ) (κ * R) := by
  have hbase : 2 * (L * κ) / (κ * R) = 2 * L / R := by
    field_simp [hκ.ne', hR.ne']
  rw [radialExpansion, radialSeries, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hbase, div_pow, pow_succ R]
  field_simp [hR.ne', pow_ne_zero i hR.ne']

/-- For a nonnegative parameter the radial series decreases with the positive denominator. -/
theorem antitoneOn_radialSeries (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (radialSeries n t) (Ioi 0) := by
  intro y hy z hz hyz
  have ht' : 0 ≤ 2 * t := mul_nonneg zero_le_two ht
  have hdiv : 2 * t / z ≤ 2 * t / y := div_le_div_of_nonneg_left ht' hy hyz
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ht' hz.le) hdiv i)
    (Nat.cast_nonneg _)

/-- The distance between two positive arguments is bounded by their fixed-point defects. -/
theorem abs_sub_le_radialSeries_defects (n : ℕ) {t y z : ℝ} (ht : 0 ≤ t)
    (hy : 0 < y) (hz : 0 < z) :
    |z - y| ≤ |z - radialSeries n t z| + |y - radialSeries n t y| := by
  have ordered (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
      b - a ≤ |b - radialSeries n t b| + |a - radialSeries n t a| := by
    have h := antitoneOn_radialSeries n ht ha hb hab
    calc
      b - a ≤ (b - radialSeries n t b) + (-(a - radialSeries n t a)) := by
        linarith only [h]
      _ ≤ _ := add_le_add (le_abs_self _) (neg_le_abs _)
  rcases le_total y z with hyz | hzy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyz)]
    exact ordered y z hy hz hyz
  · rw [abs_of_nonpos (sub_nonpos.mpr hzy), neg_sub]
    simpa only [add_comm] using ordered z y hz hy hzy

/-- The transport error bounds the defect in the radial series equation when `κ * R ≥ 1`. -/
theorem abs_radialSeries_defect_le (n : ℕ) {κ R L A : ℝ} (hκ : 0 < κ)
    (hz : 1 ≤ κ * R)
    (h : |κ - radialExpansion (2 * L) n R| ≤ A * L ^ (n + 1) / R ^ (n + 2)) :
    |κ * R - radialSeries n (L * κ) (κ * R)| ≤ A * (L * κ) ^ (n + 1) := by
  have hzpos : 0 < κ * R := zero_lt_one.trans_le hz
  have hR : 0 < R := pos_of_mul_pos_right hzpos hκ.le
  have hnum : 0 ≤ A * L ^ (n + 1) := by
    simpa only [zero_mul] using
      (le_div_iff₀ (pow_pos hR (n + 2))).mp ((abs_nonneg _).trans h)
  have hscaled : 0 ≤ A * (L * κ) ^ (n + 1) := by
    rw [mul_pow, ← mul_assoc]
    exact mul_nonneg hnum (pow_nonneg hκ.le _)
  have hrescale : κ * R - radialSeries n (L * κ) (κ * R) =
      R * (κ - radialExpansion (2 * L) n R) := by
    rw [← mul_radialExpansion_eq_radialSeries n L hκ hR]
    ring
  calc
    |κ * R - radialSeries n (L * κ) (κ * R)| =
        R * |κ - radialExpansion (2 * L) n R| := by
      rw [hrescale, abs_mul, abs_of_pos hR]
    _ ≤ R * (A * L ^ (n + 1) / R ^ (n + 2)) := mul_le_mul_of_nonneg_left h hR.le
    _ = (A * L ^ (n + 1)) / R ^ (n + 1) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ R]
      field_simp [hR.ne', pow_ne_zero (n + 1) hR.ne']
    _ = (A * (L * κ) ^ (n + 1)) / (κ * R) ^ (n + 1) := by
      rw [mul_pow, mul_pow]
      field_simp [hκ.ne', hR.ne', pow_ne_zero (n + 1) hκ.ne', pow_ne_zero (n + 1) hR.ne']
    _ ≤ A * (L * κ) ^ (n + 1) := div_le_self hscaled (one_le_pow₀ hz)

end NLW
