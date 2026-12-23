module

public import NLW.Angular.DoubleDifference
public import NLW.Angular.CompactKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coefficient bounds for a compactly supported spectral symbol -/

public section

open Set

namespace NLW

/-- For a smooth symbol supported below two on the nonnegative half-line, the
sampled coefficients vanish beyond the degree cutoff and their second zonal
differences are uniformly of order `L⁻⁴`. -/
theorem compact_zonal_symbol_bounds {m : ℝ → ℝ} (hm : ContDiff ℝ 4 m)
    (hzero : ∀ x ≥ 2, m x = 0) {B : ℝ}
    (hB : ∀ x ≥ 0, |m x| ≤ B ∧ |deriv (deriv m) x| ≤ B ∧
      |deriv (deriv (deriv m)) x| ≤ B ∧ |deriv (deriv (deriv (deriv m))) x| ≤ B)
    {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) {L : ℕ}
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3) :
    let a := fun l => m (zonalEigen h l)
    (∀ l ≥ L, a l = 0) ∧ (∀ l, |a l| ≤ B) ∧
      ∀ l, |(zonalDifference^[2]) a l| ≤ 243000000 * B / (L : ℝ) ^ 4 := by
  intro a
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  have hL : 0 < L := by
    by_contra! hn
    have h := Nat.eq_zero_of_le_zero hn
    norm_num [h] at hLlo
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hnonneg (l : ℕ) : 0 ≤ zonalEigen h l := by unfold zonalEigen; positivity
  have hsupport (l : ℕ) (hl : L ≤ l) : a l = 0 := by
    have hprod : 2 ≤ h * (l : ℝ) := calc
      _ ≤ (L : ℝ) * h := hLlo
      _ ≤ (l : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hh.le
      _ = _ := mul_comm _ _
    have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hprod 2
    apply hzero
    unfold zonalEigen
    nlinarith only [hsq, mul_nonneg (sq_nonneg h) (show 0 ≤ (l : ℝ) from Nat.cast_nonneg l)]
  refine ⟨hsupport, fun l => (hB _ (hnonneg l)).1, ?_⟩
  intro l
  by_cases hl : L + 2 ≤ l
  · rw [iterate_zonal_difference_eq_zero hsupport 2 l hl, abs_zero]
    positivity
  have hls : l + 1 ≤ L + 2 := by omega
  have hzupper : zonalEigen h l ≤ 16 := by
    have hupper : h * ((l : ℝ) + 1) ≤ 4 := by
      calc
        _ ≤ h * ((L : ℝ) + 2) := mul_le_mul_of_nonneg_left (by exact_mod_cast hls) hh.le
        _ = (L : ℝ) * h + 2 * h := by ring
        _ ≤ _ := by linarith only [hLhi, hh₂]
    have hlupper : h * (l : ℝ) ≤ 4 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hh.le).trans hupper
    calc
      _ = (h * (l : ℝ)) * (h * ((l : ℝ) + 1)) := by unfold zonalEigen; ring
      _ ≤ 4 * 4 := mul_le_mul hlupper hupper (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hrem := abs_zonal_difference_twice_sub_cubic_taylor_le hm hh hh₂ l
    (fun x hx => (hB x ((hnonneg _).trans hx.1)).2.2.2)
  let z := zonalEigen h l
  let c := 16 * h ^ 4 * z + (64 / 3) * h ^ 6
  let P := 8 * h ^ 4 * deriv (deriv m) z + c * deriv (deriv (deriv m)) z
  have hrem' : |(zonalDifference^[2]) a l - P| ≤ 4 * 2401 * B * h ^ 4 * (1 + z) ^ 2 := hrem
  have hz : 0 ≤ z := hnonneg _
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hcupper : c ≤ 270 * h ^ 4 := by
    have hhSq := pow_le_pow_left₀ hh.le hh₂ 2
    calc
      c = h ^ 4 * (16 * z + (64 / 3) * h ^ 2) := by dsimp only [c]; ring
      _ ≤ h ^ 4 * 270 := mul_le_mul_of_nonneg_left
        (by linarith only [hhSq, hzupper]) (pow_nonneg hh.le _)
      _ = _ := mul_comm _ _
  have hP : |P| ≤ (8 * h ^ 4) * B + (270 * h ^ 4) * B := by
    dsimp only [P]
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num),
      abs_of_nonneg (pow_nonneg hh.le 4), abs_of_nonneg hc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB z hz).2.1 (by positivity))
      (mul_le_mul hcupper (hB z hz).2.2.1 (abs_nonneg _) (by positivity))
  have hweight : (1 + z) ^ 2 ≤ 289 := by
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + z) (add_le_add le_rfl hzupper) 2).trans_eq
      (by norm_num)
  have hsmall : h ^ 4 ≤ 81 / (L : ℝ) ^ 4 := by
    apply (le_div_iff₀ (pow_pos hLpos _)).mpr
    rw [← mul_pow, mul_comm h]
    exact (pow_le_pow_left₀ (by positivity) hLhi 4).trans_eq (by norm_num)
  have hdouble : |(zonalDifference^[2]) a l| ≤ 3000000 * B * h ^ 4 := by
    calc
      _ ≤ |(zonalDifference^[2]) a l - P| + |P| := by
        have ht := abs_add_le ((zonalDifference^[2]) a l - P) P
        rwa [sub_add_cancel] at ht
      _ ≤ (4 * 2401 * B * h ^ 4) * 289 + ((8 * h ^ 4) * B + (270 * h ^ 4) * B) :=
        add_le_add (hrem'.trans (mul_le_mul_of_nonneg_left hweight (by positivity))) hP
      _ ≤ _ := by nlinarith only [mul_nonneg hB₀ (pow_nonneg hh.le 4)]
  calc
    _ ≤ 3000000 * B * h ^ 4 := hdouble
    _ ≤ 3000000 * B * (81 / (L : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring

/-- Sampling a compactly supported smooth symbol gives both the pointwise
kernel estimate and its first tangential derivative estimate. -/
theorem compact_zonal_symbol_kernel_bounds {m : ℝ → ℝ} (hm : ContDiff ℝ 4 m)
    (hzero : ∀ x ≥ 2, m x = 0) {B : ℝ}
    (hB : ∀ x ≥ 0, |m x| ≤ B ∧ |deriv (deriv m) x| ≤ B ∧
      |deriv (deriv (deriv m)) x| ≤ B ∧ |deriv (deriv (deriv (deriv m))) x| ≤ B)
    {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) {L : ℕ}
    (hLlo : 2 ≤ (L : ℝ) * h) (hLhi : (L : ℝ) * h ≤ 3) {x : ℝ} (hx : |x| ≤ 1) :
    let a := fun l => m (zonalEigen h l)
    |zonalSum L a x| ≤
      252 * (L : ℝ) ^ 2 * (243000000 * B) / (1 + (L : ℝ) ^ 2 * (1 - x)) ^ 2 ∧
    Real.sqrt (1 - x ^ 2) * |deriv (zonalSum L a) x| ≤
      252 * (L : ℝ) ^ 3 * (243000000 * B) / (1 + (L : ℝ) ^ 2 * (1 - x)) ^ 2 := by
  have hL : 1 ≤ L := by
    by_contra! hn
    have h := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hn)
    norm_num [h] at hLlo
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  obtain ⟨hsupport, hvalue, hdiff⟩ := compact_zonal_symbol_bounds hm hzero hB hh hh₂ hLlo hLhi
  exact compact_zonal_kernel_bounds hL
    (fun l => (hvalue l).trans (le_mul_of_one_le_left hB₀ (by norm_num))) hsupport hdiff hx

end NLW
