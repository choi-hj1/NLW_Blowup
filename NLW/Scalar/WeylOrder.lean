module

public import NLW.Scalar.ShiftWeight
public import NLW.Scalar.WeylShift
public import NLW.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Frequency order of the quadratic Weyl shift remainder -/

public section

namespace NLW

private theorem one_le_two_mul_japaneseBracket (z : Space) :
    1 ≤ 2 * japaneseBracket z := by
  linarith only [one_le_japaneseBracket z]

/-- Peetre's comparison at any point on a real segment with parameter of absolute value
at most one. The weight can have any real order. -/
theorem japaneseBracket_add_smul_rpow_le (ξ z : Space) {s : ℝ} (hs : |s| ≤ 1) (r : ℝ) :
    japaneseBracket (ξ + s • z) ^ r ≤ (2 * japaneseBracket z) ^ |r| * japaneseBracket ξ ^ r := by
  have hsNorm : ‖s • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg z) hs
  have hsBracket : japaneseBracket (s • z) ≤ japaneseBracket z := by
    unfold japaneseBracket
    exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hsNorm 2) 1)
  have hshift : 2 * japaneseBracket (s • z) ≤ 2 * japaneseBracket z :=
    mul_le_mul_of_nonneg_left hsBracket (by norm_num)
  have hforward : japaneseBracket (ξ + s • z) ≤ (2 * japaneseBracket z) * japaneseBracket ξ :=
    (japaneseBracket_add_le_mul ξ (s • z)).trans
      (mul_le_mul_of_nonneg_right hshift (japaneseBracket_pos ξ).le)
  have hreverse : japaneseBracket ξ ≤ (2 * japaneseBracket z) * japaneseBracket (ξ + s • z) := by
    have h := japaneseBracket_add_le_mul (ξ + s • z) (-(s • z))
    rw [add_neg_cancel_right, japaneseBracket_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hshift (japaneseBracket_pos _).le)
  have hz : 0 < 2 * japaneseBracket z := mul_pos (by norm_num) (japaneseBracket_pos z)
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr, ← Real.mul_rpow hz.le (japaneseBracket_pos ξ).le]
    exact Real.rpow_le_rpow (japaneseBracket_pos _).le hforward hr
  · have hr' := le_of_not_ge hr
    have h : japaneseBracket ξ / (2 * japaneseBracket z) ≤ japaneseBracket (ξ + s • z) :=
      (div_le_iff₀ hz).2 (by simpa only [mul_comm] using hreverse)
    calc
      _ ≤ (japaneseBracket ξ / (2 * japaneseBracket z)) ^ r :=
        Real.rpow_le_rpow_of_nonpos (div_pos (japaneseBracket_pos ξ) hz) h hr'
      _ = _ := by
        rw [Real.div_rpow (japaneseBracket_pos ξ).le hz.le r, abs_of_nonpos hr',
          Real.rpow_neg hz.le, div_eq_mul_inv, mul_comm]

private theorem nonneg_symbol_bound_coefficient {ξ : Space} {C r a : ℝ}
    (h : a ≤ C * japaneseBracket ξ ^ r) (ha : 0 ≤ a) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left (ha.trans h) (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) r)

private theorem symbol_bound_on_weyl_segment_le
    {g : Space → ℝ} {C r : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x, g x ≤ C * japaneseBracket x ^ r)
    (ξ z : Space) {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g (ξ + t • (s • z)) ≤ C * (2 * japaneseBracket z) ^ |r| * japaneseBracket ξ ^ r := by
  have hts : |t * s| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right ht.1 hs).trans ht.2
  rw [smul_smul, mul_assoc]
  exact (hg _).trans (mul_le_mul_of_nonneg_left (japaneseBracket_add_smul_rpow_le ξ z hts r) hC)

/-- Global symbol estimates of orders `j` and `k` through two Fréchet derivatives give a
pointwise quadratic Weyl remainder of order `j + k - 2`. Each Taylor term records the
translation loss from the derivatives it uses and the corresponding shift norms. -/
theorem norm_weyl_shift_remainder_le_order
    {q f : Space → ℂ} (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 f)
    {j k Q₀ Q₁ Q₂ F₀ F₁ F₂ : ℝ}
    (hq₀ : ∀ x, ‖q x‖ ≤ Q₀ * japaneseBracket x ^ j)
    (hq₁ : ∀ x, ‖fderiv ℝ q x‖ ≤ Q₁ * japaneseBracket x ^ (j - 1))
    (hq₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ Q₂ * japaneseBracket x ^ (j - 2))
    (hf₀ : ∀ x, ‖f x‖ ≤ F₀ * japaneseBracket x ^ k)
    (hf₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ F₁ * japaneseBracket x ^ (k - 1))
    (hf₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ F₂ * japaneseBracket x ^ (k - 2))
    (ξ z z' : Space) :
    ‖q (ξ + (1 / 2 : ℝ) • z') * f (ξ + (-(1 / 2 : ℝ)) • z) -
        q ξ * f ξ - weylShiftCorrection q f ξ z z'‖ ≤
      (Q₂ * F₀ * (‖z'‖ ^ 2 * (2 * japaneseBracket z') ^ |j - 2|) / 8 +
        Q₀ * F₂ * (‖z‖ ^ 2 * (2 * japaneseBracket z) ^ |k - 2|) / 8 +
        Q₁ * F₁ * ((‖z'‖ * (2 * japaneseBracket z') ^ |j - 1|) *
          (‖z‖ * (2 * japaneseBracket z) ^ |k - 1|)) / 4) *
        japaneseBracket ξ ^ (j + k - 2) := by
  have hQ₁ := nonneg_symbol_bound_coefficient (hq₁ ξ) (norm_nonneg _)
  have hQ₂ := nonneg_symbol_bound_coefficient (hq₂ ξ) (fderiv ℝ (fderiv ℝ q) ξ).opNorm_nonneg
  have hF₁ := nonneg_symbol_bound_coefficient (hf₁ ξ) (norm_nonneg _)
  have hF₂ := nonneg_symbol_bound_coefficient (hf₂ ξ) (fderiv ℝ (fderiv ℝ f) ξ).opNorm_nonneg
  have hfreq (a b : ℝ) :
      japaneseBracket ξ ^ a * japaneseBracket ξ ^ b = japaneseBracket ξ ^ (a + b) :=
    (Real.rpow_add (japaneseBracket_pos ξ) a b).symm
  calc
    _ ≤ ((Q₂ * (2 * japaneseBracket z') ^ |j - 2| * japaneseBracket ξ ^ (j - 2)) *
          ‖z'‖ ^ 2 * ‖f ξ‖ +
          ‖q ξ‖ * (F₂ * (2 * japaneseBracket z) ^ |k - 2| * japaneseBracket ξ ^ (k - 2)) *
            ‖z‖ ^ 2) / 8 +
        (Q₁ * (2 * japaneseBracket z') ^ |j - 1| * japaneseBracket ξ ^ (j - 1)) *
          (F₁ * (2 * japaneseBracket z) ^ |k - 1| * japaneseBracket ξ ^ (k - 1)) *
          ‖z'‖ * ‖z‖ / 4 :=
      norm_weyl_shift_remainder_le hq hf ξ z z'
        (symbol_bound_on_weyl_segment_le hQ₁ hq₁ ξ z' (by norm_num))
        (symbol_bound_on_weyl_segment_le hQ₂ hq₂ ξ z' (by norm_num))
        (symbol_bound_on_weyl_segment_le hF₁ hf₁ ξ z (by norm_num))
        (symbol_bound_on_weyl_segment_le hF₂ hf₂ ξ z (by norm_num))
    _ ≤ ((Q₂ * (2 * japaneseBracket z') ^ |j - 2| * japaneseBracket ξ ^ (j - 2)) *
          ‖z'‖ ^ 2 * (F₀ * japaneseBracket ξ ^ k) +
          (Q₀ * japaneseBracket ξ ^ j) *
            (F₂ * (2 * japaneseBracket z) ^ |k - 2| * japaneseBracket ξ ^ (k - 2)) *
            ‖z‖ ^ 2) / 8 +
        (Q₁ * (2 * japaneseBracket z') ^ |j - 1| * japaneseBracket ξ ^ (j - 1)) *
          (F₁ * (2 * japaneseBracket z) ^ |k - 1| * japaneseBracket ξ ^ (k - 1)) *
          ‖z'‖ * ‖z‖ / 4 := by
      have hξ : 0 ≤ japaneseBracket ξ := (japaneseBracket_pos ξ).le
      have hz : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
      have hz' : 0 ≤ japaneseBracket z' := (japaneseBracket_pos z').le
      gcongr
      · exact hf₀ ξ
      · exact hq₀ ξ
    _ = (Q₂ * F₀ * (‖z'‖ ^ 2 * (2 * japaneseBracket z') ^ |j - 2|) / 8) *
          (japaneseBracket ξ ^ (j - 2) * japaneseBracket ξ ^ k) +
        (Q₀ * F₂ * (‖z‖ ^ 2 * (2 * japaneseBracket z) ^ |k - 2|) / 8) *
          (japaneseBracket ξ ^ j * japaneseBracket ξ ^ (k - 2)) +
        (Q₁ * F₁ * ((‖z'‖ * (2 * japaneseBracket z') ^ |j - 1|) *
          (‖z‖ * (2 * japaneseBracket z) ^ |k - 1|)) / 4) *
          (japaneseBracket ξ ^ (j - 1) * japaneseBracket ξ ^ (k - 1)) := by ring
    _ = _ := by
      rw [hfreq, hfreq, hfreq, show j - 2 + k = j + k - 2 by ring,
        show j + (k - 2) = j + k - 2 by ring, show j - 1 + (k - 1) = j + k - 2 by ring]
      ring

private theorem shift_factor_le_pow_six (z : Space) {r : ℝ} (hr : |r| ≤ 4)
    {d : ℕ} (hd : d ≤ 2) :
    ‖z‖ ^ d * (2 * japaneseBracket z) ^ |r| ≤ (2 * japaneseBracket z) ^ (6 : ℕ) := by
  have hz := one_le_two_mul_japaneseBracket z
  have hnorm : ‖z‖ ≤ 2 * japaneseBracket z :=
    (norm_le_japaneseBracket z).trans
      (le_mul_of_one_le_left (japaneseBracket_pos z).le (by norm_num))
  have hrpow := Real.rpow_le_rpow_of_exponent_le hz hr
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrpow
  calc
    _ ≤ (2 * japaneseBracket z) ^ d * (2 * japaneseBracket z) ^ (4 : ℕ) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hnorm d) hrpow
        (Real.rpow_nonneg (zero_le_one.trans hz) _) (pow_nonneg (zero_le_one.trans hz) _)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hz (Nat.add_le_add_right hd 4)

/-- For symbol orders between `-2` and `3`, degree six in each shift suffices uniformly
for the pointwise quadratic Weyl remainder. The midpoint weight still has order
`j + k - 2`. -/
theorem norm_weyl_shift_remainder_le_order_of_mem_Icc
    {q f : Space → ℂ} (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 2 f)
    {j k Q₀ Q₁ Q₂ F₀ F₁ F₂ : ℝ} (hj : j ∈ Set.Icc (-2 : ℝ) 3) (hk : k ∈ Set.Icc (-2 : ℝ) 3)
    (hq₀ : ∀ x, ‖q x‖ ≤ Q₀ * japaneseBracket x ^ j)
    (hq₁ : ∀ x, ‖fderiv ℝ q x‖ ≤ Q₁ * japaneseBracket x ^ (j - 1))
    (hq₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ q) x‖ ≤ Q₂ * japaneseBracket x ^ (j - 2))
    (hf₀ : ∀ x, ‖f x‖ ≤ F₀ * japaneseBracket x ^ k)
    (hf₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ F₁ * japaneseBracket x ^ (k - 1))
    (hf₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ F₂ * japaneseBracket x ^ (k - 2))
    (ξ z z' : Space) :
    ‖q (ξ + (1 / 2 : ℝ) • z') * f (ξ + (-(1 / 2 : ℝ)) • z) -
        q ξ * f ξ - weylShiftCorrection q f ξ z z'‖ ≤
      ((Q₂ * F₀ + Q₀ * F₂) / 8 + Q₁ * F₁ / 4) *
        ((2 * japaneseBracket z') ^ (6 : ℕ) * (2 * japaneseBracket z) ^ (6 : ℕ)) *
        japaneseBracket ξ ^ (j + k - 2) := by
  have hQ₀ := nonneg_symbol_bound_coefficient (hq₀ ξ) (norm_nonneg _)
  have hQ₁ := nonneg_symbol_bound_coefficient (hq₁ ξ) (norm_nonneg _)
  have hQ₂ := nonneg_symbol_bound_coefficient (hq₂ ξ) (fderiv ℝ (fderiv ℝ q) ξ).opNorm_nonneg
  have hF₀ := nonneg_symbol_bound_coefficient (hf₀ ξ) (norm_nonneg _)
  have hF₁ := nonneg_symbol_bound_coefficient (hf₁ ξ) (norm_nonneg _)
  have hF₂ := nonneg_symbol_bound_coefficient (hf₂ ξ) (fderiv ℝ (fderiv ℝ f) ξ).opNorm_nonneg
  let A := (2 * japaneseBracket z') ^ (6 : ℕ)
  let B := (2 * japaneseBracket z) ^ (6 : ℕ)
  have hA : 1 ≤ A := one_le_pow₀ (one_le_two_mul_japaneseBracket z')
  have hB : 1 ≤ B := one_le_pow₀ (one_le_two_mul_japaneseBracket z)
  have hqPure : ‖z'‖ ^ 2 * (2 * japaneseBracket z') ^ |j - 2| ≤ A * B := by
    refine (shift_factor_le_pow_six z' ?_ (d := 2) le_rfl).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) hB)
    exact abs_le.mpr ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  have hfPure : ‖z‖ ^ 2 * (2 * japaneseBracket z) ^ |k - 2| ≤ A * B := by
    refine (shift_factor_le_pow_six z ?_ (d := 2) le_rfl).trans
      (le_mul_of_one_le_left (zero_le_one.trans hB) hA)
    exact abs_le.mpr ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hqMixed : ‖z'‖ * (2 * japaneseBracket z') ^ |j - 1| ≤ A := by
    rw [← pow_one ‖z'‖]
    exact shift_factor_le_pow_six z'
      (abs_le.mpr ⟨by linarith only [hj.1], by linarith only [hj.2]⟩) (by decide)
  have hfMixed : ‖z‖ * (2 * japaneseBracket z) ^ |k - 1| ≤ B := by
    rw [← pow_one ‖z‖]
    exact shift_factor_le_pow_six z
      (abs_le.mpr ⟨by linarith only [hk.1], by linarith only [hk.2]⟩) (by decide)
  refine (norm_weyl_shift_remainder_le_order hq hf hq₀ hq₁ hq₂ hf₀ hf₁ hf₂ ξ z z').trans ?_
  calc
    _ ≤ (Q₂ * F₀ * (A * B) / 8 + Q₀ * F₂ * (A * B) / 8 +
        Q₁ * F₁ * (A * B) / 4) * japaneseBracket ξ ^ (j + k - 2) := by
      have hξ : 0 ≤ japaneseBracket ξ := (japaneseBracket_pos ξ).le
      have hz : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
      gcongr
    _ = _ := by
      change _ = ((Q₂ * F₀ + Q₀ * F₂) / 8 + Q₁ * F₁ / 4) *
        (A * B) * japaneseBracket ξ ^ (j + k - 2)
      ring

end NLW
