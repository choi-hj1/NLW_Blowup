module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum

/-! # The scalar nonlinear remainder

Newton's binomial theorem gives the exact polynomial left after subtracting the
constant and linear terms of the conjugated power nonlinearity.
-/

public section

open scoped BigOperators

namespace NLW

/-- The constant and linear terms in the binomial expansion cancel, leaving the
sum over degrees two through `p` after multiplication by the density factor `s`. -/
theorem scaled_binomial_remainder (V q s : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    s * ((V + q / s) ^ p - V ^ p - (p : ℝ) * V ^ (p - 1) * (q / s)) =
      ∑ l ∈ Finset.Icc 2 p, ((p.choose l : ℝ) * (s / s ^ l) * V ^ (p - l)) * q ^ l := by
  have hzero : 0 < p + 1 := Nat.zero_lt_succ p
  have hone : 1 < p + 1 := by omega
  have hbinom :
      (V + q / s) ^ p - V ^ p - (p : ℝ) * V ^ (p - 1) * (q / s) =
        ∑ l ∈ Finset.Icc 2 p, (q / s) ^ l * V ^ (p - l) * (p.choose l : ℝ) := by
    rw [add_comm V (q / s), add_pow, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot hzero, Finset.sum_eq_sum_Ico_succ_bot hone,
      Finset.Ico_add_one_right_eq_Icc]
    simp only [pow_zero, pow_one, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, one_mul, mul_one]
    ring
  rw [hbinom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [div_pow]
  simp only [div_eq_mul_inv]
  ring

/-- Dividing the square root of a positive density by its `l`th power gives the
real-power density factor in the coefficient of degree `l`. -/
theorem div_pow_rpow_half {σ : ℝ} (hσ : 0 < σ) (l : ℕ) :
    σ ^ (1 / 2 : ℝ) / (σ ^ (1 / 2 : ℝ)) ^ l = σ ^ ((1 - (l : ℝ)) / 2) := by
  rw [← Real.rpow_natCast (σ ^ (1 / 2 : ℝ)) l, ← Real.rpow_mul hσ.le,
    ← Real.rpow_sub hσ]
  congr 1
  ring

/-- The pointwise nonlinear remainder in the density variable `σ`, with the coefficients of (2.15).
-/
theorem density_binomial_remainder (V q : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℕ} (hp : 2 ≤ p) :
    σ ^ (1 / 2 : ℝ) *
        ((V + q / σ ^ (1 / 2 : ℝ)) ^ p - V ^ p -
          (p : ℝ) * V ^ (p - 1) * (q / σ ^ (1 / 2 : ℝ))) =
      ∑ l ∈ Finset.Icc 2 p, ((p.choose l : ℝ) * σ ^ ((1 - (l : ℝ)) / 2) *
        V ^ (p - l)) * q ^ l := by
  rw [scaled_binomial_remainder V q (σ ^ (1 / 2 : ℝ)) hp]
  simp_rw [div_pow_rpow_half hσ]

/-- Pointwise rearrangement into the scalar equation, with `Lq` the value of
the conjugated linear operator and `E` the normalized trial residual. -/
theorem scalar_remainder_eq_iff (V q H Lq E : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p : ℕ} (hp : 2 ≤ p) :
    (Lq + (H ^ 2)⁻¹ * (σ ^ (1 / 2 : ℝ) *
          ((V + q / σ ^ (1 / 2 : ℝ)) ^ p - V ^ p -
            (p : ℝ) * V ^ (p - 1) * (q / σ ^ (1 / 2 : ℝ)))) +
        σ ^ (1 / 2 : ℝ) * (H ^ 2)⁻¹ * E = 0) ↔
      Lq = -(σ ^ (1 / 2 : ℝ) * (H ^ 2)⁻¹ * E) -
        ∑ l ∈ Finset.Icc 2 p, ((H ^ 2)⁻¹ * ((p.choose l : ℝ) *
          σ ^ ((1 - (l : ℝ)) / 2) * V ^ (p - l))) * q ^ l := by
  rw [density_binomial_remainder V q hσ hp, Finset.mul_sum,
    ← eq_neg_iff_add_eq_zero, eq_sub_iff_add_eq]
  simp_rw [mul_assoc]

end NLW
