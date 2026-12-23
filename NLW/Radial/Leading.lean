module

public import NLW.Radial.Expansion
public import NLW.Radial.Forcing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Leading quantitative inversion of the radial expansion in Section 3.2 -/

public section

namespace NLW

/-- The zeroth radial expansion is the reciprocal radius. -/
theorem radial_expansion_zero (D R : ℝ) :
    radialExpansion D 0 R = 1 / R := by
  simp only [radialExpansion, Nat.zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one,
    pow_zero, pow_one, mul_one]

/-- The first radial expansion adds the term of order two in the reciprocal radius. -/
theorem radial_expansion_one (D R : ℝ) :
    radialExpansion D 1 R = 1 / R + D / R ^ 2 := by
  rw [radialExpansion, Finset.sum_range_succ (n := 1), Finset.sum_range_one]
  norm_num

/-- Two successive reciprocal-radius estimates give the leading radius and
reciprocal deficit, with explicit constants in terms of the common error bound. -/
theorem radial_leading_bounds {κ L R A : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hR : 0 < R)
    (hκR : 1 ≤ κ * R) (hA : 0 ≤ A)
    (h₀ : |κ - 1 / R| ≤ A * L / R ^ 2)
    (h₁ : |κ - (1 / R + 2 * L / R ^ 2)| ≤ A * L ^ 2 / R ^ 3) :
    |R - (1 / κ + 2 * L)| ≤ 3 * A * L ^ 2 * κ ∧
      |(κ - 1 / R) - 2 * L * κ ^ 2| ≤ 5 * A * L ^ 2 * κ ^ 3 := by
  have hInv₀ : 0 ≤ 1 / R := (one_div_pos.mpr hR).le
  have hInv : 1 / R ≤ κ := (div_le_iff₀ hR).mpr hκR
  have h₂ : 1 / R ^ 2 ≤ κ ^ 2 := by
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ hInv₀ hInv 2
  have h₃ : 1 / R ^ 3 ≤ κ ^ 3 := by
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ hInv₀ hInv 3
  have hAL : 0 ≤ A * L := mul_nonneg hA hL.le
  have hAL₂ : 0 ≤ A * L ^ 2 := mul_nonneg hA (sq_nonneg _)
  have h₀κ : |κ - 1 / R| ≤ A * L * κ ^ 2 := calc
    _ ≤ A * L / R ^ 2 := h₀
    _ = A * L * (1 / R ^ 2) := by rw [mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hAL
  constructor
  · have hscaled : |κ * R - 1 - 2 * L / R| ≤ A * L ^ 2 / R ^ 2 := by
      have heq : κ * R - 1 - 2 * L / R = R * (κ - (1 / R + 2 * L / R ^ 2)) := by
        field_simp
        ring
      rw [heq, abs_mul, abs_of_pos hR]
      calc
        _ ≤ R * (A * L ^ 2 / R ^ 3) := mul_le_mul_of_nonneg_left h₁ hR.le
        _ = _ := by field_simp
    have hsplit : R - (1 / κ + 2 * L) =
        ((κ * R - 1 - 2 * L / R) + 2 * L * (1 / R - κ)) / κ := by
      field_simp
      ring
    rw [hsplit, abs_div, abs_of_pos hκ]
    apply (div_le_iff₀ hκ).mpr
    calc
      _ ≤ |κ * R - 1 - 2 * L / R| + |2 * L * (1 / R - κ)| := abs_add_le _ _
      _ ≤ A * L ^ 2 / R ^ 2 + (2 * L) * (A * L * κ ^ 2) := by
        rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hL), abs_sub_comm (1 / R) κ]
        exact add_le_add hscaled (mul_le_mul_of_nonneg_left h₀κ (mul_pos zero_lt_two hL).le)
      _ ≤ A * L ^ 2 * κ ^ 2 + (2 * L) * (A * L * κ ^ 2) := by
        rw [← mul_one_div (A * L ^ 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left h₂ hAL₂) le_rfl
      _ = _ := by ring
  · have hsq : |κ ^ 2 - 1 / R ^ 2| ≤ (2 * κ) * (A * L * κ ^ 2) := by
      rw [show κ ^ 2 - 1 / R ^ 2 = (κ + 1 / R) * (κ - 1 / R) by
        rw [← one_pow 2, ← div_pow]
        ring,
        abs_mul, abs_of_nonneg (add_nonneg hκ.le hInv₀)]
      exact mul_le_mul (by linarith only [hInv]) h₀κ (abs_nonneg _)
        (mul_nonneg zero_le_two hκ.le)
    have hsplit : (κ - 1 / R) - 2 * L * κ ^ 2 =
        (κ - (1 / R + 2 * L / R ^ 2)) + 2 * L * (1 / R ^ 2 - κ ^ 2) := by
      ring
    rw [hsplit]
    calc
      _ ≤ |κ - (1 / R + 2 * L / R ^ 2)| + |2 * L * (1 / R ^ 2 - κ ^ 2)| := abs_add_le _ _
      _ ≤ A * L ^ 2 / R ^ 3 + (2 * L) * ((2 * κ) * (A * L * κ ^ 2)) := by
        rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hL), abs_sub_comm (1 / R ^ 2) (κ ^ 2)]
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left hsq (mul_pos zero_lt_two hL).le)
      _ ≤ A * L ^ 2 * κ ^ 3 + (2 * L) * ((2 * κ) * (A * L * κ ^ 2)) := by
        rw [← mul_one_div (A * L ^ 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left h₃ hAL₂) le_rfl
      _ = _ := by ring

/-- The zeroth and first radial expansion estimates may have different error constants. -/
theorem radial_leading_bounds_of_expansion {κ L R A₀ A₁ : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (hR : 0 < R) (hκR : 1 ≤ κ * R)
    (h₀ : |κ - radialExpansion (2 * L) 0 R| ≤ A₀ * L / R ^ 2)
    (h₁ : |κ - radialExpansion (2 * L) 1 R| ≤ A₁ * L ^ 2 / R ^ 3) :
    |R - (1 / κ + 2 * L)| ≤ 3 * max A₀ A₁ * L ^ 2 * κ ∧
      |(κ - 1 / R) - 2 * L * κ ^ 2| ≤ 5 * max A₀ A₁ * L ^ 2 * κ ^ 3 := by
  rw [radial_expansion_zero] at h₀
  rw [radial_expansion_one] at h₁
  have hA₀L : 0 ≤ A₀ * L := by
    simpa only [zero_mul] using (le_div_iff₀ (pow_pos hR 2)).mp ((abs_nonneg _).trans h₀)
  have hA₀ : 0 ≤ A₀ := nonneg_of_mul_nonneg_left hA₀L hL
  apply radial_leading_bounds hκ hL hR hκR (hA₀.trans (le_max_left _ _))
  · exact h₀.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le) (sq_nonneg _))
  · exact h₁.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (pow_nonneg hR.le _))

/-- The scaled coefficient has the same leading term as the reciprocal deficit
when the scaling correction is at most quadratic in `L * κ`. -/
theorem abs_radialP_sub_leading_le_of_expansion {α κ L R A₀ A₁ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hL : 0 < L) (hR : 0 < R) (hκR : 1 ≤ κ * R)
    (hscale : α * κ * R ≤ 1 / 2) (hαsmall : α ≤ L ^ 2 * κ ^ 2)
    (h₀ : |κ - radialExpansion (2 * L) 0 R| ≤ A₀ * L / R ^ 2)
    (h₁ : |κ - radialExpansion (2 * L) 1 R| ≤ A₁ * L ^ 2 / R ^ 3) :
    |radialP α κ R - 2 * L * κ ^ 2| ≤ (5 * max A₀ A₁ + 2) * L ^ 2 * κ ^ 3 := by
  have hlead := (radial_leading_bounds_of_expansion hκ hL hR hκR h₀ h₁).2
  have hcorr := abs_radialP_correction_le hα hκ hscale
  rw [show radialP α κ R - 2 * L * κ ^ 2 =
    (radialP α κ R - (κ - 1 / R)) + ((κ - 1 / R) - 2 * L * κ ^ 2) by ring]
  calc
    _ ≤ |radialP α κ R - (κ - 1 / R)| + |(κ - 1 / R) - 2 * L * κ ^ 2| := abs_add_le _ _
    _ ≤ 2 * α * κ + 5 * max A₀ A₁ * L ^ 2 * κ ^ 3 := add_le_add hcorr hlead
    _ ≤ 2 * (L ^ 2 * κ ^ 2) * κ + 5 * max A₀ A₁ * L ^ 2 * κ ^ 3 :=
      add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαsmall zero_le_two) hκ.le) le_rfl
    _ = _ := by ring

end NLW
