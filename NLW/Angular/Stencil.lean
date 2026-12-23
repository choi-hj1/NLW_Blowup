module

public import NLW.Angular.LegendreSum
public import NLW.Angular.ZonalDifference

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local bounds for the zonal difference stencil -/

public section

namespace NLW

/-- The zonal coefficient difference preserves addition. -/
theorem zonal_difference_add (a b : ℕ → ℝ) :
    zonalDifference (a + b) = zonalDifference a + zonalDifference b := by
  funext l
  simp only [zonalDifference, Pi.add_apply, div_eq_mul_inv]
  ring

/-- The zonal coefficient difference preserves subtraction. -/
theorem zonal_difference_sub (a b : ℕ → ℝ) :
    zonalDifference (a - b) = zonalDifference a - zonalDifference b := by
  funext l
  simp only [zonalDifference, Pi.sub_apply, div_eq_mul_inv]
  ring

/-- The zonal coefficient difference commutes with real scalar multiplication. -/
theorem zonal_difference_smul (c : ℝ) (a : ℕ → ℝ) :
    zonalDifference (c • a) = c • zonalDifference a := by
  funext l
  simp only [zonalDifference, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- A bound on the three adjacent coefficients controls one zonal difference. -/
theorem abs_zonal_difference_le {a : ℕ → ℝ} {A : ℝ} {l : ℕ}
    (ha : ∀ j, l - 1 ≤ j → j ≤ l + 1 → |a j| ≤ A) :
    |zonalDifference a l| ≤ 2 * A := by
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  have hl₁ : 0 ≤ (l : ℝ) + 1 := by positivity
  have hden : 0 < 2 * (l : ℝ) + 1 := by positivity
  have hnum : |(l : ℝ) * a (l - 1) + ((l : ℝ) + 1) * a (l + 1)| ≤
      A * (2 * (l : ℝ) + 1) := by
    calc
      _ ≤ |(l : ℝ) * a (l - 1)| + |((l : ℝ) + 1) * a (l + 1)| := abs_add_le _ _
      _ ≤ (l : ℝ) * A + ((l : ℝ) + 1) * A := by
        rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hl₁]
        exact add_le_add (mul_le_mul_of_nonneg_left (ha _ le_rfl (by omega)) hl)
          (mul_le_mul_of_nonneg_left (ha _ (by omega) le_rfl) hl₁)
      _ = _ := by ring
  have havg : |((l : ℝ) * a (l - 1) + ((l : ℝ) + 1) * a (l + 1)) /
      (2 * (l : ℝ) + 1)| ≤ A := by
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    exact hnum
  rw [zonalDifference]
  calc
    _ ≤ |a l| + |((l : ℝ) * a (l - 1) + ((l : ℝ) + 1) * a (l + 1)) /
        (2 * (l : ℝ) + 1)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a l)
        (-(((l : ℝ) * a (l - 1) + ((l : ℝ) + 1) * a (l + 1)) / (2 * (l : ℝ) + 1)))
    _ ≤ A + A := add_le_add (ha _ (by omega) (by omega)) havg
    _ = 2 * A := by ring

/-- Two zonal differences are bounded by four times the local bound on the radius-two stencil. -/
theorem abs_zonal_difference_twice_le {a : ℕ → ℝ} {A : ℝ} {l : ℕ}
    (ha : ∀ j, l - 2 ≤ j → j ≤ l + 2 → |a j| ≤ A) :
    |zonalDifference (zonalDifference a) l| ≤ 4 * A := by
  calc
    _ ≤ 2 * (2 * A) := by
      apply abs_zonal_difference_le
      intro j hj₁ hj₂
      apply abs_zonal_difference_le
      intro k hk₁ hk₂
      exact ha k (by omega) (by omega)
    _ = _ := by ring

/-- The fourth power of an eigenvalue jump on the radius-two stencil has quadratic spectral weight. -/
theorem zonal_eigen_sub_pow_four_le {h : ℝ} {l j : ℕ}
    (hh : 0 < h) (hh₂ : h ≤ 1 / 2) (hlj : l - 2 ≤ j) (hjl : j ≤ l + 2) :
    (zonalEigen h j - zonalEigen h l) ^ 4 ≤ 2401 * h ^ 4 * (1 + zonalEigen h l) ^ 2 := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  have hlj' : (l : ℝ) ≤ (j : ℝ) + 2 := by exact_mod_cast (show l ≤ j + 2 by omega)
  have hjl' : (j : ℝ) ≤ (l : ℝ) + 2 := by exact_mod_cast hjl
  have hdist : |(j : ℝ) - (l : ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hfactor : zonalEigen h j - zonalEigen h l =
      h ^ 2 * ((j : ℝ) - (l : ℝ)) * ((j : ℝ) + (l : ℝ) + 1) := by
    simp only [zonalEigen]
    ring
  have hjump : |zonalEigen h j - zonalEigen h l| ≤ h * (4 * (h * (l : ℝ)) + 3) := by
    rw [hfactor, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h),
      abs_of_nonneg (show 0 ≤ (j : ℝ) + (l : ℝ) + 1 by positivity)]
    calc
      _ ≤ (h ^ 2 * 2) * (2 * (l : ℝ) + 3) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdist (sq_nonneg h))
          (by linarith only [hjl']) (by positivity) (by positivity)
      _ = h * (4 * (h * (l : ℝ)) + 6 * h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hh₂]) hh.le
  have hweight : (4 * (h * (l : ℝ)) + 3) ^ 2 ≤ 49 * (1 + zonalEigen h l) := by
    calc
      _ ≤ 25 * (1 + (h * (l : ℝ)) ^ 2) := by
        nlinarith only [sq_nonneg (3 * (h * (l : ℝ)) - 4)]
      _ ≤ _ := by
        dsimp only [zonalEigen]
        nlinarith only [mul_nonneg (sq_nonneg h) hl, sq_nonneg (h * (l : ℝ))]
  have hsq : (zonalEigen h j - zonalEigen h l) ^ 2 ≤ 49 * h ^ 2 * (1 + zonalEigen h l) := by
    calc
      _ = |zonalEigen h j - zonalEigen h l| ^ 2 := (sq_abs _).symm
      _ ≤ (h * (4 * (h * (l : ℝ)) + 3)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hjump 2
      _ = h ^ 2 * (4 * (h * (l : ℝ)) + 3) ^ 2 := by ring
      _ ≤ h ^ 2 * (49 * (1 + zonalEigen h l)) := mul_le_mul_of_nonneg_left hweight (sq_nonneg h)
      _ = _ := by ring
  calc
    _ = ((zonalEigen h j - zonalEigen h l) ^ 2) ^ 2 := by ring
    _ ≤ (49 * h ^ 2 * (1 + zonalEigen h l)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = _ := by ring

/-- The shifted eigenvalue at the center is at most four times that at a radius-two neighbor. -/
theorem one_add_zonal_eigen_le_four_mul {h : ℝ} {l j : ℕ}
    (hh : 0 < h) (hh₂ : h ≤ 1 / 2) (hlj : l - 2 ≤ j) (_hjl : j ≤ l + 2) :
    1 + zonalEigen h l ≤ 4 * (1 + zonalEigen h j) := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  have hlj' : (l : ℝ) ≤ (j : ℝ) + 2 := by exact_mod_cast (show l ≤ j + 2 by omega)
  have hscale : h ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hh.le hh₂ 2
  have hpoly : (l : ℝ) * ((l : ℝ) + 1) ≤ 4 * ((j : ℝ) * ((j : ℝ) + 1)) + 7 := by
    calc
      _ ≤ ((j : ℝ) + 2) * ((j : ℝ) + 3) :=
        mul_le_mul hlj' (by linarith only [hlj']) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg ((j : ℝ) - 1), sq_nonneg (j : ℝ), hj]
  have hscaled := mul_le_mul_of_nonneg_left hpoly (sq_nonneg h)
  simp only [zonalEigen]
  nlinarith only [hscaled, hscale]

end NLW
