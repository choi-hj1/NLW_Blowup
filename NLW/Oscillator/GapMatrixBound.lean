module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Entry and squared Euclidean norm bounds for gap transfer matrices -/

public section

namespace NLW

private theorem abs_eq_one_of_sq_eq_one {a : ℝ} (ha : a ^ 2 = 1) : |a| = 1 := by
  apply (sq_eq_sq₀ (abs_nonneg a) zero_le_one).mp
  rw [sq_abs, ha, one_pow]

private theorem sq_linear_combination_le {a b u v A B : ℝ}
    (ha : a ^ 2 ≤ A) (hb : b ^ 2 ≤ B) :
    (a * u + b * v) ^ 2 ≤ (A + B) * (u ^ 2 + v ^ 2) := by
  calc
    (a * u + b * v) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
      nlinarith only [sq_nonneg (a * v - b * u)]
    _ ≤ (A + B) * (u ^ 2 + v ^ 2) :=
      mul_le_mul_of_nonneg_right (add_le_add ha hb) (add_nonneg (sq_nonneg u) (sq_nonneg v))

/-- Diagonal errors at most `1/10` from `τ` and off-diagonal magnitudes at most `1/5`
give squared Euclidean norm bounds with constants `1/4` and `4`. -/
theorem gap_matrix_sq_norm_bounds {M : Matrix (Fin 2) (Fin 2) ℝ} {τ : ℝ}
    (hτ : τ ^ 2 = 1) (hdiag : ∀ i, |M i i - τ| ≤ 1 / 10)
    (hoff : ∀ i j, i ≠ j → |M i j| ≤ 1 / 5) (x : Fin 2 → ℝ) :
    (x 0 ^ 2 + x 1 ^ 2) / 4 ≤ (M.mulVec x) 0 ^ 2 + (M.mulVec x) 1 ^ 2 ∧
      (M.mulVec x) 0 ^ 2 + (M.mulVec x) 1 ^ 2 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2) := by
  have hdiagSq (i : Fin 2) : (M i i - τ) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by norm_num : 0 ≤ (1 / 10 : ℝ))] using hdiag i)
  have hoffSq (i j : Fin 2) (hij : i ≠ j) : M i j ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by norm_num : 0 ≤ (1 / 5 : ℝ))] using hoff i j hij)
  have hrow₀ : ((M.mulVec x) 0 - τ * x 0) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) / 20 := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    have h := sq_linear_combination_le (u := x 0) (v := x 1) (hdiagSq 0)
      (hoffSq 0 1 (by decide))
    convert h using 1 <;> ring
  have hrow₁ : ((M.mulVec x) 1 - τ * x 1) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) / 20 := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    have h := sq_linear_combination_le (u := x 0) (v := x 1) (hoffSq 1 0 (by decide))
      (hdiagSq 1)
    convert h using 1 <;> ring
  have hτx (i : Fin 2) : (τ * x i) ^ 2 = x i ^ 2 := by rw [mul_pow, hτ, one_mul]
  have hlower (i : Fin 2) :
      x i ^ 2 ≤ 2 * ((M.mulVec x) i ^ 2 + ((M.mulVec x) i - τ * x i) ^ 2) := by
    rw [← hτx i]
    nlinarith only [sq_nonneg (2 * (M.mulVec x) i - τ * x i)]
  have hupper (i : Fin 2) :
      (M.mulVec x) i ^ 2 ≤ 2 * (x i ^ 2 + ((M.mulVec x) i - τ * x i) ^ 2) := by
    rw [← hτx i]
    nlinarith only [sq_nonneg ((M.mulVec x) i - 2 * (τ * x i))]
  have hx := add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))
  exact ⟨by linarith only [hlower 0, hlower 1, hrow₀, hrow₁, hx],
    by linarith only [hupper 0, hupper 1, hrow₀, hrow₁, hx]⟩

/-- An entrywise deviation of at most `h/8` from the gap center gives the diagonal
error bound `h/4` relative to `τ` and the off-diagonal error bound `h/4` relative to `τσh`. -/
theorem gap_matrix_entry_bounds_of_center {M : Matrix (Fin 2) (Fin 2) ℝ} {τ σ h : ℝ}
    (hτ : τ ^ 2 = 1) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 10)
    (hdiag : ∀ i, |M i i - τ * Real.sqrt (1 + h ^ 2)| ≤ h / 8)
    (hoff : ∀ i j, i ≠ j → |M i j - τ * σ * h| ≤ h / 8) :
    (∀ i, |M i i - τ| ≤ h / 4) ∧ (∀ i j, i ≠ j → |M i j - τ * σ * h| ≤ h / 4) := by
  have habsτ := abs_eq_one_of_sq_eq_one hτ
  have hsqrt₁ : 1 ≤ Real.sqrt (1 + h ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg h))
  have hsqrt₂ : Real.sqrt (1 + h ^ 2) ≤ 1 + h / 8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith only [hh], ?_⟩
    nlinarith only [mul_nonneg hh (sub_nonneg.mpr hsmall), hh]
  have hshift : |τ * Real.sqrt (1 + h ^ 2) - τ| ≤ h / 8 := by
    rw [← mul_sub_one, abs_mul, habsτ, one_mul, abs_of_nonneg (sub_nonneg.mpr hsqrt₁)]
    exact sub_le_iff_le_add'.mpr hsqrt₂
  constructor
  · intro i
    exact (abs_sub_le (M i i) (τ * Real.sqrt (1 + h ^ 2)) τ).trans
      (by linarith only [hdiag i, hshift])
  · intro i j hij
    exact (hoff i j hij).trans (by linarith only [hh])

/-- The `h/4` error bounds imply the fixed entry bounds used for squared Euclidean norms. -/
theorem gap_matrix_fixed_entry_bounds {M : Matrix (Fin 2) (Fin 2) ℝ} {τ σ h : ℝ}
    (hτ : τ ^ 2 = 1) (hσ : |σ| ≤ 1) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 10)
    (hdiag : ∀ i, |M i i - τ| ≤ h / 4)
    (hoff : ∀ i j, i ≠ j → |M i j - τ * σ * h| ≤ h / 4) :
    (∀ i, |M i i - τ| ≤ 1 / 10) ∧ (∀ i j, i ≠ j → |M i j| ≤ 1 / 5) := by
  have hcenter : |τ * σ * h| ≤ h := by
    rw [abs_mul, abs_mul, abs_eq_one_of_sq_eq_one hτ, one_mul, abs_of_nonneg hh]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hσ hh
  constructor
  · intro i
    exact (hdiag i).trans (by linarith only [hsmall])
  · intro i j hij
    calc
      |M i j| ≤ |M i j - τ * σ * h| + |τ * σ * h| := by
        simpa only [sub_zero] using abs_sub_le (M i j) (τ * σ * h) 0
      _ ≤ 1 / 5 := by linarith only [hoff i j hij, hcenter, hsmall]

/-- The squared Euclidean norm bounds hold for matrices within `h/8` entrywise of the gap center. -/
theorem gap_matrix_sq_norm_bounds_of_center {M : Matrix (Fin 2) (Fin 2) ℝ} {τ σ h : ℝ}
    (hτ : τ ^ 2 = 1) (hσ : |σ| ≤ 1) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 10)
    (hdiag : ∀ i, |M i i - τ * Real.sqrt (1 + h ^ 2)| ≤ h / 8)
    (hoff : ∀ i j, i ≠ j → |M i j - τ * σ * h| ≤ h / 8) (x : Fin 2 → ℝ) :
    (x 0 ^ 2 + x 1 ^ 2) / 4 ≤ (M.mulVec x) 0 ^ 2 + (M.mulVec x) 1 ^ 2 ∧
      (M.mulVec x) 0 ^ 2 + (M.mulVec x) 1 ^ 2 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2) := by
  obtain ⟨hd, ho⟩ := gap_matrix_entry_bounds_of_center hτ hh hsmall hdiag hoff
  obtain ⟨hd', ho'⟩ := gap_matrix_fixed_entry_bounds hτ hσ hh hsmall hd ho
  exact gap_matrix_sq_norm_bounds hτ hd' ho' x

end NLW
