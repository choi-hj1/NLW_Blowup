module

public import NLW.Radial.Coordinates
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Derivatives of the truncated radial expansion -/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- Evaluate the Taylor polynomial through degree `n` in the scaled radial coordinate. -/
@[expose] noncomputable def radialTaylorValue (c : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), c i * t ^ i

private theorem hasDerivAt_radial_scale (α L ξ : ℝ) :
    HasDerivAt (fun x => L * radialKappa α L x) (-2 * (L * radialKappa α L ξ)) ξ := by
  convert (hasDerivAt_radial_kappa α L ξ).const_mul L using 1
  ring

private theorem hasDerivAt_radial_monomial (a α L ξ : ℝ) (i : ℕ) :
    HasDerivAt (fun x => a * (L * radialKappa α L x) ^ i)
      ((a * (-2 * (i : ℝ))) * (L * radialKappa α L ξ) ^ i) ξ := by
  cases i with
  | zero => simpa using hasDerivAt_const ξ a
  | succ i =>
    convert ((hasDerivAt_radial_scale α L ξ).fun_pow (i + 1)).const_mul a using 1
    simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    ring

private theorem iteratedDeriv_radial_monomial (a α L ξ : ℝ) (i m : ℕ) :
    iteratedDeriv m (fun x => a * (L * radialKappa α L x) ^ i) ξ =
      a * (-2 * (i : ℝ)) ^ m * (L * radialKappa α L ξ) ^ i := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', show deriv (fun x => a * (L * radialKappa α L x) ^ i) =
      fun x => (a * (-2 * (i : ℝ))) * (L * radialKappa α L x) ^ i from
        funext fun x => (hasDerivAt_radial_monomial a α L x i).deriv, ih, pow_succ]
    ring

/-- Each derivative in the physical radius multiplies a degree-`i` monomial by `-2i`. -/
theorem iteratedDeriv_radialTaylorValue (c : ℕ → ℝ) (n m : ℕ) (α L ξ : ℝ) :
    iteratedDeriv m (fun x => radialTaylorValue c n (L * radialKappa α L x)) ξ =
      ∑ i ∈ Finset.range (n + 1), c i * (-2 * (i : ℝ)) ^ m * (L * radialKappa α L ξ) ^ i := by
  have hκ : ContDiff ℝ (m : ℕ∞ω) (radialKappa α L) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div_const (α * L)
  unfold radialTaylorValue
  rw [iteratedDeriv_fun_sum (fun i _ =>
    (contDiff_const.mul ((contDiff_const.mul hκ).pow i)).contDiffAt)]
  simp only [iteratedDeriv_radial_monomial]

/-- The absolute value of any fixed derivative of a truncated expansion is
uniformly bounded when the scaled radial coordinate belongs to `[0,1]`. -/
theorem abs_iteratedDeriv_radialTaylorValue_le (c : ℕ → ℝ) (n m : ℕ) {α L ξ : ℝ}
    (hτ : L * radialKappa α L ξ ∈ Set.Icc 0 1) :
    |iteratedDeriv m (fun x => radialTaylorValue c n (L * radialKappa α L x)) ξ| ≤
      ∑ i ∈ Finset.range (n + 1), |c i * (-2 * (i : ℝ)) ^ m| := by
  rw [iteratedDeriv_radialTaylorValue]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hτ.1 i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hτ.1 hτ.2)

/-- The difference of the degree-`n` and degree-`j` truncations has a factor
of degree at least `j+1` after any fixed number of radial derivatives. -/
theorem abs_iteratedDeriv_radialTaylorValue_sub_le (c : ℕ → ℝ) {n j : ℕ} (m : ℕ)
    {α L ξ : ℝ} (hjn : j ≤ n) (hτ : L * radialKappa α L ξ ∈ Set.Icc 0 1) :
    |iteratedDeriv m (fun x => radialTaylorValue c n (L * radialKappa α L x)) ξ -
      iteratedDeriv m (fun x => radialTaylorValue c j (L * radialKappa α L x)) ξ| ≤
      (∑ i ∈ Finset.range (n + 1), |c i * (-2 * (i : ℝ)) ^ m|) *
        (L * radialKappa α L ξ) ^ (j + 1) := by
  rw [iteratedDeriv_radialTaylorValue, iteratedDeriv_radialTaylorValue,
    ← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hjn)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.Ico (j + 1) (n + 1),
        |c i * (-2 * (i : ℝ)) ^ m| * (L * radialKappa α L ξ) ^ (j + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (pow_nonneg hτ.1 i)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hτ.1 hτ.2 (Finset.mem_Ico.mp hi).1) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hτ.1 _)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun _ _ _ => abs_nonneg _)

end NLW
