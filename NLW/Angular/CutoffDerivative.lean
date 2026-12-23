module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Derivative bounds for a spatial cutoff

The positive derivatives of a localized coefficient are controlled by its positive
derivatives and by its zeroth-order bound times the inverse cutoff radius.
-/

public section

open scoped BigOperators ContDiff

namespace NLW

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Dilating the argument of a cutoff multiplies the norm of its derivative
of order `j` by `(R⁻¹)^j`. -/
theorem norm_iteratedFDeriv_rescaled_cutoff {χ : Space → ℝ} {j : ℕ}
    (hχ : ContDiff ℝ j χ) {R : ℝ} (hR : 0 < R) (x : Space) :
    ‖iteratedFDeriv ℝ j (fun y => χ (R⁻¹ • y)) x‖ =
      (R⁻¹) ^ j * ‖iteratedFDeriv ℝ j χ (R⁻¹ • x)‖ := by
  rw [iteratedFDeriv_comp_const_smul R⁻¹ hχ, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) j)]

/-- The positive derivatives through order `N` of the localized coefficient
have a common bound. The zeroth-order bound on the coefficient is needed only
when all derivatives fall on the cutoff. -/
theorem norm_iteratedFDeriv_rescaled_cutoff_smul_le
    {χ : Space → ℝ} {a : Space → F} {N : ℕ} {K A B R : ℝ}
    (hχ : ContDiff ℝ N χ) (ha : ContDiff ℝ N a) (hR : 1 ≤ R)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hχbound : ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ K)
    (habound : ∀ j, 0 < j → j ≤ N → ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ A)
    (ha₀ : ∀ x, ‖a x‖ ≤ B) {n : ℕ} (hn : 0 < n) (hnN : n ≤ N) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => χ (R⁻¹ • y) • a y) x‖ ≤
      (2 : ℝ)^N * K * (A + R⁻¹ * B) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hRpos.le
  have hinv_le : R⁻¹ ≤ 1 := (inv_le_one₀ hRpos).2 hR
  have hscaled : ContDiff ℝ N (fun y : Space => χ (R⁻¹ • y)) :=
    hχ.comp (contDiff_id.const_smul R⁻¹)
  have hscale_bound (j : ℕ) (hj : j ≤ N) :
      ‖iteratedFDeriv ℝ j (fun y => χ (R⁻¹ • y)) x‖ ≤ (R⁻¹)^j * K := by
    rw [norm_iteratedFDeriv_rescaled_cutoff (hχ.of_le (by exact_mod_cast hj)) hRpos]
    exact mul_le_mul_of_nonneg_left (hχbound j hj _) (pow_nonneg hinv _)
  have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y => χ (R⁻¹ • y)) x‖ *
        ‖iteratedFDeriv ℝ (n - i) a x‖ :=
      norm_iteratedFDeriv_smul_le hscaled ha x (by exact_mod_cast hnN)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K * (A + R⁻¹ * B)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rcases hin.lt_or_eq with hil | rfl
      · have hcut : ‖iteratedFDeriv ℝ i (fun y => χ (R⁻¹ • y)) x‖ ≤ K :=
          (hscale_bound i (hin.trans hnN)).trans
            (mul_le_of_le_one_left hK (pow_le_one₀ hinv hinv_le))
        exact (mul_le_mul hcut (habound (n - i) (Nat.sub_pos_of_lt hil)
          ((Nat.sub_le n i).trans hnN) x) (norm_nonneg _) hK).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hinv hB)) hK)
      · rw [Nat.sub_self, norm_iteratedFDeriv_zero]
        have hcut : ‖iteratedFDeriv ℝ i (fun y => χ (R⁻¹ • y)) x‖ ≤ R⁻¹ * K :=
          (hscale_bound i hnN).trans
            (mul_le_mul_of_nonneg_right (pow_le_of_le_one hinv hinv_le hn.ne') hK)
        calc
          _ ≤ (R⁻¹ * K) * B := mul_le_mul hcut (ha₀ x) (norm_nonneg _) (mul_nonneg hinv hK)
          _ = K * (R⁻¹ * B) := by rw [mul_assoc, mul_left_comm]
          _ ≤ K * (A + R⁻¹ * B) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hK
    _ = (2 : ℝ)^n * K * (A + R⁻¹ * B) := by rw [← Finset.sum_mul, hsum, mul_assoc]
    _ ≤ (2 : ℝ)^N * K * (A + R⁻¹ * B) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnN) hK)
        (add_nonneg hA (mul_nonneg hinv hB))

/-- The real product with a rescaled cutoff has a single bound for derivative
orders one through ten, uniformly over radii at least one. -/
theorem norm_iteratedFDeriv_rescaled_cutoff_mul_le_ten
    {χ a : Space → ℝ} {K A B R : ℝ}
    (hχ : ContDiff ℝ 10 χ) (ha : ContDiff ℝ 10 a) (hR : 1 ≤ R)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hχbound : ∀ j ≤ 10, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ K)
    (habound : ∀ j, 0 < j → j ≤ 10 → ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ A)
    (ha₀ : ∀ x, ‖a x‖ ≤ B) {n : ℕ} (hn : 0 < n) (hn₁₀ : n ≤ 10) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => χ (R⁻¹ • y) * a y) x‖ ≤
      1024 * K * (A + R⁻¹ * B) := by
  simpa only [smul_eq_mul, show (2 : ℝ)^10 = 1024 by norm_num] using
    norm_iteratedFDeriv_rescaled_cutoff_smul_le (N := 10)
      hχ ha hR hK hA hB hχbound habound ha₀ hn hn₁₀ x

/-- A compactly supported cutoff gives a compactly supported localized
coefficient at every nonzero radius. -/
theorem hasCompactSupport_rescaled_cutoff_smul
    {χ : Space → ℝ} (hχ : HasCompactSupport χ) (a : Space → F)
    {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (fun x => χ (R⁻¹ • x) • a x) :=
  (hχ.comp_smul (inv_ne_zero hR)).smul_right

/-- A fixed smooth compactly supported cutoff supplies its own finite derivative
bound. Its rescaled product is smooth and compactly supported and obeys the
positive derivative budget uniformly in the radius and the coefficient. -/
theorem exists_rescaled_cutoff_mul_bound_ten
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Space → ℝ} {A B R : ℝ}, ContDiff ℝ ∞ a → 1 ≤ R → 0 ≤ A → 0 ≤ B →
        (∀ j, 0 < j → j ≤ 10 → ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ A) →
        (∀ x, ‖a x‖ ≤ B) →
        ContDiff ℝ ∞ (fun x => χ (R⁻¹ • x) * a x) ∧
        HasCompactSupport (fun x => χ (R⁻¹ • x) * a x) ∧
        ∀ n, 0 < n → n ≤ 10 → ∀ x,
          ‖iteratedFDeriv ℝ n (fun y => χ (R⁻¹ • y) * a y) x‖ ≤ C * (A + R⁻¹ * B) := by
  obtain ⟨K, hK, hχbound⟩ := hχc.exists_bound_iteratedFDeriv hχ 10
  refine ⟨1024 * K, mul_nonneg (by norm_num) hK, ?_⟩
  intro a A B R ha hR hA hB habound ha₀
  refine ⟨(hχ.comp (contDiff_id.const_smul R⁻¹)).mul ha, ?_, ?_⟩
  · exact hasCompactSupport_rescaled_cutoff_smul hχc a (zero_lt_one.trans_le hR).ne'
  · intro n hn hn₁₀ x
    exact norm_iteratedFDeriv_rescaled_cutoff_mul_le_ten
      (contDiff_infty.mp hχ 10) (contDiff_infty.mp ha 10)
      hR hK hA hB hχbound habound ha₀ hn hn₁₀ x

end NLW

end
