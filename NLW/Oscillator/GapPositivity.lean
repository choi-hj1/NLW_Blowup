module

public import NLW.Oscillator.GapForm
public import NLW.Oscillator.GapMatrixBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Positivity and norm bounds near a gap center

Entrywise proximity to a signed gap center gives coercivity of the change of
the signed swap form, an absolute trace above two, and two-sided length control.
-/

public section

open scoped Matrix

namespace NLW

private theorem gap_form_isHermitian (σ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (gapForm σ M).IsHermitian := by
  have hswap : (signedSwap σ).IsHermitian := by
    apply Matrix.IsHermitian.ext
    simp only [Fin.forall_fin_two, star_trivial, signedSwap, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, and_self]
  unfold gapForm
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isHermitian_conjTranspose_mul_mul M hswap).sub hswap

private theorem sq_sum_pos_of_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < x 0 ^ 2 + x 1 ^ 2 := by
  by_cases h₀ : x 0 = 0
  · have h₁ : x 1 ≠ 0 := by
      intro h₁
      apply hx
      funext i
      exact (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩ : ∀ j : Fin 2, x j = 0) i
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₁)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₀) (sq_nonneg _)

/-- Within `h / 8` entrywise of the signed gap center, a determinant-one transfer
has a positive definite gap form with lower bound `h / 2`, absolute trace greater
than two, and squared Euclidean norm bounds with constants `1 / 4` and `4`. -/
theorem gap_matrix_bounds_of_center {M : Matrix (Fin 2) (Fin 2) ℝ} {σ τ h : ℝ}
    (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (hh : 0 < h) (hsmall : h ≤ 1 / 10)
    (hdet : M.det = 1)
    (hdiag : ∀ i, |M i i - τ * Real.sqrt (1 + h ^ 2)| ≤ h / 8)
    (hoff : ∀ i j, i ≠ j → |M i j - τ * σ * h| ≤ h / 8) :
    (gapForm σ M).PosDef ∧ 2 < |M.trace| ∧
      ∀ x : Fin 2 → ℝ,
        h / 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ (gapForm σ M *ᵥ x) ∧
          (x 0 ^ 2 + x 1 ^ 2) / 4 ≤ (M *ᵥ x) 0 ^ 2 + (M *ᵥ x) 1 ^ 2 ∧
          (M *ᵥ x) 0 ^ 2 + (M *ᵥ x) 1 ^ 2 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2) := by
  obtain ⟨hdiag', hoff'⟩ := gap_matrix_entry_bounds_of_center hτ hh.le hsmall hdiag hoff
  have hlower := gap_form_lower_bound hσ hτ hh hsmall hdet (hdiag' 0) (hdiag' 1)
    (hoff' 0 1 (by decide)) (hoff' 1 0 (by decide))
  have hpos : (gapForm σ M).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (gap_form_isHermitian σ M) fun x hx => ?_
    rw [star_trivial]
    exact (mul_pos (div_pos hh (by norm_num)) (sq_sum_pos_of_ne_zero hx)).trans_le (hlower x)
  have habsσ : |σ| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).mp
    rw [sq_abs, hσ, one_pow]
  obtain ⟨hdiag'', hoff''⟩ :=
    gap_matrix_fixed_entry_bounds hτ habsσ.le hh.le hsmall hdiag' hoff'
  exact ⟨hpos, two_lt_abs_trace_of_gap_form_posDef hσ hdet hpos,
    fun x => ⟨hlower x, gap_matrix_sq_norm_bounds hτ hdiag'' hoff'' x⟩⟩

/-- A centered entrywise Lipschitz estimate with constant `L` on the closed radius
`r` neighborhood gives the gap bounds on the closed radius `c₀ * h` neighborhood.
The positive constant `c₀` depends only on `r` and `L`. -/
theorem gap_matrix_bounds_on_frequency_neighborhood
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {k₀ r L σ τ h : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    (hh : 0 < h) (hsmall : h ≤ 1 / 10)
    (hdet : ∀ k, |k - k₀| ≤ r → (M k).det = 1)
    (hdiag : ∀ i, M k₀ i i = τ * Real.sqrt (1 + h ^ 2))
    (hoff : ∀ i j, i ≠ j → M k₀ i j = τ * σ * h)
    (hLip : ∀ k, |k - k₀| ≤ r → ∀ i j, |M k i j - M k₀ i j| ≤ L * |k - k₀|) :
    let c₀ := min (10 * r) ((1 / 8) / (L + 1))
    0 < c₀ ∧ ∀ k, |k - k₀| ≤ c₀ * h →
      (gapForm σ (M k)).PosDef ∧ 2 < |(M k).trace| ∧
        ∀ x : Fin 2 → ℝ,
          h / 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ (gapForm σ (M k) *ᵥ x) ∧
            (x 0 ^ 2 + x 1 ^ 2) / 4 ≤ (M k *ᵥ x) 0 ^ 2 + (M k *ᵥ x) 1 ^ 2 ∧
            (M k *ᵥ x) 0 ^ 2 + (M k *ᵥ x) 1 ^ 2 ≤ 4 * (x 0 ^ 2 + x 1 ^ 2) := by
  intro c₀
  have hL' : 0 < L + 1 := add_pos_of_nonneg_of_pos hL zero_lt_one
  have hr' : 0 < 10 * r := mul_pos (by norm_num) hr
  have hc₀ : 0 < c₀ := lt_min hr' (div_pos (by norm_num) hL')
  refine ⟨hc₀, fun k hk => ?_⟩
  have hkr : |k - k₀| ≤ r := calc
    |k - k₀| ≤ c₀ * h := hk
    _ ≤ (10 * r) * h := mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le
    _ ≤ (10 * r) * (1 / 10) := mul_le_mul_of_nonneg_left hsmall hr'.le
    _ = r := by ring
  have hLc₀ : L * c₀ ≤ 1 / 8 := calc
    L * c₀ ≤ (L + 1) * c₀ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc₀.le
    _ ≤ 1 / 8 := by
      rw [mul_comm]
      exact (le_div_iff₀ hL').mp (min_le_right _ _)
  have hentry (i j : Fin 2) : |M k i j - M k₀ i j| ≤ h / 8 := calc
    |M k i j - M k₀ i j| ≤ L * |k - k₀| := hLip k hkr i j
    _ ≤ L * (c₀ * h) := mul_le_mul_of_nonneg_left hk hL
    _ = (L * c₀) * h := (mul_assoc _ _ _).symm
    _ ≤ (1 / 8) * h := mul_le_mul_of_nonneg_right hLc₀ hh.le
    _ = h / 8 := by ring
  refine gap_matrix_bounds_of_center hσ hτ hh hsmall (hdet k hkr) ?_ ?_
  · intro i
    rw [← hdiag i]
    exact hentry i i
  · intro i j hij
    rw [← hoff i j hij]
    exact hentry i j

end NLW
