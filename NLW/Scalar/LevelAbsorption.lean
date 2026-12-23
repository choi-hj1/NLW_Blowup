module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Absorption of the finite level sum

The level weights have a geometric square sum. The two stage-restricted time
integrals in the level and reconstruction estimates are controlled by the
total squared slice norms, with a constant independent of the last level.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace NLW

/-- The level weight is the reciprocal of `2 ^ (j + 2)` divided by `D j`. -/
@[expose] noncomputable def levelWeight (D : ℕ → ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (j + 2) / D j

/-- Squaring the level weight and multiplying by the squared level constant
gives an exact finite geometric sum. -/
theorem sum_levelWeight_sq_mul_sq (D : ℕ → ℝ) (J : ℕ)
    (hD : ∀ j ∈ Finset.range (J + 1), D j ≠ 0) :
    (∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2 * D j ^ 2) =
      (1 / 12 : ℝ) * (1 - (1 / 4 : ℝ) ^ (J + 1)) := by
  calc
    _ = ∑ j ∈ Finset.range (J + 1), (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [levelWeight, ← mul_pow, div_mul_cancel₀ _ (hD j hj), pow_add, mul_pow, ← pow_mul]
      rw [Nat.mul_comm j 2, pow_mul]
      norm_num
      exact mul_comm _ _
    _ = _ := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      ring

/-- The unscaled square sum is bounded by the scaled geometric sum, since each
level constant is at least one. Both sums are bounded by `1 / 12`. -/
theorem sum_levelWeight_sq_bounds (D : ℕ → ℝ) (J : ℕ)
    (hD : ∀ j ∈ Finset.range (J + 1), 1 ≤ D j) :
    (∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2) ≤
        (∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2 * D j ^ 2) ∧
      (∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2 * D j ^ 2) ≤ 1 / 12 := by
  constructor
  · apply Finset.sum_le_sum
    intro j hj
    have hDsq : 1 ≤ D j ^ 2 := by
      simpa only [one_pow] using
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (hD j hj) 2)
    exact le_mul_of_one_le_right (sq_nonneg _) hDsq
  · rw [sum_levelWeight_sq_mul_sq D J (fun j hj ↦ (zero_lt_one.trans_le (hD j hj)).ne')]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ (J + 1) := pow_nonneg (by norm_num) _
    linarith only [hp]

/-- On a measurable stage set where the error coefficient is between zero and
`1 / 10000`, the restricted error integral costs at most that fraction of
the total squared slice norms. -/
theorem level_error_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {e x y : α → ℝ} (hs : MeasurableSet s) (he : Measurable e)
    (hx : Integrable (fun a ↦ x a ^ 2) μ) (hy : Integrable (fun a ↦ y a ^ 2) μ)
    (hsmall : ∀ a ∈ s, 0 ≤ e a ∧ e a ≤ 1 / 10000) :
    (∫ a in s, e a * (x a ^ 2 + y a ^ 2) ∂μ) ≤
      (1 / 10000 : ℝ) * ((∫ a, x a ^ 2 ∂μ) + (∫ a, y a ^ 2 ∂μ)) := by
  have hmajorant : Integrable (fun a ↦ (1 / 10000 : ℝ) * (x a ^ 2 + y a ^ 2)) μ :=
    (hx.add hy).const_mul _
  have hbounds : ∀ᵐ a ∂μ.restrict s,
      0 ≤ e a * (x a ^ 2 + y a ^ 2) ∧
        e a * (x a ^ 2 + y a ^ 2) ≤ (1 / 10000 : ℝ) * (x a ^ 2 + y a ^ 2) := by
    filter_upwards [ae_restrict_mem hs] with a ha
    have hsq := add_nonneg (sq_nonneg (x a)) (sq_nonneg (y a))
    exact ⟨mul_nonneg (hsmall a ha).1 hsq, mul_le_mul_of_nonneg_right (hsmall a ha).2 hsq⟩
  have hmeas : AEStronglyMeasurable (fun a ↦ e a * (x a ^ 2 + y a ^ 2)) (μ.restrict s) :=
    he.aestronglyMeasurable.mul
      ((hx.add hy).mono_measure Measure.restrict_le_self).aestronglyMeasurable
  have hrestricted := hmajorant.mono_measure (Measure.restrict_le_self (s := s))
  have herr : Integrable (fun a ↦ e a * (x a ^ 2 + y a ^ 2)) (μ.restrict s) :=
    hrestricted.mono_nonneg hmeas (hbounds.mono fun _ h ↦ h.1)
      (hbounds.mono fun _ h ↦ h.2)
  calc
    _ ≤ ∫ a in s, (1 / 10000 : ℝ) * (x a ^ 2 + y a ^ 2) ∂μ :=
      integral_mono_ae herr hrestricted (hbounds.mono fun _ h ↦ h.2)
    _ ≤ ∫ a, (1 / 10000 : ℝ) * (x a ^ 2 + y a ^ 2) ∂μ :=
      integral_mono_measure Measure.restrict_le_self (ae_of_all μ fun a ↦
        mul_nonneg (by norm_num) (add_nonneg (sq_nonneg (x a)) (sq_nonneg (y a)))) hmajorant
    _ = _ := by rw [integral_const_mul, integral_add hx hy]

/-- For any last contributing level `J`, the level estimates and reconstruction
absorb both restricted errors. The global slice norms satisfy `X ≤ Y`, which
in particular gives the bound with constant four. -/
theorem level_absorption {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (J : ℕ) {N : α → ℕ} {D B C : ℕ → ℝ} {E : ℕ → α → ℝ}
    {H x y : α → ℝ} {X Y : ℝ}
    (hN : Measurable N) (hD : ∀ j ∈ Finset.range (J + 1), 1 ≤ D j)
    (hE : Measurable (fun a ↦ E (N a) a))
    (hCH : Measurable (fun a ↦ C (N a) * H a ^ 2))
    (hx : Integrable (fun a ↦ x a ^ 2) μ) (hy : Integrable (fun a ↦ y a ^ 2) μ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXsq : (∫ a, x a ^ 2 ∂μ) = X ^ 2) (hYsq : (∫ a, y a ^ 2 ∂μ) = Y ^ 2)
    (hEsmall : ∀ a, 1 ≤ N a → 0 ≤ E (N a) a ∧ E (N a) a ≤ 1 / 10000)
    (hCHsmall : ∀ a, 1 ≤ N a → 0 ≤ C (N a) * H a ^ 2 ∧ C (N a) * H a ^ 2 ≤ 1 / 10000)
    (hlevel : ∀ j ∈ Finset.range (J + 1),
      B j ^ 2 ≤ D j ^ 2 * Y ^ 2 +
        ∫ a in {a | max j 1 ≤ N a}, E (N a) a * (x a ^ 2 + y a ^ 2) ∂μ)
    (hreconstruct : X ^ 2 ≤ 8 * (∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2 * B j ^ 2) +
      ∫ a in {a | 1 ≤ N a}, C (N a) * H a ^ 2 * (x a ^ 2 + y a ^ 2) ∂μ) :
    X ≤ Y := by
  have hlevelError (j : ℕ) :
      (∫ a in {a | max j 1 ≤ N a}, E (N a) a * (x a ^ 2 + y a ^ 2) ∂μ) ≤
        (1 / 10000 : ℝ) * (X ^ 2 + Y ^ 2) := by
    rw [← hXsq, ← hYsq]
    exact level_error_integral_le (measurableSet_le measurable_const hN) hE hx hy
      (fun a ha ↦ hEsmall a ((le_max_right j 1).trans ha))
  have hreconstructError :
      (∫ a in {a | 1 ≤ N a}, C (N a) * H a ^ 2 * (x a ^ 2 + y a ^ 2) ∂μ) ≤
        (1 / 10000 : ℝ) * (X ^ 2 + Y ^ 2) := by
    rw [← hXsq, ← hYsq]
    exact level_error_integral_le (measurableSet_le measurable_const hN) hCH hx hy hCHsmall
  obtain ⟨hweights, hscaled⟩ := sum_levelWeight_sq_bounds D J hD
  have hsum :
      (∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2 * B j ^ 2) ≤
        (1 / 12 : ℝ) * Y ^ 2 + (1 / 12 : ℝ) * ((1 / 10000 : ℝ) * (X ^ 2 + Y ^ 2)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (J + 1),
          levelWeight D j ^ 2 * (D j ^ 2 * Y ^ 2 + (1 / 10000 : ℝ) * (X ^ 2 + Y ^ 2)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left
          ((hlevel j hj).trans (add_le_add (le_refl _) (hlevelError j))) (sq_nonneg _)
      _ = (∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2 * D j ^ 2) * Y ^ 2 +
          (∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2) *
            ((1 / 10000 : ℝ) * (X ^ 2 + Y ^ 2)) := by
        simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hscaled (sq_nonneg Y))
        (mul_le_mul_of_nonneg_right (hweights.trans hscaled)
          (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg X) (sq_nonneg Y))))
  apply (sq_le_sq₀ hX hY).mp
  linarith only [hreconstruct, hreconstructError, hsum, sq_nonneg Y]

end NLW
