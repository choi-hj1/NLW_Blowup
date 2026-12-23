module

public import NLW.Scalar.ShiftWeight
public import NLW.Scalar.Thresholds
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Monotonicity and measurability of the fixed-time input weight

The input weight in Section 9.4 is the product of `thresholdWeightOut` and `thresholdD4`. The
exponential factor changes when a threshold in the finite set of available levels is reached,
including at equality.
-/

public section

namespace NLW

/-- At a fixed threshold scale, increasing frequency can only add selected levels when
`H` is nonnegative. Nonnegative increments then give a nondecreasing weight. -/
theorem monotone_thresholdWeight {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ s H : ℝ}
    (hH : 0 ≤ H) (hΔ : ∀ i ∈ levels, 0 ≤ Δ i) :
    Monotone (thresholdWeight levels K Δ F₀ s H) := by
  intro x y hxy
  apply thresholdWeight_le_of_subset hΔ
  intro i hi
  obtain ⟨hiL, hix⟩ := mem_thresholdLevels.mp hi
  exact mem_thresholdLevels.mpr ⟨hiL, hix.trans (mul_le_mul_of_nonneg_left hxy hH)⟩

/-- The finite threshold weight is Borel measurable on the whole real line. -/
theorem measurable_thresholdWeight (levels : Finset ℕ) (K Δ : ℕ → ℝ) (F₀ s H : ℝ) :
    Measurable (thresholdWeight levels K Δ F₀ s H) := by
  unfold thresholdWeight thresholdLevels
  simp_rw [Finset.sum_filter]
  apply Real.continuous_exp.measurable.comp
  apply measurable_const.add
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_le measurable_const (measurable_const.mul measurable_id))
    measurable_const measurable_const

/-- The fourth-order factor is strictly positive at every real frequency. -/
theorem thresholdD4_pos (H x : ℝ) : 0 < thresholdD4 H x := by
  have hfour : Even (4 : ℕ) := ⟨2, rfl⟩
  exact add_pos_of_pos_of_nonneg zero_lt_one (hfour.pow_nonneg (H ^ 5 * x))

/-- The fourth-order factor increases on nonnegative frequencies when `H` is nonnegative. -/
theorem monotoneOn_thresholdD4 {H : ℝ} (hH : 0 ≤ H) :
    MonotoneOn (thresholdD4 H) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hscale : 0 ≤ H ^ 5 := pow_nonneg hH _
  exact add_le_add_right
    (pow_le_pow_left₀ (mul_nonneg hscale (Set.mem_Ici.mp hx))
      (mul_le_mul_of_nonneg_left hxy hscale) 4) 1

/-- The fourth-order factor is continuous in frequency. -/
theorem continuous_thresholdD4 (H : ℝ) : Continuous (thresholdD4 H) :=
  continuous_const.add ((continuous_const.mul continuous_id).pow 4)

/-- The input product weight `W_o d₄` is strictly positive on the whole real line. -/
theorem thresholdWeightOut_mul_thresholdD4_pos
    (levels : Finset ℕ) (K Δ : ℕ → ℝ) (F₀ C H x : ℝ) :
    0 < thresholdWeightOut levels K Δ F₀ C H x * thresholdD4 H x :=
  mul_pos (Real.exp_pos _) (thresholdD4_pos H x)

/-- The input product weight `W_o d₄` is nondecreasing on nonnegative frequencies. -/
theorem monotoneOn_thresholdWeightOut_mul_thresholdD4
    {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ C H : ℝ}
    (hH : 0 ≤ H) (hΔ : ∀ i ∈ levels, 0 ≤ Δ i) :
    MonotoneOn (fun x ↦ thresholdWeightOut levels K Δ F₀ C H x * thresholdD4 H x)
      (Set.Ici 0) := by
  intro x hx y hy hxy
  exact mul_le_mul (monotone_thresholdWeight (F₀ := F₀) (s := 4 * C) hH hΔ hxy)
    (monotoneOn_thresholdD4 hH hx hy hxy) (thresholdD4_pos H x).le (Real.exp_pos _).le

/-- The input product weight `W_o d₄` is Borel measurable on the whole real line. -/
theorem measurable_thresholdWeightOut_mul_thresholdD4
    (levels : Finset ℕ) (K Δ : ℕ → ℝ) (F₀ C H : ℝ) :
    Measurable (fun x ↦ thresholdWeightOut levels K Δ F₀ C H x * thresholdD4 H x) :=
  (measurable_thresholdWeight levels K Δ F₀ (4 * C) H).mul (continuous_thresholdD4 H).measurable

/-- Evaluating the input product weight at the positive Japanese bracket gives a measurable
frequency weight on a normed additive group with measurable open sets. -/
theorem measurable_thresholdWeightOut_mul_thresholdD4_japaneseBracket
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (levels : Finset ℕ) (K Δ : ℕ → ℝ) (F₀ C H : ℝ) :
    Measurable (fun ξ : E ↦ thresholdWeightOut levels K Δ F₀ C H (japaneseBracket ξ) *
      thresholdD4 H (japaneseBracket ξ)) :=
  (measurable_thresholdWeightOut_mul_thresholdD4 levels K Δ F₀ C H).comp
    (lipschitzWith_japaneseBracket (E := E)).continuous.measurable

end NLW
