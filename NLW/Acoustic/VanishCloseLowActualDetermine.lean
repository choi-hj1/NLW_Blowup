module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import NLW.Scalar.CurrentDomination
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Finite measures on an open set and smooth tests

Lemma B.9: limit measures are determined by the limits of the pairings with smooth tests. On an open
set of a finite-dimensional space the smooth tests with compact support in the open set suffice.

* `measure_restrict_eq_of_lowActual_tests`: the statement.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- One inequality on compact subsets. -/
private theorem measure_le_of_tests {O : Set E} (hO : IsOpen O) {m₁ m₂ : Measure E} [IsFiniteMeasure m₁]
    [IsFiniteMeasure m₂] (h : ∀ F : E → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F → tsupport F ⊆ O →
      ∫ x, F x ∂m₁ = ∫ x, F x ∂m₂) {K : Set E} (hK : IsCompact K) (hKO : K ⊆ O) : m₁ K ≤ m₂ K := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨U, hKU, hU, hUr⟩ := K.exists_isOpen_lt_of_lt r hr
  obtain ⟨F, hF, hFc, hFs, hFb, hF₁⟩ := exists_contDiff_cutoff_of_isCompact_subset hK (hU.inter hO)
    (subset_inter hKU hKO)
  have hi (m : Measure E) [IsFiniteMeasure m] : Integrable F m :=
    .of_bound hF.continuous.measurable.aestronglyMeasurable 1
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hFb x).1]; exact (hFb x).2)
  have he (m : Measure E) [IsFiniteMeasure m] : ENNReal.ofReal (∫ x, F x ∂m) = ∫⁻ x, ENNReal.ofReal (F x) ∂m :=
    ofReal_integral_eq_lintegral_ofReal (hi m) (.of_forall fun x ↦ (hFb x).1)
  calc m₁ K = ∫⁻ x, K.indicator 1 x ∂m₁ := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (F x) ∂m₁ := lintegral_mono fun x ↦ by
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx, hF₁ hx, Pi.one_apply, Pi.one_apply, ENNReal.ofReal_one]
        · rw [indicator_of_notMem hx]
          exact zero_le
    _ = ∫⁻ x, ENNReal.ofReal (F x) ∂m₂ := by rw [← he, ← he, h F hF hFc (hFs.trans inter_subset_right)]
    _ ≤ ∫⁻ x, U.indicator 1 x ∂m₂ := lintegral_mono fun x ↦ by
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hFb x).2
        · rw [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hFs hx').1, ENNReal.ofReal_zero]
          exact zero_le
    _ = m₂ U := lintegral_indicator_one hU.measurableSet
    _ < r := hUr

/-- Two finite measures which have the same integrals for all smooth tests with compact support in an open set
coincide on this open set. -/
theorem measure_restrict_eq_of_lowActual_tests {O : Set E} (hO : IsOpen O) {m₁ m₂ : Measure E}
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] (h : ∀ F : E → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      tsupport F ⊆ O → ∫ x, F x ∂m₁ = ∫ x, F x ∂m₂) : m₁.restrict O = m₂.restrict O := by
  have hK {K : Set E} (hK : IsCompact K) (hKO : K ⊆ O) : m₁ K = m₂ K :=
    le_antisymm (measure_le_of_tests hO h hK hKO)
      (measure_le_of_tests hO (fun F hF hFc hFs ↦ (h F hF hFc hFs).symm) hK hKO)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hsO := hs.inter hO.measurableSet
  rw [hsO.measure_eq_iSup_isCompact, hsO.measure_eq_iSup_isCompact]
  exact iSup_congr fun K ↦ iSup_congr fun hKs ↦ iSup_congr fun hKc ↦ hK hKc (hKs.trans inter_subset_right)

end NLW
