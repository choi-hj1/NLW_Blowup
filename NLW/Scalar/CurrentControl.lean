module

public import NLW.Scalar.BoundedCurrent
public import NLW.Scalar.CurrentDomination
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

/-! # Localized control of a signed current

Smooth tests on an open region control the difference of two finite positive
measures. One bounded measurable density represents this difference on every
measurable restriction inside the region, including the closed frequency threshold.
-/

public section

open Set Function MeasureTheory
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {μ νPlus νMinus : Measure E}
variable [IsFiniteMeasure μ] [IsFiniteMeasure νPlus] [IsFiniteMeasure νMinus]
variable {C : ℝ}

/-- Smooth-test control on an open region gives one measurable density with
pointwise bound `C`. On every measurable subset of the region the same density
represents the signed current on tests integrable against the three restricted
measures, and the density times the test is integrable against restricted mass. -/
theorem exists_bounded_current_density_of_smooth_tests {U : Set E}
    (hU : IsOpen U) (hC : 0 ≤ C)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ x, 0 ≤ f x) →
      |(∫ x, f x ∂νPlus) - (∫ x, f x ∂νMinus)| ≤ C * (∫ x, f x ∂μ)) :
    ∃ v : E → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧
      ∀ A : Set E, MeasurableSet A → A ⊆ U →
        ∀ f : E → ℝ, Integrable f (μ.restrict A) → Integrable f (νPlus.restrict A) →
          Integrable f (νMinus.restrict A) →
          Integrable (fun x ↦ v x * f x) (μ.restrict A) ∧
          (∫ x, f x ∂νPlus.restrict A) - (∫ x, f x ∂νMinus.restrict A) =
            ∫ x, v x * f x ∂μ.restrict A := by
  have hdom (B : Set E) (hB : MeasurableSet B) :
      |(νPlus.restrict U).real B - (νMinus.restrict U).real B| ≤
        C * (μ.restrict U).real B := by
    simp only [measureReal_restrict_apply hB]
    exact abs_measureReal_sub_le_of_abs_integral_sub_le_contDiff hU hC h
      (hB.inter hU.measurableSet) inter_subset_right
  obtain ⟨v, hv, hvBound, hIntegral⟩ := exists_bounded_current_density
    (μ.restrict U) (νPlus.restrict U) (νMinus.restrict U) hC hdom
  refine ⟨v, hv, hvBound, ?_⟩
  intro A hA hAU f hfμ hfPlus hfMinus
  have hIndicator (ξ : Measure E) (hf : Integrable f (ξ.restrict A)) :
      Integrable (A.indicator f) (ξ.restrict U) := by
    apply (integrable_indicator_iff hA).2
    change Integrable f ((ξ.restrict U).restrict A)
    rwa [Measure.restrict_restrict_of_subset hAU]
  have hEq := hIntegral (A.indicator f) (hIndicator μ hfμ)
    (hIndicator νPlus hfPlus) (hIndicator νMinus hfMinus)
  refine ⟨hfμ.bdd_mul (c := C) hv.aestronglyMeasurable ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using hvBound x
  · simp only [← indicator_mul_right A v f, integral_indicator hA,
      Measure.restrict_restrict_of_subset hAU] at hEq
    exact hEq

/-- A smooth-test bound above `1/16` gives a single bounded measurable velocity
on the closed region `k ≥ 1/8`. For each measurable subset, bounded measurable
tests are integrable against all three restricted measures, the density times
the test is integrable against restricted mass, and the signed current equals
integration against the density. The setwise formula applies
in particular to the entire level `k = 1/8` and to singletons on that level. -/
theorem exists_bounded_current_density_at_and_above_threshold {k : E → ℝ}
    (hk : Continuous k) (hC : 0 ≤ C)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | (1 : ℝ) / 16 < k x} → (∀ x, 0 ≤ f x) →
      |(∫ x, f x ∂νPlus) - (∫ x, f x ∂νMinus)| ≤ C * (∫ x, f x ∂μ)) :
    ∃ v : E → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧
      ∀ A : Set E, MeasurableSet A → A ⊆ {x | (1 : ℝ) / 8 ≤ k x} →
        (νPlus.real A - νMinus.real A = ∫ x, v x ∂μ.restrict A) ∧
        ∀ f : E → ℝ, Measurable f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
          Integrable f (μ.restrict A) ∧ Integrable f (νPlus.restrict A) ∧
          Integrable f (νMinus.restrict A) ∧
          Integrable (fun x ↦ v x * f x) (μ.restrict A) ∧
          (∫ x, f x ∂νPlus.restrict A) - (∫ x, f x ∂νMinus.restrict A) =
            ∫ x, v x * f x ∂μ.restrict A := by
  obtain ⟨v, hv, hvBound, hIntegral⟩ := exists_bounded_current_density_of_smooth_tests
    (isOpen_lt continuous_const hk) hC h
  refine ⟨v, hv, hvBound, ?_⟩
  intro A hA hAk
  have hAU : A ⊆ {x | (1 : ℝ) / 16 < k x} := fun x hx ↦
    lt_of_lt_of_le (by norm_num : (1 : ℝ) / 16 < 1 / 8) (hAk hx)
  have hTest (f : E → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M)
      (ξ : Measure E) [IsFiniteMeasure ξ] : Integrable f ξ :=
    Integrable.of_bound hf.aestronglyMeasurable M <|
      Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hM x
  refine ⟨?_, ?_⟩
  · have hOne := hIntegral A hA hAU (fun _ ↦ 1) (integrable_const 1)
      (integrable_const 1) (integrable_const 1)
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
      using hOne.2
  · rintro f hf ⟨M, hM⟩
    have hfμ := hTest f hf M hM (μ.restrict A)
    have hfPlus := hTest f hf M hM (νPlus.restrict A)
    have hfMinus := hTest f hf M hM (νMinus.restrict A)
    exact ⟨hfμ, hfPlus, hfMinus, hIntegral A hA hAU f hfμ hfPlus hfMinus⟩

end NLW
