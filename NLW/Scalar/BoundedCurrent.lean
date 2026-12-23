module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Tactic.Linarith

/-! # Bounded densities of signed currents

A signed difference of finite measures dominated by a mass measure has a bounded
measurable density. The two measures may have a common singular component.
-/

public section

namespace NLW

open MeasureTheory
open scoped ENNReal NNReal

private theorem measure_le_of_measureReal_le {α : Type*} [MeasurableSpace α]
    {η ξ : Measure α} [IsFiniteMeasure η] [IsFiniteMeasure ξ]
    (h : ∀ B, MeasurableSet B → η.real B ≤ ξ.real B) : η ≤ ξ := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  exact (ENNReal.toReal_le_toReal (measure_ne_top η B) (measure_ne_top ξ B)).mp (h B hB)

/-- Setwise domination of a signed difference gives an everywhere measurable,
everywhere bounded density. The integral formula holds for every real test
integrable against all three measures, including bounded measurable tests. -/
theorem exists_bounded_current_density
    {α : Type*} [MeasurableSpace α] (μ νPlus νMinus : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure νPlus] [IsFiniteMeasure νMinus]
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ B, MeasurableSet B → |νPlus.real B - νMinus.real B| ≤ C * μ.real B) :
    ∃ v : α → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧
      ∀ f : α → ℝ, Integrable f μ → Integrable f νPlus → Integrable f νMinus →
        (∫ x, f x ∂νPlus) - (∫ x, f x ∂νMinus) = ∫ x, v x * f x ∂μ := by
  let c : ℝ≥0 := ⟨C, hC⟩
  let d : ℝ≥0 := ⟨2 * C, mul_nonneg (by norm_num) hC⟩
  have hLower : νMinus ≤ νPlus + c • μ := by
    apply measure_le_of_measureReal_le
    intro B hB
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply]
    change νMinus.real B ≤ νPlus.real B + C * μ.real B
    linarith only [(abs_le.mp (hdom B hB)).1]
  have hUpper : νPlus + c • μ ≤ d • μ + νMinus := by
    apply measure_le_of_measureReal_le
    intro B hB
    rw [measureReal_add_apply, measureReal_add_apply, measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply]
    change νPlus.real B + C * μ.real B ≤ (2 * C) * μ.real B + νMinus.real B
    linarith only [(abs_le.mp (hdom B hB)).2]
  -- The shifted difference is a nonnegative measure dominated by twice the shift.
  let ρ := (νPlus + c • μ) - νMinus
  have hρadd : ρ + νMinus = νPlus + c • μ := Measure.sub_add_cancel_of_le hLower
  have hρle : ρ ≤ d • μ := Measure.sub_le_of_le_add hUpper
  let : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hρle
  have hρac : ρ ≪ μ := Measure.absolutelyContinuous_of_le_smul
    (show ρ ≤ (d : ℝ≥0∞) • μ from hρle)
  let r := ρ.rnDeriv μ
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  have hdensity : μ.withDensity r = ρ := by
    simpa only [Measure.singularPart_eq_zero_of_ac hρac, zero_add] using
      Measure.singularPart_add_rnDeriv ρ μ
  have hrBound : r ≤ᵐ[μ] fun _ ↦ (d : ℝ≥0∞) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hr fun B hB _ ↦ ?_
    rw [← withDensity_apply _ hB, hdensity, setLIntegral_const]
    exact hρle B
  let v : α → ℝ := fun x ↦ min (r x).toReal (2 * C) - C
  have hv : Measurable v := (hr.ennreal_toReal.min measurable_const).sub measurable_const
  have hvBound (x : α) : |v x| ≤ C := by
    apply abs_le.mpr
    change -(C) ≤ min (r x).toReal (2 * C) - C ∧ min (r x).toReal (2 * C) - C ≤ C
    have hmin : 0 ≤ min (r x).toReal (2 * C) :=
      le_min ENNReal.toReal_nonneg (mul_nonneg (by norm_num) hC)
    exact ⟨by linarith only [hmin], by linarith only [min_le_right (r x).toReal (2 * C)]⟩
  refine ⟨v, hv, hvBound, ?_⟩
  intro f hfμ hfPlus hfMinus
  have hShift (b : ℝ≥0) : Integrable f (b • μ) := by
    rw [← Measure.coe_nnreal_smul]
    exact hfμ.smul_measure ENNReal.coe_ne_top
  have hfρ : Integrable f ρ := (hShift d).mono_measure hρle
  have hAdd :
      (∫ x, f x ∂ρ) + (∫ x, f x ∂νMinus) =
        (∫ x, f x ∂νPlus) + C * (∫ x, f x ∂μ) := by
    rw [← integral_add_measure hfρ hfMinus, hρadd,
      integral_add_measure hfPlus (hShift c), integral_smul_nnreal_measure]
    rfl
  have hrRealBound : ∀ᵐ x ∂μ, (r x).toReal ≤ 2 * C :=
    hrBound.mono fun _ hx ↦ ENNReal.toReal_mono ENNReal.coe_ne_top hx
  have hρIntegral : (∫ x, f x ∂ρ) = ∫ x, (r x).toReal * f x ∂μ := by
    calc
      (∫ x, f x ∂ρ) = ∫ x, f x ∂μ.withDensity r := by rw [hdensity]
      _ = ∫ x, (r x).toReal * f x ∂μ :=
        integral_withDensity_eq_integral_toReal_smul hr (ρ.rnDeriv_lt_top μ) f
  have hrMul : Integrable (fun x ↦ (r x).toReal * f x) μ :=
    hfμ.bdd_mul hr.ennreal_toReal.aestronglyMeasurable <|
      hrRealBound.mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (ENNReal.toReal_nonneg (a := r x))] using hx
  calc
    (∫ x, f x ∂νPlus) - (∫ x, f x ∂νMinus) =
        (∫ x, (r x).toReal * f x ∂μ) - C * (∫ x, f x ∂μ) := by
      rw [hρIntegral] at hAdd
      linarith only [hAdd]
    _ = ∫ x, ((r x).toReal * f x - C * f x) ∂μ := by
      rw [integral_sub hrMul (hfμ.const_mul C), integral_const_mul]
    _ = ∫ x, v x * f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hrRealBound] with x hx
      dsimp only [v]
      rw [min_eq_left hx, sub_mul]

/-- A single bounded measurable density represents the current on all bounded
measurable tests. -/
theorem exists_bounded_current_density_for_bounded_tests
    {α : Type*} [MeasurableSpace α] (μ νPlus νMinus : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure νPlus] [IsFiniteMeasure νMinus]
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ B, MeasurableSet B → |νPlus.real B - νMinus.real B| ≤ C * μ.real B) :
    ∃ v : α → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧
      ∀ f : α → ℝ, Measurable f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
        (∫ x, f x ∂νPlus) - (∫ x, f x ∂νMinus) = ∫ x, v x * f x ∂μ := by
  obtain ⟨v, hv, hvBound, hIntegral⟩ := exists_bounded_current_density μ νPlus νMinus hC hdom
  refine ⟨v, hv, hvBound, ?_⟩
  rintro f hf ⟨M, hM⟩
  have hIntegrable (ξ : Measure α) [IsFiniteMeasure ξ] : Integrable f ξ :=
    Integrable.of_bound hf.aestronglyMeasurable M <|
      Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hM x
  exact hIntegral f (hIntegrable μ) (hIntegrable νPlus) (hIntegrable νMinus)

/-- In the two-measures identity, the signed current acting on
`TQ - (2 * c + e) * Q` can be replaced by the same bounded density times
the mass measure for all tests. The inputs `HQ` and `TQ` are the evaluations
of the two differential operators on the tests. -/
theorem exists_bounded_current_density_two_measures
    {α ι : Type*} [MeasurableSpace α] (μ νPlus νMinus : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure νPlus] [IsFiniteMeasure νMinus]
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ B, MeasurableSet B → |νPlus.real B - νMinus.real B| ≤ C * μ.real B)
    (c : ℝ) (e : α → ℝ) (Q TQ HQ : ι → α → ℝ)
    (hMeas : ∀ i, Measurable (fun x ↦ TQ i x - (2 * c + e x) * Q i x))
    (hBound : ∀ i, ∃ M : ℝ, ∀ x, |TQ i x - (2 * c + e x) * Q i x| ≤ M)
    (hIdentity : ∀ i, (∫ x, HQ i x ∂μ) =
      (∫ x, (TQ i x - (2 * c + e x) * Q i x) ∂νPlus) -
      (∫ x, (TQ i x - (2 * c + e x) * Q i x) ∂νMinus)) :
    ∃ v : α → ℝ, Measurable v ∧ (∀ x, |v x| ≤ C) ∧
      ∀ i, (∫ x, HQ i x ∂μ) = ∫ x, v x * (TQ i x - (2 * c + e x) * Q i x) ∂μ := by
  obtain ⟨v, hv, hvBound, hIntegral⟩ :=
    exists_bounded_current_density_for_bounded_tests μ νPlus νMinus hC hdom
  exact ⟨v, hv, hvBound, fun i ↦ (hIdentity i).trans (hIntegral _ (hMeas i) (hBound i))⟩

end NLW
