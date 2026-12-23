module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-! # Weighted transfer to chart coordinates

A pushforward identity for the chart density determines a contractive coordinate
transfer on complex L². Its norm on each input is the L² norm restricted to the
ambient chart, and the representative is extended by zero outside the chart.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace NLW

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {A : Set α} {B : Set β}
  {T : β → α} {dens : β → ℝ≥0}

/-- The square-root weighted pullback of a representative, extended by zero. -/
@[expose] noncomputable def chartTransferFun (T : β → α) (B : Set β) (dens : β → ℝ≥0)
    (u : α → ℂ) : β → ℂ :=
  B.indicator (fun y ↦ (Real.sqrt (dens y : ℝ) : ℂ) * u (T y))

/-- The density transports the nonnegative integral on the chart to the ambient set. -/
theorem lintegral_chartTransfer_weighted (hT : Measurable T) (hdens : Measurable dens)
    (hmap : Measure.map T ((ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))) =
      μ.restrict A) {g : α → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in B, (dens y : ℝ≥0∞) * g (T y) ∂ν) = ∫⁻ x in A, g x ∂μ := by
  change (∫⁻ y, (((fun y ↦ (dens y : ℝ≥0∞)) * (g ∘ T)) y) ∂ν.restrict B) = _
  rw [← lintegral_withDensity_eq_lintegral_mul (ν.restrict B) hdens.coe_nnreal_ennreal (hg.comp hT)]
  change (∫⁻ y, g (T y) ∂(ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))) = _
  rw [← lintegral_map hg hT, hmap]

/-- The weighted chart change of variables for Bochner integrals of complex representatives. -/
theorem integral_chartTransfer_weighted (hT : Measurable T) (hdens : Measurable dens)
    (hmap : Measure.map T ((ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))) =
      μ.restrict A) {g : α → ℂ} (hg : AEStronglyMeasurable g (μ.restrict A)) :
    (∫ y in B, (dens y : ℝ) • g (T y) ∂ν) = ∫ x in A, g x ∂μ := by
  change (∫ y, dens y • (g ∘ T) y ∂ν.restrict B) = _
  rw [← integral_withDensity_eq_integral_smul hdens (g ∘ T)]
  have hg' : AEStronglyMeasurable g
      (Measure.map T ((ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞)))) :=
    hmap.symm ▸ hg
  change (∫ y, g (T y) ∂(ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))) = _
  rw [← integral_map hT.aemeasurable hg', hmap]

private theorem measurable_chartTransferFun (hT : Measurable T) (hB : MeasurableSet B)
    (hdens : Measurable dens) {u : α → ℂ} (hu : Measurable u) :
    Measurable (chartTransferFun T B dens u) :=
  ((Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp hdens.coe_nnreal_real)).mul
      (hu.comp hT)).indicator hB

private theorem enorm_chartTransferFactor_sq (d : ℝ≥0) (z : ℂ) :
    ‖(Real.sqrt (d : ℝ) : ℂ) * z‖ₑ ^ (2 : ℕ) = (d : ℝ≥0∞) * ‖z‖ₑ ^ (2 : ℕ) := by
  rw [← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt d.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ofReal_norm]

/-- The squared magnitude of the weighted representative integrates to the
squared magnitude of the input on the ambient chart. -/
theorem lintegral_enorm_chartTransferFun_sq (hT : Measurable T) (hB : MeasurableSet B)
    (hdens : Measurable dens)
    (hmap : Measure.map T ((ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))) =
      μ.restrict A) {u : α → ℂ} (hu : Measurable u) :
    (∫⁻ y, ‖chartTransferFun T B dens u y‖ₑ ^ (2 : ℕ) ∂ν) =
      ∫⁻ x in A, ‖u x‖ₑ ^ (2 : ℕ) ∂μ := by
  calc
    _ = ∫⁻ y, B.indicator (fun y ↦ (dens y : ℝ≥0∞) * ‖u (T y)‖ₑ ^ (2 : ℕ)) y ∂ν := by
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ B
      · simpa only [chartTransferFun, Set.indicator_of_mem hy] using
          enorm_chartTransferFactor_sq (dens y) (u (T y))
      · simp [chartTransferFun, Set.indicator_of_notMem hy]
    _ = ∫⁻ x in A, ‖u x‖ₑ ^ (2 : ℕ) ∂μ := by
      rw [lintegral_indicator hB]
      exact lintegral_chartTransfer_weighted hT hdens hmap (hu.eNorm.pow_const _)

private theorem eLpNorm_two_eq_lintegral {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {u : γ → ℂ} (hu : AEStronglyMeasurable u ρ) :
    eLpNorm u 2 ρ = (∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) ∂ρ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu]
  simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, Nat.cast_ofNat]

/-- The pullback with square-root density preserves the localized L² seminorm. -/
theorem eLpNorm_chartTransferFun (hT : Measurable T) (hB : MeasurableSet B)
    (hdens : Measurable dens)
    (hmap : Measure.map T ((ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))) =
      μ.restrict A) {u : α → ℂ} (hu : Measurable u) :
    eLpNorm (chartTransferFun T B dens u) 2 ν = eLpNorm u 2 (μ.restrict A) := by
  rw [eLpNorm_two_eq_lintegral
      (measurable_chartTransferFun hT hB hdens hu).aestronglyMeasurable,
    eLpNorm_two_eq_lintegral hu.aestronglyMeasurable,
    lintegral_enorm_chartTransferFun_sq hT hB hdens hmap hu]

/-- Agreement almost everywhere on the ambient chart gives agreement of the
transferred representatives, including on the zero-density part of the chart. -/
theorem chartTransferFun_congr_ae (hT : Measurable T) (hB : MeasurableSet B)
    (hdens : Measurable dens)
    (hmap : Measure.map T ((ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))) =
      μ.restrict A) {u v : α → ℂ} (huv : u =ᵐ[μ.restrict A] v) :
    chartTransferFun T B dens u =ᵐ[ν] chartTransferFun T B dens v := by
  have hm : ∀ᵐ x ∂Measure.map T
      ((ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))), u x = v x := by
    rw [hmap]
    exact huv
  have h := ae_of_ae_map hT.aemeasurable hm
  rw [ae_withDensity_iff hdens.coe_nnreal_ennreal, ae_restrict_iff' hB] at h
  filter_upwards [h] with y hy
  by_cases hyB : y ∈ B
  · simp only [chartTransferFun, Set.indicator_of_mem hyB]
    by_cases hy0 : dens y = 0
    · simp [hy0]
    · rw [hy hyB (fun hz ↦ hy0 (ENNReal.coe_eq_zero.mp hz))]
  · simp only [chartTransferFun, Set.indicator_of_notMem hyB]

variable (hT : Measurable T) (hB : MeasurableSet B) (hdens : Measurable dens)
  (hmap : Measure.map T ((ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))) =
    μ.restrict A)

include hT hB hdens hmap in
private theorem memLp_chartTransferFun (u : Lp ℂ 2 μ) :
    MemLp (chartTransferFun T B dens u) 2 ν := by
  apply (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
  rw [eLpNorm_chartTransferFun hT hB hdens hmap (Lp.stronglyMeasurable u).measurable]
  exact ((eLpNorm_mono_measure u Measure.restrict_le_self).trans_lt (Lp.memLp u).eLpNorm_lt_top)

private noncomputable def chartTransferLp (u : Lp ℂ 2 μ) : Lp ℂ 2 ν :=
  (memLp_chartTransferFun hT hB hdens hmap u).toLp (chartTransferFun T B dens u)

private theorem chartTransferLp_coeFn (u : Lp ℂ 2 μ) :
    chartTransferLp hT hB hdens hmap u =ᵐ[ν] chartTransferFun T B dens u :=
  (memLp_chartTransferFun hT hB hdens hmap u).coeFn_toLp

private theorem norm_chartTransferLp (u : Lp ℂ 2 μ) :
    ‖chartTransferLp hT hB hdens hmap u‖ = (eLpNorm u 2 (μ.restrict A)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (chartTransferLp_coeFn hT hB hdens hmap u),
    eLpNorm_chartTransferFun hT hB hdens hmap (Lp.stronglyMeasurable u).measurable]

/-- The continuous complex-linear chart transfer on scalar L². -/
noncomputable def l2ChartTransfer : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := chartTransferLp hT hB hdens hmap
      map_add' := by
        intro u v
        have hin := chartTransferFun_congr_ae hT hB hdens hmap
          (ae_mono Measure.restrict_le_self (Lp.coeFn_add u v))
        apply Lp.ext
        filter_upwards [chartTransferLp_coeFn hT hB hdens hmap (u + v),
          chartTransferLp_coeFn hT hB hdens hmap u, chartTransferLp_coeFn hT hB hdens hmap v,
          Lp.coeFn_add (chartTransferLp hT hB hdens hmap u) (chartTransferLp hT hB hdens hmap v),
          hin] with y huv hu hv hout hi
        rw [huv, hi, hout, Pi.add_apply, hu, hv]
        by_cases hy : y ∈ B
        · simp only [chartTransferFun, Set.indicator_of_mem hy, Pi.add_apply, mul_add]
        · simp only [chartTransferFun, Set.indicator_of_notMem hy, add_zero]
      map_smul' := by
        intro c u
        have hin := chartTransferFun_congr_ae hT hB hdens hmap
          (ae_mono Measure.restrict_le_self (Lp.coeFn_smul c u))
        apply Lp.ext
        filter_upwards [chartTransferLp_coeFn hT hB hdens hmap (c • u),
          chartTransferLp_coeFn hT hB hdens hmap u,
          Lp.coeFn_smul c (chartTransferLp hT hB hdens hmap u), hin] with y hcu hu hout hi
        rw [RingHom.id_apply, hcu, hi, hout, Pi.smul_apply, hu]
        by_cases hy : y ∈ B
        · simp only [chartTransferFun, Set.indicator_of_mem hy, Pi.smul_apply,
            smul_eq_mul, mul_left_comm]
        · simp only [chartTransferFun, Set.indicator_of_notMem hy, smul_zero] } 1
    (fun u ↦ by
      change ‖chartTransferLp hT hB hdens hmap u‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_chartTransferLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure u Measure.restrict_le_self))

/-- The chart transfer acts by square-root weighting and zero extension almost everywhere. -/
theorem l2ChartTransfer_coeFn (u : Lp ℂ 2 μ) :
    l2ChartTransfer hT hB hdens hmap u =ᵐ[ν] chartTransferFun T B dens u := by
  rw [l2ChartTransfer, LinearMap.mkContinuous_apply]
  exact chartTransferLp_coeFn hT hB hdens hmap u

/-- The output norm equals the input L² seminorm on the ambient chart. -/
theorem norm_l2ChartTransfer (u : Lp ℂ 2 μ) :
    ‖l2ChartTransfer hT hB hdens hmap u‖ = (eLpNorm u 2 (μ.restrict A)).toReal := by
  rw [l2ChartTransfer, LinearMap.mkContinuous_apply]
  exact norm_chartTransferLp hT hB hdens hmap u

/-- The chart transfer has operator norm at most one. -/
theorem norm_l2ChartTransfer_le : ‖l2ChartTransfer hT hB hdens hmap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul, norm_l2ChartTransfer, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure u Measure.restrict_le_self)

/-- If the input vanishes almost everywhere off the ambient chart, transfer preserves its norm. -/
theorem norm_l2ChartTransfer_eq_of_ae_zero_off (hA : MeasurableSet A) (u : Lp ℂ 2 μ)
    (hu : ∀ᵐ x ∂μ, x ∉ A → u x = 0) :
    ‖l2ChartTransfer hT hB hdens hmap u‖ = ‖u‖ := by
  have h : A.indicator (u : α → ℂ) =ᵐ[μ] u := by
    filter_upwards [hu] with x hx
    by_cases hxA : x ∈ A
    · exact Set.indicator_of_mem hxA _
    · rw [Set.indicator_of_notMem hxA, hx hxA]
  rw [norm_l2ChartTransfer, Lp.norm_def, ← eLpNorm_congr_ae h, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]

/-- Any representative agreeing on the ambient chart gives the same output
almost everywhere in chart coordinates. -/
theorem l2ChartTransfer_coeFn_of_ae_eq (u : Lp ℂ 2 μ) {f : α → ℂ}
    (hf : (u : α → ℂ) =ᵐ[μ.restrict A] f) :
    l2ChartTransfer hT hB hdens hmap u =ᵐ[ν] chartTransferFun T B dens f :=
  (l2ChartTransfer_coeFn hT hB hdens hmap u).trans
    (chartTransferFun_congr_ae hT hB hdens hmap hf)

/-- The L² pairing of transferred fields equals the ambient pairing over the chart. -/
theorem inner_l2ChartTransfer (u v : Lp ℂ 2 μ) :
    ⟪l2ChartTransfer hT hB hdens hmap u, l2ChartTransfer hT hB hdens hmap v⟫_ℂ =
      ∫ x in A, ⟪u x, v x⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  calc
    _ = ∫ y, B.indicator (fun y ↦ (dens y : ℝ) • ⟪u (T y), v (T y)⟫_ℂ) y ∂ν := by
      apply integral_congr_ae
      filter_upwards [l2ChartTransfer_coeFn hT hB hdens hmap u,
        l2ChartTransfer_coeFn hT hB hdens hmap v] with y hu hv
      rw [hu, hv]
      by_cases hy : y ∈ B
      · simp only [chartTransferFun, Set.indicator_of_mem hy]
        rw [← Complex.real_smul, ← Complex.real_smul,
          inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul,
          ← pow_two, Real.sq_sqrt (dens y).coe_nonneg]
      · simp only [chartTransferFun, Set.indicator_of_notMem hy, inner_zero_left]
    _ = _ := by
      rw [integral_indicator hB]
      exact integral_chartTransfer_weighted hT hdens hmap
        (((Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable v)).mono_measure
          Measure.restrict_le_self)

section Product

variable {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ)
  [SFinite μ] [SFinite ν] [SFinite ρ]

/-- The chart density and pushforward identity extend to a product with an
unchanged coordinate carrying an arbitrary s-finite measure. -/
theorem map_chartTransfer_prod (hT : Measurable T) (hdens : Measurable dens)
    (hmap : Measure.map T ((ν.restrict B).withDensity (fun y ↦ (dens y : ℝ≥0∞))) =
      μ.restrict A) :
    Measure.map (Prod.map T (id : γ → γ))
      (((ν.prod ρ).restrict (B ×ˢ Set.univ)).withDensity
        (fun y ↦ (dens y.1 : ℝ≥0∞))) =
      (μ.prod ρ).restrict (A ×ˢ Set.univ) := by
  rw [← Measure.restrict_prod_eq_prod_univ, ← prod_withDensity_left hdens.coe_nnreal_ennreal,
    ← Measure.map_prod_map _ _ hT measurable_id, hmap, Measure.map_id,
    Measure.restrict_prod_eq_prod_univ]

/-- Complex L² chart transfer on a product, acting on the first coordinate and
leaving the second coordinate unchanged. -/
noncomputable def l2ChartTransferProd : Lp ℂ 2 (μ.prod ρ) →L[ℂ] Lp ℂ 2 (ν.prod ρ) :=
  l2ChartTransfer (hT.prodMap measurable_id) (hB.prod MeasurableSet.univ)
    (hdens.comp measurable_fst) (map_chartTransfer_prod ρ hT hdens hmap)

/-- The product transfer uses the same density and pulls back only the first coordinate. -/
theorem l2ChartTransferProd_coeFn (u : Lp ℂ 2 (μ.prod ρ)) :
    l2ChartTransferProd hT hB hdens hmap ρ u =ᵐ[ν.prod ρ]
      (B ×ˢ (Set.univ : Set γ)).indicator
        (fun y ↦ (Real.sqrt (dens y.1 : ℝ) : ℂ) * u (T y.1, y.2)) := by
  rw [l2ChartTransferProd]
  exact l2ChartTransfer_coeFn (hT.prodMap measurable_id) (hB.prod MeasurableSet.univ)
    (hdens.comp measurable_fst) (map_chartTransfer_prod ρ hT hdens hmap) u

/-- Adding an unchanged coordinate preserves the same operator norm bound. -/
theorem norm_l2ChartTransferProd_le : ‖l2ChartTransferProd hT hB hdens hmap ρ‖ ≤ 1 := by
  rw [l2ChartTransferProd]
  exact norm_l2ChartTransfer_le _ _ _ _

/-- The product transfer has exactly the localized L² norm on the product chart. -/
theorem norm_l2ChartTransferProd (u : Lp ℂ 2 (μ.prod ρ)) :
    ‖l2ChartTransferProd hT hB hdens hmap ρ u‖ =
      (eLpNorm u 2 ((μ.prod ρ).restrict (A ×ˢ Set.univ))).toReal := by
  rw [l2ChartTransferProd]
  exact norm_l2ChartTransfer _ _ _ _ u

end Product

end NLW
