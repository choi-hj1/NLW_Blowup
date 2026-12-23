module

public import NLW.Angular.ChartDilation

import NLW.Angular.ProjectionArea
import Mathlib.Tactic.NormNum

/-! # Exact physical chart transfer and localization in complex L² -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace NLW

private theorem lintegral_north_for_dilation {g : UnitSphere → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w in {w : UnitSphere | 0 < (w : Space) 2}, g w ∂sphereProb) =
      ENNReal.ofReal (1 / (4 * Real.pi)) *
        ∫⁻ y in {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1},
          ENNReal.ofReal (Real.sqrt (1 - y.1 ^ 2 - y.2 ^ 2))⁻¹ *
            g (sphereNormalize !₂[y.1, y.2, Real.sqrt (1 - y.1 ^ 2 - y.2 ^ 2)]) :=
  lintegral_northHemisphere_eq_projection hg

/-- Physical surface integration in an open projection chart of any positive radius. -/
theorem lintegral_physicalFrameChart {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    {g : UnitSphere → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w in frameChartUnitHemisphere p, g w ∂physicalSphereArea J) =
      ∫⁻ y in frameChartDisk J,
        (frameChartAreaDensity J y : ℝ≥0∞) * g (frameChartDirection p J y) :=
  lintegral_frameChartArea lintegral_north_for_dilation hJ p hg

/-- The physical projection density pushes planar Lebesgue measure on the disk
to physical surface area on the centered open hemisphere. -/
theorem map_physicalFrameChart {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    Measure.map (frameChartDirection p J) ((volume.restrict (frameChartDisk J)).withDensity
      (fun y => (frameChartAreaDensity J y : ℝ≥0∞))) =
      (physicalSphereArea J).restrict (frameChartUnitHemisphere p) :=
  map_frameChartArea lintegral_north_for_dilation hJ p

/-- The same planar measure pushes through the physical lift to the hemisphere in ambient
space, with physical area transported by multiplication of unit directions by the radius. -/
theorem map_frameChart_eq_map_physicalSphereArea {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    Measure.map (frameChart p J) ((volume.restrict (frameChartDisk J)).withDensity
      (fun y => (frameChartAreaDensity J y : ℝ≥0∞))) =
      Measure.map (fun w : UnitSphere => J • (w : Space))
        ((physicalSphereArea J).restrict (frameChartUnitHemisphere p)) := by
  have hscale : Measurable (fun w : UnitSphere => J • (w : Space)) :=
    (measurable_const_smul J).comp measurable_subtypeVal
  rw [← map_physicalFrameChart hJ p, Measure.map_map hscale (measurable_frameChartDirection p J)]
  apply Measure.map_congr
  apply (ae_withDensity_iff (measurable_frameChartAreaDensity J).coe_nnreal_ennreal).2
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_frameChartDisk J)] with y hy _
  exact (smul_frameChartDirection hJ p hy).symm

/-- Physical sphere area is finite at every radius. -/
instance instIsFiniteMeasurePhysicalSphereArea (J : ℝ) : IsFiniteMeasure (physicalSphereArea J) where
  measure_univ_lt_top := by
    rw [physicalSphereArea, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top sphereProb univ)

/-- The continuous linear physical chart transfer with square-root weighting and zero extension. -/
noncomputable def l2PhysicalFrameChart {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    Lp ℂ 2 (physicalSphereArea J) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  l2FrameChartTransfer lintegral_north_for_dilation hJ p

/-- The weighted representative of the physical chart transfer. -/
theorem l2PhysicalFrameChart_coeFn {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 (physicalSphereArea J)) :
    l2PhysicalFrameChart hJ p u =ᵐ[volume]
      chartTransferFun (frameChartDirection p J) (frameChartDisk J) (frameChartAreaDensity J) u :=
  l2FrameChartTransfer_coeFn lintegral_north_for_dilation hJ p u

/-- The physical chart transfer preserves the localized L² norm. -/
theorem norm_l2PhysicalFrameChart {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 (physicalSphereArea J)) :
    ‖l2PhysicalFrameChart hJ p u‖ =
      (eLpNorm u 2 ((physicalSphereArea J).restrict (frameChartUnitHemisphere p))).toReal :=
  norm_l2FrameChartTransfer lintegral_north_for_dilation hJ p u

/-- For an input supported on the chart, the physical transfer preserves the full L² norm. -/
theorem norm_l2PhysicalFrameChart_eq_of_ae_zero_off {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 (physicalSphereArea J))
    (hu : ∀ᵐ w ∂physicalSphereArea J, w ∉ frameChartUnitHemisphere p → u w = 0) :
    ‖l2PhysicalFrameChart hJ p u‖ = ‖u‖ :=
  norm_l2FrameChartTransfer_eq_of_ae_zero_off lintegral_north_for_dilation hJ p u hu

/-- Linear L² isometry from restricted physical surface area into planar L². -/
noncomputable def l2PhysicalFrameChartIsometry {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    Lp ℂ 2 ((physicalSphereArea J).restrict (frameChartUnitHemisphere p)) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toLinearMap := (l2ChartTransfer (measurable_frameChartDirection p J)
    (measurableSet_frameChartDisk J) (measurable_frameChartAreaDensity J)
    (by rw [Measure.restrict_restrict_of_subset Subset.rfl]; exact map_physicalFrameChart hJ p)).toLinearMap
  norm_map' u := by
    rw [ContinuousLinearMap.coe_coe, norm_l2ChartTransfer,
      Measure.restrict_restrict_of_subset Subset.rfl, Lp.norm_def]

/-- The restricted linear isometry uses the same zero-extended weighted lift. -/
theorem l2PhysicalFrameChartIsometry_coeFn {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 ((physicalSphereArea J).restrict (frameChartUnitHemisphere p))) :
    l2PhysicalFrameChartIsometry hJ p u =ᵐ[volume]
      chartTransferFun (frameChartDirection p J) (frameChartDisk J) (frameChartAreaDensity J) u := by
  unfold l2PhysicalFrameChartIsometry
  exact l2ChartTransfer_coeFn _ _ _ _ u

section Product

variable {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ) [SFinite ρ]

/-- The physical chart pushforward with an arbitrary unchanged s-finite coordinate. -/
theorem map_physicalFrameChart_prod {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    Measure.map (Prod.map (frameChartDirection p J) (id : γ → γ))
      ((((volume : Measure (ℝ × ℝ)).prod ρ).restrict (frameChartDisk J ×ˢ univ)).withDensity
        (fun y => (frameChartAreaDensity J y.1 : ℝ≥0∞))) =
      ((physicalSphereArea J).prod ρ).restrict (frameChartUnitHemisphere p ×ˢ univ) :=
  map_chartTransfer_prod ρ (measurable_frameChartDirection p J)
    (measurable_frameChartAreaDensity J) (map_physicalFrameChart hJ p)

/-- The square-root weighted physical transfer on product L². -/
noncomputable def l2PhysicalFrameChartProd {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    Lp ℂ 2 ((physicalSphereArea J).prod ρ) →L[ℂ]
      Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).prod ρ) :=
  l2ChartTransferProd (measurable_frameChartDirection p J) (measurableSet_frameChartDisk J)
    (measurable_frameChartAreaDensity J) (map_physicalFrameChart hJ p) ρ

/-- The product representative has the chart weight and retains the second coordinate. -/
theorem l2PhysicalFrameChartProd_coeFn {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 ((physicalSphereArea J).prod ρ)) :
    l2PhysicalFrameChartProd ρ hJ p u =ᵐ[(volume : Measure (ℝ × ℝ)).prod ρ]
      (frameChartDisk J ×ˢ (univ : Set γ)).indicator
        (fun y => (Real.sqrt (frameChartAreaDensity J y.1 : ℝ) : ℂ) *
          u (frameChartDirection p J y.1, y.2)) :=
  l2ChartTransferProd_coeFn _ _ _ _ ρ u

/-- The product transfer preserves the localized L² norm on the physical product chart. -/
theorem norm_l2PhysicalFrameChartProd {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 ((physicalSphereArea J).prod ρ)) :
    ‖l2PhysicalFrameChartProd ρ hJ p u‖ =
      (eLpNorm u 2 (((physicalSphereArea J).prod ρ).restrict
        (frameChartUnitHemisphere p ×ˢ univ))).toReal :=
  norm_l2ChartTransferProd _ _ _ _ ρ u

/-- The product transfer is norm-preserving on inputs supported on the physical product chart. -/
theorem norm_l2PhysicalFrameChartProd_eq_of_ae_zero_off {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 ((physicalSphereArea J).prod ρ))
    (hu : ∀ᵐ w ∂(physicalSphereArea J).prod ρ, w.1 ∉ frameChartUnitHemisphere p → u w = 0) :
    ‖l2PhysicalFrameChartProd ρ hJ p u‖ = ‖u‖ := by
  have hA := (measurableSet_frameChartUnitHemisphere p).prod (MeasurableSet.univ : MeasurableSet (univ : Set γ))
  have h : (frameChartUnitHemisphere p ×ˢ univ).indicator (u : UnitSphere × γ → ℂ)
      =ᵐ[(physicalSphereArea J).prod ρ] u := by
    filter_upwards [hu] with x hx
    by_cases hmem : x.1 ∈ frameChartUnitHemisphere p
    · exact indicator_of_mem (show x ∈ frameChartUnitHemisphere p ×ˢ univ from ⟨hmem, mem_univ _⟩) _
    · have hout : x ∉ frameChartUnitHemisphere p ×ˢ (univ : Set γ) := fun h => hmem h.1
      rw [indicator_of_notMem hout, hx hmem]
  rw [norm_l2PhysicalFrameChartProd, Lp.norm_def, ← eLpNorm_congr_ae h,
    eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]

/-- Linear L² isometry from the restricted physical product chart into planar product L². -/
noncomputable def l2PhysicalFrameChartProdIsometry {J : ℝ} (hJ : 0 < J) (p : UnitSphere) :
    Lp ℂ 2 (((physicalSphereArea J).prod ρ).restrict (frameChartUnitHemisphere p ×ˢ univ)) →ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).prod ρ) where
  toLinearMap := (l2ChartTransfer ((measurable_frameChartDirection p J).prodMap measurable_id)
    ((measurableSet_frameChartDisk J).prod MeasurableSet.univ)
    ((measurable_frameChartAreaDensity J).comp measurable_fst)
    (by rw [Measure.restrict_restrict_of_subset Subset.rfl]
        exact map_physicalFrameChart_prod ρ hJ p)).toLinearMap
  norm_map' u := by
    rw [ContinuousLinearMap.coe_coe, norm_l2ChartTransfer,
      Measure.restrict_restrict_of_subset Subset.rfl, Lp.norm_def]

/-- The restricted product isometry uses the same lift, weight, and unchanged coordinate. -/
theorem l2PhysicalFrameChartProdIsometry_coeFn {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
    (u : Lp ℂ 2 (((physicalSphereArea J).prod ρ).restrict (frameChartUnitHemisphere p ×ˢ univ))) :
    l2PhysicalFrameChartProdIsometry ρ hJ p u =ᵐ[(volume : Measure (ℝ × ℝ)).prod ρ]
      (frameChartDisk J ×ˢ (univ : Set γ)).indicator
        (fun y => (Real.sqrt (frameChartAreaDensity J y.1 : ℝ) : ℂ) *
          u (frameChartDirection p J y.1, y.2)) := by
  unfold l2PhysicalFrameChartProdIsometry
  exact l2ChartTransfer_coeFn _ _ _ _ u

end Product

section Cutoffs

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {C : ℝ}

/-- A bounded measurable real cutoff acts on a complex L² representative. -/
theorem memLp_chartCutoff {χ : α → ℝ} (hχ : Measurable χ) (hbound : ∀ x, |χ x| ≤ C)
    (u : Lp ℂ 2 μ) : MemLp (fun x => χ x • u x) 2 μ := by
  apply (Lp.memLp u).of_le_mul (c := C) (hχ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
  exact ae_of_all _ fun x => by
    change ‖χ x • u x‖ ≤ C * ‖u x‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

/-- The L² element obtained by multiplication by a bounded real chart cutoff. -/
noncomputable def chartCutoffL2 {χ : α → ℝ} (hχ : Measurable χ) (hbound : ∀ x, |χ x| ≤ C)
    (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_chartCutoff hχ hbound u).toLp (fun x => χ x • u x)

/-- Cutoff multiplication on L² has the pointwise product as its representative. -/
theorem chartCutoffL2_coeFn {χ : α → ℝ} (hχ : Measurable χ) (hbound : ∀ x, |χ x| ≤ C)
    (u : Lp ℂ 2 μ) : chartCutoffL2 hχ hbound u =ᵐ[μ] fun x => χ x • u x :=
  (memLp_chartCutoff hχ hbound u).coeFn_toLp

private theorem lintegral_enorm_sq_eq_ofReal_norm_sq (u : Lp ℂ 2 μ) :
    (∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) ∂μ) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hpow : eLpNorm u 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u)]
    simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
      Nat.cast_ofNat, ← ENNReal.rpow_mul]
    norm_num
  rw [← hpow, Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u))]

private theorem ennreal_tsum_sq_eq_one {ι : Type*} {f : ι → ℝ}
    (h : HasSum (fun i => f i ^ 2) 1) : ∑' i, ENNReal.ofReal (f i ^ 2) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg (f i)) h.summable,
    h.tsum_eq, ENNReal.ofReal_one]

/-- Each real cutoff in a square partition of unity is bounded in absolute value by one. -/
theorem abs_le_one_of_hasSum_sq_eq_one {ι : Type*} {f : ι → ℝ}
    (h : HasSum (fun i => f i ^ 2) 1) (i : ι) : |f i| ≤ 1 := by
  have hi := le_tsum (fun j => ENNReal.ofReal (f j ^ 2)) i
  rw [ennreal_tsum_sq_eq_one h, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at hi
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs, one_pow] using hi)

/-- A countable square partition of unity preserves squared L² mass after multiplication. -/
theorem hasSum_norm_chartCutoffL2_sq {ι : Type*} [Countable ι] (χ : ι → α → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hpartition : ∀ x, HasSum (fun i => χ i x ^ 2) 1)
    (u : Lp ℂ 2 μ) :
    HasSum (fun i => ‖chartCutoffL2 (hχ i)
      (fun x => abs_le_one_of_hasSum_sq_eq_one (hpartition x) i) u‖ ^ 2) (‖u‖ ^ 2) := by
  let F : ι → α → ℝ≥0∞ := fun i x => ENNReal.ofReal (χ i x ^ 2) * ‖u x‖ₑ ^ (2 : ℕ)
  have hmeas (i : ι) : Measurable (F i) :=
    ((hχ i).pow_const _).ennreal_ofReal.mul ((Lp.stronglyMeasurable u).measurable.eNorm.pow_const _)
  have hpart (x : α) : ∑' i, F i x = ‖u x‖ₑ ^ (2 : ℕ) := by
    simp only [F, ENNReal.tsum_mul_right, ennreal_tsum_sq_eq_one (hpartition x), one_mul]
  have htotal : (∑' i, ∫⁻ x, F i x ∂μ) = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [← lintegral_tsum (fun i => (hmeas i).aemeasurable)]
    simp_rw [hpart]
    exact lintegral_enorm_sq_eq_ofReal_norm_sq u
  have hpiece (i : ι) :
      (∫⁻ x, F i x ∂μ) = ENNReal.ofReal (‖chartCutoffL2 (hχ i)
        (fun x => abs_le_one_of_hasSum_sq_eq_one (hpartition x) i) u‖ ^ 2) := by
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq]
    apply lintegral_congr_ae
    filter_upwards [chartCutoffL2_coeFn (hχ i)
      (fun x => abs_le_one_of_hasSum_sq_eq_one (hpartition x) i) u] with x hx
    rw [hx]
    dsimp only [F]
    rw [← ofReal_norm (χ i x • u x), norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _),
      mul_pow, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ofReal_norm]
  simp_rw [hpiece] at htotal
  have hs := (ENNReal.summable_toReal (htotal.trans_ne ENNReal.ofReal_ne_top)).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), htotal,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hs

end Cutoffs

section ProductCutoffs

variable {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ) [SFinite ρ]
variable {J : ℝ} (hJ : 0 < J) (p : UnitSphere)
variable {χ : UnitSphere × γ → ℝ} {C : ℝ} (hχ : Measurable χ) (hbound : ∀ x, |χ x| ≤ C)

/-- The physical transfer of a jointly cut-off field evaluates the cutoff at the lifted
physical point and the unchanged coordinate. -/
theorem l2PhysicalFrameChartProd_cutoff_coeFn (u : Lp ℂ 2 ((physicalSphereArea J).prod ρ)) :
    l2PhysicalFrameChartProd ρ hJ p (chartCutoffL2 hχ hbound u)
      =ᵐ[(volume : Measure (ℝ × ℝ)).prod ρ]
      (frameChartDisk J ×ˢ (univ : Set γ)).indicator
        (fun y => (Real.sqrt (frameChartAreaDensity J y.1 : ℝ) : ℂ) *
          (χ (frameChartDirection p J y.1, y.2) • u (frameChartDirection p J y.1, y.2))) := by
  refine (l2PhysicalFrameChartProd_coeFn ρ hJ p _).trans ?_
  exact chartTransferFun_congr_ae ((measurable_frameChartDirection p J).prodMap measurable_id)
    ((measurableSet_frameChartDisk J).prod MeasurableSet.univ)
    ((measurable_frameChartAreaDensity J).comp measurable_fst) (map_physicalFrameChart_prod ρ hJ p)
    (ae_mono Measure.restrict_le_self (chartCutoffL2_coeFn hχ hbound u))

/-- Multiplication by a jointly measurable cutoff supported on the physical chart followed
by the product transfer preserves the full norm of the cut-off input. -/
theorem norm_l2PhysicalFrameChartProd_cutoff (hzero : ∀ x, x.1 ∉ frameChartUnitHemisphere p → χ x = 0)
    (u : Lp ℂ 2 ((physicalSphereArea J).prod ρ)) :
    ‖l2PhysicalFrameChartProd ρ hJ p (chartCutoffL2 hχ hbound u)‖ = ‖chartCutoffL2 hχ hbound u‖ := by
  apply norm_l2PhysicalFrameChartProd_eq_of_ae_zero_off
  filter_upwards [chartCutoffL2_coeFn hχ hbound u] with x hx
  intro hout
  rw [hx, hzero x hout, zero_smul]

/-- The chart images of a countable square partition of unity have total squared norm
equal to the original physical product L² norm squared. The cutoffs may depend jointly
on the sphere and the extra coordinate. -/
theorem hasSum_norm_l2PhysicalFrameChartProd_cutoff_sq {ι : Type*} [Countable ι]
    (center : ι → UnitSphere) (χ : ι → UnitSphere × γ → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hzero : ∀ i x, x.1 ∉ frameChartUnitHemisphere (center i) → χ i x = 0)
    (hpartition : ∀ x, HasSum (fun i => χ i x ^ 2) 1)
    (u : Lp ℂ 2 ((physicalSphereArea J).prod ρ)) :
    HasSum (fun i => ‖l2PhysicalFrameChartProd ρ hJ (center i) (chartCutoffL2 (hχ i)
      (fun x => abs_le_one_of_hasSum_sq_eq_one (hpartition x) i) u)‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [norm_l2PhysicalFrameChartProd_cutoff ρ hJ _ _ _ (hzero _)] using
    hasSum_norm_chartCutoffL2_sq χ hχ hpartition u

end ProductCutoffs

section SmoothProductCutoffs

variable {γ : Type*} [NormedAddCommGroup γ] [NormedSpace ℝ γ] [MeasurableSpace γ] [BorelSpace γ]

/-- A smooth ambient cutoff restricts to a measurable cutoff on the radius-`J` sphere product. -/
theorem measurable_chartCutoff_of_contDiff (J : ℝ) {χ : Space × γ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Measurable (fun x : UnitSphere × γ => χ (J • (x.1 : Space), x.2)) :=
  hχ.continuous.measurable.comp
    (((measurable_const_smul J).comp measurable_subtypeVal).prodMap measurable_id)

/-- A countable smooth square partition, with each cutoff supported on its chart, preserves
total squared L² mass under the weighted chart transfers. -/
theorem hasSum_norm_l2PhysicalFrameChartProd_smooth_cutoff_sq
    (ρ : Measure γ) [SFinite ρ] {J : ℝ} (hJ : 0 < J) {ι : Type*} [Countable ι]
    (center : ι → UnitSphere) (χ : ι → Space × γ → ℝ) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hzero : ∀ i (x : UnitSphere × γ), x.1 ∉ frameChartUnitHemisphere (center i) → χ i (J • (x.1 : Space), x.2) = 0)
    (hpartition : ∀ x : UnitSphere × γ, HasSum (fun i => χ i (J • (x.1 : Space), x.2) ^ 2) 1)
    (u : Lp ℂ 2 ((physicalSphereArea J).prod ρ)) :
    HasSum (fun i => ‖l2PhysicalFrameChartProd ρ hJ (center i)
      (chartCutoffL2 (measurable_chartCutoff_of_contDiff J (hχ i))
        (fun x => abs_le_one_of_hasSum_sq_eq_one (hpartition x) i) u)‖ ^ 2) (‖u‖ ^ 2) :=
  hasSum_norm_l2PhysicalFrameChartProd_cutoff_sq ρ hJ center (fun i x => χ i (J • (x.1 : Space), x.2))
    (fun i => measurable_chartCutoff_of_contDiff J (hχ i)) hzero hpartition u

end SmoothProductCutoffs

end NLW
