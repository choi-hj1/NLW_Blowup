module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Differentiation and smoothness of integrals over compact parameter spaces -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {K H G : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure K} [IsFiniteMeasure μ]

/-- A jointly continuous integrand over a compact space of finite measure has
a continuous parameter integral. -/
theorem continuous_compact_integral {X : Type*} [TopologicalSpace X]
    {F : X → K → G} (hF : Continuous (uncurry F)) :
    Continuous (fun x ↦ ∫ k, F x k ∂μ) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (μ := μ) (k := Set.univ) isCompact_univ hF.continuousOn (fun _ _ _ hk ↦
      False.elim (hk (mem_univ _))))

/-- For jointly continuous values and parameter derivatives, the Fréchet
derivative of the compact integral is the integral of the derivatives. -/
theorem hasFDerivAt_compact_integral {F : H → K → G} {F' : H → K → H →L[ℝ] G}
    (hF : Continuous (uncurry F)) (hF' : Continuous (uncurry F'))
    (hderiv : ∀ x k, HasFDerivAt (F · k) (F' x k) x) (x : H) :
    HasFDerivAt (fun y ↦ ∫ k, F y k ∂μ) (∫ k, F' x k ∂μ) x := by
  have hD : (fun z : H × K ↦ fderiv ℝ (F · z.2) z.1) = uncurry F' :=
    funext fun z ↦ (hderiv z.1 z.2).fderiv
  have hdiff : ∀ k : K, Differentiable ℝ (F · k) :=
    fun k y ↦ (hderiv y k).differentiableAt
  have hg := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := μ) (F := F) (x₀ := x) (u := Set.univ) (k := Set.univ) (s := Set.univ)
    univ_mem isCompact_univ MeasurableSet.univ (measure_ne_top μ _) Subset.rfl
    hF.continuousOn (fun k _ ↦ (hdiff k).differentiableOn)
    (by rw [hD]; exact hF'.continuousOn)
  have hDslice : (fun k ↦ fderiv ℝ (F · k) x) = F' x :=
    funext fun k ↦ (hderiv x k).fderiv
  simpa only [Measure.restrict_univ, hDslice] using hg

/-- The integrated Fréchet derivative is continuous under the same joint
continuity hypotheses. -/
theorem continuous_fderiv_compact_integral {F : H → K → G} {F' : H → K → H →L[ℝ] G}
    (hF : Continuous (uncurry F)) (hF' : Continuous (uncurry F'))
    (hderiv : ∀ x k, HasFDerivAt (F · k) (F' x k) x) :
    Continuous (fderiv ℝ (fun y ↦ ∫ k, F y k ∂μ)) := by
  have heq : fderiv ℝ (fun y ↦ ∫ k, F y k ∂μ) = fun y ↦ ∫ k, F' y k ∂μ :=
    funext fun y ↦ (hasFDerivAt_compact_integral (μ := μ) hF hF' hderiv y).fderiv
  rw [heq]
  exact continuous_compact_integral hF'

/-- The scalar-parameter version integrates ordinary derivatives of a
Banach-valued integrand. -/
theorem hasDerivAt_compact_integral {F F' : ℝ → K → G}
    (hF : Continuous (uncurry F)) (hF' : Continuous (uncurry F'))
    (hderiv : ∀ x k, HasDerivAt (F · k) (F' x k) x) (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ k, F y k ∂μ) (∫ k, F' x k ∂μ) x := by
  let D : ℝ → K → ℝ →L[ℝ] G :=
    fun t k ↦ ContinuousLinearMap.toSpanSingleton ℝ (F' t k)
  have hD : Continuous (uncurry D) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ G).continuous.comp hF'
  have hDi : Integrable (D x) μ := (hD.uncurry_left x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h := (hasFDerivAt_compact_integral (μ := μ) hF hD
    (fun t k ↦ (hderiv t k).hasFDerivAt) x).hasDerivAt
  rwa [ContinuousLinearMap.integral_apply hDi, show (fun k ↦ D x k 1) = F' x from
    funext fun k ↦ one_smul ℝ (F' x k)] at h

/-- A smooth function of a parameter and an ambient variable remains smooth
in the parameter after integration over a compact space mapped continuously
into the ambient space. -/
theorem contDiff_compact_integral_image {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {F : H → V → G} {A : K → V} {n : ℕ∞} (hA : Continuous A)
    (hF : ContDiff ℝ n (uncurry F)) : ContDiff ℝ n (fun x ↦ ∫ k, F x (A k) ∂μ) := by
  let ν := μ.map A
  let _ : IsFiniteMeasure ν := μ.isFiniteMeasure_map A
  have hK : IsCompact (range A) := isCompact_range hA
  have hae : ∀ᵐ y ∂ν, y ∈ range A :=
    (ae_map_iff hA.measurable.aemeasurable hK.measurableSet).mpr
      (Eventually.of_forall fun k ↦ mem_range_self k)
  have hν : ν.restrict (range A) = ν := Measure.restrict_eq_self_of_ae_mem hae
  have hsmooth : ContDiff ℝ n (fun x ↦ ∫ y in range A, F x y ∂ν) :=
    hF.parametric_integral hK Subset.rfl (measure_ne_top ν _)
  have heq (x : H) : (∫ y in range A, F x y ∂ν) = ∫ k, F x (A k) ∂μ := by
    rw [hν]
    apply integral_map hA.measurable.aemeasurable
    have hFx : ContinuousOn (F x) (range A) := (hF.continuous.uncurry_left x).continuousOn
    have hmeas := hFx.aestronglyMeasurable_of_subset_isCompact
      (μ := ν) hK hK.measurableSet Subset.rfl
    rwa [hν] at hmeas
  simpa only [heq] using hsmooth

/-- Smoothness of translated compact averages. -/
theorem contDiff_compact_integral_add [MeasurableSpace H] [BorelSpace H]
    {f : H → G} {A : K → H} {n : ℕ∞} (hf : ContDiff ℝ n f) (hA : Continuous A) :
    ContDiff ℝ n (fun x ↦ ∫ k, f (x + A k) ∂μ) :=
  contDiff_compact_integral_image (F := fun x y ↦ f (x + y)) hA
    (hf.comp (contDiff_fst.add contDiff_snd))

/-- Smoothness in time and position of the averages of a smooth function
over translated and dilated compact sets. -/
theorem contDiff_compact_integral_add_smul [MeasurableSpace H] [BorelSpace H]
    {f : H → G} {A : K → H} {n : ℕ∞} (hf : ContDiff ℝ n f) (hA : Continuous A) :
    ContDiff ℝ n (fun z : ℝ × H ↦ ∫ k, f (z.2 + z.1 • A k) ∂μ) :=
  contDiff_compact_integral_image (F := fun (z : ℝ × H) y ↦ f (z.2 + z.1 • y)) hA
    (hf.comp ((contDiff_snd.comp contDiff_fst).add
      ((contDiff_fst.comp contDiff_fst).smul contDiff_snd)))

end NLW
