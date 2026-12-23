module

public import NLW.Radial.PrincipalSmallFlow
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Flows on a measured space and derivatives in `L²`

Lemma 5.6 and Lemma B.1. A continuous flow of measure-preserving maps acts on `L²` by composition.
Assume that `f` is continuous along every orbit, differentiable along it outside a countable set of
times with derivative `f'`, and that `f'` is interval integrable along every orbit
(`SmallPointFlow.Deriv`). Assume also that `f` and `f'` are square integrable and `f'` is
measurable. Then `f` has the derivative `f'` along the flow on `L²`. The space is a second-countable
Borel `R₁` space, and the measure is s-finite, locally finite and inner regular on sets of finite
measure by compact sets. The exceptional times allow the second radial derivative of a joined field,
and the first derivative of the joined multiplier, to jump at the interface.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Interval ENNReal symmDiff

namespace NLW

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A continuous one-parameter group of measure-preserving maps. -/
structure SmallPointFlow (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  /-- The map at a given time. -/
  map : ℝ → X → X
  /-- The flow is jointly continuous. -/
  continuous_map : Continuous fun p : ℝ × X => map p.1 p.2
  /-- The flow starts at the identity. -/
  map_zero : ∀ x, map 0 x = x
  /-- The group law. -/
  map_add : ∀ s t x, map (s + t) x = map t (map s x)
  /-- Every map preserves the measure. -/
  measurePreserving : ∀ t, MeasurePreserving (map t) μ μ

/-- The function `f` is continuous along the orbits of the flow, and it has the
derivative `f'` along each orbit outside a countable set of times. -/
@[expose] def SmallPointFlow.Deriv {μ : Measure X} (φ : SmallPointFlow X μ) (f f' : X → ℝ) :
    Prop :=
  ∀ x, Continuous (fun t => f (φ.map t x)) ∧
    (∃ s : Set ℝ, s.Countable ∧
      ∀ t ∉ s, HasDerivAt (fun t => f (φ.map t x)) (f' (φ.map t x)) t) ∧
    ∀ a b, IntervalIntegrable (fun t => f' (φ.map t x)) volume a b

variable {μ : Measure X}

theorem SmallPointFlow.Deriv.increment {φ : SmallPointFlow X μ} {f f' : X → ℝ}
    (h : φ.Deriv f f') (t : ℝ) (x : X) :
    f (φ.map t x) - f x = ∫ s in (0 : ℝ)..t, f' (φ.map s x) := by
  obtain ⟨hc, ⟨s, hs, hd⟩, hi⟩ := h x
  have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable
    (fun t => f (φ.map t x)) (fun t => f' (φ.map t x)) hs hc.continuousOn
    (fun r hr => hd r hr.2) (hi 0 t)
  rw [h, φ.map_zero]

variable [BorelSpace X] [R1Space X] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

-- Specialization of Mathlib's ContinuousPreimage argument to a family of maps.
private theorem tendsto_flow_symmDiff {V : Type*} [TopologicalSpace V] {g : V → C(X, X)}
    (hg : Continuous g) (hm : ∀ v, MeasurePreserving (g v) μ μ) (v : V)
    {s : Set X} (hs : NullMeasurableSet s μ) (hfin : μ s ≠ ∞) :
    Tendsto (fun a => μ ((g a ⁻¹' s) ∆ (g v ⁻¹' s))) (𝓝 v) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  wlog hso : IsOpen s generalizing s ε
  · have hp : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
    obtain ⟨U, hUo, hU, hUs⟩ := hs.exists_isOpen_symmDiff_lt hfin hp.ne'
    have hmU := hUo.measurableSet.nullMeasurableSet (μ := μ)
    filter_upwards [this hmU hU.ne _ hp hUo] with a ha
    have h1 := measure_symmDiff_le (μ := μ) (g a ⁻¹' s) (g a ⁻¹' U) (g v ⁻¹' s)
    have h2 := measure_symmDiff_le (μ := μ) (g a ⁻¹' U) (g v ⁻¹' U) (g v ⁻¹' s)
    refine h1.trans ((add_le_add_right h2 _).trans ?_)
    rw [← preimage_symmDiff, (hm a).measure_preimage (hs.symmDiff hmU), symmDiff_comm s U,
      ← preimage_symmDiff, (hm v).measure_preimage (hmU.symmDiff hs)]
    exact (add_le_add hUs.le (add_le_add ha hUs.le)).trans (by simp [← add_assoc])
  have hfin' : μ (g v ⁻¹' s) ≠ ∞ := by rwa [(hm v).measure_preimage hs]
  obtain ⟨K, hK, hKco, hKcl, hKμ⟩ :=
    ((hm v).measurable hso.measurableSet).exists_isCompact_isClosed_sdiff_lt hfin'
      (show ε / 2 ≠ 0 by simp [hε.ne'])
  filter_upwards [ContinuousMap.tendsto_nhds_compactOpen.mp (hg.tendsto v) K hKco s hso hK] with a ha
  rw [← ENNReal.add_halves ε]
  refine (measure_symmDiff_le _ K _).trans ?_
  rw [symmDiff_of_ge ha.subset_preimage, symmDiff_of_le hK]
  refine add_le_add ?_ hKμ.le
  have hKt := ne_top_of_le_ne_top hfin' (measure_mono hK)
  rw [measure_sdiff_le_iff_le_add hKcl.nullMeasurableSet ha.subset_preimage hKt,
    (hm a).measure_preimage hs, ← (hm v).measure_preimage hs,
    ← measure_sdiff_le_iff_le_add hKcl.nullMeasurableSet hK hKt]
  exact hKμ.le

/-- Composition with a continuous family of measure-preserving maps is jointly
continuous on `L²`. -/
theorem continuous_small_comp {V : Type*} [TopologicalSpace V] {g : V → X → X}
    (hg : Continuous fun p : V × X => g p.1 p.2) (hm : ∀ v, MeasurePreserving (g v) μ μ) :
    Continuous fun p : V × Lp ℝ 2 μ => Lp.compMeasurePreservingₗᵢ ℝ (g p.1) (hm p.1) p.2 := by
  let g' (v : V) : C(X, X) := ⟨g v, hg.comp (continuous_const.prodMk continuous_id)⟩
  have hg' : Continuous g' := ContinuousMap.continuous_of_continuous_uncurry _ hg
  let F (p : Lp ℝ 2 μ × V) := Lp.compMeasurePreservingₗᵢ ℝ (g p.2) (hm p.2) p.1
  have hF : Continuous F := by
    refine continuous_prod_of_dense_continuous_lipschitzWith F 1
      (Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ∞)) ?_ (fun v =>
        (Lp.compMeasurePreservingₗᵢ ℝ (g v) (hm v)).isometry.lipschitzWith)
    intro f hf
    lift f to Lp.simpleFunc ℝ 2 μ using hf
    induction f using Lp.simpleFunc.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) with
    | add hfp hgp _ ihf ihg =>
      exact (ihf.add ihg).congr fun v => (_root_.map_add
        (Lp.compMeasurePreservingₗᵢ ℝ (g v) (hm v)) _ _).symm
    | @indicatorConst c s hs hνs =>
      change Continuous fun v : V => Lp.compMeasurePreserving (g v)
        (hm v) (↑(Lp.simpleFunc.indicatorConst 2 hs hνs.ne c) : Lp ℝ 2 μ)
      simp only [Lp.simpleFunc.coe_indicatorConst, Lp.indicatorConstLp_compMeasurePreserving]
      exact continuous_indicatorConstLp_set (p := 2) (by norm_num) fun v =>
        tendsto_flow_symmDiff hg' hm v hs.nullMeasurableSet hνs.ne
  exact hF.comp (continuous_snd.prodMk continuous_fst)

/-- Composition with the maps of the flow is jointly continuous on `L²`. -/
theorem SmallPointFlow.continuous_comp (φ : SmallPointFlow X μ) : Continuous fun p : ℝ × Lp ℝ 2 μ =>
    Lp.compMeasurePreservingₗᵢ ℝ (φ.map p.1) (φ.measurePreserving p.1) p.2 :=
  continuous_small_comp φ.continuous_map φ.measurePreserving

/-- The isometric translation flow on `L²` given by composition with the flow. -/
@[expose] noncomputable def SmallPointFlow.lpFlow (φ : SmallPointFlow X μ) :
    AcousticTranslationFlow (Lp ℝ 2 μ) where
  act t := Lp.compMeasurePreservingₗᵢ ℝ (φ.map t) (φ.measurePreserving t)
  act_zero u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u (φ.measurePreserving 0)] with x hx
    exact hx.trans (congrArg u (φ.map_zero x))
  act_add s t u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u (φ.measurePreserving (s + t)),
      Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ (φ.measurePreserving t) u)
        (φ.measurePreserving s),
      (φ.measurePreserving s).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u (φ.measurePreserving t))] with x h₁ h₂ h₃
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    exact (congrArg u (φ.map_add s t x)).trans h₃.symm
  continuous_act := φ.continuous_comp

theorem SmallPointFlow.lpFlow_ae (φ : SmallPointFlow X μ) (t : ℝ) (u : Lp ℝ 2 μ) :
    φ.lpFlow.act t u =ᵐ[μ] fun x => u (φ.map t x) :=
  Lp.coeFn_compMeasurePreserving u (φ.measurePreserving t)

theorem SmallPointFlow.lpFlow_toLp (φ : SmallPointFlow X μ) (t : ℝ) {f : X → ℝ}
    (hf : MemLp f 2 μ) : φ.lpFlow.act t (hf.toLp f) =ᵐ[μ] fun x => f (φ.map t x) :=
  (φ.lpFlow_ae t _).trans
    ((φ.measurePreserving t).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

/-- Two flows that commute as maps commute on `L²`. -/
theorem SmallPointFlow.lpFlow_comm (φ ψ : SmallPointFlow X μ)
    (h : ∀ s t x, φ.map s (ψ.map t x) = ψ.map t (φ.map s x)) (s t : ℝ) (u : Lp ℝ 2 μ) :
    φ.lpFlow.act s (ψ.lpFlow.act t u) = ψ.lpFlow.act t (φ.lpFlow.act s u) := by
  apply Lp.ext
  filter_upwards [φ.lpFlow_ae s (ψ.lpFlow.act t u), ψ.lpFlow_ae t (φ.lpFlow.act s u),
    (φ.measurePreserving s).quasiMeasurePreserving.ae_eq_comp (ψ.lpFlow_ae t u),
    (ψ.measurePreserving t).quasiMeasurePreserving.ae_eq_comp (φ.lpFlow_ae s u)]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  exact h₃.trans ((congrArg u (h s t x).symm).trans h₄.symm)

omit [R1Space X] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
private theorem integrable_flow_pairing [SecondCountableTopology X] [SFinite μ]
    (φ : SmallPointFlow X μ) {f g : X → ℝ} (hfm : Measurable f) (hf : MemLp f 2 μ)
    (hgm : Measurable g) (hg : MemLp g 2 μ) (t : ℝ) :
    Integrable (Function.uncurry fun (s : ℝ) (x : X) => f (φ.map s x) * g x)
      ((volume.restrict (Ι 0 t)).prod μ) := by
  have hm : Measurable (Function.uncurry fun (s : ℝ) (x : X) => f (φ.map s x) * g x) :=
    (hfm.comp φ.continuous_map.measurable).mul (hgm.comp measurable_snd)
  have hfs (s : ℝ) : MemLp (fun x => f (φ.map s x)) 2 μ :=
    hf.comp_measurePreserving (φ.measurePreserving s)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨Eventually.of_forall fun s => (hfs s).integrable_mul hg, ?_⟩
  have hc : IsFiniteMeasure (volume.restrict (Ι 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  refine Integrable.mono' (g := fun _ => ‖hf.toLp f‖ * ‖hg.toLp g‖) (integrable_const _)
    (hm.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hn : ‖(hfs s).norm.toLp _‖ = ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (hfs s).aestronglyMeasurable, Lp.norm_toLp]
    congr 1
    exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (φ.measurePreserving s)
  have hn' : ‖hg.norm.toLp _‖ = ‖hg.toLp g‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ hg.aestronglyMeasurable, Lp.norm_toLp]
  have h := abs_real_inner_le_norm ((hfs s).norm.toLp _) (hg.norm.toLp _)
  rw [hn, hn', L2.inner_def] at h
  rw [Real.norm_eq_abs]
  refine le_trans (le_of_eq (congrArg _ (integral_congr_ae ?_))) h
  filter_upwards [(hfs s).norm.coeFn_toLp, hg.norm.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂]
  simp [Function.uncurry, mul_comm]

/-- A square integrable function with a square integrable derivative along the
orbits has this derivative along the flow on `L²`. -/
theorem SmallPointFlow.Deriv.hasDerivAt_toLp [SecondCountableTopology X] [SFinite μ]
    {φ : SmallPointFlow X μ} {f f' : X → ℝ} (h : φ.Deriv f f') (hf : MemLp f 2 μ)
    (hfm' : Measurable f') (hf' : MemLp f' 2 μ) :
    HasDerivAt (fun t => φ.lpFlow.act t (hf.toLp f)) (hf'.toLp f') 0 := by
  let v : Lp ℝ 2 μ := hf'.toLp f'
  have hc : Continuous fun t => φ.lpFlow.act t v :=
    φ.lpFlow.continuous_act.comp (continuous_id.prodMk continuous_const)
  have hinc (t : ℝ) : φ.lpFlow.act t (hf.toLp f) - hf.toLp f =
      ∫ s in (0 : ℝ)..t, φ.lpFlow.act s v := by
    refine ext_inner_right ℝ fun w => ?_
    have hgm : Measurable w := (Lp.stronglyMeasurable w).measurable
    have hR : ⟪∫ s in (0 : ℝ)..t, φ.lpFlow.act s v, w⟫_ℝ =
        ∫ s in (0 : ℝ)..t, ∫ x, f' (φ.map s x) * w x ∂μ := by
      rw [real_inner_comm]
      change (innerSL ℝ w) _ = _
      rw [← (innerSL ℝ w).intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      change ⟪w, φ.lpFlow.act s v⟫_ℝ = ∫ x, f' (φ.map s x) * w x ∂μ
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [φ.lpFlow_toLp s hf'] with x h₁
      change φ.lpFlow.act s v x = _ at h₁
      rw [h₁]
      rfl
    have hL : ⟪φ.lpFlow.act t (hf.toLp f) - hf.toLp f, w⟫_ℝ =
        ∫ x, (∫ s in (0 : ℝ)..t, f' (φ.map s x)) * w x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (φ.lpFlow.act t (hf.toLp f)) (hf.toLp f), φ.lpFlow_toLp t hf,
        hf.coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, Pi.sub_apply, h₂, h₃, h.increment t x, real_inner_comm]
      rfl
    rw [hL, hR]
    have hswap := integral_integral_swap (integrable_flow_pairing φ hfm' hf' hgm (Lp.memLp w) t)
    simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul, mul_assoc,
      ← integral_mul_const, integral_const_mul]
    rw [hswap]
  have hder := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (hf.toLp f)
  rw [φ.lpFlow.act_zero] at hder
  refine hder.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change φ.lpFlow.act t (hf.toLp f) = hf.toLp f + ∫ s in (0 : ℝ)..t, φ.lpFlow.act s v
  rw [← hinc t, add_sub_cancel]

end NLW
