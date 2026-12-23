module

public import NLW.Radial.JoinedIntegratedWave

import all NLW.Radial.JoinedShellWaveGain
import all NLW.Radial.SphereChartMultiplier
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.JoinedFullDomainForm

/-! # Native shell realizations for the wave test of Lemma 5.5

The physical chart acts on representatives by the same square-root surface density
for the field and for its load. Phase differentiation takes place before the
signed phase integration, not by a skew-adjointness assertion on a single fibre.
-/

public section

open MeasureTheory Set Filter
open scoped InnerProductSpace SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))

/-- Proposition 5.7, (5.40): an explicit representative of the physical localized chart. This
applies to the physical wave load as well as the radial field. -/
theorem l2ShellWaveChart_cutoff_rep {J : ℝ} (hJ : 0 < J) (y : UnitSphere)
    (χ : UnitSphere × ℝ → ℝ) (hχ : Measurable χ) (hχb : ∀ z, |χ z| ≤ 1)
    (u : Shell[J]) {f : UnitSphere × ℝ → ℂ}
    (hf : u =ᵐ[(physicalSphereArea J).prod (volume : Measure ℝ)] f) :
    l2ChartMap (l2ShellWaveChart hJ y) χ hχ hχb u =ᵐ[volume]
      fun v : Space => (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
        (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
          ((χ (frameChartDirection y J z.1, z.2) : ℂ) *
            f (frameChartDirection y J z.1, z.2))) (((v 1, v 2) : ℝ × ℝ), v 0) := by
  let ρ := (volume : Measure ℝ)
  let T := Prod.map (frameChartDirection y J) (id : ℝ → ℝ)
  let D := frameChartDisk J ×ˢ (univ : Set ℝ)
  let d := fun z : (ℝ × ℝ) × ℝ => frameChartAreaDensity J z.1
  have he : (l2ChartCutoff χ hχ hχb u : UnitSphere × ℝ → ℂ) =ᵐ[(physicalSphereArea J).prod ρ]
      fun z => (χ z : ℂ) * f z := by
    filter_upwards [l2ChartCutoff_coeFn χ hχ hχb u, hf] with z h₁ h₂
    rw [h₁, h₂, smul_eq_mul]
  have hc := chartTransferFun_congr_ae
    (show Measurable T from (measurable_frameChartDirection y J).prodMap measurable_id)
    (show MeasurableSet D from (measurableSet_frameChartDisk J).prod MeasurableSet.univ)
    (show Measurable d from (measurable_frameChartAreaDensity J).comp measurable_fst)
    (map_physicalFrameChart_prod ρ hJ y) (ae_mono Measure.restrict_le_self he)
  rw [l2ChartMap_apply, ← l2ChartCutoff_apply χ hχ hχb u]
  refine (l2ShellWaveChart_coeFn hJ y _).trans ?_
  exact measurePreserving_shellWaveCoordinates.quasiMeasurePreserving.ae_eq_comp hc

section Fubini

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
  [SecondCountableTopology (Lp E 2 ν)]

private noncomputable def nativeLpSlice (f : X × Y → E) (x : X) : Lp E 2 ν :=
  by
    classical
    exact if h : MemLp (fun y => f (x, y)) 2 ν then h.toLp _ else 0

private theorem nativeLpSlice_ae {f : X × Y → E} {x : X}
    (h : MemLp (fun y => f (x, y)) 2 ν) :
    nativeLpSlice ν f x =ᵐ[ν] fun y => f (x, y) := by
  rw [nativeLpSlice, dite_eq_left h]
  exact h.coeFn_toLp

private theorem ae_nativeLpSlice_mem {f : X × Y → E} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
  have h := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [h.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hx

private theorem measurable_of_dist_joinedNativeBasic {H : Type*} [MetricSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {u : X → H}
    (hu : ∀ v : H, Measurable (fun x => dist (u x) v)) : Measurable u := by
  apply measurable_of_isOpen
  intro s hs
  let I := {p : H × ℝ // Metric.ball p.1 p.2 ⊆ s}
  have he : s = ⋃ p : I, Metric.ball p.1.1 p.1.2 := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
      exact mem_iUnion.mpr ⟨⟨(x, r), hsub⟩, Metric.mem_ball_self hr⟩
    · exact iUnion_subset fun p => p.2
  obtain ⟨t, ht, ht'⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : I => Metric.ball p.1.1 p.1.2) (fun _ => Metric.isOpen_ball)
  rw [he, ← ht', preimage_iUnion₂]
  exact MeasurableSet.biUnion ht fun p _ => measurableSet_lt (hu p.1.1) measurable_const

private theorem aestronglyMeasurable_nativeLpSlice {f : X × Y → E} (hf : Measurable f) :
    AEStronglyMeasurable (nativeLpSlice ν f) μ := by
  classical
  borelize (↥(Lp E 2 ν))
  apply Measurable.aestronglyMeasurable
  show Measurable (nativeLpSlice ν f)
  let s := {x | MemLp (fun y => f (x, y)) 2 ν}
  have hs : MeasurableSet s := by
    have h (x : X) : AEStronglyMeasurable (fun y => f (x, y)) ν :=
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have he (x : X) : x ∈ s ↔ (∫⁻ y, ‖f (x, y)‖ₑ ^ (2 : ℕ) ∂ν) < ⊤ := by
      change MemLp _ _ _ ↔ _
      have hm : AEStronglyMeasurable (fun y => ‖f (x, y)‖ ^ 2) ν := (h x).norm.pow 2
      rw [memLp_two_iff_integrable_sq_norm (h x), Integrable, and_iff_right hm]
      simp only [HasFiniteIntegral, eNorm_pow, eNorm_norm]
    rw [show s = {x | (∫⁻ y, ‖f (x, y)‖ₑ ^ (2 : ℕ) ∂ν) < ⊤} from Set.ext he]
    exact measurableSet_lt (hf.eNorm.pow_const _).lintegral_prod_right' measurable_const
  apply measurable_of_dist_joinedNativeBasic
  intro v
  let g := fun z : X × Y => f z - v z.2
  have hg : Measurable g := hf.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  have he : (fun x => dist (nativeLpSlice ν f x) v) =
      s.piecewise (fun x => Real.sqrt (∫ y, ‖g (x, y)‖ ^ 2 ∂ν)) (fun _ => dist 0 v) := by
    funext x
    by_cases hx : x ∈ s
    · rw [piecewise_eq_of_mem s _ _ hx, dist_eq_norm, Lp.norm_def, toReal_eLpNorm,
        lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable _), Real.sqrt_eq_rpow]
      norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
      congr 1
      apply integral_congr_ae
      filter_upwards [(Lp.coeFn_sub (nativeLpSlice ν f x) v).trans
        ((nativeLpSlice_ae ν hx).sub (Filter.EventuallyEq.rfl : (v : Y → E) =ᵐ[ν] v))]
        with y hy
      rw [hy]
      rfl
    · rw [piecewise_eq_of_notMem s _ _ hx, nativeLpSlice,
        dite_eq_right (show ¬ MemLp (fun y => f (x, y)) 2 ν from hx)]
  rw [he]
  exact (Real.continuous_sqrt.measurable.comp (hg.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable).piecewise hs measurable_const

private theorem norm_two_eq_sqrt {Z F : Type*} [MeasurableSpace Z] [NormedAddCommGroup F]
    {κ : Measure Z} (u : Lp F 2 κ) : ‖u‖ = √(∫ z, ‖u z‖ ^ 2 ∂κ) := by
  rw [Lp.norm_def, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable u), Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

private theorem nativeLpSlice_memLp (f : Lp E 2 (μ.prod ν)) :
    MemLp (nativeLpSlice ν f) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_nativeLpSlice μ ν (Lp.stronglyMeasurable f).measurable)).mpr
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  apply hi.integral_prod_left.congr
  filter_upwards [ae_nativeLpSlice_mem μ ν (Lp.memLp f)] with x hx
  rw [norm_two_eq_sqrt, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact integral_congr_ae ((nativeLpSlice_ae ν hx).symm.mono fun _ h => congrArg (fun z : E => ‖z‖ ^ 2) h)

private noncomputable def nativeLpCurry (f : Lp E 2 (μ.prod ν)) : Lp (Lp E 2 ν) 2 μ :=
  (nativeLpSlice_memLp μ ν f).toLp _

private theorem nativeLpCurry_ae (f : Lp E 2 (μ.prod ν)) {g : X × Y → E}
    (hg : f =ᵐ[μ.prod ν] g) : ∀ᵐ x ∂μ, nativeLpCurry μ ν f x =ᵐ[ν] fun y => g (x, y) := by
  filter_upwards [(nativeLpSlice_memLp μ ν f).coeFn_toLp,
    ae_nativeLpSlice_mem μ ν (Lp.memLp f), Measure.ae_ae_eq_curry_of_prod hg] with x h₁ h₂ h₃
  change nativeLpCurry μ ν f x = nativeLpSlice ν f x at h₁
  rw [h₁]
  exact (nativeLpSlice_ae ν h₂).trans h₃

/-- Fubini's isometry into iterated `L²`, with the outer variable first. -/
noncomputable def joinedLpCurry :
    Lp E 2 (μ.prod ν) →ₗᵢ[ℝ] Lp (Lp E 2 ν) 2 μ where
  toFun := nativeLpCurry μ ν
  map_add' f g := by
    apply Lp.ext
    filter_upwards [nativeLpCurry_ae μ ν _ (Lp.coeFn_add f g),
      nativeLpCurry_ae μ ν f Filter.EventuallyEq.rfl,
      nativeLpCurry_ae μ ν g Filter.EventuallyEq.rfl,
      Lp.coeFn_add (nativeLpCurry μ ν f) (nativeLpCurry μ ν g)] with x h₁ h₂ h₃ h₄
    rw [h₄]
    exact Lp.ext (h₁.trans ((Lp.coeFn_add _ _).trans (h₂.add h₃)).symm)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [nativeLpCurry_ae μ ν _ (Lp.coeFn_smul c f),
      nativeLpCurry_ae μ ν f Filter.EventuallyEq.rfl,
      Lp.coeFn_smul c (nativeLpCurry μ ν f)] with x h₁ h₂ h₃
    rw [RingHom.id_apply, h₃]
    exact Lp.ext (h₁.trans ((Lp.coeFn_smul c _).trans (h₂.const_smul c)).symm)
  norm_map' f := by
    rw [norm_two_eq_sqrt, norm_two_eq_sqrt f,
      integral_prod _ ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))]
    congr 1
    apply integral_congr_ae
    filter_upwards [nativeLpCurry_ae μ ν f Filter.EventuallyEq.rfl] with x hx
    rw [norm_two_eq_sqrt, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact integral_congr_ae (hx.mono fun _ hy => congrArg (fun z : E => ‖z‖ ^ 2) hy)

/-- The Fubini isometry reads back the slices of any joint representative. -/
theorem joinedLpCurry_ae (f : Lp E 2 (μ.prod ν)) {g : X × Y → E}
    (hg : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ x ∂μ, joinedLpCurry μ ν f x =ᵐ[ν] fun y => g (x, y) :=
  nativeLpCurry_ae μ ν f hg

private theorem surjective_joinedLpCurry :
    Function.Surjective (joinedLpCurry (E := E) μ ν) := by
  classical
  let C := joinedLpCurry (E := E) μ ν
  have hclosed : IsClosed (Set.range C) := C.isometry.isClosedEmbedding.isClosed_range
  intro u
  borelize (↥(Lp E 2 ν))
  refine Lp.induction (by norm_num) (fun w => w ∈ Set.range C) ?_ ?_ hclosed u
  · intro v s hs hμs
    let f : X × Y → E := (Prod.fst ⁻¹' s).indicator (fun z => v z.2)
    have hm : AEStronglyMeasurable f (μ.prod ν) :=
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).aestronglyMeasurable.indicator
        (measurable_fst hs)
    have hν := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    have hF : MemLp f 2 (μ.prod ν) := by
      apply (memLp_two_iff_integrable_sq_norm hm).mpr
      apply (integrable_prod_iff (hm.norm.pow 2)).mpr
      have h (x : X) : (fun y => f (x, y)) = if x ∈ s then (v : Y → E) else 0 := by
        classical
        funext y
        by_cases hx : x ∈ s <;> simp [f, hx]
      refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
      · change Integrable (fun y => ‖(fun z => f (x, z)) y‖ ^ 2) ν
        rw [h x]
        split_ifs
        · exact hν
        · simp
      · let c := ∫ y, |‖v y‖ ^ 2| ∂ν
        have hc : IntegrableOn (fun _ : X => c) s μ := integrableOn_const hμs.ne
        refine (hc.integrable_indicator hs).congr (Filter.Eventually.of_forall fun x => ?_)
        change s.indicator (fun _ => c) x = ∫ y, |‖(fun z => f (x, z)) y‖ ^ 2| ∂ν
        rw [h x]
        by_cases hx : x ∈ s <;> simp [c, hx]
    refine ⟨hF.toLp f, Lp.ext ?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst]
    filter_upwards [joinedLpCurry_ae μ ν _ hF.coeFn_toLp,
      (indicatorConstLp_coeFn : indicatorConstLp 2 hs hμs.ne v =ᵐ[μ] s.indicator (fun _ => v))]
      with x hx hy
    change C (hF.toLp f) x = _
    rw [hy]
    apply Lp.ext
    by_cases hxs : x ∈ s
    · simpa [f, hxs] using hx
    · rw [indicator_of_notMem hxs]
      have hz : (fun y => f (x, y)) =ᵐ[ν] (0 : Y → E) :=
        Filter.Eventually.of_forall fun y => by simp [f, hxs]
      exact hx.trans (hz.trans (Lp.coeFn_zero E 2 ν).symm)
  · rintro f g hf hg _ ⟨F, rflF⟩ ⟨G, rflG⟩
    exact ⟨F + G, by rw [map_add, rflF, rflG]⟩

/-- Fubini identifies joint and iterated `L²` in both directions. -/
noncomputable def joinedLpCurryEquiv :
    Lp E 2 (μ.prod ν) ≃ₗᵢ[ℝ] Lp (Lp E 2 ν) 2 μ :=
  LinearIsometryEquiv.ofSurjective (joinedLpCurry μ ν) (surjective_joinedLpCurry μ ν)

end Fubini

section NativePhase

private theorem separable_continuousMap_compact {Z F : Type*} [MetricSpace Z] [CompactSpace Z]
    [NormedAddCommGroup F] [SecondCountableTopology F] :
    TopologicalSpace.SeparableSpace C(Z, F) := by
  classical
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have hp (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hcover (n : ℕ) : ∃ t : Finset Z, (univ : Set Z) ⊆ ⋃ z ∈ t, Metric.ball z (r n) :=
    isCompact_univ.elim_finite_subcover (fun z => Metric.ball z (r n))
      (fun _ => Metric.isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hp n)⟩)
  choose t ht using hcover
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense F
  letI := hD.to_subtype
  let I := Σ n : ℕ, Σ k : ℕ, (↥(t n) → D)
  let P (i : I) (f : C(Z, F)) : Prop :=
    ∀ z : ↥(t i.1), ∀ x ∈ Metric.ball (z : Z) (r i.1), dist (f x) (i.2.2 z : F) ≤ r i.2.1
  let G (i : I) : C(Z, F) := if h : ∃ f, P i f then h.choose else 0
  refine ⟨⟨range G, countable_range G, ?_⟩⟩
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (map_continuous f)) (r k / 2)
      (half_pos (hp k))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hnear (z : ↥(t n)) : ∃ v : D, dist (f z) v < r k / 2 := by
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (hDd (f z)) _ (by positivity : 0 < r k / 2)
    exact ⟨⟨v, hv⟩, hdist⟩
  choose q hq using hnear
  let i : I := ⟨n, k, q⟩
  have hP : P i f := by
    intro z x hx
    have hh := hmod (lt_trans (Metric.mem_ball.mp hx) hn)
    change dist (f x) (q z : F) ≤ r k
    exact (dist_triangle (f x) (f z) (q z : F)).trans
      ((add_le_add hh.le (hq z).le).trans_eq (add_halves _))
  have hG : P i (G i) := by
    dsimp only [G]
    rw [dite_eq_left (show ∃ f, P i f from ⟨f, hP⟩)]
    exact Classical.choose_spec (show ∃ f, P i f from ⟨f, hP⟩)
  refine ⟨G i, mem_range_self _, lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ 2 * r k)).2 ?_) ?_⟩
  · intro x
    obtain ⟨z, hz⟩ := mem_iUnion.mp (ht n (mem_univ x))
    obtain ⟨hzt, hzx⟩ := mem_iUnion.mp hz
    let z' : ↥(t n) := ⟨z, hzt⟩
    have h₁ : dist (f x) (q z' : F) ≤ r k := hP z' x hzx
    have h₂ : dist (G i x) (q z' : F) ≤ r k := hG z' x hzx
    exact (dist_triangle (f x) (q z' : F) (G i x)).trans
      ((add_le_add h₁ ((dist_comm _ _).trans_le h₂)).trans_eq (two_mul _).symm)
  · change 2 * r k < ε
    have hh : r k < ε / 3 := hk
    linarith only [hh, hε]

private theorem secondCountableLp_compact {Z F : Type*} [MetricSpace Z]
    [SecondCountableTopology Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    (κ : Measure Z) [IsFiniteMeasure κ] [κ.WeaklyRegular] :
    SecondCountableTopology (Lp F 2 κ) := by
  letI : TopologicalSpace.SeparableSpace C(Z, F) := separable_continuousMap_compact
  letI : TopologicalSpace.SeparableSpace (Lp F 2 κ) :=
    (ContinuousMap.toLp_denseRange F κ ℝ (by norm_num : (2 : ENNReal) ≠ ⊤)).separableSpace
      (ContinuousMap.toLp 2 κ ℝ).continuous
  exact UniformSpace.secondCountable_of_separable _

@[expose] noncomputable def nativeIntervalMeasure (a b : ℝ) : Measure (Icc a b) :=
  (volume : Measure ℝ).comap Subtype.val

private theorem measurePreserving_nativeInterval (a b : ℝ) :
    MeasurePreserving (Subtype.val : Icc a b → ℝ) (nativeIntervalMeasure a b)
      (shellIntervalMeasure a b) := by
  rw [shellIntervalMeasure, restrict_Ioc_eq_restrict_Icc]
  exact measurePreserving_subtypeVal measurableSet_Icc

local instance instFiniteShellIntervalJoinedNativeBasic (a b : ℝ) :
    IsFiniteMeasure (shellIntervalMeasure a b) := by
  unfold shellIntervalMeasure
  infer_instance

local instance instFiniteNativeIntervalJoinedNativeBasic (a b : ℝ) :
    IsFiniteMeasure (nativeIntervalMeasure a b) := by
  have h := measurePreserving_nativeInterval a b
  apply (Measure.isFiniteMeasure_map_iff h.measurable.aemeasurable).mp
  rw [h.map_eq]
  infer_instance

local notation "Phase" => outerTorusMeasure
local notation "Angular[" S "]" => physicalSphereArea S
local notation "Spatial[" a "," b "," S "]" => Measure.prod (Angular[S]) (nativeIntervalMeasure a b)

private theorem measurePreserving_nativePhaseReorder (a b S : ℝ) :
    MeasurePreserving (fun z : OuterTorus × (UnitSphere × Icc a b) =>
      ((z.2.2 : ℝ), z.1, z.2.1)) (Measure.prod Phase (Spatial[a,b,S]))
      ((shellIntervalMeasure a b).prod (Measure.prod Phase (Angular[S]))) :=
  ((measurePreserving_nativeInterval a b).prod (MeasurePreserving.id _)).comp
    (Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc _ _ _).symm)

private noncomputable def nativeComplexL2 {Z : Type*} [MeasurableSpace Z] (κ : Measure Z) :
    Lp ℝ 2 κ →ₗᵢ[ℝ] Lp ℂ 2 κ where
  toLinearMap := Complex.ofRealCLM.compLpₗ 2 κ
  norm_map' f := by
    apply Complex.ofRealCLM.norm_compLp_of_isometry _ f
    exact Complex.isometry_ofReal

private theorem measurePreserving_nativePhase (a b S : ℝ) :
    MeasurePreserving (fun z : OuterTorus × (UnitSphere × Icc a b) =>
      ((z.2.2 : ℝ), z.1, z.2.1)) (Measure.prod Phase (Spatial[a,b,S]))
      ((shellIntervalMeasure a b).prod (joinedAngularArea S • outerTransverseMeasure)) := by
  have harea : joinedAngularArea S • outerTransverseMeasure =
      Measure.prod Phase (Angular[S]) := sphereArea_eq S
  rw [harea]
  exact measurePreserving_nativePhaseReorder a b S

local instance instCompactIntervalJoinedNativeBasic (a b : ℝ) : CompactSpace (Icc a b) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

local instance instCompactSphereJoinedNativeBasic : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance instSecondCountableTransverseJoinedNativeBasic (S : ℝ) :
    SecondCountableTopology (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) :=
  secondCountableLp_compact _

local instance instSecondCountableSpatialJoinedNativeBasic (a b S : ℝ) :
    SecondCountableTopology (Lp ℂ 2 (Spatial[a,b,S])) := secondCountableLp_compact _

private noncomputable def nativeShellCurry (a b S : ℝ) :=
  joinedLpCurryEquiv (E := ℝ) (shellIntervalMeasure a b) (joinedAngularArea S • outerTransverseMeasure)

/-- Proposition 5.7, (5.40): regroup the real native shell into complex spatial fibres at fixed
phase. The angular area is the physical one; the spatial radius is taken on the compact interval,
with no derivative of an extension. -/
noncomputable def joinedNativePhaseSlice (a b S : ℝ) : JoinedPhysicalShellScalarL2 a b S →ₗᵢ[ℝ]
    Lp (Lp ℂ 2 (Spatial[a,b,S])) 2 Phase :=
  (joinedLpCurry Phase (Spatial[a,b,S])).comp
    ((nativeComplexL2 _).comp ((Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_nativePhase a b S)).comp
      (nativeShellCurry a b S).symm.toLinearIsometry))

/-- Read back a jointly measurable physical representative in the native phase
fibres. The two successive almost-everywhere quantifiers are in phase-first order. -/
theorem joinedNativePhaseSlice_ae {a b S : ℝ} (u : JoinedPhysicalShellScalarL2 a b S)
    {f : ℝ × (OuterTorus × UnitSphere) → ℝ} (hf : Measurable f)
    (hu : ∀ᵐ x ∂shellIntervalMeasure a b, u x =ᵐ[joinedAngularArea S • outerTransverseMeasure]
      fun z => f (x, z)) :
    ∀ᵐ θ ∂Phase, joinedNativePhaseSlice a b S u θ =ᵐ[Spatial[a,b,S]]
      fun z => (f (z.2, θ, z.1) : ℂ) := by
  let A := nativeShellCurry a b S
  let U := A.symm u
  have ha : ∀ᵐ x ∂shellIntervalMeasure a b,
      u x =ᵐ[joinedAngularArea S • outerTransverseMeasure] fun z => U (x, z) := by
    have h := joinedLpCurry_ae (shellIntervalMeasure a b) (joinedAngularArea S • outerTransverseMeasure)
      U (Filter.EventuallyEq.rfl : U =ᵐ[_] U)
    change ∀ᵐ x ∂shellIntervalMeasure a b,
      A U x =ᵐ[joinedAngularArea S • outerTransverseMeasure] fun z => U (x, z) at h
    rwa [show A U = u from A.apply_symm_apply u] at h
  have hU : U =ᵐ[(shellIntervalMeasure a b).prod (joinedAngularArea S • outerTransverseMeasure)] f :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable U).measurable hf)).mpr
      (ha.mp (hu.mono fun _ h₁ h₂ => h₂.symm.trans h₁))
  let hm := measurePreserving_nativePhase a b S
  let V := Lp.compMeasurePreservingₗᵢ ℝ _ hm U
  have hV : V =ᵐ[Measure.prod Phase (Spatial[a,b,S])] fun z => f (z.2.2, z.1, z.2.1) :=
    (Lp.coeFn_compMeasurePreserving U hm).trans (hm.quasiMeasurePreserving.ae_eq_comp hU)
  have hC : nativeComplexL2 _ V =ᵐ[Measure.prod Phase (Spatial[a,b,S])]
      fun z => (f (z.2.2, z.1, z.2.1) : ℂ) := by
    have he := Complex.ofRealCLM.coeFn_compLp V
    filter_upwards [he, hV] with z hz hv
    change (Complex.ofRealCLM.compLp V) z = _
    exact hz.trans (congrArg (fun x : ℝ => (x : ℂ)) hv)
  exact joinedLpCurry_ae Phase (Spatial[a,b,S]) (nativeComplexL2 _ V) hC

private theorem joinedNativePhaseSlice_modal_aux {a b S : ℝ} (hab : a ≤ b)
    (u : JoinedPhysicalShellScalarL2 a b S) (m : ℤ × ℤ) {Y : Space → ℝ}
    (hY : Continuous Y) {A : ℝ → ℂ} (hA : ContinuousOn A (Icc a b))
    (hu : u =ᵐ[shellIntervalMeasure a b] (joinedShellModalSlice S m hY ∘ A)) :
    ∀ᵐ θ ∂Phase, joinedNativePhaseSlice a b S u θ =ᵐ[Spatial[a,b,S]]
      fun z => (matchedTorusPair m θ (Y z.1) (A z.2) : ℂ) := by
  let clamp := fun x : ℝ => max a (min b x)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hc' (x : ℝ) : clamp x ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hmem (x : ℝ) (hx : x ∈ Icc a b) : clamp x = x := by
    change max a (min b x) = x
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let f := fun z : ℝ × (OuterTorus × UnitSphere) =>
    matchedTorusPair m z.2.1 (Y z.2.2) (A (clamp z.1))
  have hAc : Continuous (A ∘ clamp) := continuousOn_univ.mp
    (hA.comp hc.continuousOn (fun x _ => hc' x))
  have hf : Continuous f := continuousOn_univ.mp <| by
    exact (continuousOn_matchedTorusPair_transverse (S := univ) hAc.continuousOn m hY).mono
      (fun z _ => ⟨mem_univ z.1, mem_univ z.2⟩)
  have hstrip : ∀ᵐ x ∂shellIntervalMeasure a b, x ∈ Icc a b :=
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))).mono
      fun _ hx => Ioc_subset_Icc_self hx
  have h := joinedNativePhaseSlice_ae u hf.measurable (by
    filter_upwards [hu, hstrip] with x hx hx'
    rw [hx]
    simpa only [f, Function.comp_apply, hmem x hx'] using joinedShellModalSlice_ae_eq S m hY (A x))
  exact h.mono fun θ hθ => hθ.mono fun z hz => by simpa only [f, hmem z.2 z.2.property] using hz

/-- Proposition 5.7, (5.40): the three native scalar slots read back, at fixed phase, as the
separated value, radial derivative and slow time derivative. -/
theorem JoinedSmoothJetMode.joinedNativePhaseSlice_jet {R a b S ε : ℝ} {Ω : ℝ × ℝ}
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) (i : Fin 3) :
    let A := ![p.shellValue, p.shellRadial,
      fun x => Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ) * p.shellValue x] i
    ∀ᵐ θ ∂Phase, joinedNativePhaseSlice a b S ((p.jet ε Ω S hR hab).snd.fst i) θ
      =ᵐ[Spatial[a,b,S]] fun z => (matchedTorusPair p.frequency θ (p.harmonic z.1) (A z.2) : ℂ) := by
  intro A
  apply joinedNativePhaseSlice_modal_aux hab.le _ p.frequency p.solid.contDiff.continuous
    (A := A) ?_
  · exact p.shellScalar_ae hR hab i
  · fin_cases i
    · exact p.shell_smooth.continuousOn
    · exact p.shellRadial_continuousOn hab
    · exact p.shell_smooth.continuousOn.const_mul _

/-- The separated amplitude of the *wave* part of the native load, without
radial divergence, damping, or the small coefficient errors. -/
noncomputable def JoinedSmoothJetMode.nativeWaveLoadAmplitude {R a b : ℝ}
    (p : JoinedSmoothJetMode R a b) (ε S : ℝ) (Ω : ℝ × ℝ) (x : ℝ) : ℂ :=
  (Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ)) * p.shellRadial x +
    (((S ^ 2)⁻¹ / 4 * (-(p.degree : ℝ) * (p.degree + 1)) : ℝ) : ℂ) * p.shellValue x

/-- Proposition 5.7, (5.40): the native modal wave load is exactly `∂_Ω U + Δ_* F / 4`, with the
actual phase direction and spherical eigenvalue. -/
theorem JoinedSmoothJetMode.nativeWaveLoadAmplitude_eq {R a b S ε : ℝ} {Ω : ℝ × ℝ}
    (p : JoinedSmoothJetMode R a b) (hε : ε ≠ 0) (θ : OuterTorus) (y : UnitSphere) (x : ℝ) :
    let F := fun (φ : OuterTorus) (w : UnitSphere) =>
      matchedTorusPair p.frequency φ (p.harmonic w) (p.shellValue x)
    let U := fun (φ : OuterTorus) => matchedTorusPair p.frequency φ (p.harmonic y) (p.shellRadial x)
    matchedTorusPair p.frequency θ (p.harmonic y) (p.nativeWaveLoadAmplitude ε S Ω x) =
      deriv (fun t => U (θ + outerPhaseShift (ε • ballPhysicalTorusVelocity Ω ε) t)) 0 +
        (S ^ 2)⁻¹ / 4 * sphereLaplacian (F θ) y := by
  intro F U
  have hd := (hasDerivAt_matchedTorusPair_shellFlow p.frequency Ω hε θ
    (p.harmonic y) (p.shellRadial x) 0).deriv
  rw [outerPhaseShift_zero, add_zero] at hd
  change deriv (fun t => U (θ + outerPhaseShift (ε • ballPhysicalTorusVelocity Ω ε) t)) 0 = _ at hd
  rw [hd, show sphereLaplacian (F θ) y = _ from
      p.solid.sphereLaplacian_matchedTorusPair p.frequency θ (p.shellValue x) y]
  rw [JoinedSmoothJetMode.nativeWaveLoadAmplitude, matchedTorusPair_add_amplitude,
    matchedTorusPair_real_mul]
  ring

private theorem JoinedSmoothJetMode.nativeWaveLoadAmplitude_continuousOn {R a b : ℝ}
    (p : JoinedSmoothJetMode R a b) (hab : a < b) (ε S : ℝ) (Ω : ℝ × ℝ) :
    ContinuousOn (p.nativeWaveLoadAmplitude ε S Ω) (Icc a b) :=
  ((p.shellRadial_continuousOn hab).const_mul _).add (p.shell_smooth.continuousOn.const_mul _)

/-- The wave load class in the native shell measure for one smooth joined mode. -/
noncomputable def JoinedSmoothJetMode.nativeWaveLoad {R a b : ℝ} (p : JoinedSmoothJetMode R a b)
    (hab : a < b) (ε S : ℝ) (Ω : ℝ × ℝ) : JoinedPhysicalShellScalarL2 a b S :=
  (joined_shell_memLp_of_continuousOn ((p.shellSlice S).continuous.comp_continuousOn
    (p.nativeWaveLoadAmplitude_continuousOn hab ε S Ω))).toLp
    (p.shellSlice S ∘ p.nativeWaveLoadAmplitude ε S Ω)

/-- Proposition 5.7, (5.40): the native wave-load class slices to its physical modal amplitude, with
the same normalization as the radial field. -/
theorem JoinedSmoothJetMode.joinedNativePhaseSlice_load {R a b : ℝ} (p : JoinedSmoothJetMode R a b)
    (hab : a < b) (ε S : ℝ) (Ω : ℝ × ℝ) :
    ∀ᵐ θ ∂Phase, joinedNativePhaseSlice a b S (p.nativeWaveLoad hab ε S Ω) θ =ᵐ[Spatial[a,b,S]]
      fun z => (matchedTorusPair p.frequency θ (p.harmonic z.1) (p.nativeWaveLoadAmplitude ε S Ω z.2) : ℂ) :=
  joinedNativePhaseSlice_modal_aux hab.le _ _ p.solid.contDiff.continuous
    (p.nativeWaveLoadAmplitude_continuousOn hab ε S Ω) (MemLp.coeFn_toLp _)

section Extension

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {i : X → Y} (hi : MeasurableEmbedding i) {μ : Measure X} {ν : Measure Y}
    (hm : Measure.map i μ = ν.restrict (range i))

include hi hm

private theorem memLp_nativeZeroExtend (u : Lp ℂ 2 μ) :
    MemLp (Function.extend i u 0) 2 ν := by
  have he : (range i).indicator (Function.extend i u 0) = Function.extend i u 0 := by
    funext y
    by_cases hy : y ∈ range i
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, Function.extend_apply' _ _ _ hy, Pi.zero_apply]
  rw [← he, memLp_indicator_iff_restrict hi.measurableSet_range.nullMeasurableSet, ← hm,
    hi.memLp_map_measure_iff]
  simpa only [Function.comp_def, hi.injective.extend_apply] using Lp.memLp u

private noncomputable def nativeZeroExtend : Lp ℂ 2 μ →ₗᵢ[ℝ] Lp ℂ 2 ν where
  toFun u := (memLp_nativeZeroExtend hi hm u).toLp _
  map_add' u v := by
    apply Lp.ext
    have he : Function.extend i (u + v : Lp ℂ 2 μ) 0 =ᵐ[ν.restrict (range i)]
        fun y => Function.extend i u 0 y + Function.extend i v 0 y := by
      rw [← hm, Filter.EventuallyEq, hi.ae_map_iff]
      filter_upwards [Lp.coeFn_add u v] with x hx
      simpa only [hi.injective.extend_apply, Pi.add_apply] using hx
    filter_upwards [(memLp_nativeZeroExtend hi hm (u + v)).coeFn_toLp,
      (memLp_nativeZeroExtend hi hm u).coeFn_toLp, (memLp_nativeZeroExtend hi hm v).coeFn_toLp,
      Lp.coeFn_add ((memLp_nativeZeroExtend hi hm u).toLp _) ((memLp_nativeZeroExtend hi hm v).toLp _),
      (ae_restrict_iff' hi.measurableSet_range).1 he] with y h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    by_cases hy : y ∈ range i
    · exact h₅ hy
    · simp only [Function.extend_apply' _ _ _ hy, Pi.zero_apply, add_zero]
  map_smul' c u := by
    apply Lp.ext
    have he : Function.extend i (c • u : Lp ℂ 2 μ) 0 =ᵐ[ν.restrict (range i)]
        fun y => c • Function.extend i u 0 y := by
      rw [← hm, Filter.EventuallyEq, hi.ae_map_iff]
      filter_upwards [Lp.coeFn_smul c u] with x hx
      simpa only [hi.injective.extend_apply, Pi.smul_apply] using hx
    filter_upwards [(memLp_nativeZeroExtend hi hm (c • u)).coeFn_toLp,
      (memLp_nativeZeroExtend hi hm u).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_nativeZeroExtend hi hm u).toLp _),
      (ae_restrict_iff' hi.measurableSet_range).1 he] with y h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂]
    by_cases hy : y ∈ range i
    · exact h₄ hy
    · simp only [Function.extend_apply' _ _ _ hy, Pi.zero_apply, smul_zero]
  norm_map' u := by
    change ‖(memLp_nativeZeroExtend hi hm u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have he : (range i).indicator (Function.extend i u 0) = Function.extend i u 0 := by
      funext y
      by_cases hy : y ∈ range i
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, Function.extend_apply' _ _ _ hy, Pi.zero_apply]
    rw [← he, eLpNorm_indicator_eq_eLpNorm_restrict hi.measurableSet_range.nullMeasurableSet,
      ← hm, hi.eLpNorm_map_measure]
    simp only [Function.comp_def, hi.injective.extend_apply]

private theorem nativeZeroExtend_ae (u : Lp ℂ 2 μ) {g : Y → ℂ}
    (hg : u =ᵐ[μ] g ∘ i) :
    nativeZeroExtend hi hm u =ᵐ[ν] (range i).indicator g := by
  have he : Function.extend i u 0 =ᵐ[ν.restrict (range i)] g := by
    rw [← hm, Filter.EventuallyEq, hi.ae_map_iff]
    simp only [hi.injective.extend_apply]
    exact hg
  filter_upwards [(memLp_nativeZeroExtend hi hm u).coeFn_toLp,
    (ae_restrict_iff' hi.measurableSet_range).1 he] with y h₁ h₂
  rw [show nativeZeroExtend hi hm u y = _ from h₁]
  by_cases hy : y ∈ range i
  · exact (h₂ hy).trans (indicator_of_mem hy _).symm
  · rw [Function.extend_apply' _ _ _ hy, indicator_of_notMem hy, Pi.zero_apply]

end Extension

private def nativeSpatialIncl (a b : ℝ) : UnitSphere × Icc a b → UnitSphere × ℝ :=
  Prod.map id Subtype.val

private theorem nativeSpatialIncl_range (a b : ℝ) :
    range (nativeSpatialIncl a b) = (univ : Set UnitSphere) ×ˢ Icc a b := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨mem_univ _, w.2.property⟩
  · intro hz
    exact ⟨(z.1, ⟨z.2, hz.2⟩), rfl⟩

private noncomputable def nativeSpatialZero (a b S : ℝ) : Lp ℂ 2 (Spatial[a,b,S]) →ₗᵢ[ℝ] Shell[S] :=
  nativeZeroExtend (MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal measurableSet_Icc))
    (i := nativeSpatialIncl a b) (μ := Spatial[a,b,S]) (ν := Measure.prod (Angular[S]) volume) (by
      have hm := (MeasurePreserving.id (Angular[S])).prod (measurePreserving_nativeInterval a b)
      rw [nativeSpatialIncl_range, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [shellIntervalMeasure, restrict_Ioc_eq_restrict_Icc] at hm
      exact hm.map_eq)

/-- Proposition 5.7, (5.40): the phase-slicing isometry into the *full-line* physical chart input
space. Zero extension is performed after slicing; this asserts no commutation with the radial
derivative. -/
noncomputable def joinedNativePhaseSliceLine (a b S : ℝ) :
    JoinedPhysicalShellScalarL2 a b S →ₗᵢ[ℝ] Lp Shell[S] 2 Phase :=
  (LinearIsometry.mk ((nativeSpatialZero a b S).toContinuousLinearMap.compLpₗ 2 Phase)
    ((nativeSpatialZero a b S).toContinuousLinearMap.norm_compLp_of_isometry
      (nativeSpatialZero a b S).isometry)).comp (joinedNativePhaseSlice a b S)

/-- The phase-resolved full-line field is the zero extension of the physical
representative on the shell. This applies to the wave load independently. -/
theorem joinedNativePhaseSliceLine_ae {a b S : ℝ} (u : JoinedPhysicalShellScalarL2 a b S)
    {f : ℝ × (OuterTorus × UnitSphere) → ℝ} (hf : Measurable f)
    (hu : ∀ᵐ x ∂shellIntervalMeasure a b, u x =ᵐ[joinedAngularArea S • outerTransverseMeasure]
      fun z => f (x, z)) :
    ∀ᵐ θ ∂Phase, joinedNativePhaseSliceLine a b S u θ =ᵐ[(physicalSphereArea S).prod volume]
      ((univ : Set UnitSphere) ×ˢ Icc a b).indicator (fun z => (f (z.2, θ, z.1) : ℂ)) := by
  have he := (nativeSpatialZero a b S).toContinuousLinearMap.coeFn_compLp
    (joinedNativePhaseSlice a b S u)
  filter_upwards [he, joinedNativePhaseSlice_ae u hf hu] with θ hθ hfθ
  change joinedNativePhaseSliceLine a b S u θ = (nativeSpatialZero a b S) (joinedNativePhaseSlice a b S u θ) at hθ
  rw [hθ, ← nativeSpatialIncl_range]
  exact nativeZeroExtend_ae _ _ _ hfθ

end NativePhase

end NLW
