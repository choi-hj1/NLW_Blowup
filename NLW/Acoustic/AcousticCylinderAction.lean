module

public import NLW.Acoustic.AcousticMultiplierAveraging

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Translations of the acoustic cylinder

The radial and periodized angular shifts act isometrically on the cylinder's
Lebesgue–Haar space.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Topology ContDiff

namespace NLW

variable {p : ℝ} [Fact (0 < p)]

/-- Real square-integrable functions on the full acoustic cylinder. -/
noncomputable abbrev AcousticCylinderL2 (p : ℝ) [Fact (0 < p)] :=
  Lp ℝ 2 (acousticCylinderMeasure p)

/-- Every cylinder translation preserves the Lebesgue–Haar measure. -/
theorem measurePreserving_acousticCylinder_add (d : AcousticCylinder p) :
    MeasurePreserving (fun z : AcousticCylinder p ↦ z + d)
      (acousticCylinderMeasure p) (acousticCylinderMeasure p) :=
  (measurePreserving_add_right (volume : Measure ℝ) d.1).prod
    ((measurePreserving_add_right AddCircle.haarAddCircle d.2.1).prod
      (measurePreserving_add_right AddCircle.haarAddCircle d.2.2))

/-- Pullback by a cylinder shift as a linear isometry of the actual square-integrable space. -/
noncomputable def acousticCylinderShift (d : AcousticCylinder p) :
    AcousticCylinderL2 p →ₗᵢ[ℝ] AcousticCylinderL2 p :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_acousticCylinder_add d)

/-- Translation is computed by addition in the argument of any representative. -/
theorem acousticCylinderShift_ae (d : AcousticCylinder p) (u : AcousticCylinderL2 p) :
    acousticCylinderShift d u =ᵐ[acousticCylinderMeasure p] fun z ↦ u (z + d) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_acousticCylinder_add d)

private theorem shift_toLp (d : AcousticCylinder p) {f : AcousticCylinder p → ℝ}
    (hf : MemLp f 2 (acousticCylinderMeasure p)) :
    acousticCylinderShift d (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_acousticCylinder_add d)).toLp
        (fun z ↦ (f : AcousticCylinder p → ℝ) (z + d)) :=
  Lp.toLp_compMeasurePreserving hf (measurePreserving_acousticCylinder_add d)

private theorem shift_zero (u : AcousticCylinderL2 p) : acousticCylinderShift 0 u = u := by
  apply Lp.ext
  simpa only [add_zero] using acousticCylinderShift_ae 0 u

private theorem shift_add (d e : AcousticCylinder p) (u : AcousticCylinderL2 p) :
    acousticCylinderShift (d + e) u = acousticCylinderShift d (acousticCylinderShift e u) := by
  apply Lp.ext
  filter_upwards [acousticCylinderShift_ae (d + e) u,
    acousticCylinderShift_ae d (acousticCylinderShift e u),
    (measurePreserving_acousticCylinder_add d).quasiMeasurePreserving.ae
      (acousticCylinderShift_ae e u)] with z h₁ h₂ h₃
  rw [h₁, h₂]
  exact (congrArg u (add_assoc z d e).symm).trans h₃.symm

private theorem norm_toLp_le_of_support {f : AcousticCylinder p → ℝ}
    (hf : MemLp f 2 (acousticCylinderMeasure p)) {K : Set (AcousticCylinder p)}
    (hK : IsCompact K) (hs : Function.support f ⊆ K)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ z ∈ K, ‖f z‖ ≤ b) :
    ‖hf.toLp f‖ ≤ ((acousticCylinderMeasure p) K ^ ((2 : ℝ≥0∞).toReal⁻¹)).toReal * b := by
  rw [Lp.norm_toLp, ← eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hs]
  have hbound : ∀ᵐ z ∂(acousticCylinderMeasure p).restrict K, ‖f z‖ ≤ b :=
    (ae_restrict_mem hK.isClosed.measurableSet).mono h
  have he := eLpNorm_le_of_ae_bound (p := 2) hf.aestronglyMeasurable.restrict hbound
  apply (ENNReal.toReal_mono ?_ he).trans_eq
  · rw [Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb]
  · rw [Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top
      (by exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by
        exact (hK.measure_lt_top).ne))
      ENNReal.ofReal_ne_top

private theorem dense_toLp_continuous_compact :
    Dense {u : AcousticCylinderL2 p | ∃ f : AcousticCylinder p → ℝ,
      Continuous f ∧ HasCompactSupport f ∧ f =ᵐ[acousticCylinderMeasure p] u} := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f, hfK, he, hf, hfLp⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
  refine ⟨hfLp.toLp f, ⟨f, hf, hfK, (MemLp.coeFn_toLp hfLp).symm⟩, ?_⟩
  rw [dist_eq_norm, ← Lp.toLp_coeFn u (Lp.memLp u), ← MemLp.toLp_sub, Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; exact half_lt_self hε)

omit [Fact (0 < p)] in
private theorem locally_shift_support {f : AcousticCylinder p → ℝ} (hf : HasCompactSupport f)
    (d : AcousticCylinder p) :
    ∃ K : Set (AcousticCylinder p), IsCompact K ∧
      ∀ᶠ e in 𝓝 d, Function.support (fun z ↦ f (z + e)) ⊆ K := by
  obtain ⟨B, hB, hBd⟩ := exists_compact_mem_nhds d
  refine ⟨(fun q : AcousticCylinder p × AcousticCylinder p ↦ q.1 - q.2) '' (tsupport f ×ˢ B),
    (hf.prod hB).image (continuous_fst.sub continuous_snd), ?_⟩
  filter_upwards [hBd] with e he z hz
  exact ⟨(z + e, e), ⟨subset_tsupport _ hz, he⟩, add_sub_cancel_right z e⟩

private theorem continuous_shift_continuous_compact {f : AcousticCylinder p → ℝ}
    (hf : Continuous f) (hfK : HasCompactSupport f) :
    Continuous (fun d ↦ acousticCylinderShift d ((hf.memLp_of_hasCompactSupport hfK).toLp f)) := by
  let hfLp : MemLp f 2 (acousticCylinderMeasure p) := hf.memLp_of_hasCompactSupport hfK
  rw [continuous_iff_continuousAt]
  intro d
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hsup⟩ := locally_shift_support hfK d
  let M := ((acousticCylinderMeasure p) K ^ ((2 : ℝ≥0∞).toReal⁻¹)).toReal
  let b := ε / (M + 1)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hb : 0 < b := div_pos hε (by positivity)
  have hbM : M * b < ε := by
    dsimp [b]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < M + 1)]
    nlinarith
  have he : ∀ᶠ e in 𝓝 d, ∀ z ∈ K, ‖f (z + e) - f (z + d)‖ < b := by
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    have hc : Continuous (fun q : AcousticCylinder p × AcousticCylinder p ↦
        ‖f (q.2 + q.1) - f (q.2 + d)‖) :=
      ((hf.comp (continuous_snd.add continuous_fst)).sub
        (hf.comp (continuous_snd.add continuous_const))).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa only [sub_self, norm_zero] using hb))
  filter_upwards [hsup, he] with e hse he
  change dist (acousticCylinderShift e (hfLp.toLp f)) (acousticCylinderShift d (hfLp.toLp f)) < ε
  rw [dist_eq_norm, shift_toLp, shift_toLp, ← MemLp.toLp_sub]
  refine (norm_toLp_le_of_support _ hK ?_ hb.le (fun z hz ↦ (he z hz).le)).trans_lt hbM
  intro z hz
  by_contra hn
  have h₁ : f (z + e) = 0 := by by_contra hs; exact hn (hse hs)
  have h₂ : f (z + d) = 0 := by by_contra hs; exact hn (hsup.self_of_nhds hs)
  exact hz (by simp only [h₁, h₂, sub_self])

/-- The jointly continuous translation representation on the cylinder. -/
noncomputable def acousticCylinderTranslations (p : ℝ) [Fact (0 < p)] :
    AcousticCylinderTranslations p (AcousticCylinderL2 p) where
  act := acousticCylinderShift
  act_zero := shift_zero
  act_add := shift_add
  continuous_act := by
    suffices Continuous (fun q : AcousticCylinderL2 p × AcousticCylinder p ↦
        acousticCylinderShift q.2 q.1) from this.comp continuous_swap
    refine continuous_prod_of_dense_continuous_lipschitzWith
      (fun q : AcousticCylinderL2 p × AcousticCylinder p ↦ acousticCylinderShift q.2 q.1)
      1 dense_toLp_continuous_compact ?_ (fun d ↦ (acousticCylinderShift d).isometry.lipschitzWith)
    rintro u ⟨f, hf, hK, hu⟩
    have h : u = (hf.memLp_of_hasCompactSupport hK).toLp f :=
      Lp.ext (hu.symm.trans (MemLp.coeFn_toLp _).symm)
    rw [h]
    exact continuous_shift_continuous_compact hf hK

/-- The cylinder representation acts by pullback by the indicated displacement. -/
theorem acousticCylinderTranslations_act (d : AcousticCylinder p) (u : AcousticCylinderL2 p) :
    (acousticCylinderTranslations p).act d u = acousticCylinderShift d u := by
  rfl

/-- The real coordinates before quotienting the two periodic variables. -/
abbrev AcousticCylinderCover := ℝ × (ℝ × ℝ)

/-- The map from real coordinates to the cylinder, leaving the radial coordinate fixed. -/
@[expose] noncomputable def acousticCylinderQuotient (p : ℝ) :
    AcousticCylinderCover →+ AcousticCylinder p where
  toFun a := (a.1, (a.2.1 : AddCircle p), (a.2.2 : AddCircle p))
  map_zero' := by simp
  map_add' a b := by simp [Prod.add_def]

omit [Fact (0 < p)] in
private theorem quotient_topology (p : ℝ) :
    IsQuotientMap (acousticCylinderQuotient p) := by
  change IsQuotientMap (Prod.map id (Prod.map (fun x : ℝ ↦ (x : AddCircle p))
    (fun x : ℝ ↦ (x : AddCircle p))))
  have ho : IsOpenMap (fun x : ℝ ↦ (x : AddCircle p)) := QuotientAddGroup.isOpenMap_coe
  have hs : Function.Surjective (fun x : ℝ ↦ (x : AddCircle p)) := QuotientAddGroup.mk_surjective
  exact (IsOpenMap.id.prodMap (ho.prodMap ho)).isQuotientMap
    (continuous_id.prodMap ((AddCircle.continuous_mk' p).prodMap (AddCircle.continuous_mk' p)))
    (Function.surjective_id.prodMap (hs.prodMap hs))

/-- Smooth compactly supported scalar functions, with smoothness tested on the real cover. -/
@[expose] def acousticCylinderTestFunctions (p : ℝ) : Submodule ℝ (AcousticCylinder p → ℝ) where
  carrier := {f | HasCompactSupport f ∧ ContDiff ℝ ∞ (f ∘ acousticCylinderQuotient p)}
  zero_mem' := ⟨HasCompactSupport.zero, contDiff_const⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' _ _ hf := ⟨hf.1.smul_left, contDiff_const.smul hf.2⟩

omit [Fact (0 < p)] in
/-- Smooth functions on the cover descend to continuous functions on the cylinder. -/
theorem acousticCylinderTestFunctions_continuous (f : acousticCylinderTestFunctions p) :
    Continuous (f : AcousticCylinder p → ℝ) :=
  (quotient_topology p).continuous_iff.mpr f.property.2.continuous

private theorem test_memLp (f : acousticCylinderTestFunctions p) :
    MemLp (f : AcousticCylinder p → ℝ) 2 (acousticCylinderMeasure p) :=
  (acousticCylinderTestFunctions_continuous f).memLp_of_hasCompactSupport f.property.1

/-- The inclusion of smooth compactly supported functions into the ambient square-integrable space. -/
noncomputable def acousticCylinderTestToL2 (p : ℝ) [Fact (0 < p)] :
    acousticCylinderTestFunctions p →ₗ[ℝ] AcousticCylinderL2 p where
  toFun f := (test_memLp f).toLp f
  map_add' f g := MemLp.toLp_add (test_memLp f) (test_memLp g)
  map_smul' c f := MemLp.toLp_const_smul c (test_memLp f)

/-- The square-integrable class has the given test function as a representative. -/
theorem acousticCylinderTestToL2_ae (f : acousticCylinderTestFunctions p) :
    (acousticCylinderTestToL2 p f : AcousticCylinder p → ℝ)
      =ᵐ[acousticCylinderMeasure p] (f : AcousticCylinder p → ℝ) :=
  MemLp.coeFn_toLp (test_memLp f)

/-- The common cylinder core consists of classes of smooth compactly supported functions. -/
@[expose] noncomputable def acousticCylinderSmoothCore (p : ℝ) [Fact (0 < p)] :
    Submodule ℝ (AcousticCylinderL2 p) :=
  (acousticCylinderTestToL2 p).range

omit [Fact (0 < p)] in
private noncomputable def shiftTest (d : AcousticCylinder p) (f : acousticCylinderTestFunctions p) :
    acousticCylinderTestFunctions p := by
  refine ⟨fun z ↦ (f : AcousticCylinder p → ℝ) (z + d), ?_, ?_⟩
  · exact f.property.1.comp_homeomorph (Homeomorph.addRight d)
  · obtain ⟨a, rfl⟩ := (quotient_topology p).surjective d
    have h := f.property.2.comp (contDiff_id.add (contDiff_const (c := a)))
    simpa only [Function.comp_def, id_eq, map_add] using h

/-- Translation stays on the common smooth compactly supported core. -/
theorem acousticCylinderShift_mem_smoothCore (d : AcousticCylinder p)
    {u : AcousticCylinderL2 p} (hu : u ∈ acousticCylinderSmoothCore p) :
    acousticCylinderShift d u ∈ acousticCylinderSmoothCore p := by
  obtain ⟨f, rfl⟩ := hu
  exact ⟨shiftTest d f, (shift_toLp d (test_memLp f)).symm⟩

omit [Fact (0 < p)] in
private theorem hasDerivAt_test_lift (f : acousticCylinderTestFunctions p)
    (a v : AcousticCylinderCover) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (f : AcousticCylinder p → ℝ) (acousticCylinderQuotient p a +
        acousticCylinderQuotient p (s • v)))
      (fderiv ℝ ((f : AcousticCylinder p → ℝ) ∘ acousticCylinderQuotient p) (a + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ a + s • v) v t := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const v).const_add a)
  have hc := (f.property.2.differentiable (by simp) (a + t • v)).hasFDerivAt
    |>.comp_hasDerivAt t hline
  simpa only [Function.comp_def, map_add] using hc

/-- The pointwise directional derivative, with angular coordinates differentiated before
periodization. -/
@[expose] noncomputable def acousticCylinderTestDeriv (v : AcousticCylinderCover)
    (f : acousticCylinderTestFunctions p) (z : AcousticCylinder p) : ℝ :=
  deriv (fun t : ℝ ↦ (f : AcousticCylinder p → ℝ) (z + acousticCylinderQuotient p (t • v))) 0

omit [Fact (0 < p)] in
/-- The cylinder directional derivative lifts to the ordinary Fréchet derivative on the cover. -/
theorem acousticCylinderTestDeriv_quotient (v : AcousticCylinderCover)
    (f : acousticCylinderTestFunctions p) (a : AcousticCylinderCover) :
    acousticCylinderTestDeriv v f (acousticCylinderQuotient p a) =
      fderiv ℝ ((f : AcousticCylinder p → ℝ) ∘ acousticCylinderQuotient p) a v := by
  simpa only [acousticCylinderTestDeriv, zero_smul, add_zero] using
    (hasDerivAt_test_lift f a v 0).deriv

omit [Fact (0 < p)] in
/-- The scalar orbit differentiates at every parameter value to the translated derivative. -/
theorem hasDerivAt_acousticCylinderTest (f : acousticCylinderTestFunctions p)
    (v : AcousticCylinderCover) (z : AcousticCylinder p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (f : AcousticCylinder p → ℝ) (z + acousticCylinderQuotient p (s • v)))
      (acousticCylinderTestDeriv v f (z + acousticCylinderQuotient p (t • v))) t := by
  obtain ⟨a, rfl⟩ := (quotient_topology p).surjective z
  rw [← map_add, acousticCylinderTestDeriv_quotient]
  exact hasDerivAt_test_lift f a v t

omit [Fact (0 < p)] in
/-- The directional derivative as a smooth compactly supported function. -/
noncomputable def acousticCylinderDirectionalTest (v : AcousticCylinderCover)
    (f : acousticCylinderTestFunctions p) : acousticCylinderTestFunctions p := by
  refine ⟨acousticCylinderTestDeriv v f, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact f.property.1
    intro z hz
    by_contra hn
    have hcont : Continuous (fun s : ℝ ↦ z + acousticCylinderQuotient p (s • v)) :=
      continuous_const.add ((quotient_topology p).continuous.comp (continuous_id.smul continuous_const))
    have he : ∀ᶠ s : ℝ in 𝓝 0, z + acousticCylinderQuotient p (s • v) ∉ tsupport (f : AcousticCylinder p → ℝ) :=
      hcont.continuousAt.eventually
        ((isClosed_tsupport _).isOpen_compl.mem_nhds (by simpa only [zero_smul, map_zero, add_zero, mem_compl_iff] using hn))
    have hzero : (fun s : ℝ ↦ (f : AcousticCylinder p → ℝ) (z + acousticCylinderQuotient p (s • v))) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      he.mono fun s hs ↦ by by_contra h; exact hs (subset_tsupport _ h)
    exact hz (by
      change deriv _ 0 = 0
      rw [hzero.deriv_eq]
      exact deriv_const _ _)
  · have h := (f.property.2.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := v))
    convert h using 1
    funext a
    exact acousticCylinderTestDeriv_quotient v f a

omit [Fact (0 < p)] in
/-- Evaluation of the bundled directional derivative in real cover coordinates. -/
theorem acousticCylinderDirectionalTest_quotient (v : AcousticCylinderCover)
    (f : acousticCylinderTestFunctions p) (a : AcousticCylinderCover) :
    (acousticCylinderDirectionalTest v f : AcousticCylinder p → ℝ) (acousticCylinderQuotient p a) =
      fderiv ℝ ((f : AcousticCylinder p → ℝ) ∘ acousticCylinderQuotient p) a v :=
  acousticCylinderTestDeriv_quotient v f a

/-- Differentiation of a translated test function holds in the square-integrable norm. -/
theorem hasDerivAt_acousticCylinderShift_test (v : AcousticCylinderCover)
    (f : acousticCylinderTestFunctions p) :
    HasDerivAt (fun t : ℝ ↦ acousticCylinderShift (acousticCylinderQuotient p (t • v))
      (acousticCylinderTestToL2 p f)) (acousticCylinderTestToL2 p (acousticCylinderDirectionalTest v f)) 0 := by
  let q := acousticCylinderQuotient p
  let F : AcousticCylinder p → ℝ := f
  let D : AcousticCylinder p → ℝ := acousticCylinderDirectionalTest v f
  have hq : Continuous (fun t : ℝ ↦ q (t • v)) :=
    (quotient_topology p).continuous.comp (continuous_id.smul continuous_const)
  have hq0 : q ((0 : ℝ) • v) = 0 := by rw [zero_smul, map_zero]
  obtain ⟨K₀, hK₀, hsup⟩ := locally_shift_support f.property.1 0
  let K := K₀ ∪ tsupport D
  have hK : IsCompact K := hK₀.union (acousticCylinderDirectionalTest v f).property.1
  let M := ((acousticCylinderMeasure p) K ^ ((2 : ℝ≥0∞).toReal⁻¹)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  let b := ε / (M + 1)
  have hb : 0 < b := div_pos hε (by positivity)
  have hbM : M * b < ε := by
    dsimp [b]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < M + 1)]
    nlinarith
  have hD := acousticCylinderTestFunctions_continuous (acousticCylinderDirectionalTest v f)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, ‖D (z + q (t • v)) - D z‖ < b := by
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    have hc : Continuous (fun w : ℝ × AcousticCylinder p ↦
        ‖D (w.2 + q (w.1 • v)) - D w.2‖) :=
      ((hD.comp (continuous_snd.add (hq.comp continuous_fst))).sub
        (hD.comp continuous_snd)).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by
      simpa only [hq0, add_zero, sub_self, norm_zero] using hb))
  obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff_ball.mp hu
  have hsu : ∀ᶠ t : ℝ in 𝓝 0, Function.support (fun z ↦ F (z + q (t • v))) ⊆ K₀ :=
    (hq.continuousAt (x := 0)).eventually (by simpa only [hq0] using hsup)
  filter_upwards [hsu, Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht hs
  let R : AcousticCylinder p → ℝ := fun z ↦ F (z + q (t • v)) - F z - t * D z
  have htLp := (test_memLp f).comp_measurePreserving (measurePreserving_acousticCylinder_add (q (t • v)))
  have hRLp : MemLp R 2 (acousticCylinderMeasure p) :=
    (htLp.sub (test_memLp f)).sub ((test_memLp (acousticCylinderDirectionalTest v f)).const_smul t)
  have hRs : Function.support R ⊆ K := by
    intro z hz
    by_contra h
    have h₁ : F (z + q (t • v)) = 0 := by
      by_contra h₁
      exact h (Or.inl (ht h₁))
    have h₂ : F z = 0 := by
      by_contra h₂
      exact h (Or.inl (hsup.self_of_nhds (by intro hzero; exact h₂ (by simpa only [add_zero] using hzero))))
    have h₃ : D z = 0 := by
      by_contra h₃
      exact h (Or.inr (subset_tsupport D h₃))
    exact hz (by simp only [R, h₁, h₂, h₃, mul_zero, sub_self])
  have hRb (z : AcousticCylinder p) (hz : z ∈ K) : ‖R z‖ ≤ b * ‖t‖ := by
    let G : ℝ → ℝ := fun s ↦ F (z + q ((t * s) • v)) - F z - (t * s) * D z
    have hG (s : ℝ) : HasDerivAt G (t * (D (z + q ((t * s) • v)) - D z)) s := by
      have hl := (hasDerivAt_id s).const_mul t
      have hd := (hasDerivAt_acousticCylinderTest f v z (t * s)).comp s hl
      convert (hd.sub_const (F z)).sub (hl.mul_const (D z)) using 1
      · rfl
      · change t * (D _ - D z) = D _ * (t * 1) - t * 1 * D z
        ring
    have hbG (s : ℝ) (hs' : s ∈ Ico (0 : ℝ) 1) :
        ‖t * (D (z + q ((t * s) • v)) - D z)‖ ≤ b * ‖t‖ := by
      have hst : t * s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg t)
          (by rw [Real.norm_of_nonneg hs'.1]; exact hs'.2.le)).trans_lt
            (by simpa only [Metric.mem_ball, dist_zero_right] using hs)
      rw [norm_mul, mul_comm b]
      exact mul_le_mul_of_nonneg_left (hδu _ hst z hz).le (norm_nonneg t)
    have hg := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s _ ↦ (hG s).hasDerivWithinAt) hbG
    simpa only [G, R, mul_one, mul_zero, zero_smul, map_zero, add_zero, sub_self, sub_zero, zero_mul] using hg
  have hnorm := norm_toLp_le_of_support hRLp hK hRs (mul_nonneg hb.le (norm_nonneg t)) hRb
  change dist (‖t - 0‖⁻¹ * ‖acousticCylinderShift (q (t • v)) ((test_memLp f).toLp F) -
      acousticCylinderShift (q ((0 : ℝ) • v)) ((test_memLp f).toLp F) -
      (t - 0) • (test_memLp (acousticCylinderDirectionalTest v f)).toLp D‖) 0 < ε
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
    sub_zero, hq0, shift_zero, shift_toLp, ← MemLp.toLp_const_smul,
    ← MemLp.toLp_sub, ← MemLp.toLp_sub]
  change ‖t‖⁻¹ * ‖hRLp.toLp R‖ < ε
  calc
    _ ≤ ‖t‖⁻¹ * (M * (b * ‖t‖)) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (norm_nonneg t))
    _ ≤ M * b := by
      rw [show ‖t‖⁻¹ * (M * (b * ‖t‖)) = (‖t‖⁻¹ * ‖t‖) * (M * b) by ring]
      by_cases ht : ‖t‖ = 0
      · simp [ht, mul_nonneg hM hb.le]
      · rw [inv_mul_cancel₀ ht, one_mul]
    _ < ε := hbM

open scoped Convolution in
private theorem approx_smooth (f : AcousticCylinder p → ℝ) (hf : Continuous f)
    (hfK : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : acousticCylinderTestFunctions p,
      ‖(hf.memLp_of_hasCompactSupport hfK).toLp f - acousticCylinderTestToL2 p g‖ < ε := by
  let q := acousticCylinderQuotient p
  have hq := (quotient_topology p).continuous
  obtain ⟨B, hB, hB₀⟩ := exists_compact_mem_nhds (0 : AcousticCylinder p)
  let K := tsupport f ∪ (fun w : AcousticCylinder p × AcousticCylinder p ↦ w.1 + w.2) ''
    (tsupport f ×ˢ B)
  have hK : IsCompact K := hfK.union ((hfK.prod hB).image (continuous_fst.add continuous_snd))
  let M := ((acousticCylinderMeasure p) K ^ ((2 : ℝ≥0∞).toReal⁻¹)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let b := ε / (M + 1)
  have hb : 0 < b := div_pos hε (by positivity)
  have hbM : M * b < ε := by
    dsimp [b]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < M + 1)]
    nlinarith
  have hclose : ∀ᶠ a : AcousticCylinderCover in 𝓝 0, ∀ z ∈ K, ‖f (z - q a) - f z‖ < b := by
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    have hc : Continuous (fun w : AcousticCylinderCover × AcousticCylinder p ↦
        ‖f (w.2 - q w.1) - f w.2‖) :=
      ((hf.comp (continuous_snd.sub (hq.comp continuous_fst))).sub
        (hf.comp continuous_snd)).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by
      simpa only [map_zero, sub_zero, sub_self, norm_zero] using hb))
  have hnear : {a : AcousticCylinderCover | q a ∈ B ∧
      ∀ z ∈ K, ‖f (z - q a) - f z‖ < b} ∈ 𝓝 0 :=
    (hq.continuousAt (x := 0)).eventually (by simpa only [map_zero] using (show ∀ᶠ z in 𝓝 (0 : AcousticCylinder p), z ∈ B from hB₀)) |>.and hclose
  obtain ⟨φ, hφs, hφK, hφ, hφ01, hφ0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hnear
  let m : Measure AcousticCylinderCover := Measure.addHaar
  have hφn (a : AcousticCylinderCover) : 0 ≤ φ a := (hφ01 (mem_range_self a)).1
  have hi : 0 < ∫ a, φ a ∂m :=
    hφ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφK hφn
      (by rw [hφ0]; exact one_ne_zero)
  let ψ : AcousticCylinderCover → ℝ := (∫ a, φ a ∂m)⁻¹ • φ
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.smul hφ
  have hψK : HasCompactSupport ψ := hφK.smul_left
  have hψi : Integrable ψ m := hψ.continuous.integrable_of_hasCompactSupport hψK
  have hψn (a : AcousticCylinderCover) : 0 ≤ ψ a :=
    mul_nonneg (inv_nonneg.mpr hi.le) (hφn a)
  have hmass : ∫ a, ψ a ∂m = 1 := by
    rw [show ψ = fun a ↦ (∫ a, φ a ∂m)⁻¹ • φ a from rfl, integral_smul,
      smul_eq_mul, inv_mul_cancel₀ hi.ne']
  have hs (a : AcousticCylinderCover) (ha : ψ a ≠ 0) : q a ∈ B ∧
      ∀ z ∈ K, ‖f (z - q a) - f z‖ < b := by
    apply hφs (subset_tsupport φ ?_)
    intro he
    exact ha (by change (∫ a, φ a ∂m)⁻¹ * φ a = 0; rw [he, mul_zero])
  let G : AcousticCylinder p → ℝ := fun z ↦ ∫ a, ψ a * f (z - q a) ∂m
  have hGs : Function.support G ⊆ K := by
    intro z hz
    by_contra hn
    apply hz
    have hzero (a : AcousticCylinderCover) : ψ a * f (z - q a) = 0 := by
      by_cases ha : ψ a = 0
      · rw [ha, zero_mul]
      · have hf0 : f (z - q a) = 0 := by
          by_contra h
          exact hn (Or.inr ⟨(z - q a, q a), ⟨subset_tsupport f h, (hs a ha).1⟩,
            sub_add_cancel z (q a)⟩)
        rw [hf0, mul_zero]
    simp only [G, hzero, integral_zero]
  have hGc : ContDiff ℝ ∞ (G ∘ q) := by
    let L := ContinuousLinearMap.mul ℝ ℝ
    have hc := hψK.contDiff_convolution_left L hψ
      ((hf.comp hq).locallyIntegrable (μ := m))
    convert hc using 1
    funext a
    simp only [Function.comp_apply, convolution_def, G, L, ContinuousLinearMap.mul_apply', map_sub, q]
  let g : acousticCylinderTestFunctions p :=
    ⟨G, HasCompactSupport.of_support_subset_isCompact hK hGs, hGc⟩
  refine ⟨g, ?_⟩
  change ‖(hf.memLp_of_hasCompactSupport hfK).toLp f - (test_memLp g).toLp G‖ < ε
  rw [← MemLp.toLp_sub]
  refine (norm_toLp_le_of_support _ hK ?_ hb.le ?_).trans_lt hbM
  · intro z hz
    by_contra hn
    have hf₀ : f z = 0 := by by_contra h; exact hn (Or.inl (subset_tsupport f h))
    have hg₀ : G z = 0 := by by_contra h; exact hn (hGs h)
    exact hz (by simp only [Pi.sub_apply, hf₀, hg₀, sub_self])
  · intro z hz
    have hj : Integrable (fun a ↦ ψ a * f (z - q a)) m :=
      (hψ.continuous.mul (hf.comp (continuous_const.sub hq))).integrable_of_hasCompactSupport
        hψK.mul_right
    have hk : Integrable (fun a ↦ ψ a * f z) m := hψi.mul_const _
    have hconst : ∫ a, ψ a * f z ∂m = f z := by rw [integral_mul_const, hmass, one_mul]
    change ‖f z - G z‖ ≤ b
    rw [← hconst, show G z = ∫ a, ψ a * f (z - q a) ∂m from rfl, ← integral_sub hk hj]
    calc
      _ ≤ ∫ a, ψ a * b ∂m := norm_integral_le_of_norm_le (hψi.mul_const b) <|
        Eventually.of_forall fun a ↦ by
          by_cases ha : ψ a = 0
          · simp only [ha, zero_mul, sub_self, norm_zero, le_refl]
          · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hψn a), norm_sub_rev]
            exact mul_le_mul_of_nonneg_left ((hs a ha).2 z hz).le (hψn a)
      _ = b := by rw [integral_mul_const, hmass, one_mul]

/-- The smooth compactly supported core is dense in the cylinder's square-integrable space. -/
theorem dense_acousticCylinderSmoothCore (p : ℝ) [Fact (0 < p)] :
    Dense (acousticCylinderSmoothCore p : Set (AcousticCylinderL2 p)) := by
  intro u
  apply closure_minimal (s := {u : AcousticCylinderL2 p | ∃ f : AcousticCylinder p → ℝ,
      Continuous f ∧ HasCompactSupport f ∧ f =ᵐ[acousticCylinderMeasure p] u})
    _ isClosed_closure (dense_toLp_continuous_compact u)
  rintro w ⟨f, hf, hfK, hw⟩
  have he : w = (hf.memLp_of_hasCompactSupport hfK).toLp f :=
    Lp.ext (hw.symm.trans (MemLp.coeFn_toLp _).symm)
  rw [he, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg⟩ := approx_smooth f hf hfK hε
  exact ⟨acousticCylinderTestToL2 p g, ⟨g, rfl⟩, by rwa [dist_eq_norm]⟩

private theorem testToL2_injective (p : ℝ) [Fact (0 < p)] :
    Function.Injective (acousticCylinderTestToL2 p) := by
  intro f g h
  apply Subtype.ext
  have hfg : (f : AcousticCylinder p → ℝ) =ᵐ[acousticCylinderMeasure p] g :=
    (acousticCylinderTestToL2_ae f).symm.trans
      (h.symm ▸ acousticCylinderTestToL2_ae g)
  exact Measure.eq_of_ae_eq hfg (acousticCylinderTestFunctions_continuous f)
    (acousticCylinderTestFunctions_continuous g)

private noncomputable def testEquiv (p : ℝ) [Fact (0 < p)] :
    acousticCylinderTestFunctions p ≃ₗ[ℝ] acousticCylinderSmoothCore p :=
  LinearEquiv.ofInjective (acousticCylinderTestToL2 p) (testToL2_injective p)

omit [Fact (0 < p)] in
private noncomputable def testDerivLinear (v : AcousticCylinderCover) :
    Module.End ℝ (acousticCylinderTestFunctions p) where
  toFun := acousticCylinderDirectionalTest v
  map_add' f g := by
    apply Subtype.ext
    funext z
    change acousticCylinderTestDeriv v (f + g) z =
      acousticCylinderTestDeriv v f z + acousticCylinderTestDeriv v g z
    simpa only [zero_smul, map_zero, add_zero] using
      (hasDerivAt_acousticCylinderTest (f + g) v z 0).unique
      ((hasDerivAt_acousticCylinderTest f v z 0).add (hasDerivAt_acousticCylinderTest g v z 0))
  map_smul' c f := by
    apply Subtype.ext
    funext z
    change acousticCylinderTestDeriv v (c • f) z = c • acousticCylinderTestDeriv v f z
    simpa only [zero_smul, map_zero, add_zero] using
      (hasDerivAt_acousticCylinderTest (c • f) v z 0).unique
      ((hasDerivAt_acousticCylinderTest f v z 0).const_smul c)

/-- The directional derivative on the dense cylinder core. -/
noncomputable def acousticCylinderCoreDeriv (p : ℝ) [Fact (0 < p)]
    (v : AcousticCylinderCover) : Module.End ℝ (acousticCylinderSmoothCore p) :=
  (testEquiv p).toLinearMap ∘ₗ testDerivLinear v ∘ₗ (testEquiv p).symm.toLinearMap

/-- The generator maps the class of a smooth test to the class of its directional derivative. -/
theorem acousticCylinderCoreDeriv_toL2 (v : AcousticCylinderCover)
    (f : acousticCylinderTestFunctions p) :
    (acousticCylinderCoreDeriv p v ⟨acousticCylinderTestToL2 p f, ⟨f, rfl⟩⟩ :
      AcousticCylinderL2 p) = acousticCylinderTestToL2 p (acousticCylinderDirectionalTest v f) := by
  change (testEquiv p (testDerivLinear v ((testEquiv p).symm (testEquiv p f))) :
    AcousticCylinderL2 p) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private noncomputable def generatorOfDirection (v : AcousticCylinderCover)
    (T : AcousticTranslationFlow (AcousticCylinderL2 p))
    (hT : ∀ t u, T.act t u = acousticCylinderShift (acousticCylinderQuotient p (t • v)) u) :
    AcousticTranslationGenerator (acousticCylinderSmoothCore p) T where
  deriv := acousticCylinderCoreDeriv p v
  mem t u := by rw [hT]; exact acousticCylinderShift_mem_smoothCore _ u.property
  hasDerivAt_zero u := by
    obtain ⟨f, rfl⟩ := (testEquiv p).surjective u
    simp only [hT]
    change HasDerivAt (fun t ↦ acousticCylinderShift (acousticCylinderQuotient p (t • v))
      (acousticCylinderTestToL2 p f))
      (acousticCylinderCoreDeriv p v ⟨acousticCylinderTestToL2 p f, ⟨f, rfl⟩⟩ :
        AcousticCylinderL2 p) 0
    rw [acousticCylinderCoreDeriv_toL2]
    exact hasDerivAt_acousticCylinderShift_test v f

/-- The radial generator is differentiation in the real coordinate. -/
noncomputable def acousticCylinderRadialGenerator (p : ℝ) [Fact (0 < p)] :
    AcousticTranslationGenerator (acousticCylinderSmoothCore p)
      (acousticCylinderTranslations p).radial :=
  generatorOfDirection (1, 0) _ fun t u ↦ by
    change (acousticCylinderTranslations p).act (t, 0) u = _
    rw [acousticCylinderTranslations_act]
    have h : acousticCylinderQuotient p (t • ((1, 0) : AcousticCylinderCover)) = (t, 0) := by
      simp [acousticCylinderQuotient, Prod.smul_def]
    rw [h]

/-- Angular translation in any real velocity differentiates along that velocity on the cover. -/
noncomputable def acousticCylinderAngularGenerator (p : ℝ) [Fact (0 < p)] (v : ℝ × ℝ) :
    AcousticTranslationGenerator (acousticCylinderSmoothCore p)
      ((acousticCylinderTranslations p).angular v) :=
  generatorOfDirection (0, v) _ fun t u ↦ by
    change (acousticCylinderTranslations p).act (0, acousticAngleStep p v t) u = _
    rw [acousticCylinderTranslations_act]
    have h : acousticCylinderQuotient p (t • ((0, v) : AcousticCylinderCover)) =
        (0, acousticAngleStep p v t) := by
      simp [acousticCylinderQuotient, acousticAngleStep, Prod.smul_def]
    rw [h]

/-- The radial generator on a smooth representative is its real-coordinate partial derivative. -/
theorem acousticCylinderRadialGenerator_toL2 (f : acousticCylinderTestFunctions p) :
    ((acousticCylinderRadialGenerator p).deriv
      ⟨acousticCylinderTestToL2 p f, ⟨f, rfl⟩⟩ : AcousticCylinderL2 p) =
      acousticCylinderTestToL2 p (acousticCylinderDirectionalTest (1, 0) f) := by
  exact acousticCylinderCoreDeriv_toL2 (1, 0) f

/-- The two coordinate velocities give the two angular partial derivatives. General velocities
give the corresponding directional derivative. -/
theorem acousticCylinderAngularGenerator_toL2 (v : ℝ × ℝ) (f : acousticCylinderTestFunctions p) :
    ((acousticCylinderAngularGenerator p v).deriv
      ⟨acousticCylinderTestToL2 p f, ⟨f, rfl⟩⟩ : AcousticCylinderL2 p) =
      acousticCylinderTestToL2 p (acousticCylinderDirectionalTest (0, v) f) := by
  exact acousticCylinderCoreDeriv_toL2 (0, v) f

/-- The radial and two angular averages acting on the actual cylinder space. -/
@[expose] noncomputable def acousticCylinderAverage (p : ℝ) [Fact (0 < p)]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ) :
    AcousticCylinderL2 p →L[ℝ] AcousticCylinderL2 p :=
  acousticOperatorAverage k (acousticCylinderTranslations p).radial
    ((acousticCylinderTranslations p).angular v) ((acousticCylinderTranslations p).angular w) τ η

/-- The concrete Bochner average agrees with the periodized directional kernel on every
continuous linear probe of a cylinder orbit. -/
theorem acousticCylinderAverage_probe (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    (ℓ : AcousticCylinderL2 p →L[ℝ] ℝ) (u : AcousticCylinderL2 p) (z : AcousticCylinder p) :
    ℓ (acousticCylinderShift z (acousticCylinderAverage p k v w τ η u)) =
      acousticDirectionalAverage k v w τ η (fun y ↦ ℓ (acousticCylinderShift y u)) z := by
  simpa only [acousticCylinderAverage, acousticCylinderTranslations_act] using
    (acousticCylinderTranslations p).acoustic_operator_average_eq_directional_average k v w τ η ℓ u z

/-- The uniform derivative-weighted averaging estimate for a bounded cylinder operator
under its three commutator bounds on smooth compactly supported tests. -/
theorem norm_acousticCylinderAverage_commutator_radial_le
    (v w : ℝ × ℝ) (S₀ : AcousticCylinderL2 p →L[ℝ] AcousticCylinderL2 p)
    (hS₀ : ∀ u : acousticCylinderSmoothCore p, S₀ u ∈ acousticCylinderSmoothCore p)
    {Lx Ly Lz : ℝ} (hy : 0 ≤ Ly) (hz : 0 ≤ Lz)
    (hX : ∀ u : acousticCylinderSmoothCore p,
      ‖(acousticCylinderCoreDeriv p (1, 0) ⟨S₀ u, hS₀ u⟩ : AcousticCylinderL2 p) -
        S₀ (acousticCylinderCoreDeriv p (1, 0) u)‖ ≤ Lx * ‖u‖)
    (hY : ∀ u : acousticCylinderSmoothCore p,
      ‖(acousticCylinderCoreDeriv p (0, v) ⟨S₀ u, hS₀ u⟩ : AcousticCylinderL2 p) -
        S₀ (acousticCylinderCoreDeriv p (0, v) u)‖ ≤ Ly * ‖u‖)
    (hZ : ∀ u : acousticCylinderSmoothCore p,
      ‖(acousticCylinderCoreDeriv p (0, w) ⟨S₀ u, hS₀ u⟩ : AcousticCylinderL2 p) -
        S₀ (acousticCylinderCoreDeriv p (0, w) u)‖ ≤ Lz * ‖u‖)
    (k : AcousticAverageProfile) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hη₁ : η ≤ 1)
    (u : acousticCylinderSmoothCore p) :
    ‖acousticCylinderAverage p k v w τ η (S₀ (acousticCylinderCoreDeriv p (1, 0) u)) -
      S₀ (acousticCylinderAverage p k v w τ η (acousticCylinderCoreDeriv p (1, 0) u))‖ ≤
      (k.radialCommutatorConstant * Lx + k.radialDerivativeMass * (Ly + Lz)) * ‖u‖ := by
  exact norm_acoustic_operator_average_commutator_deriv_le (dense_acousticCylinderSmoothCore p)
    (acousticCylinderRadialGenerator p) (acousticCylinderAngularGenerator p v)
    (acousticCylinderAngularGenerator p w) S₀ hS₀ hy hz hX hY hZ k hτ hη hη₁ u

end NLW
