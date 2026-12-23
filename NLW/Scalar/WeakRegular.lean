module

public import NLW.Scalar.SpatialWeightField
public import NLW.Scalar.WeakTimePrimitive

import NLW.Scalar.FieldControl
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Spatial and mixed norms from a weak time derivative -/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-- The span of indicators from a countable generating family, restricted to the finite
spanning sets, is dense in spatial Fourier L². -/
private theorem separable_fourierL2 :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 (volume : Measure Space)) := by
  classical
  let ν : Measure Space := volume
  let S (I : Finset ℕ) : Set Space := ⋂ i ∈ I, MeasurableSpace.natGeneratingSequence Space i
  have hS (I : Finset ℕ) : MeasurableSet (S I) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSpace.measurableSet_natGeneratingSequence i
  have hgen : (inferInstance : MeasurableSpace Space) = MeasurableSpace.generateFrom (range S) := by
    apply le_antisymm _ (MeasurableSpace.generateFrom_le (by rintro _ ⟨I, rfl⟩; exact hS I))
    rw [← MeasurableSpace.generateFrom_natGeneratingSequence Space]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨{i}, by simp [S]⟩
  have hpi : IsPiSystem (range S) := by
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    refine ⟨I ∪ J, ?_⟩
    ext x
    simp only [S, mem_iInter, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
      fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
  let B := MeasureTheory.spanningSets ν
  let v (i : ℕ × Finset ℕ) : Lp ℂ 2 ν :=
    indicatorConstLp 2 ((hS i.2).inter (measurableSet_spanningSets ν i.1))
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν i.1)).ne (1 : ℂ)
  let K := Submodule.span ℂ (range v)
  have horth : Kᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro F hF
    have hzero (n : ℕ) (I : Finset ℕ) : ∫ x in S I ∩ B n, F x ∂ν = 0 := by
      have hv : v (n, I) ∈ K := Submodule.subset_span (mem_range_self _)
      exact (L2.inner_indicatorConstLp_one ((hS I).inter (measurableSet_spanningSets ν n))
        ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)).ne F).symm.trans
        (K.inner_right_of_mem_orthogonal hv hF)
    have hrestrict (n : ℕ) : ∀ᵐ x ∂ν.restrict (B n), F x = 0 := by
      have : IsFiniteMeasure (ν.restrict (B n)) := ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact measure_spanningSets_lt_top ν n⟩
      have hFi : Integrable F (ν.restrict (B n)) :=
        ((Lp.memLp F).mono_measure Measure.restrict_le_self).integrable (by norm_num)
      have hbasic (I : Finset ℕ) : ∫ x in S I, F x ∂ν.restrict (B n) = 0 := by
        rw [Measure.restrict_restrict (hS I)]
        exact hzero n I
      have htotal : ∫ x, F x ∂ν.restrict (B n) = 0 := by
        simpa [S] using hbasic ∅
      suffices hAll : ∀ t : Set Space, MeasurableSet t →
          ∫ x in t, F x ∂ν.restrict (B n) = 0 from
        hFi.ae_eq_zero_of_forall_setIntegral_eq_zero (fun t ht _ => hAll t ht)
      intro t ht
      induction t, ht using MeasurableSpace.induction_on_inter hgen hpi with
      | empty => simp
      | basic t ht =>
        obtain ⟨I, rfl⟩ := ht
        exact hbasic I
      | compl t ht ih => rw [setIntegral_compl ht hFi, htotal, ih, sub_self]
      | iUnion f hd hm ih =>
        rw [integral_iUnion hm hd hFi.integrableOn]
        simp only [ih, tsum_zero]
    apply Lp.ext
    have hFzero : ∀ᵐ x ∂ν, F x = 0 := by
      simpa only [B, iUnion_spanningSets, Measure.restrict_univ] using
        (ae_restrict_iUnion_iff B (fun x => F x = 0)).2 hrestrict
    exact (show (F : Space → ℂ) =ᵐ[ν] (0 : Space → ℂ) from hFzero).trans
      (Lp.coeFn_zero ℂ 2 ν).symm
  have htop : K.topologicalClosure = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.1 (by rwa [Submodule.orthogonal_closure])
  apply TopologicalSpace.isSeparable_univ_iff.1
  have hsep : TopologicalSpace.IsSeparable (closure (K : Set (Lp ℂ 2 ν))) :=
    (countable_range v).isSeparable.span.closure
  have hcl : closure (K : Set (Lp ℂ 2 ν)) = univ := by
    change (K.topologicalClosure : Set (Lp ℂ 2 ν)) = univ
    rw [htop]
    rfl
  exact hcl ▸ hsep

/-- A jointly measurable Fourier profile gives an almost everywhere strongly measurable
time map whenever the map represents its spatial L² slices almost everywhere. -/
theorem aestronglyMeasurable_of_ae_fourier_slice
    {μ : Measure ℝ} {u : ℝ → Space → ℂ} {U : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hu : Measurable (uncurry u)) (hU : ∀ᵐ a ∂μ, U a =ᵐ[volume] u a) :
    AEStronglyMeasurable U μ := by
  classical
  let ν : Measure Space := volume
  let E : Type := Lp ℂ 2 ν
  have : TopologicalSpace.SeparableSpace E := separable_fourierL2
  borelize E
  have hslice (a : ℝ) : Measurable (u a) :=
    hu.comp (measurable_const.prodMk measurable_id)
  let s := {a | MemLp (u a) 2 ν}
  have hs : MeasurableSet s := by
    have hnorm : Measurable (fun a => ∫⁻ x, ‖u a x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν) :=
      (hu.eNorm.pow_const _).lintegral_prod_right'
    convert measurableSet_lt hnorm measurable_const using 1
    ext a
    exact memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (hslice a).aestronglyMeasurable
  let u₀ (a : ℝ) (x : Space) : ℂ := if a ∈ s then u a x else 0
  have hu₀ : Measurable (uncurry u₀) := by
    change Measurable ((Prod.fst ⁻¹' s).piecewise (uncurry u) (fun _ => (0 : ℂ)))
    exact hu.piecewise (measurable_fst hs) measurable_const
  have h₂ (a : ℝ) : MemLp (u₀ a) 2 ν := by
    by_cases ha : a ∈ s
    · have ha₂ : MemLp (u a) 2 ν := ha
      simpa only [u₀, ite_eq_left ha] using ha₂
    · rw [show u₀ a = (0 : Space → ℂ) from funext fun _ => ite_eq_right ha]
      exact MemLp.zero
  let U₀ (a : ℝ) : E := (h₂ a).toLp (u₀ a)
  have hdist (Q : E) : Measurable (fun a => dist (U₀ a) Q) := by
    let w (a : ℝ) (x : Space) := u₀ a x - Q x
    have hw : Measurable (uncurry w) :=
      hu₀.sub ((Lp.stronglyMeasurable (Q : Lp ℂ 2 ν)).measurable.comp measurable_snd)
    have hnorm : Measurable (fun a => ENNReal.toReal
        ((∫⁻ x, ‖w a x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν) ^ (1 / (2 : ℝ≥0∞).toReal))) :=
      (((hw.eNorm.pow_const _).lintegral_prod_right').pow_const _).ennreal_toReal
    convert hnorm using 1
    funext a
    have heq : (U₀ a - Q : E) =ᵐ[ν] w a :=
      (Lp.coeFn_sub (U₀ a) Q).trans ((h₂ a).coeFn_toLp.sub (EventuallyEq.refl _ _))
    have hwa : AEStronglyMeasurable (w a) ν :=
      (hw.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [dist_eq_norm_sub, Lp.norm_def, eLpNorm_congr_ae heq,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hwa]
  have hU₀ : Measurable U₀ := by
    apply measurable_of_isOpen
    intro V hV
    let balls := {b : Set E | ∃ Q r, b = Metric.ball Q r ∧ b ⊆ V}
    have hVb : ⋃₀ balls = V := by
      apply Subset.antisymm
      · apply sUnion_subset
        intro b hb
        obtain ⟨_, _, _, h⟩ : ∃ Q r, b = Metric.ball Q r ∧ b ⊆ V := hb
        exact h
      ·
        intro Q hQ
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hV Q hQ
        exact mem_sUnion_of_mem (Metric.mem_ball_self hr)
          (show Metric.ball Q r ∈ balls from ⟨Q, r, rfl, hsub⟩)
    obtain ⟨T, hc, hsub, hT⟩ := TopologicalSpace.isOpen_sUnion_countable balls
      (by rintro _ ⟨Q, r, rfl, _⟩; exact Metric.isOpen_ball)
    rw [← hVb, ← hT, sUnion_eq_biUnion]
    simp only [preimage_iUnion]
    apply MeasurableSet.biUnion hc
    intro b hb
    obtain ⟨Q, r, rfl, _⟩ : ∃ Q r, b = Metric.ball Q r ∧ b ⊆ V := hsub hb
    exact measurableSet_lt (hdist Q) measurable_const
  apply hU₀.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [hU] with a ha
  have has : a ∈ s := (Lp.memLp (U a)).ae_eq ha
  exact Lp.ext ((h₂ a).coeFn_toLp.trans (by
    simpa only [u₀, ite_eq_left has] using ha.symm))

private theorem locallyIntegrableOn_Ioi_of_memLp_two
    {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {t : ℝ}
    (hF : MemLp F 2 (volume.restrict (Ioi t))) :
    LocallyIntegrableOn F (Ioi t) := by
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
  intro K hKt hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  exact (hF.mono_measure (Measure.restrict_mono hKt le_rfl)).integrable (by norm_num)

private theorem memLp_two_of_ae_fourier_slice
    {μ : Measure ℝ} {u : ℝ → Space → ℂ} {U : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hUm : AEStronglyMeasurable U μ)
    (hUrep : ∀ᵐ a ∂μ, U a =ᵐ[volume] u a)
    (hu : MemLp (fun a => lpNorm (u a) 2 volume) 2 μ) :
    MemLp U 2 μ := by
  have hnorm : (fun a => ‖U a‖) =ᵐ[μ] fun a => lpNorm (u a) 2 volume :=
    hUrep.mono fun a ha => (Lp.norm_def (U a)).trans
      (congrArg ENNReal.toReal (eLpNorm_congr_ae ha))
  exact (memLp_norm_iff hUm).1 (hu.ae_eq hnorm.symm)

/-- The regular inverse bounds yield the spatial and mixed field norms from the
weighted Fourier weak time derivative tested by smooth functions with compact support
in the open tail. The Bochner primitive is obtained from that identity and the joint bounds. -/
theorem field_spatial_and_mixed_norms_of_regular_of_weak_deriv
    {h δ C t M : ℝ} {K : ℕ → ℝ} {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}
    {q q' : ℝ → Space → ℂ} {F G : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hactive : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0))
    (hq : Measurable (Function.uncurry q)) (hq' : Measurable (Function.uncurry q')) :
    let μ := volume.restrict (Ioi t)
    let ρ := μ.prod (volume : Measure Space)
    let H := fun a : ℝ => h * Real.exp (-δ * a)
    let A := fieldTimeWeight h δ
    let V := fun a (x : Space) =>
      thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a) C (H a)
        (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x)
    let w := fun a x => V a x • q a x
    let w' := fun a x => (V a x * (japaneseBracket x + (H a)⁻¹)⁻¹) • q' a x
    let g := fun a => lpNorm (w a) 2 volume
    let f := fun a => A a * lpNorm (q a) 1 volume
    let B := (1 + fourierSobolevConstant * (2 + 80 * δ)) * M
    (∀ᵐ a ∂μ, ∀ i ∈ levels a, 0 ≤ Δ i a) →
    MemLp (Function.uncurry w) 2 ρ → MemLp (Function.uncurry w') 2 ρ →
    lpNorm (Function.uncurry w) 2 ρ + lpNorm (Function.uncurry w') 2 ρ ≤ M →
    (∀ᵐ a ∂μ, F a =ᵐ[volume] fun x => (A a * fourierSobolevWeight x) • q a x) →
    (∀ᵐ a ∂μ, G a =ᵐ[volume] fun x =>
      (A a * fourierSobolevWeight x) • (q' a x + (80 * δ) • q a x)) →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • F a) = -(∫ a, φ a • G a)) →
    (∀ᵐ a ∂μ, Integrable (q a) ∧ MemLp (w a) 2 volume) ∧
    MemLp f 2 μ ∧ MemLp g 2 μ ∧
    lpNorm f 2 μ ≤ B ∧ lpNorm g 2 μ ≤ B ∧ (∀ᵐ a ∂μ, f a ≤ B) ∧
    MemLp f ∞ μ ∧
    lpNorm (Function.uncurry w) 2 ρ + max (lpNorm f 2 μ) (lpNorm f ∞ μ) ≤ B := by
  intro μ ρ H A V w w' g f B hΔ hw hw' hM hFrep hGrep hweak
  have hH : Measurable H := by dsimp only [H]; fun_prop
  have hj : Measurable (fun z : ℝ × Space => japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hV : Measurable (Function.uncurry V) :=
    (measurable_thresholdWeightOut_schedule_of_finite_levels levels K C hactive
      (by fun_prop) hH).mul
      (measurable_const.add ((((hH.comp measurable_fst).pow_const 5).mul hj).pow_const 4))
  have hW : Measurable (Function.uncurry w) := hV.smul hq
  have hW' : Measurable (Function.uncurry w') :=
    (hV.mul ((hj.add (hH.comp measurable_fst).inv).inv)).smul hq'
  obtain ⟨hs, hg, _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hW hw
  obtain ⟨hs', hg', _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hW' hw'
  obtain ⟨_, hu, _, hv, _, _⟩ :=
    fieldControl_memLp_and_lpNorm_le hh hh₁ hδ ht hq hq' hΔ (hs.and hs') hg hg'
  have hA : Measurable A := by
    change Measurable (fun a : ℝ => Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ 20)
    fun_prop
  have hj₃ : Measurable (fun z : ℝ × Space => fourierSobolevWeight z.2) := by
    unfold fourierSobolevWeight
    exact (by fun_prop : Continuous (fun x : Space => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3)).measurable.comp
      measurable_snd
  have hscale := (hA.comp measurable_fst).mul hj₃
  have hFm := aestronglyMeasurable_of_ae_fourier_slice
    (u := fun a x => (A a * fourierSobolevWeight x) • q a x) (hscale.smul hq) hFrep
  have hGm := aestronglyMeasurable_of_ae_fourier_slice
    (u := fun a x => (A a * fourierSobolevWeight x) • (q' a x + (80 * δ) • q a x))
    (hscale.smul (hq'.add ((measurable_const (a := (80 * δ : ℝ))).smul hq))) hGrep
  have hF₂ := memLp_two_of_ae_fourier_slice hFm hFrep hu
  have hG₂ := memLp_two_of_ae_fourier_slice hGm hGrep hv
  obtain ⟨U, hUF, hinc, _, _⟩ := exists_time_primitive_of_weak_deriv_Ioi
    (locallyIntegrableOn_Ioi_of_memLp_two hF₂) (locallyIntegrableOn_Ioi_of_memLp_two hG₂) hweak
  have hUrep : ∀ᵐ a ∂μ, U a =ᵐ[volume] fun x =>
      (A a * fourierSobolevWeight x) • q a x := by
    filter_upwards [hUF, hFrep] with a ha hrep
    exact ha.symm ▸ hrep
  exact field_spatial_and_mixed_norms_of_regular hh hh₁ hδ ht hactive hq hq'
    hΔ hw hw' hM hGm hUrep hGrep (fun s a hs hsa => hinc s a hs (hs.trans_le hsa))

end NLW
