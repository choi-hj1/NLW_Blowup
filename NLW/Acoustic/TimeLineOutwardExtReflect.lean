module

public import NLW.Analysis.ReflectionExtension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import all NLW.Analysis.ReflectionExtension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-! # Extension in time from a segment, with constants independent of its length

Theorem 3(ii). For a source given on the whole time line, the solve on a chart uses only its
restriction to the segment `|t| < T₁`, and that restriction has to be extended past the ends of the
segment within the chart. This is done by finite reflection at each of the two ends with a cutoff.
The bounds do not depend on the length of the segment, and the spatial variable is a parameter.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space

section HalfLine

private def timeSample {k : ℕ} (a : ℝ) (i : Fin (k + 1)) (z : ST) : ST :=
  (trialReflectionTime a i z.1, z.2)

private theorem measurable_trialReflectionTime {k : ℕ} (a : ℝ) (i : Fin (k + 1)) :
    Measurable (trialReflectionTime a i) := by
  unfold trialReflectionTime
  fun_prop

private theorem map_trialReflectionTime_le {k : ℕ} (a : ℝ) (i : Fin (k + 1)) :
    Measure.map (trialReflectionTime a i) (volume.restrict (Iio a)) ≤
      volume.restrict (Ici a) := by
  let c := trialReflectionNode i
  have hc : c < 0 := (reflectionNode_le i).trans_lt (by norm_num)
  have htime := measurable_trialReflectionTime a i
  have hmap : Measure.map (trialReflectionTime a i) volume =
      ENNReal.ofReal |c⁻¹| • volume := by
    have he : trialReflectionTime a i = (a + ·) ∘ (c * ·) ∘ (· + -a) := by
      funext t
      simp [trialReflectionTime, c, sub_eq_add_neg]
    have ha : Measurable (a + ·) := by fun_prop
    have hb : Measurable (· + -a) := by fun_prop
    have hc' : Measurable (c * ·) := by fun_prop
    rw [he, ← Measure.map_map ha (hc'.comp hb), ← Measure.map_map hc' hb,
      map_add_right_eq_self, Real.map_volume_mul_left hc.ne, Measure.map_smul _ ha.aemeasurable,
      map_add_left_eq_self]
  have hsub : Iio a ⊆ trialReflectionTime a i ⁻¹' Ici a :=
    fun t ht ↦ trialReflectionTime_mem_Ici i (le_of_lt ht)
  calc
    _ ≤ Measure.map (trialReflectionTime a i)
        (volume.restrict (trialReflectionTime a i ⁻¹' Ici a)) :=
      Measure.map_mono (Measure.restrict_mono hsub le_rfl) htime
    _ = ENNReal.ofReal |c⁻¹| • volume.restrict (Ici a) := by
      rw [← Measure.restrict_map htime measurableSet_Ici, hmap, Measure.restrict_smul]
    _ ≤ _ := by
      have h : |c⁻¹| ≤ 1 := by
        rw [abs_inv, inv_le_one₀ (abs_pos.mpr hc.ne), abs_of_neg hc]
        linarith [reflectionNode_le i]
      intro t
      rw [smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal h)

private theorem map_timeSample_le {k : ℕ} (a : ℝ) (i : Fin (k + 1)) (B : Set Space) :
    Measure.map (timeSample a i) ((volume : Measure ST).restrict (Iio a ×ˢ B)) ≤
      volume.restrict (Ici a ×ˢ B) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  change Measure.map (Prod.map (trialReflectionTime a i) id) _ ≤ _
  rw [← Measure.map_prod_map _ _ (measurable_trialReflectionTime a i) measurable_id, Measure.map_id]
  exact Measure.prod_mono (map_trialReflectionTime_le a i) le_rfl

private theorem measurable_timeSample {k : ℕ} (a : ℝ) (i : Fin (k + 1)) :
    Measurable (timeSample a i) :=
  ((measurable_trialReflectionTime a i).comp measurable_fst).prodMk measurable_snd

private theorem exists_halfLine_reflection_bound (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (a : ℝ) (B : Set Space) (g : ST → ℝ), ContDiff ℝ k g → ∀ j ≤ k,
      eLpNorm (iteratedFDeriv ℝ j (trialReflectionProduct k a g)) 2
          (volume.restrict (univ ×ˢ B)) ≤
        (C : ℝ≥0∞) * eLpNorm (iteratedFDeriv ℝ j g) 2 (volume.restrict (Ici a ×ˢ B)) := by
  let b (i : Fin (k + 1)) : ℝ :=
    |trialReflectionWeight i| * max 1 ‖trialReflectionProdLinear Space i‖ ^ k
  have hb (i : Fin (k + 1)) : 0 ≤ b i :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  let b' (i : Fin (k + 1)) : ℝ≥0 := ⟨b i, hb i⟩
  refine ⟨1 + ∑ i, b' i, fun a B g hg j hj ↦ ?_⟩
  let s := trialReflectionHalfspace Space a
  have hs : MeasurableSet s := measurableSet_Ici.prod MeasurableSet.univ
  have huniq : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hgs : ContDiffOn ℝ k g s := hg.contDiffOn
  have hwithin {z : ST} (hz : z ∈ s) :
      iteratedFDerivWithin ℝ j g s z = iteratedFDeriv ℝ j g z :=
    iteratedFDerivWithin_eq_iteratedFDeriv huniq
      ((hg.of_le (Nat.cast_le.mpr hj)).contDiffAt) hz
  let d := iteratedFDeriv ℝ j g
  let D := iteratedFDeriv ℝ j (trialReflectionProduct k a g)
  let μ := (volume : Measure ST).restrict (Ici a ×ˢ B)
  let ν := (volume : Measure ST).restrict (Iio a ×ˢ B)
  have hd : Continuous d := hg.continuous_iteratedFDeriv (Nat.cast_le.mpr hj)
  have hD : Continuous D :=
    (contDiff_trialReflectionProduct hgs).continuous_iteratedFDeriv (Nat.cast_le.mpr hj)
  have hμ : (volume.restrict ((univ : Set ℝ) ×ˢ B)).restrict s = μ := by
    rw [Measure.restrict_restrict hs]
    congr 1
    ext z
    simp [s, trialReflectionHalfspace]
  have hν : (volume.restrict ((univ : Set ℝ) ×ˢ B)).restrict sᶜ = ν := by
    rw [Measure.restrict_restrict hs.compl]
    congr 1
    ext z
    simp [s, trialReflectionHalfspace]
  have hr : eLpNorm D 2 μ = eLpNorm d 2 μ := by
    rw [← hμ]
    refine eLpNorm_congr_ae ((ae_restrict_mem hs).mono fun z hz ↦ ?_)
    exact (iteratedFDeriv_trialReflectionProduct_right hj hgs hz.1).trans (hwithin hz)
  let v (i : Fin (k + 1)) := (fun z ↦ ‖d z‖) ∘ timeSample a i
  have hv (i : Fin (k + 1)) : eLpNorm (v i) 2 ν ≤ eLpNorm d 2 μ := by
    dsimp only [v]
    rw [← eLpNorm_map_measure hd.norm.aestronglyMeasurable (measurable_timeSample a i).aemeasurable,
      ← eLpNorm_norm d hd.aestronglyMeasurable]
    exact eLpNorm_mono_measure _ (map_timeSample_le a i B)
  have hl : eLpNorm D 2 ν ≤ (∑ i, (b' i : ℝ≥0∞)) * eLpNorm d 2 μ := by
    calc
      _ ≤ eLpNorm (∑ i, b i • v i) 2 ν := by
        apply eLpNorm_mono_ae_real hD.aestronglyMeasurable
        rw [← hν]
        filter_upwards [ae_restrict_mem hs.compl] with z hz
        have hza : z.1 ≤ a := by
          by_contra! h
          exact hz ⟨h.le, mem_univ _⟩
        change ‖iteratedFDeriv ℝ j (trialReflectionProduct k a g) z‖ ≤ _
        rw [iteratedFDeriv_trialReflectionProduct_left hj hgs hza, Finset.sum_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have hmem : (trialReflectionTime a i z.1, z.2) ∈ s :=
          ⟨trialReflectionTime_mem_Ici i hza, mem_univ _⟩
        rw [norm_smul, Real.norm_eq_abs, hwithin hmem]
        change |trialReflectionWeight i| * ‖(d (timeSample a i z)).compContinuousLinearMap
          (fun _ ↦ trialReflectionProdLinear Space i)‖ ≤ b i * ‖d (timeSample a i z)‖
        have he := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (d (timeSample a i z)) (fun _ ↦ trialReflectionProdLinear Space i)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
        have hp : ‖trialReflectionProdLinear Space i‖ ^ j ≤
            max 1 ‖trialReflectionProdLinear Space i‖ ^ k :=
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
            (pow_le_pow_right₀ (le_max_left _ _) hj)
        unfold b
        rw [mul_assoc, mul_comm (max 1 ‖trialReflectionProdLinear Space i‖ ^ k)]
        exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)))
          (abs_nonneg _)
      _ ≤ ∑ i, eLpNorm (b i • v i) 2 ν :=
        eLpNorm_sum_le (f := fun i ↦ b i • v i) (s := Finset.univ) (μ := ν)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        exact (eLpNorm_const_smul_le (f := v i) (c := b i)).trans (by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hb i), ENNReal.ofReal_eq_coe_nnreal (hb i)]
          exact mul_le_mul_right (hv i) _)
  have h := eLpNorm_two_partition (μ := volume.restrict ((univ : Set ℝ) ×ˢ B)) hs D
  rw [hμ, hν, hr] at h
  refine h.trans ((add_le_add_right hl _).trans_eq ?_)
  push_cast
  rw [add_mul, one_mul]

end HalfLine

section Cutoffs

private theorem exists_bound_iteratedFDeriv_transition {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw1 : ∀ t, |w t| ≤ 1) (hconst : ∀ t, 2 < |t| → ∃ c, w =ᶠ[𝓝 t] fun _ ↦ c) (k : ℕ) :
    ∃ M : ℝ≥0, ∀ i ≤ k, ∀ t, ‖iteratedFDeriv ℝ i w t‖ ≤ M := by
  have h (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖iteratedFDeriv ℝ i w t‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      (hw.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
    refine ⟨max M 1, zero_le_one.trans (le_max_right _ _), fun t ↦ ?_⟩
    by_cases ht : t ∈ Icc (-2 : ℝ) 2
    · exact (hM t ht).trans (le_max_left _ _)
    · have ht' : 2 < |t| := by
        by_contra! h
        exact ht (abs_le.mp h)
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        exact (hw1 t).trans (le_max_right _ _)
      · obtain ⟨c, hc⟩ := hconst t ht'
        rw [(hc.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi.ne', Pi.zero_apply,
          norm_zero]
        exact zero_le_one.trans (le_max_right _ _)
  choose M hM0 hM using h
  refine ⟨⟨∑ i ∈ Finset.range (k + 1), M i, Finset.sum_nonneg fun i _ ↦ hM0 i⟩, fun i hi t ↦ ?_⟩
  exact (hM i t).trans (Finset.single_le_sum (f := M) (fun i _ ↦ hM0 i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

private theorem norm_iteratedFDeriv_time_le {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (i : ℕ) (z : ST) :
    ‖iteratedFDeriv ℝ i (fun w : ST ↦ c w.1) z‖ ≤ ‖iteratedFDeriv ℝ i c z.1‖ := by
  change ‖iteratedFDeriv ℝ i (c ∘ ContinuousLinearMap.fst ℝ ℝ Space) z‖ ≤ _
  rw [(ContinuousLinearMap.fst ℝ ℝ Space).iteratedFDeriv_comp_right
    (show ContDiff ℝ (i : ℕ) c from hc.of_le (by simp)) z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))

private theorem eLpNorm_iteratedFDeriv_time_mul_le {k : ℕ} {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {M : ℝ≥0} (hM : ∀ i ≤ k, ∀ t, ‖iteratedFDeriv ℝ i c t‖ ≤ M) {g : ST → ℝ}
    (hg : ContDiff ℝ k g) (μ : Measure ST) {j : ℕ} (hj : j ≤ k) :
    eLpNorm (iteratedFDeriv ℝ j (fun z ↦ c z.1 * g z)) 2 μ ≤
      ((2 ^ k * M : ℝ≥0) : ℝ≥0∞) *
        ∑ l : Fin (k + 1), eLpNorm (iteratedFDeriv ℝ l.val g) 2 μ := by
  have hc' : ContDiff ℝ k (fun z : ST ↦ c z.1) :=
    (hc.of_le (by simp)).comp contDiff_fst
  have hdl (l : Fin (k + 1)) : Continuous (iteratedFDeriv ℝ l.val g) :=
    hg.continuous_iteratedFDeriv (Nat.cast_le.mpr (Nat.le_of_lt_succ l.isLt))
  let v (l : Fin (k + 1)) := fun z ↦ ‖iteratedFDeriv ℝ l.val g z‖
  have hpt (z : ST) : ‖iteratedFDeriv ℝ j (fun z ↦ c z.1 * g z) z‖ ≤
      (((2 ^ k * M : ℝ≥0) : ℝ) • ∑ l, v l) z := by
    refine (norm_iteratedFDeriv_mul_le hc' hg z (Nat.cast_le.mpr hj)).trans ?_
    have hS : ∀ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ (j - i) g z‖ ≤ ∑ l, v l z := by
      intro i _
      exact Finset.single_le_sum (f := fun l : Fin (k + 1) ↦ v l z) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ ⟨j - i, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hj)⟩)
    have hS0 : 0 ≤ ∑ l, v l z := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (M * ∑ l, v l z) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hS i hi) (norm_nonneg _) M.coe_nonneg)
          (Nat.cast_nonneg _)
        exact (norm_iteratedFDeriv_time_le hc i z).trans
          (hM i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj) z.1)
      _ = 2 ^ j * (M * ∑ l, v l z) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
      _ ≤ 2 ^ k * (M * ∑ l, v l z) := by
        gcongr
        norm_num
      _ = _ := by
        rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        push_cast
        ring
  refine (eLpNorm_mono_ae_real ((hc'.mul hg).continuous_iteratedFDeriv
    (Nat.cast_le.mpr hj)).aestronglyMeasurable (Eventually.of_forall hpt)).trans ?_
  refine (eLpNorm_const_smul_le (f := ∑ l, v l) (c := ((2 ^ k * M : ℝ≥0) : ℝ))).trans ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  refine mul_le_mul_right ((eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_) _
  exact Finset.sum_le_sum fun l _ ↦ (eLpNorm_norm _ (hdl l).aestronglyMeasurable).le

end Cutoffs

section Negation

private def timeNeg : ST ≃ₗᵢ[ℝ] ST where
  toLinearEquiv := (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ Space)
  norm_map' z := by
    change ‖((-z.1, z.2) : ST)‖ = ‖z‖
    simp [Prod.norm_def]

private theorem timeNeg_apply (z : ST) : timeNeg z = (-z.1, z.2) := rfl

private theorem measurePreserving_timeNeg {J J' : Set ℝ} (hJ : MeasurableSet J)
    (h : Neg.neg ⁻¹' J = J') (B : Set Space) :
    MeasurePreserving timeNeg (volume.restrict (J' ×ˢ B)) (volume.restrict (J ×ˢ B)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  have h₁ : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume.restrict J') (volume.restrict J) := by
    rw [← h]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage hJ
  exact h₁.prod (MeasurePreserving.id _)

private theorem eLpNorm_iteratedFDeriv_comp_timeNeg {J J' : Set ℝ} (hJ : MeasurableSet J)
    (h : Neg.neg ⁻¹' J = J') (B : Set Space) {k j : ℕ} (hj : j ≤ k) {g : ST → ℝ}
    (hg : ContDiff ℝ k g) :
    eLpNorm (iteratedFDeriv ℝ j (g ∘ timeNeg)) 2 (volume.restrict (J' ×ˢ B)) =
      eLpNorm (iteratedFDeriv ℝ j g) 2 (volume.restrict (J ×ˢ B)) := by
  have hc : Continuous (iteratedFDeriv ℝ j g) :=
    hg.continuous_iteratedFDeriv (Nat.cast_le.mpr hj)
  have hc' : Continuous (iteratedFDeriv ℝ j (g ∘ timeNeg)) :=
    (hg.comp timeNeg.contDiff).continuous_iteratedFDeriv (Nat.cast_le.mpr hj)
  rw [← eLpNorm_comp_measurePreserving hc.aestronglyMeasurable
    (measurePreserving_timeNeg hJ h B)]
  refine eLpNorm_congr_norm_ae hc'.aestronglyMeasurable
    (hc.comp timeNeg.continuous).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  exact timeNeg.norm_iteratedFDeriv_comp_right g z j

end Negation

section Segment

private theorem eLpNorm_restrict_prod_of_zero {F : Type*} [NormedAddCommGroup F] {g : ST → F}
    {J J' : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ J') (hJ' : MeasurableSet J') (B : Set Space)
    (hz : ∀ z : ST, z.1 ∈ J' → z.1 ∉ J → g z = 0) :
    eLpNorm g 2 (volume.restrict (J' ×ˢ B)) = eLpNorm g 2 (volume.restrict (J ×ˢ B)) := by
  classical
  have hs : MeasurableSet (J ×ˢ (univ : Set Space)) := hJ.prod MeasurableSet.univ
  have hs' : MeasurableSet (J' ×ˢ (univ : Set Space)) := hJ'.prod MeasurableSet.univ
  have hr : (volume.restrict (J' ×ˢ B)).restrict (J ×ˢ (univ : Set Space)) =
      (volume : Measure ST).restrict (J ×ˢ B) := by
    rw [Measure.restrict_restrict hs]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hsub h.1, h.2⟩⟩
  have hmem : ∀ᵐ z ∂(volume : Measure ST).restrict (J' ×ˢ B), z.1 ∈ J' := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hJ')
  rw [← hr, ← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  refine eLpNorm_congr_ae (hmem.mono fun z hzJ ↦ ?_)
  by_cases h : z.1 ∈ J
  · rw [indicator_of_mem (show z ∈ J ×ˢ (univ : Set Space) from ⟨h, mem_univ _⟩)]
  · rw [indicator_of_notMem (fun h' : z ∈ J ×ˢ (univ : Set Space) ↦ h h'.1), hz z hzJ h]

private theorem iteratedFDeriv_eq_zero_of_eventually {g : ST → ℝ} {z : ST}
    (h : g =ᶠ[𝓝 z] fun _ ↦ 0) (j : ℕ) : iteratedFDeriv ℝ j g z = 0 := by
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_zero, norm_zero])
  · rw [iteratedFDeriv_const_of_ne hj.ne', Pi.zero_apply]

/-- Theorem 3(ii): extension in time of a `C^k` function from the segment `|t| ≤ T`, for all `T ≥
1`, by reflection at the two ends. The extension vanishes for `|t| ≥ T + 1/2`. Its derivatives in
`L²` over the time line are bounded by those of the function over the segment, over any set of
spatial points, with a constant independent of `T`. -/
theorem exists_timeLineOutwardExt_smooth_extension (k : ℕ) :
    ∃ C : ℝ≥0, ∀ T : ℝ, 1 ≤ T → ∀ (B : Set Space) (f : ST → ℝ), ContDiff ℝ k f →
      ∃ g : ST → ℝ, ContDiff ℝ k g ∧ (∀ z : ST, |z.1| ≤ T → g z = f z) ∧
        (∀ z : ST, T + 1 / 2 ≤ |z.1| → g z = 0) ∧
        ∀ j ≤ k, eLpNorm (iteratedFDeriv ℝ j g) 2 (volume.restrict (univ ×ˢ B)) ≤
          (C : ℝ≥0∞) * ∑ l : Fin (k + 1),
            eLpNorm (iteratedFDeriv ℝ l.val f) 2 (volume.restrict (Icc (-T) T ×ˢ B)) := by
  obtain ⟨A, hA⟩ := exists_halfLine_reflection_bound k
  let ψ : ℝ → ℝ := Real.smoothTransition
  let ψ' : ℝ → ℝ := fun t ↦ 1 - ψ t
  let w₁ : ℝ → ℝ := fun s ↦ ψ (1 - 2 * s)
  let w₂ : ℝ → ℝ := fun s ↦ ψ (1 + 2 * s)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff
  have hψ' : ContDiff ℝ ∞ ψ' := contDiff_const.sub hψ
  have hw₁ : ContDiff ℝ ∞ w₁ := hψ.comp (by fun_prop)
  have hw₂ : ContDiff ℝ ∞ w₂ := hψ.comp (by fun_prop)
  have hψ1 (t : ℝ) : |ψ t| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact Real.smoothTransition.le_one t
  have hψ'1 (t : ℝ) : |ψ' t| ≤ 1 := by
    have h₁ := Real.smoothTransition.nonneg t
    have h₂ := Real.smoothTransition.le_one t
    exact abs_le.mpr ⟨by change -1 ≤ 1 - Real.smoothTransition t; linarith,
      by change 1 - Real.smoothTransition t ≤ 1; linarith⟩
  have hlow {t : ℝ} (ht : t < 0) : ψ =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  have hhigh {t : ℝ} (ht : 1 < t) : ψ =ᶠ[𝓝 t] fun _ ↦ 1 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
  have hcψ (t : ℝ) (ht : 2 < |t|) : ∃ c, ψ =ᶠ[𝓝 t] fun _ ↦ c := by
    rcases lt_abs.mp ht with h | h
    · exact ⟨1, hhigh (by linarith)⟩
    · exact ⟨0, hlow (by linarith)⟩
  have hcψ' (t : ℝ) (ht : 2 < |t|) : ∃ c, ψ' =ᶠ[𝓝 t] fun _ ↦ c := by
    obtain ⟨c, hc⟩ := hcψ t ht
    exact ⟨1 - c, hc.mono fun s hs ↦ by change 1 - ψ s = _; rw [hs]⟩
  have hcw₁ (t : ℝ) (ht : 2 < |t|) : ∃ c, w₁ =ᶠ[𝓝 t] fun _ ↦ c := by
    have hcont : ContinuousAt (fun s : ℝ ↦ 1 - 2 * s) t := by fun_prop
    rcases lt_abs.mp ht with h | h
    · exact ⟨0, hcont.eventually (hlow (by linarith : 1 - 2 * t < 0))⟩
    · exact ⟨1, hcont.eventually (hhigh (by linarith : 1 < 1 - 2 * t))⟩
  have hcw₂ (t : ℝ) (ht : 2 < |t|) : ∃ c, w₂ =ᶠ[𝓝 t] fun _ ↦ c := by
    have hcont : ContinuousAt (fun s : ℝ ↦ 1 + 2 * s) t := by fun_prop
    rcases lt_abs.mp ht with h | h
    · exact ⟨1, hcont.eventually (hhigh (by linarith : 1 < 1 + 2 * t))⟩
    · exact ⟨0, hcont.eventually (hlow (by linarith : 1 + 2 * t < 0))⟩
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_transition hψ hψ1 hcψ k
  obtain ⟨M', hM'⟩ := exists_bound_iteratedFDeriv_transition hψ' hψ'1 hcψ' k
  obtain ⟨M₁, hM₁⟩ := exists_bound_iteratedFDeriv_transition hw₁ (fun _ ↦ hψ1 _) hcw₁ k
  obtain ⟨M₂, hM₂⟩ := exists_bound_iteratedFDeriv_transition hw₂ (fun _ ↦ hψ1 _) hcw₂ k
  let D₁ : ℝ≥0 := A * (2 ^ k * M)
  let D₂ : ℝ≥0 := A * (2 ^ k * M')
  let C₂ : ℝ≥0 := 2 ^ k * M₂
  let C₁ : ℝ≥0 := 2 ^ k * M₁
  refine ⟨C₁ * ((k + 1 : ℕ) * (C₂ * ((k + 1 : ℕ) * (D₁ + D₂)))), fun T hT B f hf ↦ ?_⟩
  let N : ℝ≥0∞ := ∑ l : Fin (k + 1),
    eLpNorm (iteratedFDeriv ℝ l.val f) 2 (volume.restrict (Icc (-T) T ×ˢ B))
  let f₁ : ST → ℝ := fun z ↦ ψ z.1 * f z
  let f₂ : ST → ℝ := fun z ↦ ψ' z.1 * f z
  have hf₁ : ContDiff ℝ k f₁ := ((hψ.of_le (by simp)).comp contDiff_fst).mul hf
  have hf₂ : ContDiff ℝ k f₂ := ((hψ'.of_le (by simp)).comp contDiff_fst).mul hf
  have hf₁N : ContDiff ℝ k (f₁ ∘ timeNeg) := hf₁.comp timeNeg.contDiff
  let r₁ : ST → ℝ := trialReflectionProduct k (-T) (f₁ ∘ timeNeg) ∘ timeNeg
  let r₂ : ST → ℝ := trialReflectionProduct k (-T) f₂
  have hr₁' : ContDiff ℝ k (trialReflectionProduct k (-T) (f₁ ∘ timeNeg)) :=
    contDiff_trialReflectionProduct hf₁N.contDiffOn
  have hr₁ : ContDiff ℝ k r₁ := hr₁'.comp timeNeg.contDiff
  have hr₂ : ContDiff ℝ k r₂ := contDiff_trialReflectionProduct hf₂.contDiffOn
  have hseg {J : Set ℝ} (hJ : J ⊆ Icc (-T) T) (g : ST → ℝ) (j : ℕ) :
      eLpNorm (iteratedFDeriv ℝ j g) 2 (volume.restrict (J ×ˢ B)) ≤
        eLpNorm (iteratedFDeriv ℝ j g) 2 (volume.restrict (Icc (-T) T ×ˢ B)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (prod_mono hJ Subset.rfl))
  have hb₁ (j : ℕ) (hj : j ≤ k) :
      eLpNorm (iteratedFDeriv ℝ j r₁) 2 (volume.restrict (univ ×ˢ B)) ≤ (D₁ : ℝ≥0∞) * N := by
    have h₁ := eLpNorm_iteratedFDeriv_comp_timeNeg (J := univ) (J' := univ) MeasurableSet.univ
      (by simp) B hj hr₁'
    have h₂ := hA (-T) B (f₁ ∘ timeNeg) hf₁N j hj
    have h₃ := eLpNorm_iteratedFDeriv_comp_timeNeg (J := Iic T) (J' := Ici (-T)) measurableSet_Iic
      (by ext t; simp) B hj hf₁
    have h₄ : eLpNorm (iteratedFDeriv ℝ j f₁) 2 (volume.restrict (Iic T ×ˢ B)) =
        eLpNorm (iteratedFDeriv ℝ j f₁) 2 (volume.restrict (Icc (-T) T ×ˢ B)) := by
      refine eLpNorm_restrict_prod_of_zero measurableSet_Icc Icc_subset_Iic_self measurableSet_Iic B
        fun z hz hz' ↦ iteratedFDeriv_eq_zero_of_eventually ?_ j
      have hzT : z.1 < 0 := by
        by_contra! h
        exact hz' ⟨by linarith, hz⟩
      filter_upwards [continuous_fst.continuousAt.eventually (hlow hzT)] with y hy
      change ψ y.1 * f y = 0
      rw [hy, zero_mul]
    rw [h₃, h₄] at h₂
    refine h₁.trans_le (h₂.trans ?_)
    refine (mul_le_mul_right (eLpNorm_iteratedFDeriv_time_mul_le hψ hM hf _ hj) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
  have hb₂ (j : ℕ) (hj : j ≤ k) :
      eLpNorm (iteratedFDeriv ℝ j r₂) 2 (volume.restrict (univ ×ˢ B)) ≤ (D₂ : ℝ≥0∞) * N := by
    have h₂ := hA (-T) B f₂ hf₂ j hj
    have h₄ : eLpNorm (iteratedFDeriv ℝ j f₂) 2 (volume.restrict (Ici (-T) ×ˢ B)) =
        eLpNorm (iteratedFDeriv ℝ j f₂) 2 (volume.restrict (Icc (-T) T ×ˢ B)) := by
      refine eLpNorm_restrict_prod_of_zero measurableSet_Icc Icc_subset_Ici_self measurableSet_Ici B
        fun z hz hz' ↦ iteratedFDeriv_eq_zero_of_eventually ?_ j
      have hzT : 1 < z.1 := by
        by_contra! h
        exact hz' ⟨hz, by linarith⟩
      filter_upwards [continuous_fst.continuousAt.eventually (hhigh hzT)] with y hy
      change (1 - ψ y.1) * f y = 0
      rw [hy, sub_self, zero_mul]
    rw [h₄] at h₂
    refine h₂.trans ?_
    refine (mul_le_mul_right (eLpNorm_iteratedFDeriv_time_mul_le hψ' hM' hf _ hj) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
  let s : ST → ℝ := r₁ + r₂
  have hs : ContDiff ℝ k s := hr₁.add hr₂
  have hbs (j : ℕ) (hj : j ≤ k) :
      eLpNorm (iteratedFDeriv ℝ j s) 2 (volume.restrict (univ ×ˢ B)) ≤
        ((D₁ + D₂ : ℝ≥0) : ℝ≥0∞) * N := by
    have he : iteratedFDeriv ℝ j s = iteratedFDeriv ℝ j r₁ + iteratedFDeriv ℝ j r₂ := by
      funext z
      exact iteratedFDeriv_add_apply ((hr₁.of_le (Nat.cast_le.mpr hj)).contDiffAt)
        ((hr₂.of_le (Nat.cast_le.mpr hj)).contDiffAt)
    rw [he]
    refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      ((add_le_add (hb₁ j hj) (hb₂ j hj)).trans_eq ?_)
    rw [ENNReal.coe_add, add_mul]
  have hshift {w : ℝ → ℝ} {m : ℝ≥0} (hm : ∀ i ≤ k, ∀ t, ‖iteratedFDeriv ℝ i w t‖ ≤ m) (c : ℝ) :
      ∀ i ≤ k, ∀ t, ‖iteratedFDeriv ℝ i (fun t ↦ w (t + c)) t‖ ≤ m := by
    intro i hi t
    rw [iteratedFDeriv_comp_add_right]
    exact hm i hi _
  have hsum {g : ST → ℝ} {c : ℝ≥0}
      (hg : ∀ j ≤ k, eLpNorm (iteratedFDeriv ℝ j g) 2 (volume.restrict (univ ×ˢ B)) ≤
        (c : ℝ≥0∞) * N) :
      ∑ l : Fin (k + 1), eLpNorm (iteratedFDeriv ℝ l.val g) 2 (volume.restrict (univ ×ˢ B)) ≤
        (((k + 1 : ℕ) * c : ℝ≥0) : ℝ≥0∞) * N := by
    refine (Finset.sum_le_sum fun l _ ↦ hg l.val (Nat.le_of_lt_succ l.isLt)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul,
      mul_assoc, ENNReal.coe_natCast]
  have hstep {g : ST → ℝ} {c : ℝ≥0} (hgc : ContDiff ℝ k g)
      (hg : ∀ j ≤ k, eLpNorm (iteratedFDeriv ℝ j g) 2 (volume.restrict (univ ×ˢ B)) ≤
        (c : ℝ≥0∞) * N) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {m : ℝ≥0}
      (hm : ∀ i ≤ k, ∀ t, ‖iteratedFDeriv ℝ i w t‖ ≤ m) (e : ℝ) :
      ∀ j ≤ k, eLpNorm (iteratedFDeriv ℝ j (fun z ↦ w (z.1 + e) * g z)) 2
        (volume.restrict (univ ×ˢ B)) ≤ ((2 ^ k * m * ((k + 1 : ℕ) * c) : ℝ≥0) : ℝ≥0∞) * N := by
    intro j hj
    have hwe : ContDiff ℝ ∞ (fun t ↦ w (t + e)) := hw.comp (by fun_prop)
    refine (eLpNorm_iteratedFDeriv_time_mul_le hwe (hshift hm e) hgc _ hj).trans ?_
    refine (mul_le_mul_right (hsum hg) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.coe_mul]
  let g₂ : ST → ℝ := fun z ↦ w₂ (z.1 + T) * s z
  let g₁ : ST → ℝ := fun z ↦ w₁ (z.1 + -T) * g₂ z
  have hg₂ : ContDiff ℝ k g₂ := ((hw₂.of_le (by simp)).comp (by fun_prop)).mul hs
  have hg₁ : ContDiff ℝ k g₁ := ((hw₁.of_le (by simp)).comp (by fun_prop)).mul hg₂
  refine ⟨g₁, hg₁, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
    have e₁ : w₁ (z.1 + -T) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have e₂ : w₂ (z.1 + T) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have e₃ : r₁ z = f₁ z := by
      change trialReflectionProduct k (-T) (f₁ ∘ timeNeg) (timeNeg z) = _
      rw [trialReflectionProduct_eq_of_le (by rw [timeNeg_apply]; exact neg_le_neg hz₂)]
      change f₁ (- -z.1, z.2) = f₁ z
      rw [neg_neg]
    have e₄ : r₂ z = f₂ z := trialReflectionProduct_eq_of_le hz₁
    change w₁ (z.1 + -T) * (w₂ (z.1 + T) * (r₁ z + r₂ z)) = f z
    rw [e₁, e₂, e₃, e₄]
    change 1 * (1 * (ψ z.1 * f z + (1 - ψ z.1) * f z)) = f z
    ring
  · change w₁ (z.1 + -T) * (w₂ (z.1 + T) * s z) = 0
    rcases le_abs.mp hz with h | h
    · have e₁ : w₁ (z.1 + -T) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [e₁, zero_mul]
    · have e₂ : w₂ (z.1 + T) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [e₂, zero_mul, mul_zero]
  · exact hstep hg₂ (hstep hs hbs hw₂ hM₂ T) hw₁ hM₁ (-T)

end Segment

end NLW
