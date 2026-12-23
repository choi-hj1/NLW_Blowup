module

public import NLW.Scalar.TrialKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Joint smoothness of trial regularization

Locally in radius and position, the dilated kernel only samples the input on a fixed
compact set. Integrating over the graph of the input on that set keeps every parameter
derivative on the kernel and its normalization.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The normalized convolution with a smooth compactly supported kernel is jointly
smooth in the positive radius and the spatial point for every continuous input. -/
theorem contDiffOn_trialSpatialSmooth {K f : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hcK : HasCompactSupport K) (hf : Continuous f) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ trialSpatialSmooth p.1 K f p.2)
      (Ioi 0 ×ˢ univ) := by
  obtain ⟨A, hA₀⟩ := hcK.isBounded.subset_closedBall (0 : E)
  have hA : tsupport K ⊆ Metric.closedBall 0 (max A 0) :=
    hA₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  intro p hp
  have hp₀ : 0 < p.1 := hp.1
  let u : Set (ℝ × E) := Ioo 0 (p.1 + 1) ×ˢ Metric.ball p.2 1
  have hu : IsOpen u := isOpen_Ioo.prod Metric.isOpen_ball
  have hpu : p ∈ u := ⟨⟨hp₀, lt_add_of_pos_right _ zero_lt_one⟩,
    Metric.mem_ball_self zero_lt_one⟩
  let s : Set E := Metric.closedBall p.2 ((p.1 + 1) * max A 0 + 1)
  have hs : IsCompact s := isCompact_closedBall _ _
  let g : E → E × ℝ := fun y ↦ (y, f y)
  have hg : Continuous g := continuous_id.prodMk hf
  let k := g '' s
  have hk : IsCompact k := hs.image hg
  have hpre : g ⁻¹' k = s := by
    ext y
    constructor
    · rintro ⟨z, hz, heq⟩
      have hzy : z = y := congrArg Prod.fst heq
      exact hzy ▸ hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  let μ := Measure.map g (volume : Measure E)
  have hμ : μ k ≠ ⊤ := by
    rw [Measure.map_apply hg.measurable hk.measurableSet, hpre]
    exact hs.measure_lt_top.ne
  let F (q : ℝ × E) (w : E × ℝ) : ℝ :=
    (q.1 ^ Module.finrank ℝ E)⁻¹ * K (q.1⁻¹ • (q.2 - w.1)) * w.2
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (u ×ˢ k) := by
    have hr : ContDiffOn ℝ ∞ (fun z : (ℝ × E) × (E × ℝ) ↦ z.1.1) (u ×ˢ k) :=
      (contDiff_fst.comp contDiff_fst).contDiffOn
    have hr₀ : ∀ z ∈ u ×ˢ k, z.1.1 ≠ 0 := fun _ hz ↦ (mem_Ioo.1 hz.1.1).1.ne'
    have hd : ContDiffOn ℝ ∞ (fun z : (ℝ × E) × (E × ℝ) ↦ z.1.2 - z.2.1)
        (u ×ˢ k) := by
      fun_prop
    have hw : ContDiffOn ℝ ∞ (fun z : (ℝ × E) × (E × ℝ) ↦ z.2.2) (u ×ˢ k) := by
      fun_prop
    exact (((hr.pow _).inv (fun z hz ↦ pow_ne_zero _ (hr₀ z hz))).mul
      (hK.comp_contDiffOn ((hr.inv hr₀).smul hd))).mul hw
  have hint := hF.parametric_integral hu hk (Subset.refl k) hμ
  have heq : (fun q ↦ ∫ w in k, F q w ∂μ) =ᶠ[nhds p]
      (fun q ↦ trialSpatialSmooth q.1 K f q.2) := by
    filter_upwards [hu.mem_nhds hpu] with q hq
    have hFc : Continuous (F q) := by
      dsimp [F]
      exact (continuous_const.mul (hK.continuous.comp
        ((continuous_const.sub continuous_fst).const_smul _))).mul continuous_snd
    rw [setIntegral_map hk.measurableSet hFc.aestronglyMeasurable hg.measurable.aemeasurable, hpre]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hr : 0 < q.1 := hq.1.1
    have hKzero : K (q.1⁻¹ • (q.2 - y)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      have hz' := hA hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz'
      have hd : dist y q.2 ≤ q.1 * max A 0 := by
        have hscale : q.1 • (q.1⁻¹ • (q.2 - y)) = q.2 - y := by
          rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        rw [dist_comm y q.2, dist_eq_norm, ← hscale, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_mul_of_nonneg_left hz' hr.le
      apply hy
      apply Metric.mem_closedBall.2
      calc
        dist y p.2 ≤ dist y q.2 + dist q.2 p.2 := dist_triangle _ _ _
        _ ≤ (p.1 + 1) * max A 0 + 1 :=
          add_le_add (hd.trans (mul_le_mul_of_nonneg_right hq.1.2.le (le_max_right _ _)))
            (Metric.mem_ball.1 hq.2).le
    dsimp [F, g]
    rw [hKzero, mul_zero, zero_mul]
  apply ContDiffAt.contDiffWithinAt
  exact ((hint p hpu).contDiffAt (hu.mem_nhds hpu)).congr_of_eventuallyEq heq.symm

/-- At radius `√H`, the trial regularization is jointly smooth in `H > 0` and the
spatial point. Continuity of the input suffices, including when it is bounded. -/
theorem contDiffOn_trialSpatialSmooth_sqrt {K f : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hcK : HasCompactSupport K) (hf : Continuous f) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ trialSpatialSmooth (Real.sqrt p.1) K f p.2)
      (Ioi 0 ×ˢ univ) := by
  have hfst : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ p.1) (Ioi 0 ×ˢ univ) :=
    contDiff_fst.contDiffOn
  have hpos : ∀ p : ℝ × E, p ∈ Ioi 0 ×ˢ univ → p.1 ≠ 0 :=
    fun _ hp ↦ (mem_Ioi.1 hp.1).ne'
  apply (contDiffOn_trialSpatialSmooth hK hcK hf).comp
    ((hfst.sqrt hpos).prodMk contDiff_snd.contDiffOn)
  intro p hp
  exact ⟨Real.sqrt_pos.2 hp.1, mem_univ _⟩

section TrialKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)]

/-- The signed trial kernel gives joint smoothness at radius `√H` for every
continuous input throughout the region `H > 0`. -/
theorem contDiffOn_trialSpatialSmooth_trialKernel_sqrt {f : V → ℝ} (hf : Continuous f) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × V ↦ trialSpatialSmooth (Real.sqrt p.1) (trialKernel volume) f p.2)
      (Ioi 0 ×ˢ univ) :=
  contDiffOn_trialSpatialSmooth_sqrt (trialKernel_spec (volume : Measure V)).1
    (trialKernel_spec (volume : Measure V)).2.1 hf

end TrialKernel

end NLW
