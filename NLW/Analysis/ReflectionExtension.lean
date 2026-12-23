module

public import NLW.Scalar.TrialBallReflection
public import NLW.Statement
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import all NLW.Scalar.TrialBallReflection

/-! # Bounded extension by finite reflection

The reflection leaves the parameter untouched. The coefficients used by the
project's finite reflection solve the transposed Vandermonde system.
-/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

private theorem reflectionNode_le {m : ℕ} (i : Fin (m + 1)) :
    trialReflectionNode i ≤ -1 := by
  unfold trialReflectionNode
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

private def halfSample {m : ℕ} (a : ℝ) (i : Fin (m + 1)) (x : ℝ × ℝ) : ℝ × ℝ :=
  (trialReflectionTime a i x.1, x.2)

private theorem measurable_halfSample {m : ℕ} (a : ℝ) (i : Fin (m + 1)) :
    Measurable (halfSample a i) := by
  unfold halfSample trialReflectionTime
  fun_prop

private theorem map_halfSample_le {m : ℕ} (a : ℝ) (i : Fin (m + 1)) :
    Measure.map (halfSample a i) (volume.restrict (Iio a ×ˢ (univ : Set ℝ))) ≤
      volume.restrict (trialReflectionHalfspace ℝ a) := by
  let c := trialReflectionNode i
  have hc : c < 0 := (reflectionNode_le i).trans_lt (by norm_num)
  have htime : Measurable (trialReflectionTime a i) := by
    unfold trialReflectionTime
    fun_prop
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
  have hpre : trialReflectionTime a i ⁻¹' Ici a = Iic a := by
    ext t
    change a ≤ a + c * (t - a) ↔ t ≤ a
    constructor
    · intro h
      by_contra! ht
      exact (mul_neg_of_neg_of_pos hc (sub_pos.mpr ht)).not_ge (nonneg_of_le_add_right h)
    · intro h
      exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hc.le (sub_nonpos.mpr h))
  have hfull : Measure.map (halfSample a i) volume = ENNReal.ofReal |c⁻¹| • volume := by
    rw [Measure.volume_eq_prod]
    change Measure.map (Prod.map (trialReflectionTime a i) id) (volume.prod volume) = _
    rw [← Measure.map_prod_map _ _ htime measurable_id, hmap, Measure.map_id,
      Measure.prod_smul_left]
  have hpre' : halfSample a i ⁻¹' trialReflectionHalfspace ℝ a = Iic a ×ˢ univ := by
    change (Prod.map (trialReflectionTime a i) id) ⁻¹' (Ici a ×ˢ univ) = _
    ext x
    change (x.1 ∈ trialReflectionTime a i ⁻¹' Ici a ∧ x.2 ∈ (univ : Set ℝ)) ↔ _
    rw [hpre]
    rfl
  have hR : MeasurableSet (trialReflectionHalfspace ℝ a) := measurableSet_Ici.prod MeasurableSet.univ
  calc
    _ ≤ Measure.map (halfSample a i) (volume.restrict (Iic a ×ˢ univ)) :=
      Measure.map_mono (Measure.restrict_mono (Set.prod_mono Iio_subset_Iic_self Subset.rfl) le_rfl)
        (measurable_halfSample a i)
    _ = ENNReal.ofReal |c⁻¹| • volume.restrict (trialReflectionHalfspace ℝ a) := by
      rw [← hpre', ← Measure.restrict_map (measurable_halfSample a i) hR, hfull,
        Measure.restrict_smul]
    _ ≤ _ := by
      have h : |c⁻¹| ≤ 1 := by
        rw [abs_inv, inv_le_one₀ (abs_pos.mpr hc.ne), abs_of_neg hc]
        linarith [reflectionNode_le i]
      intro t
      rw [smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal h)

private theorem eLpNorm_two_partition {X G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    (g : X → G) :
    eLpNorm g 2 μ ≤ eLpNorm g 2 (μ.restrict s) + eLpNorm g 2 (μ.restrict sᶜ) := by
  classical
  have he : g = s.indicator g + sᶜ.indicator g := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  calc
    _ = eLpNorm (s.indicator g + sᶜ.indicator g) 2 μ := congrArg (fun f ↦ eLpNorm f 2 μ) he
    _ ≤ _ := by
      simpa only [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict hs.compl.nullMeasurableSet] using
        eLpNorm_add_le (f := s.indicator g) (g := sᶜ.indicator g) (μ := μ)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Lemma B.3: finite reflection extends jointly `C^m` half-line data with a real parameter. Each
full Fréchet jet is controlled in `L²` by the same-order input jet. `eLpNorm` expresses the bound
without a finiteness convention. -/
theorem trialReflectionProduct_l2 (m : ℕ) (a : ℝ) :
    ∃ C : ℝ≥0, ∀ f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ m f (trialReflectionHalfspace ℝ a) →
      ContDiff ℝ m (trialReflectionProduct m a f) ∧
      EqOn (trialReflectionProduct m a f) f (trialReflectionHalfspace ℝ a) ∧
      ∀ j ≤ m,
        eLpNorm (iteratedFDeriv ℝ j (trialReflectionProduct m a f)) 2 volume ≤
          (C : ℝ≥0∞) * eLpNorm (iteratedFDerivWithin ℝ j f (trialReflectionHalfspace ℝ a)) 2
            (volume.restrict (trialReflectionHalfspace ℝ a)) := by
  let b (i : Fin (m + 1)) : ℝ :=
    |trialReflectionWeight i| * max 1 ‖trialReflectionProdLinear ℝ i‖ ^ m
  have hb (i : Fin (m + 1)) : 0 ≤ b i :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  let B (i : Fin (m + 1)) : ℝ≥0 := ⟨b i, hb i⟩
  refine ⟨1 + ∑ i, B i, fun f hf ↦ ?_⟩
  have hF := contDiff_trialReflectionProduct hf
  refine ⟨hF, fun x hx ↦ trialReflectionProduct_eq_of_le hx.1, fun j hj ↦ ?_⟩
  let s := trialReflectionHalfspace ℝ a
  let u : Set (ℝ × ℝ) := Iio a ×ˢ univ
  let μ := (volume : Measure (ℝ × ℝ)).restrict s
  let ν := (volume : Measure (ℝ × ℝ)).restrict u
  have hs : MeasurableSet s := measurableSet_Ici.prod MeasurableSet.univ
  have hu : MeasurableSet u := measurableSet_Iio.prod MeasurableSet.univ
  have hcompl : sᶜ = u := by ext x; simp [s, u, trialReflectionHalfspace, not_le]
  let g := iteratedFDeriv ℝ j (trialReflectionProduct m a f)
  let d := iteratedFDerivWithin ℝ j f s
  have hg : Continuous g := hF.continuous_iteratedFDeriv (Nat.cast_le.mpr hj)
  have hd : AEStronglyMeasurable d μ :=
    (hf.continuousOn_iteratedFDerivWithin (Nat.cast_le.mpr hj)
      ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)).aestronglyMeasurable hs
  have hr : eLpNorm g 2 μ = eLpNorm d 2 μ :=
    eLpNorm_congr_ae ((ae_restrict_mem hs).mono fun _ hx ↦
      iteratedFDeriv_trialReflectionProduct_right hj hf hx.1)
  let v (i : Fin (m + 1)) := (fun x ↦ ‖d x‖) ∘ halfSample a i
  have hv (i : Fin (m + 1)) : AEStronglyMeasurable (v i) ν :=
    (hd.norm.mono_measure (map_halfSample_le a i)).comp_aemeasurable
      (measurable_halfSample a i).aemeasurable
  have hnorm (i : Fin (m + 1)) : eLpNorm (v i) 2 ν ≤ eLpNorm d 2 μ := by
    dsimp only [v]
    rw [← eLpNorm_map_measure (hd.norm.mono_measure (map_halfSample_le a i))
      (measurable_halfSample a i).aemeasurable, ← eLpNorm_norm d hd]
    exact eLpNorm_mono_measure _ (map_halfSample_le a i)
  have hl : eLpNorm g 2 ν ≤ (∑ i, (B i : ℝ≥0∞)) * eLpNorm d 2 μ := by
    calc
      _ ≤ eLpNorm (∑ i, b i • v i) 2 ν := by
        apply eLpNorm_mono_ae_real (hg.aestronglyMeasurable)
        filter_upwards [ae_restrict_mem hu] with x hx
        have hxa : x.1 < a := hx.1
        change ‖iteratedFDeriv ℝ j (trialReflectionProduct m a f) x‖ ≤ _
        rw [iteratedFDeriv_trialReflectionProduct_left hj hf hxa.le, Finset.sum_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        change |trialReflectionWeight i| * ‖(d (halfSample a i x)).compContinuousLinearMap
          (fun _ ↦ trialReflectionProdLinear ℝ i)‖ ≤ b i * ‖d (halfSample a i x)‖
        have he := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (d (halfSample a i x)) (fun _ ↦ trialReflectionProdLinear ℝ i)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
        have hp : ‖trialReflectionProdLinear ℝ i‖ ^ j ≤ max 1 ‖trialReflectionProdLinear ℝ i‖ ^ m :=
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
            (pow_le_pow_right₀ (le_max_left _ _) hj)
        unfold b
        rw [mul_assoc, mul_comm (max 1 ‖trialReflectionProdLinear ℝ i‖ ^ m)]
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
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hb i)]
          rw [ENNReal.ofReal_eq_coe_nnreal (hb i)]
          exact mul_le_mul_right (hnorm i) _)
  have h := eLpNorm_two_partition (μ := volume) hs g
  change eLpNorm g 2 volume ≤ _ at h ⊢
  change eLpNorm g 2 volume ≤ eLpNorm g 2 μ + eLpNorm g 2 (volume.restrict sᶜ) at h
  rw [hcompl, hr] at h
  refine h.trans ?_
  change _ ≤ ((↑(1 + ∑ i, B i)) : ℝ≥0∞) * eLpNorm d 2 μ
  push_cast
  rw [add_mul, one_mul]
  exact add_le_add_right hl _

/-- Width of the reflection collar; all sample radii stay at least `R / 2`. -/
def reflectionCollarWidth (m : ℕ) (R : ℝ) : ℝ := R / (2 * ((m : ℝ) + 1))

private theorem reflectionCollarWidth_pos (m : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < reflectionCollarWidth m R := by
  unfold reflectionCollarWidth
  positivity

private theorem reflectionCollarWidth_le (m : ℕ) (R : ℝ) :
    ((m : ℝ) + 1) * reflectionCollarWidth m R ≤ R / 2 := by
  have h : 0 < (m : ℝ) + 1 := by positivity
  unfold reflectionCollarWidth
  rw [← mul_div_assoc, mul_comm (2 : ℝ), mul_div_mul_left _ _ h.ne']

/-- The spatial extension of Lemma B.3 on a ball, using the radially reflected samples and a smooth
cutoff in the exterior collar. The support bound is uniform in the real parameter. -/
theorem trialBallReflection_compactSpatialSupport (m : ℕ) {R : ℝ} (hR : 0 < R)
    {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ m f (trialBallDomain ℝ R)) :
    let F := trialBallReflection m R (reflectionCollarWidth m R) f
    ContDiff ℝ m F ∧ EqOn F f (trialBallDomain ℝ R) ∧
    ∀ t : ℝ, HasCompactSupport (fun x ↦ F (t, x)) := by
  dsimp only
  have hr := reflectionCollarWidth_pos m hR
  refine ⟨contDiff_trialBallReflection hR hr (reflectionCollarWidth_le m R) hf,
    eqOn_trialBallReflection .., fun t ↦ ?_⟩
  refine HasCompactSupport.intro' (isCompact_closedBall (0 : Space)
    (R + reflectionCollarWidth m R / 2)) Metric.isClosed_closedBall ?_
  intro x hx
  apply trialBallReflection_eq_zero hr
  exact le_of_lt (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx)

/-- The coefficients of the shared reflection solve the transposed power-matrix system. -/
theorem trialReflectionWeight_powerMatrix_mulVec (m : ℕ) :
    Matrix.mulVec (Matrix.of (fun (j i : Fin (m + 1)) ↦ trialReflectionNode i ^ j.val))
      (@trialReflectionWeight m) = 1 := by
  funext j
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_comm] using
    sum_trialReflectionWeight_mul_pow (n := m) (j := j.val) (Nat.le_of_lt_succ j.isLt)

private def radialAffine (R c : ℝ) (y : Space) : Space :=
  ((R + c * (‖y‖ - R)) / ‖y‖) • y

private theorem measurable_radialAffine (R c : ℝ) : Measurable (radialAffine R c) := by
  unfold radialAffine
  fun_prop

private theorem contDiffAt_radialAffine (R c : ℝ) {y : Space} (hy : 0 < ‖y‖) :
    ContDiffAt ℝ 1 (radialAffine R c) y := by
  have hn : ContDiffAt ℝ 1 (fun z : Space ↦ ‖z‖) y := contDiffAt_id.norm ℝ (norm_pos_iff.mp hy)
  exact ((contDiffAt_const.add (contDiffAt_const.mul (hn.sub contDiffAt_const))).div hn hy.ne').smul
    contDiffAt_id

private theorem norm_radialAffine {R c : ℝ} {y : Space} (hy : 0 < ‖y‖)
    (hp : 0 < R + c * (‖y‖ - R)) : ‖radialAffine R c y‖ = R + c * (‖y‖ - R) := by
  simp only [radialAffine, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hp hy),
    div_mul_cancel₀ _ hy.ne']

private theorem radialAffine_inverse {R c : ℝ} {y : Space} (hc : c ≠ 0)
    (hy : 0 < ‖y‖) (hp : 0 < R + c * (‖y‖ - R)) :
    radialAffine R c⁻¹ (radialAffine R c y) = y := by
  have hs := norm_radialAffine hy hp
  rw [radialAffine, hs, radialAffine, show R + c⁻¹ * (R + c * (‖y‖ - R) - R) = ‖y‖ by
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, add_sub_cancel],
    smul_smul, div_mul_div_cancel₀ hp.ne', div_self hy.ne', one_smul]

private theorem map_radialAffine_le {m : ℕ} {R r : ℝ} (hR : 0 < R)
    (hb : ((m : ℝ) + 1) * r ≤ R / 2) (i : Fin (m + 1)) :
    ∃ K : ℝ≥0, Measure.map (radialAffine R (trialReflectionNode i))
      (volume.restrict {y | R < ‖y‖ ∧ ‖y‖ < R + r}) ≤
      (K : ℝ≥0∞) • volume.restrict (Metric.closedBall 0 R) := by
  let c := trialReflectionNode i
  let A : Set Space := {y | R < ‖y‖ ∧ ‖y‖ < R + r}
  let K₀ : Set Space := Metric.closedBall 0 R ∩ {y | R / 2 ≤ ‖y‖}
  let g := radialAffine R c⁻¹
  have hmeas : Measurable (radialAffine R c) := measurable_radialAffine _ _
  have hA : MeasurableSet A := (isOpen_Ioo.preimage continuous_norm).measurableSet
  have hclosed : IsClosed K₀ := Metric.isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm)
  have hk : IsCompact K₀ := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hc : c ≠ 0 := ((reflectionNode_le i).trans_lt (by norm_num)).ne
  have hy (y : Space) (hy : y ∈ K₀) : 0 < ‖y‖ := (half_pos hR).trans_le hy.2
  have hdiff (y : Space) (h : y ∈ K₀) : HasFDerivAt g (fderiv ℝ g y) y :=
    (contDiffAt_radialAffine R c⁻¹ (hy y h)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hcont : ContinuousOn (fun y ↦ |(fderiv ℝ g y).det|) K₀ := by
    have ho : IsOpen {y : Space | 0 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hg : ContDiffOn ℝ 1 g {y : Space | 0 < ‖y‖} :=
      fun _ h ↦ (contDiffAt_radialAffine R c⁻¹ h).contDiffWithinAt
    have hf : ContinuousOn (fderiv ℝ g) {y : Space | 0 < ‖y‖} :=
      (hg.continuousOn_fderivWithin ho.uniqueDiffOn le_rfl).congr
        (fun y h ↦ fderivWithin_of_isOpen ho h |>.symm)
    exact (ContinuousLinearMap.continuous_det.abs.comp_continuousOn hf).mono (fun y h ↦ hy y h)
  obtain ⟨B, hB⟩ := hk.bddAbove_image hcont
  let D : ℝ≥0 := ⟨max 0 B, le_max_left _ _⟩
  refine ⟨D, Measure.le_iff.mpr fun t ht ↦ ?_⟩
  rw [Measure.map_apply hmeas ht, Measure.restrict_apply (hmeas ht), smul_apply, smul_eq_mul,
    Measure.restrict_apply ht]
  let U := t ∩ K₀
  have hU : MeasurableSet U := ht.inter hclosed.measurableSet
  have hsub : radialAffine R c ⁻¹' t ∩ A ⊆ g '' U := by
    intro y hy'
    have hyA : R < ‖y‖ ∧ ‖y‖ < R + r := hy'.2
    have hp₀ := trialReflectionTime_mem_Icc i (a := 0) (r := r) (t := R - ‖y‖)
      ⟨by linarith [hyA.2], by linarith [hyA.1]⟩
    simp only [mem_Icc, zero_add, trialReflectionTime, sub_zero] at hp₀
    have he : c * (‖y‖ - R) = -(c * (R - ‖y‖)) := by ring
    have hp : R / 2 ≤ R + c * (‖y‖ - R) := by rw [he]; linarith [hp₀.2]
    have hp' : R + c * (‖y‖ - R) ≤ R := by rw [he]; linarith [hp₀.1]
    have hpos := (half_pos hR).trans_le hp
    have hnorm := norm_radialAffine (hR.trans hyA.1) hpos
    refine ⟨radialAffine R c y, ⟨hy'.1, ?_⟩, radialAffine_inverse hc (hR.trans hyA.1) hpos⟩
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right, hnorm] using hp',
      by change R / 2 ≤ ‖radialAffine R c y‖; rw [hnorm]; exact hp⟩
  calc
    _ ≤ volume (g '' U) := measure_mono hsub
    _ ≤ ∫⁻ y in U, ENNReal.ofReal |(fderiv ℝ g y).det| ∂volume :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hU
        (fun y hy' ↦ (hdiff y hy'.2).hasFDerivWithinAt)
    _ ≤ ∫⁻ _ in U, (D : ℝ≥0∞) ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with y hy'
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((hB (mem_image_of_mem _ hy'.2)).trans (le_max_right _ _))
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact mul_le_mul_right (measure_mono (fun y (hy' : y ∈ U) ↦
        show y ∈ t ∩ Metric.closedBall 0 R from ⟨hy'.1, hy'.2.1⟩)) _

private theorem ballSample_eq_radialAffine {m : ℕ} (R : ℝ) (i : Fin (m + 1)) :
    ballSample (P := ℝ) (Y := Space) R i = Prod.map id (radialAffine R (trialReflectionNode i)) := by
  funext x
  simp only [ballSample, radialAffine, trialReflectionTime, Prod.map, id_eq, zero_add, sub_zero]
  rw [show R - trialReflectionNode i * (R - ‖x.2‖) =
    R + trialReflectionNode i * (‖x.2‖ - R) by ring]

private theorem map_ballSample_le {m : ℕ} {R r : ℝ} (hR : 0 < R)
    (hb : ((m : ℝ) + 1) * r ≤ R / 2) (i : Fin (m + 1)) :
    ∃ K : ℝ≥0, Measure.map (ballSample R i)
      ((volume : Measure (ℝ × Space)).restrict {x | R < ‖x.2‖ ∧ ‖x.2‖ < R + r}) ≤
        (K : ℝ≥0∞) • volume.restrict (trialBallDomain ℝ R) := by
  obtain ⟨K, hK⟩ := map_radialAffine_le hR hb i
  refine ⟨K, ?_⟩
  rw [ballSample_eq_radialAffine, trialBallDomain, Measure.volume_eq_prod ℝ Space]
  rw [show {x : ℝ × Space | R < ‖x.2‖ ∧ ‖x.2‖ < R + r} =
    (univ : Set ℝ) ×ˢ {y : Space | R < ‖y‖ ∧ ‖y‖ < R + r} by ext x; simp]
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.map_prod_map _ _ measurable_id (measurable_radialAffine ..), Measure.map_id,
    ← Measure.prod_smul_right]
  exact Measure.prod_mono le_rfl hK

private theorem norm_ballReflection_jet_le {m j : ℕ} (hj : j ≤ m) {R r : ℝ}
    (hR : 0 < R) (hb : ((m : ℝ) + 1) * r ≤ R / 2) :
    ∃ C : ℝ≥0, ∀ (f : ℝ × Space → ℝ), ContDiffOn ℝ m f (trialBallDomain ℝ R) →
      ∀ x : ℝ × Space, R < ‖x.2‖ → ‖x.2‖ < R + r →
      ‖iteratedFDeriv ℝ j (trialBallReflection m R r f) x‖ ≤ (C : ℝ) *
        ∑ i : Fin (m + 1), ∑ l : Fin (m + 1),
          ‖iteratedFDerivWithin ℝ l.val f (trialBallDomain ℝ R) (ballSample R i x)‖ := by
  obtain ⟨B, hB, hcut⟩ := exists_cutoffJetBound (P := ℝ) (Y := Space) (r := r) j hR
  choose D hD hsample using fun i : Fin (m + 1) ↦
    exists_sampleJetBound (P := ℝ) (Y := Space) (r := r) i hR
  let A (l : ℕ) := ∑ i : Fin (m + 1), |trialReflectionWeight i| * (l.factorial * D i ^ l)
  have hA (l : ℕ) : 0 ≤ A l := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans (hD i)) _))
  let C := ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * B * A (j - l)
  have hC : 0 ≤ C := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB)) (hA _)
  refine ⟨⟨C, hC⟩, fun f hf x h₁ h₂ ↦ ?_⟩
  let s : Set (ℝ × Space) := {z | R < ‖z.2‖ ∧ ‖z.2‖ < R + r}
  have hs : IsOpen s := isOpen_ballAnnulus R (R + r)
  have hx : x ∈ s := ⟨h₁, h₂⟩
  have he : trialBallReflection m R r f =ᶠ[𝓝 x] ballExterior m R r f :=
    eventuallyEq_of_mem (hs.mem_nhds hx) fun z hz ↦ by
      change R < ‖z.2‖ ∧ ‖z.2‖ < R + r at hz
      simp only [trialBallReflection, ite_eq_right hz.1.not_ge, ite_eq_left hz.2]
  rw [(he.iteratedFDeriv ℝ j).self_of_nhds, ← iteratedFDerivWithin_of_isOpen j hs hx]
  let q (i : Fin (m + 1)) (l : Fin (m + 1)) :=
    ‖iteratedFDerivWithin ℝ l.val f (trialBallDomain ℝ R) (ballSample R i x)‖
  let M := ∑ i, ∑ l, q i l
  have hbudget (i : Fin (m + 1)) (l : ℕ) (hl : l ≤ m) :
      ‖iteratedFDerivWithin ℝ l f (trialBallDomain ℝ R) (ballSample R i x)‖ ≤ M :=
    (Finset.single_le_sum (f := q i) (fun l _ ↦ norm_nonneg _) (Finset.mem_univ ⟨l, Nat.lt_succ_of_le hl⟩)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ l, q i l)
        (fun i _ ↦ Finset.sum_nonneg fun l _ ↦ norm_nonneg _) (Finset.mem_univ i))
  have hm (i : Fin (m + 1)) : MapsTo (ballSample R i) s (trialBallDomain ℝ R) :=
    fun _ hz ↦ sample_mem hR hb hz.1.le hz.2.le i
  have hd (i : Fin (m + 1)) : ContDiffOn ℝ m (ballSample R i) s :=
    fun _ hz ↦ (contDiffAt_ballSample R i (hR.trans hz.1)).contDiffWithinAt
  have hc : ContDiffOn ℝ m (fun z : ℝ × Space ↦ ballCutoff R r z.2) s :=
    fun _ hz ↦ (contDiffAt_cutoff (n := m) (hR.trans hz.1)).contDiffWithinAt
  let g (i : Fin (m + 1)) := f ∘ ballSample R i
  have hg (i : Fin (m + 1)) : ContDiffOn ℝ m (g i) s := hf.comp (hd i) (hm i)
  let S (z : ℝ × Space) := ∑ i : Fin (m + 1), trialReflectionWeight i • g i z
  have hS : ContDiffOn ℝ m S s := ContDiffOn.sum fun i _ ↦ (hg i).const_smul _
  have hcomp (l : ℕ) (hl : l ≤ j) (i : Fin (m + 1)) :
      ‖iteratedFDerivWithin ℝ l (g i) s x‖ ≤ (l.factorial * D i ^ l) * M := by
    have h := norm_iteratedFDerivWithin_comp_le hf (hd i) (Nat.cast_le.mpr (hl.trans hj))
      (uniqueDiffOn_trialBallDomain hR) hs.uniqueDiffOn (hm i) hx
      (fun a ha ↦ hbudget i a (ha.trans (hl.trans hj)))
      (D := D i) (fun a ha ha' ↦ by
        rw [iteratedFDerivWithin_of_isOpen a hs hx]
        exact hsample i a ha (ha'.trans (hl.trans hj)) x h₁.le h₂.le)
    simpa only [mul_right_comm (l.factorial : ℝ) M] using h
  have hsum (l : ℕ) (hl : l ≤ j) : ‖iteratedFDerivWithin ℝ l S s x‖ ≤ A l * M := by
    have hreg (i : Fin (m + 1)) := ((hg i).of_le (Nat.cast_le.mpr (hl.trans hj))) x hx
    change ‖iteratedFDerivWithin ℝ l (fun z ↦ ∑ i : Fin (m + 1),
      trialReflectionWeight i • g i z) s x‖ ≤ (∑ i, |trialReflectionWeight i| * (l.factorial * D i ^ l)) * M
    rw [iteratedFDerivWithin_fun_sum_apply hs.uniqueDiffOn hx
      (fun i _ ↦ (hreg i).const_smul (trialReflectionWeight i)), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    change ‖iteratedFDerivWithin ℝ l (trialReflectionWeight i • g i) s x‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply (hreg i) hs.uniqueDiffOn hx,
      norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcomp l hl i) (abs_nonneg _)
  change ‖iteratedFDerivWithin ℝ j (fun z ↦ ballCutoff R r z.2 • S z) s x‖ ≤ C * M
  refine (norm_iteratedFDerivWithin_smul_le hc hS hs.uniqueDiffOn hx
    (Nat.cast_le.mpr hj)).trans ?_
  dsimp only [C]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  rw [iteratedFDerivWithin_of_isOpen l hs hx, mul_assoc ((j.choose l : ℝ) * B) (A (j - l)) M]
  exact mul_le_mul_of_nonneg'
    (mul_le_mul_of_nonneg_left (hcut l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) x h₁.le h₂.le)
      (Nat.cast_nonneg _)) (hsum _ (Nat.sub_le _ _)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB))

private theorem eLpNorm_ballReflection_eq_collar {m j : ℕ} {R r : ℝ} (hr : 0 < r)
    (f : ℝ × Space → ℝ) :
    eLpNorm (iteratedFDeriv ℝ j (trialBallReflection m R r f)) 2
      (volume.restrict (trialBallDomain ℝ R)ᶜ) =
    eLpNorm (iteratedFDeriv ℝ j (trialBallReflection m R r f)) 2
      (volume.restrict {x | R < ‖x.2‖ ∧ ‖x.2‖ < R + r}) := by
  classical
  let s := trialBallDomain ℝ (Y := Space) R
  let u : Set (ℝ × Space) := {x | R < ‖x.2‖ ∧ ‖x.2‖ < R + r}
  let F := trialBallReflection m R r f
  let g := iteratedFDeriv ℝ j F
  have hs : MeasurableSet s := MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have hu : MeasurableSet u := (isOpen_ballAnnulus _ _).measurableSet
  have hsub : u ⊆ sᶜ := fun _ h hs' ↦ h.1.not_ge (mem_ballDomain.mp hs')
  have he : g =ᵐ[volume.restrict sᶜ] u.indicator g := by
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    by_cases hxu : x ∈ u
    · exact (indicator_of_mem hxu _).symm
    · rw [indicator_of_notMem hxu]
      have hlt : R < ‖x.2‖ := lt_of_not_ge (fun h ↦ hx (mem_ballDomain.mpr h))
      have hx' : R + r ≤ ‖x.2‖ := le_of_not_gt (fun h ↦ hxu ⟨hlt, h⟩)
      have hx'' : R + r / 2 < ‖x.2‖ := by linarith
      have ho : IsOpen {z : ℝ × Space | R + r / 2 < ‖z.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      have hzero : F =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
        eventuallyEq_of_mem (ho.mem_nhds hx'') fun _ hz ↦ trialBallReflection_eq_zero hr hz.le
      change iteratedFDeriv ℝ j F x = 0
      rw [(hzero.iteratedFDeriv ℝ j).self_of_nhds]
      cases j with
      | zero => exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_zero, norm_zero])
      | succ j => rw [iteratedFDeriv_succ_const]; rfl
  change eLpNorm g 2 (volume.restrict sᶜ) = eLpNorm g 2 (volume.restrict u)
  refine (eLpNorm_congr_ae he).trans ?_
  calc
    _ = eLpNorm g 2 ((volume.restrict sᶜ).restrict u) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hu.nullMeasurableSet
    _ = _ := by rw [Measure.restrict_restrict_of_subset hsub]

private theorem trialBallReflection_l2_order {m j : ℕ} (hj : j ≤ m) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hb : ((m : ℝ) + 1) * r ≤ R / 2) :
    ∃ C : ℝ≥0, ∀ f : ℝ × Space → ℝ, ContDiffOn ℝ m f (trialBallDomain ℝ R) →
      eLpNorm (iteratedFDeriv ℝ j (trialBallReflection m R r f)) 2 volume ≤ (C : ℝ≥0∞) *
        ∑ l : Fin (m + 1), eLpNorm (iteratedFDerivWithin ℝ l.val f (trialBallDomain ℝ R)) 2
          (volume.restrict (trialBallDomain ℝ R)) := by
  obtain ⟨C, hC⟩ := norm_ballReflection_jet_le hj hR hb
  choose K hK using fun i : Fin (m + 1) ↦ map_ballSample_le hR hb i
  let L (i : Fin (m + 1)) := K i ^ ((1 / (2 : ℝ≥0∞)).toReal)
  refine ⟨1 + C * ∑ i, L i, fun f hf ↦ ?_⟩
  let s := trialBallDomain ℝ (Y := Space) R
  let u : Set (ℝ × Space) := {x | R < ‖x.2‖ ∧ ‖x.2‖ < R + r}
  let μ := (volume : Measure (ℝ × Space)).restrict s
  let ν := (volume : Measure (ℝ × Space)).restrict u
  let g := iteratedFDeriv ℝ j (trialBallReflection m R r f)
  let d (l : Fin (m + 1)) := iteratedFDerivWithin ℝ l.val f s
  let v (i l : Fin (m + 1)) := (fun y ↦ ‖d l y‖) ∘ ballSample R i
  let S := ∑ l, eLpNorm (d l) 2 μ
  have hs : MeasurableSet s := MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have hu : MeasurableSet u := (isOpen_ballAnnulus _ _).measurableSet
  have hg := (contDiff_trialBallReflection hR hr hb hf).continuous_iteratedFDeriv (Nat.cast_le.mpr hj)
  have hd (l : Fin (m + 1)) : AEStronglyMeasurable (d l) μ :=
    (hf.continuousOn_iteratedFDerivWithin (Nat.cast_le.mpr (Nat.le_of_lt_succ l.isLt))
      (uniqueDiffOn_trialBallDomain hR)).aestronglyMeasurable hs
  have hv (i l : Fin (m + 1)) : eLpNorm (v i l) 2 ν ≤ (L i : ℝ≥0∞) * eLpNorm (d l) 2 μ := by
    have hmeas : Measurable (ballSample (P := ℝ) (Y := Space) R i) := by
      rw [ballSample_eq_radialAffine]
      exact measurable_id.prodMap (measurable_radialAffine ..)
    have ha := ((hd l).norm.smul_measure (K i : ℝ≥0∞)).mono_measure (hK i)
    dsimp only [v]
    rw [← eLpNorm_map_measure ha hmeas.aemeasurable]
    refine (eLpNorm_mono_measure _ (hK i)).trans ?_
    dsimp only [L]
    rw [ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg, ← eLpNorm_norm _ (hd l)]
    exact eLpNorm_smul_measure_le ..
  have hinner (i : Fin (m + 1)) : eLpNorm (∑ l, v i l) 2 ν ≤ (L i : ℝ≥0∞) * S := by
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ hv i l
  have houter : eLpNorm (∑ i, ∑ l, v i l) 2 ν ≤ (∑ i, (L i : ℝ≥0∞)) * S := by
    refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hinner i
  have hcollar : eLpNorm g 2 ν ≤ (C : ℝ≥0∞) * ((∑ i, (L i : ℝ≥0∞)) * S) := by
    calc
      _ ≤ eLpNorm ((C : ℝ) • ∑ i, ∑ l, v i l) 2 ν := by
        apply eLpNorm_mono_ae_real hg.aestronglyMeasurable
        filter_upwards [ae_restrict_mem hu] with x hx
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact hC f hf x hx.1 hx.2
      _ ≤ _ := by
        refine eLpNorm_const_smul_le.trans ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        exact mul_le_mul_right houter _
  have hball : eLpNorm g 2 μ ≤ S := by
    let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have he : g =ᵐ[μ] d k := (ae_restrict_mem hs).mono fun _ hx ↦
      iteratedFDeriv_trialBallReflection_eq hj hR hr hb hf hx
    rw [eLpNorm_congr_ae he]
    exact Finset.single_le_sum (f := fun l ↦ eLpNorm (d l) 2 μ)
      (fun _ _ ↦ zero_le) (Finset.mem_univ k)
  have he := eLpNorm_two_partition (μ := volume) hs g
  change eLpNorm g 2 volume ≤ eLpNorm g 2 μ +
    eLpNorm (iteratedFDeriv ℝ j (trialBallReflection m R r f)) 2 (volume.restrict sᶜ) at he
  rw [eLpNorm_ballReflection_eq_collar hr f] at he
  refine he.trans ((add_le_add hball hcollar).trans_eq ?_)
  change S + _ = ((↑(1 + C * ∑ i, L i)) : ℝ≥0∞) * S
  push_cast
  rw [add_mul, one_mul, mul_assoc]

/-- Lemma B.3 on a ball: the radial reflection with cutoff extends `C^m` data on the closed spatial
ball. Its joint derivatives are bounded in `L²` by the sum of all input jet norms through order `m`,
with a constant depending only on `m` and `R`. The fixed spatial support bound is uniform in the
time parameter. -/
theorem trialBallReflection_l2 (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0, ∀ f : ℝ × Space → ℝ, ContDiffOn ℝ m f (trialBallDomain ℝ R) →
      let F := trialBallReflection m R (reflectionCollarWidth m R) f
      ContDiff ℝ m F ∧ EqOn F f (trialBallDomain ℝ R) ∧
      (∀ t : ℝ, HasCompactSupport (fun x ↦ F (t, x))) ∧
      ∀ j ≤ m, eLpNorm (iteratedFDeriv ℝ j F) 2 volume ≤ (C : ℝ≥0∞) *
        ∑ l : Fin (m + 1), eLpNorm (iteratedFDerivWithin ℝ l.val f (trialBallDomain ℝ R)) 2
          (volume.restrict (trialBallDomain ℝ R)) := by
  choose C hC using fun j : Fin (m + 1) ↦ trialBallReflection_l2_order
    (Nat.le_of_lt_succ j.isLt) hR (reflectionCollarWidth_pos m hR) (reflectionCollarWidth_le m R)
  refine ⟨∑ k, C k, fun f hf ↦ ?_⟩
  obtain ⟨hreg, heq, hsupp⟩ := trialBallReflection_compactSpatialSupport m hR hf
  refine ⟨hreg, heq, hsupp, fun j hj ↦ ?_⟩
  let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  refine (hC k f hf).trans (mul_le_mul_left ?_ _)
  exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k))

/-- The reflection formula of Lemma B.3 is linear on ambient representatives of the closed-ball
data. Its restriction to those representatives with `C^m` data and square-integrable jets is bounded
by `trialBallReflection_l2`. -/
def ballReflectionLinearMap (m : ℕ) (R : ℝ) : (ℝ × Space → ℝ) →ₗ[ℝ] (ℝ × Space → ℝ) where
  toFun := trialBallReflection m R (reflectionCollarWidth m R)
  map_add' f g := by
    funext x
    by_cases h : ‖x.2‖ ≤ R
    · simp [trialBallReflection, h]
    · by_cases h' : ‖x.2‖ < R + reflectionCollarWidth m R
      · simp only [trialBallReflection, ite_eq_right h, ite_eq_left h', ballExterior, Pi.add_apply,
          smul_add, Finset.sum_add_distrib]
      · simp [trialBallReflection, h, h']
  map_smul' c f := by
    funext x
    by_cases h : ‖x.2‖ ≤ R
    · simp [trialBallReflection, h]
    · by_cases h' : ‖x.2‖ < R + reflectionCollarWidth m R
      · simp only [trialBallReflection, ite_eq_right h, ite_eq_left h', ballExterior, Pi.smul_apply,
          RingHom.id_apply]
        simp_rw [smul_comm (trialReflectionWeight _ : ℝ) c, ← Finset.smul_sum]
        exact smul_comm _ _ _
      · simp [trialBallReflection, h, h']

/-- Square-integrable closed-ball jets give square-integrable ambient jets. -/
theorem memLp_iteratedFDeriv_trialBallReflection {m j : ℕ} (hj : j ≤ m) {R : ℝ} (hR : 0 < R)
    {f : ℝ × Space → ℝ} (hf : ContDiffOn ℝ m f (trialBallDomain ℝ R))
    (hL2 : ∀ l ≤ m, MemLp (iteratedFDerivWithin ℝ l f (trialBallDomain ℝ R)) 2
      (volume.restrict (trialBallDomain ℝ R))) :
    MemLp (iteratedFDeriv ℝ j (trialBallReflection m R (reflectionCollarWidth m R) f)) 2 volume := by
  obtain ⟨C, hC⟩ := trialBallReflection_l2 m hR
  obtain ⟨_, _, _, hnorm⟩ := hC f hf
  apply (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
  refine (hnorm j hj).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
  exact ENNReal.sum_lt_top.mpr fun l _ ↦ (hL2 l.val (Nat.le_of_lt_succ l.isLt)).eLpNorm_lt_top

end NLW
