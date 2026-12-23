module

public import NLW.Scalar.LevelFullSource
public import NLW.Scalar.WeylGradientMeasure

import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Positivity

/-! # Norm conversion for the delayed level tests -/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

/-- The Cartesian bracket uses the angular frequency `2 * π • ξ`. -/
theorem japaneseBracket_le_scalarBracketFrequency (ξ : Space) :
    japaneseBracket ξ ≤ scalarBracketFrequency ξ := by
  unfold japaneseBracket scalarBracketFrequency
  apply Real.sqrt_le_sqrt
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact add_le_add_right (le_mul_of_one_le_left (sq_nonneg ‖ξ‖) (one_le_pow₀ hp)) _

private theorem scalarBracketFrequency_le_scaled_japaneseBracket (ξ : Space) :
    scalarBracketFrequency ξ ≤ (2 * Real.pi) * japaneseBracket ξ := by
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  unfold scalarBracketFrequency japaneseBracket
  have hs : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ hp
  calc
    _ ≤ Real.sqrt ((2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 2)) :=
      Real.sqrt_le_sqrt (by linarith only [hs])
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg (2 * Real.pi)),
      Real.sqrt_sq (zero_le_one.trans hp)]

private theorem sourceTailMeasure_eq_restrict (a₀ : ℝ) :
    sourceTailMeasure a₀ = (volume : Measure ST).restrict (Ioi a₀ ×ˢ univ) := by
  rw [sourceTailMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]

private theorem lpNorm_two_eq_sqrt {μ : Measure ST} {f : ST → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ z, ‖f z‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (Real.sqrt_eq_rpow _).symm

private theorem level_fourier_memLp {w : ST → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) :
    (MemLp (spatialFourierSlices w) 2 volume ∧
      lpNorm (spatialFourierSlices w) 2 volume = lpNorm w 2 volume) ∧
    MemLp (fun z : ST ↦ japaneseBracket z.2 • spatialFourierSlices w z) 2 volume := by
  have hd (i : Fin 3) :
      MemLp (fun z : ST ↦ fderiv ℝ (fun y ↦ w (z.1, y)) z.2
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) 2 volume := by
    let L : Space →L[ℝ] ST := (0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)
    let d : ST := L (EuclideanSpace.basisFun (Fin 3) ℝ i)
    have he (z : ST) : (fun y : Space ↦ (z.1, y)) = fun y ↦ (z.1, 0) + L y := by
      funext y
      simp [L]
    have h (z : ST) :
        HasFDerivAt (fun y : Space ↦ (z.1, y)) L z.2 := by
      rw [he z]
      exact L.hasFDerivAt.const_add (z.1, 0)
    have heq (z : ST) :
        fderiv ℝ (fun y ↦ w (z.1, y)) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) =
          fderiv ℝ w z d :=
      congrArg (fun L' : Space →L[ℝ] ℂ ↦ L' (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (((hw.differentiable (by simp) z).hasFDerivAt.comp z.2 (h z)).fderiv)
    simp_rw [heq]
    have hs : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ w z d) :=
      (hw.fderiv_right (by simp)).clm_apply contDiff_const
    exact hs.continuous.memLp_of_hasCompactSupport
      (hwc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ d))
  have hs (a : ℝ) : ContDiff ℝ ∞ (fun y : Space ↦ w (a, y)) :=
    hw.comp (contDiff_const.prodMk contDiff_id)
  have hc (a : ℝ) : HasCompactSupport (fun y : Space ↦ w (a, y)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
    exact fun y hy ↦ ⟨(a, y), subset_tsupport w hy, rfl⟩
  have h₀ : MemLp w 2 (volume : Measure ST) := hw.continuous.memLp_of_hasCompactSupport hwc
  rw [Measure.volume_eq_prod] at h₀ hd ⊢
  obtain ⟨hm, hn, hb, _⟩ := spatialFourierSlices_plancherel hw.continuous.measurable hs hc h₀ hd
  refine ⟨⟨hm, hn⟩, ?_⟩
  convert hb using 1
  funext z
  rw [spatialFourierWeight, Real.rpow_one]

private theorem scalarL2Norm_levelCoordinateTest (w : ST → ℝ) :
    scalarL2Norm (levelCoordinateTest w) = scalarL2Norm (fun z ↦ (w z : ℂ)) := by
  unfold scalarL2Norm
  congr 1
  exact levelPhysicalCoordinates_measurePreserving.integral_comp
    levelPhysicalCoordinates.toHomeomorph.measurableEmbedding (fun z ↦ ‖(w z : ℂ)‖ ^ 2)

private theorem scalarTimeDeriv_levelCoordinateTest {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) :
    scalarTimeDeriv (levelCoordinateTest w) = levelCoordinateTest (physicalLevelTimeDerivative w) := by
  funext x
  change fderiv ℝ (Complex.ofRealCLM ∘ (w ∘ levelPhysicalCoordinates)) x (1, 0) = _
  rw [Complex.ofRealCLM.fderiv_comp_left
      ((hw.differentiable (by simp) _).comp x levelPhysicalCoordinates.differentiableAt),
    fderiv_comp x (hw.differentiable (by simp) _) levelPhysicalCoordinates.differentiableAt,
    levelPhysicalCoordinates.fderiv]
  rfl

private theorem scalarSpatialFourier_levelCoordinateTest (w : ST → ℝ) :
    scalarSpatialFourier (levelCoordinateTest w) = weightedLevelTestFourier w := by
  rfl

/-- For a smooth compact physical field supported in the open time tail,
spatial Plancherel gives its Cartesian norm on that tail without loss. -/
theorem lpNorm_weightedLevelTestFourier_eq_scalarL2Norm
    {w : ST → ℝ} {a₀ : ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ Prod.fst ⁻¹' Ioi a₀) :
    lpNorm (weightedLevelTestFourier w) 2 (sourceTailMeasure a₀) =
      scalarL2Norm (levelCoordinateTest w) := by
  let f : ST → ℂ := fun z ↦ (w z : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hw
  have hfc : HasCompactSupport f :=
    hwc.mono fun _ hz hwz ↦ hz (Complex.ofReal_eq_zero.mpr hwz)
  have h₀ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hP := (level_fourier_memLp hf hfc).1
  have hzero : Function.support (weightedLevelTestFourier w) ⊆ Ioi a₀ ×ˢ univ := by
    intro z hz
    by_contra ht
    have hslice : (fun x : Space ↦ (w (z.1, x) : ℂ)) = 0 := by
      funext x
      apply Complex.ofReal_eq_zero.mpr
      by_contra hx
      have ha : (z.1, x) ∈ Prod.fst ⁻¹' Ioi a₀ :=
        hws (subset_tsupport w (a := (z.1, x)) hx)
      exact ht ⟨ha, mem_univ _⟩
    apply hz
    change 𝓕 (fun x : Space ↦ (w (z.1, x) : ℂ)) z.2 = 0
    rw [hslice]
    simp only [Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero]
  rw [sourceTailMeasure_eq_restrict]
  change lpNorm (spatialFourierSlices f) 2 ((volume : Measure ST).restrict (Ioi a₀ ×ˢ univ)) = _
  rw [← toReal_eLpNorm,
    eLpNorm_restrict_eq_of_support_subset hP.1.aestronglyMeasurable hzero, toReal_eLpNorm]
  rw [hP.2, lpNorm_two_eq_sqrt h₀.aestronglyMeasurable, scalarL2Norm_levelCoordinateTest]
  rfl

private theorem lpNorm_sourceTailMeasure_le_of_norm_le {f g : ST → ℂ} {a₀ : ℝ}
    (hg : MemLp g 2 volume) (hle : ∀ z, ‖f z‖ ≤ ‖g z‖) :
    lpNorm f 2 (sourceTailMeasure a₀) ≤ scalarL2Norm g := by
  have hμ : sourceTailMeasure a₀ ≤ volume := by
    rw [sourceTailMeasure_eq_restrict]
    exact Measure.restrict_le_self
  have hg' := hg.mono_measure hμ
  calc
    _ ≤ lpNorm g 2 (sourceTailMeasure a₀) := by
      rw [← lpNorm_norm hg'.aestronglyMeasurable]
      exact lpNorm_mono_real hg'.norm hle
    _ ≤ lpNorm g 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toNNReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure g hμ)
    _ = _ := lpNorm_two_eq_sqrt hg.aestronglyMeasurable

private theorem memLp_scalarBracket_of_levelTest {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    MemLp (fun z : ST ↦ scalarBracketFrequency z.2 • weightedLevelTestFourier w z) 2 volume := by
  have hf : ContDiff ℝ ∞ (fun z ↦ (w z : ℂ)) := Complex.ofRealCLM.contDiff.comp hw
  have hfc : HasCompactSupport (fun z ↦ (w z : ℂ)) :=
    hwc.mono fun _ hz hwz ↦ hz (Complex.ofReal_eq_zero.mpr hwz)
  have hJ := (level_fourier_memLp hf hfc).2
  have hbr : Continuous (scalarBracketFrequency (n := 3)) :=
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt
  have hm := (hbr.measurable.comp measurable_snd).smul (measurable_weightedLevelTestFourier hw hwc)
  apply (hJ.norm.const_smul (2 * Real.pi)).mono' hm.aestronglyMeasurable
  filter_upwards with z
  change ‖scalarBracketFrequency z.2 • weightedLevelTestFourier w z‖ ≤
    (2 * Real.pi) * ‖japaneseBracket z.2 • weightedLevelTestFourier w z‖
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (show 0 ≤ scalarBracketFrequency z.2 from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (japaneseBracket_pos z.2).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scalarBracketFrequency_le_scaled_japaneseBracket z.2) (norm_nonneg _)

private theorem levelTest_bracket_le {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a₀ : ℝ) :
    lpNorm (fun z : ST ↦ japaneseBracket z.2 • weightedLevelTestFourier w z) 2
      (sourceTailMeasure a₀) ≤ adjointBracketNorm (levelCoordinateTest w) := by
  rw [adjointBracketNorm, scalarSpatialFourier_levelCoordinateTest]
  apply lpNorm_sourceTailMeasure_le_of_norm_le (memLp_scalarBracket_of_levelTest hw hwc)
  intro z
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (japaneseBracket_pos z.2).le,
    Real.norm_of_nonneg (show 0 ≤ scalarBracketFrequency z.2 from Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (japaneseBracket_le_scalarBracketFrequency z.2) (norm_nonneg _)

private theorem levelTest_time_norms_le {w : ST → ℝ} {H : ℝ → ℝ} {a₀ : ℝ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ Prod.fst ⁻¹' Ioi a₀)
    (hH : Measurable H) (hHp : ∀ a, 0 ≤ H a) :
    let q := fun z : ST ↦ min 1 (H z.1 * japaneseBracket z.2) •
      weightedLevelTestFourier (physicalLevelTimeDerivative w) z
    lpNorm q 2 (sourceTailMeasure a₀) ≤ adjointTruncatedTimeNorm H (levelCoordinateTest w) ∧
    lpNorm q 2 (sourceTailMeasure a₀) ≤ scalarL2Norm (scalarTimeDeriv (levelCoordinateTest w)) := by
  intro q
  obtain ⟨hd, hds⟩ := physicalLevelTimeDerivative_test hw
  have hdc : HasCompactSupport (physicalLevelTimeDerivative w) := hwc.of_isClosed_subset (isClosed_tsupport _) hds
  let d := weightedLevelTestFourier (physicalLevelTimeDerivative w)
  have hfd : ContDiff ℝ ∞ (fun z ↦ (physicalLevelTimeDerivative w z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hd
  have hfdc : HasCompactSupport (fun z ↦ (physicalLevelTimeDerivative w z : ℂ)) :=
    hdc.mono fun _ hz h ↦ hz (Complex.ofReal_eq_zero.mpr h)
  have hmem : MemLp d 2 volume := (level_fourier_memLp hfd hfdc).1.1
  have hμ : sourceTailMeasure a₀ ≤ volume := by
    rw [sourceTailMeasure_eq_restrict]
    exact Measure.restrict_le_self
  have hmemTail := hmem.mono_measure hμ
  let s := fun z : ST ↦ min 1 (H z.1 * scalarBracketFrequency z.2)
  have hbr : Continuous (scalarBracketFrequency (n := 3)) :=
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt
  have hs : Measurable s := measurable_const.min ((hH.comp measurable_fst).mul
    (hbr.measurable.comp measurable_snd))
  have hq₀ (z : ST) : 0 ≤ min 1 (H z.1 * japaneseBracket z.2) :=
    le_min zero_le_one (mul_nonneg (hHp _) (japaneseBracket_pos _).le)
  have hs₀ (z : ST) : 0 ≤ s z :=
    le_min zero_le_one (mul_nonneg (hHp _) (Real.sqrt_nonneg _))
  have hm : MemLp (fun z ↦ s z • d z) 2 volume := by
    apply hmem.norm.mono' (hs.smul (measurable_weightedLevelTestFourier hd hdc)).aestronglyMeasurable
    filter_upwards with z
    change ‖s z • d z‖ ≤ ‖d z‖
    rw [norm_smul, Real.norm_of_nonneg (hs₀ z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  rw [adjointTruncatedTimeNorm, scalarTimeDeriv_levelCoordinateTest hw,
    scalarSpatialFourier_levelCoordinateTest]
  constructor
  · apply lpNorm_sourceTailMeasure_le_of_norm_le hm
    intro z
    change ‖min 1 (H z.1 * japaneseBracket z.2) • d z‖ ≤ ‖s z • d z‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hq₀ z), Real.norm_of_nonneg (hs₀ z)]
    exact mul_le_mul_of_nonneg_right (min_le_min le_rfl
      (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency z.2) (hHp _)))
      (norm_nonneg _)
  · rw [← lpNorm_weightedLevelTestFourier_eq_scalarL2Norm hd hdc (hds.trans hws),
      ← lpNorm_norm hmemTail.aestronglyMeasurable]
    apply lpNorm_mono_real hmemTail.norm
    intro z
    change ‖min 1 (H z.1 * japaneseBracket z.2) • d z‖ ≤ ‖d z‖
    rw [norm_smul, Real.norm_of_nonneg (hq₀ z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

/-- The two weighted Fourier coordinates in the estimate (9.23) for one level are controlled by
either scalar adjoint norm. The loss comes from moving the time derivative through the weight and is
independent of the delays. -/
theorem physicalLevelTransition_testPairs_norm_le
    {r R c γ δ a₀ : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hTime : T ⊆ Ioi a₀)
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwidth : ∀ i, 0 < width i) (hδ : 0 ≤ δ)
    (w : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R)) (j : ℕ) :
    let lo := levelTransitionLo K width
    let hi := levelTransitionHi K width
    let F := smoothLevel γ (δ / 32) A t j
    let v := physicalLevelCutoffDifference r H g lo hi A j w
    let u := levelCoordinateTest (physicalLevelWeightedTest F v)
    let q := physicalLevelTestPairs H A (levelPhysicalCutoffKernels r H g lo hi) w
    let Q := fun z : ST ↦ Real.exp (-F z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2)
    let μ := sourceTailMeasure a₀
    let B := lpNorm (fun z ↦ (Q z).fst) 2 μ + lpNorm (fun z ↦ (Q z).snd) 2 μ
    let C := 1 + (|γ| + j * (δ / 32))
    B ≤ C * (adjointBracketNorm u + adjointTruncatedTimeNorm H u) ∧
    B ≤ C * adjointLargeNorm H u := by
  intro lo hi F v u q Q μ B C
  obtain ⟨_, hQ, _⟩ := physicalLevelTransition_conjugation_testPairs
    (B := fun _ _ ↦ 0) (V := fun _ ↦ 0) (b := 0) (γ := γ) (δ := δ)
    (a₀ := a₀) (A := A) (t := t) hr hT hH hHp (fun _ ↦ contDiff_const) hg hc
      hEll hK hwidth hδ w.property.1 w.property.2.1 w.property.2.2 j
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwidth i)).1.le
  have hhi (i : ℕ) : lo i < hi i :=
    (levelTransition_bounds (hK i) (hwidth i)).2.1.trans
      (levelTransition_bounds (hK i) (hwidth i)).2.2.1
  obtain ⟨hv, hvc, hvs⟩ := physicalLevelCutoffDifference_test (A := A) hr hT hH hHp hg hc
    hEll hlo hhi w.property.1 w.property.2.1 w.property.2.2 j
  let W := physicalLevelWeightedTest F v
  have hs : tsupport W ⊆ tsupport v := tsupport_mul_subset_right
  have hw : ContDiff ℝ ∞ W :=
    ((contDiff_smoothLevel γ (δ / 32) A t j).neg.exp.comp contDiff_fst).mul hv
  have hwc := hvc.of_isClosed_subset (isClosed_tsupport _) hs
  have hws : tsupport W ⊆ Prod.fst ⁻¹' Ioi a₀ :=
    fun z hz ↦ hTime (hvs (hs hz)).1
  have hν : 0 ≤ δ / 32 := div_nonneg hδ (by norm_num)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hQ' : Q = fun z : ST ↦ WithLp.toLp 2
      (japaneseBracket z.2 • weightedLevelTestFourier W z,
        min 1 (H z.1 * japaneseBracket z.2) • weightedLevelTestFourier
          (physicalLevelWeightedTest F (physicalLevelTimeDerivative v)) z) :=
    funext hQ
  have hweight :
      B ≤ C * (lpNorm (fun z : ST ↦ japaneseBracket z.2 • weightedLevelTestFourier W z) 2 μ +
        lpNorm (fun z : ST ↦ min 1 (H z.1 * japaneseBracket z.2) •
          weightedLevelTestFourier (physicalLevelTimeDerivative W) z) 2 μ) := by
    unfold B
    rw [hQ']
    exact physicalLevelWeightedTest_smoothLevel_fourier_norm_le hν A t j
      hH.continuous.measurable (fun a ↦ (hHp a).le) hv hvc a₀
  have hsp := levelTest_bracket_le hw hwc a₀
  obtain ⟨htrunc, hfull⟩ := levelTest_time_norms_le hw hwc hws
    hH.continuous.measurable (fun a ↦ (hHp a).le)
  refine ⟨hweight.trans (mul_le_mul_of_nonneg_left (add_le_add hsp htrunc) hC), ?_⟩
  apply hweight.trans (mul_le_mul_of_nonneg_left ((add_le_add hsp hfull).trans ?_) hC)
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

private theorem weightedLevelTestFourier_add_compact {f g : ST → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    weightedLevelTestFourier (f + g) = weightedLevelTestFourier f + weightedLevelTestFourier g := by
  funext z
  simp only [weightedLevelTestFourier, Real.fourier_eq, Pi.add_apply, Complex.ofReal_add, smul_add]
  exact integral_add
    ((Real.fourierIntegral_convergent_iff z.2).2 (physical_level_slice_integrable hf hfc z.1))
    ((Real.fourierIntegral_convergent_iff z.2).2 (physical_level_slice_integrable hg hgc z.1))

private theorem memLp_weightedLevelTestFourier_sourceTail {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a₀ : ℝ) :
    MemLp (weightedLevelTestFourier w) 2 (sourceTailMeasure a₀) := by
  have hs : ContDiff ℝ ∞ (fun z ↦ (w z : ℂ)) := Complex.ofRealCLM.contDiff.comp hw
  have hc : HasCompactSupport (fun z ↦ (w z : ℂ)) :=
    hwc.mono fun _ hz h ↦ hz (Complex.ofReal_eq_zero.mpr h)
  apply (level_fourier_memLp hs hc).1.1.mono_measure
  rw [sourceTailMeasure_eq_restrict]
  exact Measure.restrict_le_self

/-- On the common delayed schedule, the Cartesian shifted residual has
exactly the source-tail Fourier norm of the sum of the weighted forcing
and commutator. The triangle inequality gives the two residual terms of
the level-test estimate. -/
theorem physicalLevelTransition_adjoint_forcing_norm
    {r R c γ δ b a₀ : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hTime : T ⊆ Ioi a₀) (ha₀ : 0 ≤ a₀)
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hV : ContDiff ℝ ∞ V) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwidth : ∀ i, 0 < width i)
    (hA : ∀ i, 4 < A i) (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 < A (i + 1) / 2)
    (w : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R)) (j : ℕ) :
    let F := smoothLevel γ (δ / 32) A t j
    let cutoff := physicalLevelCutoffDifference r H g (levelTransitionLo K width)
      (levelTransitionHi K width) A j
    let P := physicalLevelOperator B g V b
    let u := levelCoordinateTest (physicalLevelWeightedTest F (cutoff w))
    let force := weightedLevelTestFourier (physicalLevelWeightedTest F (cutoff (P w)))
    let comm := weightedLevelTestFourier
      (physicalLevelWeightedTest F (P (cutoff w) - cutoff (P w)))
    let μ := sourceTailMeasure a₀
    let N := scalarL2Norm (scalarTimeShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i k ↦ g i k ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates)
      (fun a ↦ b + deriv F a) u)
    N = lpNorm (force + comm) 2 μ ∧ N ≤ lpNorm force 2 μ + lpNorm comm 2 μ := by
  intro F cutoff P u force comm μ N
  obtain ⟨_, _, hsplit⟩ := physicalLevelTransition_adjoint_forcing
    (γ := γ) (δ := δ) (b := b) (V := V) (U := univ) (t := t) hr hT
    (fun a ha ↦ ha₀.trans_lt (hTime ha)) (fun _ _ ↦ mem_univ _)
    hH hHp hB hg hc hEll hK hwidth hA ht hgap w j
  have hlo (i : ℕ) : 0 ≤ levelTransitionLo K width i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwidth i)).1.le
  have hhi (i : ℕ) : levelTransitionLo K width i < levelTransitionHi K width i :=
    (levelTransition_bounds (hK i) (hwidth i)).2.1.trans
      (levelTransition_bounds (hK i) (hwidth i)).2.2.1
  obtain ⟨hwP, hwPs⟩ := physicalLevelOperator_test hB hg hV b w.property.1
  obtain ⟨hcut, hcutc, hcuts⟩ := physicalLevelCutoffDifference_test (A := A) hr hT hH hHp hg hc
    hEll hlo hhi w.property.1 w.property.2.1 w.property.2.2 j
  obtain ⟨hk, hkc, hks⟩ := physicalLevelCutoffDifference_test (A := A) hr hT hH hHp hg hc
    hEll hlo hhi hwP (w.property.2.1.of_isClosed_subset (isClosed_tsupport _) hwPs)
    (hwPs.trans w.property.2.2) j
  obtain ⟨hp, hps⟩ := physicalLevelOperator_test hB hg hV b hcut
  let f := physicalLevelWeightedTest F (cutoff (P w))
  let v := physicalLevelWeightedTest F (P (cutoff w) - cutoff (P w))
  have hweight : ContDiff ℝ ∞ (fun z : ST ↦ Real.exp (-F z.1)) :=
    (contDiff_smoothLevel γ (δ / 32) A t j).neg.exp.comp contDiff_fst
  have hf : ContDiff ℝ ∞ f := hweight.mul hk
  have hfs : tsupport f ⊆ tsupport (cutoff (P w)) := tsupport_mul_subset_right
  have hfc : HasCompactSupport f := hkc.of_isClosed_subset (isClosed_tsupport _) hfs
  have hv : ContDiff ℝ ∞ v := hweight.mul (hp.sub hk)
  have hsv : tsupport v ⊆ tsupport (P (cutoff w) - cutoff (P w)) := tsupport_mul_subset_right
  have hpvc : HasCompactSupport (P (cutoff w)) := hcutc.of_isClosed_subset (isClosed_tsupport _) hps
  have hvc : HasCompactSupport v := (hpvc.sub hkc).of_isClosed_subset (isClosed_tsupport _) hsv
  have hvs : tsupport v ⊆ T ×ˢ Metric.closedBall x₀ (R + r) :=
    hsv.trans ((tsupport_sub _ _).trans (union_subset (hps.trans hcuts) hks))
  have htime : tsupport (f + v) ⊆ Prod.fst ⁻¹' Ioi a₀ :=
    ((tsupport_add _ _).trans (union_subset (hfs.trans hks) hvs)).trans (fun _ hz ↦ hTime hz.1)
  have hsum : levelCoordinateTest f + levelCoordinateTest v = levelCoordinateTest (f + v) := by
    funext x
    exact (Complex.ofReal_add _ _).symm
  have heq : N = lpNorm (force + comm) 2 μ := by
    unfold N
    rw [hsplit, hsum]
    calc
      _ = lpNorm (weightedLevelTestFourier (f + v)) 2 μ :=
        (lpNorm_weightedLevelTestFourier_eq_scalarL2Norm
          (w := f + v) (hf.add hv) (hfc.add hvc) htime).symm
      _ = _ := by rw [weightedLevelTestFourier_add_compact hf hfc hv hvc]
  refine ⟨heq, heq.le.trans ?_⟩
  exact lpNorm_add_le (g := comm) (memLp_weightedLevelTestFourier_sourceTail hf hfc a₀)
    (by norm_num)

end NLW
