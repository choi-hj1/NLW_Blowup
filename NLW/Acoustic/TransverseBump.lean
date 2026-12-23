module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transverse localization and averaging

A normalized transverse cutoff gives an isometric embedding into a product
`L²` space. Bochner averaging against the same cutoff is a contractive left
inverse. The transverse measure can include the constant coordinate Jacobian.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace NLW

/-- For every positive Jacobian and transverse radius there is a smooth real cutoff with compact
support strictly inside the half-radius interval and with weighted square integral one. -/
theorem exists_normalized_transverse_bump {J r : ℝ} (hJ : 0 < J) (hr : 0 < r) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {η | |η| < r / 2} ∧ J * (∫ η, χ η ^ 2) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 8, r / 4, by linarith, by linarith⟩
  have hb : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hcs : HasCompactSupport (fun x : ℝ => b x ^ 2) := by
    simp_rw [pow_two]
    exact b.hasCompactSupport.mul_left (f := (b : ℝ → ℝ))
  have hp : 0 < ∫ x : ℝ, b x ^ 2 :=
    (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hcs (fun x => sq_nonneg (b x)) (x := 0) (by simp [hb])
  let c := (Real.sqrt (J * ∫ x : ℝ, b x ^ 2))⁻¹
  have hc : c ^ 2 * (J * ∫ x : ℝ, b x ^ 2) = 1 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (mul_pos hJ hp).le, inv_mul_cancel₀ (mul_pos hJ hp).ne']
  have hsupport : tsupport (fun x : ℝ => c * b x) ⊆ tsupport (b : ℝ → ℝ) :=
    tsupport_mul_subset_right (f := fun _ : ℝ => c) (g := (b : ℝ → ℝ))
  refine ⟨fun x => c * b x, contDiff_const.mul b.contDiff,
    IsCompact.of_isClosed_subset b.hasCompactSupport isClosed_closure hsupport, ?_, ?_⟩
  · intro η hη
    have hη' := hsupport hη
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hη'
    change |η| < r / 2
    exact lt_of_le_of_lt hη' (show r / 4 < r / 2 by linarith)
  · simp_rw [mul_pow, integral_const_mul]
    rw [← hc]
    ring

private theorem eLpNorm_two_sq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {m : Measure X} {f : X → F} (hf : AEStronglyMeasurable f m) :
    eLpNorm f 2 m ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂m := by
  simpa only [ENNReal.rpow_ofNat, ENNReal.coe_ofNat, NNReal.coe_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hf)

private theorem integral_sq_eq_lintegral_sq {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {χ : Y → ℝ} (hi : Integrable (fun y => χ y ^ 2) ν) :
    ENNReal.ofReal (∫ y, χ y ^ 2 ∂ν) = ∫⁻ y, ‖χ y‖ₑ ^ (2 : ℕ) ∂ν := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun y => sq_nonneg (χ y))]
  exact lintegral_congr fun y => by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem eLpNorm_two_eq_one_of_integral_sq_eq_one {ν : Measure ℝ} {χ : ℝ → ℝ}
    (hχ : AEStronglyMeasurable χ ν) (hi : Integrable (fun η => χ η ^ 2) ν)
    (hnorm : (∫ η, χ η ^ 2 ∂ν) = 1) : eLpNorm χ 2 ν = 1 := by
  apply ENNReal.rpow_left_injective (x := 2) (by norm_num)
  change eLpNorm χ 2 ν ^ (2 : ℝ) = (1 : ℝ≥0∞) ^ (2 : ℝ)
  rw [ENNReal.rpow_two, ENNReal.rpow_two, one_pow, eLpNorm_two_sq hχ,
    ← integral_sq_eq_lintegral_sq hi,
    hnorm, ENNReal.ofReal_one]

private theorem integrable_sq_of_continuous_hasCompactSupport {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hcomp : HasCompactSupport χ) :
    Integrable (fun η => χ η ^ 2) volume := by
  apply (hχ.pow 2).integrable_of_hasCompactSupport
  simp_rw [pow_two]
  exact hcomp.mul_left (f := χ)

/-- The square-integral normalization gives unit `L²` norm for Lebesgue
measure weighted by the positive Jacobian. -/
theorem eLpNorm_two_transverse_bump {J : ℝ} (hJ : 0 < J) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hcomp : HasCompactSupport χ)
    (hnorm : J * (∫ η, χ η ^ 2) = 1) :
    eLpNorm χ 2 (ENNReal.ofReal J • volume) = 1 := by
  apply eLpNorm_two_eq_one_of_integral_sq_eq_one hχ.aestronglyMeasurable
    ((integrable_sq_of_continuous_hasCompactSupport hχ hcomp).smul_measure ENNReal.ofReal_ne_top)
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal hJ.le, smul_eq_mul] using hnorm

/-- Restricting weighted Lebesgue measure to a chart containing the cutoff's
support preserves its unit `L²` norm. -/
theorem eLpNorm_two_transverse_bump_restrict {J : ℝ} (hJ : 0 < J) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hcomp : HasCompactSupport χ) {s : Set ℝ}
    (hsupp : tsupport χ ⊆ s) (hnorm : J * (∫ η, χ η ^ 2) = 1) :
    eLpNorm χ 2 (ENNReal.ofReal J • volume.restrict s) = 1 := by
  apply eLpNorm_two_eq_one_of_integral_sq_eq_one hχ.aestronglyMeasurable
    ((integrable_sq_of_continuous_hasCompactSupport hχ hcomp).restrict.smul_measure
      ENNReal.ofReal_ne_top)
  have he : (∫ η in s, χ η ^ 2) = ∫ η, χ η ^ 2 := by
    nth_rw 2 [← setIntegral_univ]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ s)
    intro η hη
    rw [image_eq_zero_of_notMem_tsupport (fun h => hη.2 (hsupp h)), zero_pow two_ne_zero]
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal hJ.le, smul_eq_mul, he] using hnorm

section Product

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {ν : Measure Y} [SFinite ν]
  {χ : Y → ℝ}

/-- Multiply a field on the base by the cutoff on the transverse factor. -/
@[expose] def transverseEmbed (χ : Y → ℝ) (u : X → E) (z : X × Y) : E :=
  χ z.2 • u z.1

/-- Integrate a product field against the transverse cutoff using the Bochner integral. -/
@[expose] noncomputable def transverseAverage (ν : Measure Y) (χ : Y → ℝ)
    (U : X × Y → E) (x : X) : E :=
  ∫ η, χ η • U (x, η) ∂ν

/-- Embedding with a unit transverse profile preserves the product `L²` seminorm. -/
theorem eLpNorm_transverseEmbed {u : X → E}
    (hχ : AEStronglyMeasurable χ ν) (hnorm : eLpNorm χ 2 ν = 1)
    (hu : AEStronglyMeasurable u μ) :
    eLpNorm (transverseEmbed χ u) 2 (μ.prod ν) = eLpNorm u 2 μ := by
  have he : AEStronglyMeasurable (transverseEmbed χ u) (μ.prod ν) :=
    (hχ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).smul
      (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  apply ENNReal.rpow_left_injective (x := 2) (by norm_num)
  simp only [ENNReal.rpow_ofNat, eLpNorm_two_sq he, eLpNorm_two_sq hu]
  simp_rw [transverseEmbed, eNorm_smul, mul_pow, mul_comm (‖χ _‖ₑ ^ (2 : ℕ))]
  rw [lintegral_prod_mul (hu.eNorm.pow_const _)
    (hχ.eNorm.pow_const _), ← eLpNorm_two_sq hχ, hnorm, one_pow, mul_one]

/-- The embedding sends square-integrable fields to square-integrable product fields. -/
theorem memLp_transverseEmbed {u : X → E}
    (hχ : AEStronglyMeasurable χ ν) (hnorm : eLpNorm χ 2 ν = 1) (hu : MemLp u 2 μ) :
    MemLp (transverseEmbed χ u) 2 (μ.prod ν) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_transverseEmbed hχ hnorm hu.aestronglyMeasurable]
  exact hu.eLpNorm_lt_top

/-- The cutoff times a square-integrable product field is Bochner integrable along
almost every transverse fiber. -/
theorem ae_integrable_transverseAverage {U : X × Y → E}
    (hnorm : eLpNorm χ 2 ν = 1) (hU : MemLp U 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, Integrable (fun η => χ η • U (x, η)) ν := by
  have hs := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  filter_upwards [(integrable_prod_iff hs.aestronglyMeasurable).mp hs |>.1,
    hU.aestronglyMeasurable.prodMk_left] with x hx hm
  have hχ₂ : MemLp χ 2 ν :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hnorm ▸ ENNReal.one_lt_top)
  have hUx := (memLp_two_iff_integrable_sq_norm hm).mpr hx
  exact memLp_one_iff_integrable.mp (hχ₂.smul hUx)

/-- Bochner averaging against a unit transverse profile is contractive in `L²`. -/
theorem eLpNorm_transverseAverage_le {U : X × Y → E}
    (hχ : AEStronglyMeasurable χ ν) (hnorm : eLpNorm χ 2 ν = 1)
    (hU : AEStronglyMeasurable U (μ.prod ν)) :
    eLpNorm (transverseAverage ν χ U) 2 μ ≤ eLpNorm U 2 (μ.prod ν) := by
  have hprod : AEStronglyMeasurable (fun z : X × Y => χ z.2 • U z) (μ.prod ν) :=
    (hχ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).smul hU
  have hav : AEStronglyMeasurable (transverseAverage ν χ U) μ := hprod.integral_prod_right'
  apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
  simp only [ENNReal.rpow_ofNat, eLpNorm_two_sq hav, eLpNorm_two_sq hU]
  rw [lintegral_prod _ (hU.eNorm.pow_const _)]
  apply lintegral_mono_ae
  filter_upwards [hU.prodMk_left] with x hx
  have hholder :
      eLpNorm (fun η => χ η • U (x, η)) 1 ν ≤ eLpNorm χ 2 ν * eLpNorm (fun η => U (x, η)) 2 ν :=
    eLpNorm_smul_le_mul_eLpNorm hχ hx
  rw [hnorm, one_mul] at hholder
  have hnormAv : ‖transverseAverage ν χ U x‖ₑ ≤ eLpNorm (fun η => U (x, η)) 2 ν :=
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans hholder)
  exact (pow_le_pow_left hnormAv 2).trans_eq (eLpNorm_two_sq hx)

/-- Averaging a square-integrable product field gives a square-integrable base field. -/
theorem memLp_transverseAverage {U : X × Y → E}
    (hχ : AEStronglyMeasurable χ ν) (hnorm : eLpNorm χ 2 ν = 1)
    (hU : MemLp U 2 (μ.prod ν)) :
    MemLp (transverseAverage ν χ U) 2 μ := by
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((eLpNorm_transverseAverage_le hχ hnorm hU.aestronglyMeasurable).trans_lt hU.eLpNorm_lt_top)

omit [MeasurableSpace X] in
/-- Fiber averaging under the Jacobian-weighted transverse measure is precisely
the ordinary transverse integral multiplied by the Jacobian. -/
theorem transverseAverage_weighted {J : ℝ} (hJ : 0 ≤ J) (χ : ℝ → ℝ) (U : X × ℝ → E) (x : X) :
    transverseAverage (ENNReal.ofReal J • volume) χ U x = J • ∫ η, χ η • U (x, η) := by
  rw [transverseAverage, integral_smul_measure, ENNReal.toReal_ofReal hJ]

omit [MeasurableSpace X] in
/-- On a transverse chart the weighted Bochner average is the Jacobian times the
set integral over that chart. -/
theorem transverseAverage_weighted_restrict {J : ℝ} (hJ : 0 ≤ J) (s : Set ℝ)
    (χ : ℝ → ℝ) (U : X × ℝ → E) (x : X) :
    transverseAverage (ENNReal.ofReal J • volume.restrict s) χ U x =
      J • ∫ η in s, χ η • U (x, η) := by
  rw [transverseAverage, integral_smul_measure, ENNReal.toReal_ofReal hJ]

omit [MeasurableSpace X] [SFinite ν] in
/-- Averaging the embedded field recovers the field pointwise. -/
theorem transverseAverage_embed [CompleteSpace E] (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) (u : X → E) : transverseAverage ν χ (transverseEmbed χ u) = u := by
  have hm : MemLp χ 2 ν :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hnorm ▸ ENNReal.one_lt_top)
  have hi := (memLp_two_iff_integrable_sq hχ).mp hm
  have hlin : (∫⁻ y, ‖χ y‖ₑ ^ (2 : ℕ) ∂ν) = 1 := by
    rw [← eLpNorm_two_sq hχ, hnorm, one_pow]
  have hq : (∫ y, χ y ^ 2 ∂ν) = 1 := by
    have hh := (integral_sq_eq_lintegral_sq hi).trans hlin
    have hn := integral_nonneg (μ := ν) fun y => sq_nonneg (χ y)
    simpa only [ENNReal.toReal_ofReal hn, ENNReal.toReal_one] using congrArg ENNReal.toReal hh
  funext x
  simp_rw [transverseAverage, transverseEmbed, smul_smul, ← pow_two]
  rw [integral_smul_const, hq, one_smul]

/-- Embed a square-integrable base field into the product space using a unit transverse profile. -/
@[expose] noncomputable def transverseEmbedLp (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) (u : Lp E 2 μ) : Lp E 2 (μ.prod ν) :=
  (memLp_transverseEmbed hχ hnorm (Lp.memLp u)).toLp (transverseEmbed χ u)

/-- The product-space embedding multiplies representatives by the transverse cutoff. -/
theorem coe_transverseEmbedLp (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) (u : Lp E 2 μ) :
    (transverseEmbedLp hχ hnorm u : X × Y → E) =ᵐ[μ.prod ν] transverseEmbed χ u :=
  MemLp.coeFn_toLp _

/-- The product-space embedding preserves the `L²` norm exactly. -/
theorem norm_transverseEmbedLp (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) (u : Lp E 2 μ) :
    ‖transverseEmbedLp hχ hnorm u‖ = ‖u‖ := by
  rw [transverseEmbedLp, Lp.norm_toLp, eLpNorm_transverseEmbed hχ hnorm
    (Lp.aestronglyMeasurable u), Lp.norm_def]

/-- The embedding preserves the distance between any two square-integrable fields. -/
theorem isometry_transverseEmbedLp (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) :
    Isometry (transverseEmbedLp (μ := μ) (E := E) hχ hnorm) := by
  intro u v
  rw [Lp.edist_def, Lp.edist_def]
  have he :
      (⇑(transverseEmbedLp hχ hnorm u) - ⇑(transverseEmbedLp hχ hnorm v)) =ᵐ[μ.prod ν]
        transverseEmbed χ (⇑u - ⇑v) := by
    filter_upwards [coe_transverseEmbedLp hχ hnorm u, coe_transverseEmbedLp hχ hnorm v]
      with z hu hv
    simp only [Pi.sub_apply, hu, hv, transverseEmbed, smul_sub]
  rw [eLpNorm_congr_ae he, eLpNorm_transverseEmbed hχ hnorm
    ((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable v))]

/-- Average a square-integrable product field against a unit transverse profile. -/
@[expose] noncomputable def transverseAverageLp (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) (U : Lp E 2 (μ.prod ν)) : Lp E 2 μ :=
  (memLp_transverseAverage hχ hnorm (Lp.memLp U)).toLp (transverseAverage ν χ U)

/-- The `L²` average is represented by the Bochner integral along the fibers. -/
theorem coe_transverseAverageLp (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) (U : Lp E 2 (μ.prod ν)) :
    (transverseAverageLp hχ hnorm U : X → E) =ᵐ[μ] transverseAverage ν χ U :=
  MemLp.coeFn_toLp _

/-- The norm of the averaged field is bounded by the product-space `L²` norm. -/
theorem norm_transverseAverageLp_le (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) (U : Lp E 2 (μ.prod ν)) :
    ‖transverseAverageLp hχ hnorm U‖ ≤ ‖U‖ := by
  rw [transverseAverageLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top U)
    (eLpNorm_transverseAverage_le hχ hnorm (Lp.aestronglyMeasurable U))

/-- Averaging product representatives respects product-measure almost-everywhere equality. -/
theorem transverseAverage_congr_ae {U V : X × Y → E} (h : U =ᵐ[μ.prod ν] V) :
    transverseAverage ν χ U =ᵐ[μ] transverseAverage ν χ V := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact integral_congr_ae (hx.mono fun η hη => congrArg (χ η • ·) hη)

/-- Transverse averaging is 1-Lipschitz on the product `L²` space. -/
theorem lipschitzWith_transverseAverageLp (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) :
    LipschitzWith 1 (transverseAverageLp (μ := μ) (E := E) hχ hnorm) := by
  intro U V
  simp only [ENNReal.coe_one, one_mul, Lp.edist_def]
  have he :
      (⇑(transverseAverageLp hχ hnorm U) - ⇑(transverseAverageLp hχ hnorm V)) =ᵐ[μ]
        transverseAverage ν χ (⇑U - ⇑V) := by
    filter_upwards [coe_transverseAverageLp hχ hnorm U, coe_transverseAverageLp hχ hnorm V,
      ae_integrable_transverseAverage hnorm (Lp.memLp U),
      ae_integrable_transverseAverage hnorm (Lp.memLp V)]
      with x hu hv hiU hiV
    simp only [Pi.sub_apply, hu, hv, transverseAverage, smul_sub, integral_sub hiU hiV]
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_transverseAverage_le hχ hnorm
    ((Lp.aestronglyMeasurable U).sub (Lp.aestronglyMeasurable V))

/-- Averaging is a left inverse to the embedding on `L²` classes. -/
theorem transverseAverageLp_embedLp [CompleteSpace E] (hχ : AEStronglyMeasurable χ ν)
    (hnorm : eLpNorm χ 2 ν = 1) (u : Lp E 2 μ) :
    transverseAverageLp hχ hnorm (transverseEmbedLp hχ hnorm u) = u := by
  apply Lp.ext
  refine (coe_transverseAverageLp hχ hnorm _).trans
    ((transverseAverage_congr_ae (coe_transverseEmbedLp hχ hnorm u)).trans ?_)
  rw [transverseAverage_embed hχ hnorm]

end Product

end NLW
