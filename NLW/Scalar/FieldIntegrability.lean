module

public import NLW.Scalar.TimeSobolev
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Fourier.LpSpace

import NLW.Scalar.Decay
import NLW.Scalar.WeightedProduct
import Mathlib.MeasureTheory.Integral.Prod

/-! # Field integrability on a late half-line

The time primitive for the order-three weighted Fourier data controls the mixed Fourier norms in
Section 9.4 and gives a continuous inverse-transform representative.
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Topology BoundedContinuousFunction

/-- The time multiplier of the Fourier field in the mixed-norm estimate. -/
@[expose] noncomputable def fieldTimeWeight (h δ a : ℝ) : ℝ :=
  Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (20 : ℕ)

private theorem fieldTimeWeight_pos {h : ℝ} (hh : 0 < h) (δ a : ℝ) :
    0 < fieldTimeWeight h δ a :=
  mul_pos (Real.exp_pos _) (pow_pos (mul_pos hh (Real.exp_pos _)) _)

private theorem lpNorm_two_eq_sqrt_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf,
    Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

private theorem fourierSobolevConstant_nonneg : 0 ≤ fourierSobolevConstant := by
  let v : Lp ℂ 2 (volume : Measure Space) :=
    indicatorConstLp (s := Metric.ball (0 : Space) 1) 2
      Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne (1 : ℂ)
  have hv : 0 < ‖v‖ := by
    dsimp only [v]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    exact mul_pos (norm_pos_iff.mpr one_ne_zero)
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos
        (Metric.measure_ball_pos volume (0 : Space) zero_lt_one).ne' measure_ball_lt_top.ne) _)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (norm_fourierUnweight_le v)) hv

private theorem ae_fourierUnweight_eq_field {q : Space → ℂ} {F : Lp ℂ 2 (volume : Measure Space)}
    {m : ℝ} (hF : F =ᵐ[volume] fun ξ ↦ (m * fourierSobolevWeight ξ) • q ξ) :
    fourierUnweight F =ᵐ[volume] fun ξ ↦ m • q ξ := by
  refine (ae_fourierUnweight F).trans ?_
  filter_upwards [hF] with ξ hξ
  rw [hξ, ← mul_smul, mul_left_comm, inv_mul_cancel₀ (fourierSobolevWeight_pos ξ).ne', mul_one]

/-- The weighted Fourier L¹ slice norm lies in time L² and is uniformly bounded.
The time L² estimate uses the primitive alone, while the uniform estimate
uses the sum of its L² norm and the L² norm of its derivative. -/
theorem field_fourierL1_timeSobolev {h δ t : ℝ} (hh : 0 < h)
    {q : ℝ → Space → ℂ} {F G : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hF : MemLp F 2 (volume.restrict (Ioi t)))
    (hG : MemLp G 2 (volume.restrict (Ioi t)))
    (hprimitive : ∀ s a, t ≤ s → s ≤ a → F a - F s = ∫ r in s..a, G r)
    (hq : ∀ a ∈ Ioi t,
      F a =ᵐ[volume] fun ξ ↦ (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • q a ξ) :
    let μ := volume.restrict (Ioi t)
    let f := fun a ↦ fieldTimeWeight h δ a * lpNorm (q a) 1 volume
    MemLp f 2 μ ∧
      lpNorm f 2 μ ≤ fourierSobolevConstant * lpNorm F 2 μ ∧
      ∀ a ∈ Ioi t, Integrable (q a) ∧
        f a ≤ fourierSobolevConstant * (lpNorm F 2 μ + lpNorm G 2 μ) := by
  intro μ f
  have hμ : μ = volume.restrict (Ici t) := restrict_Ioi_eq_restrict_Ici
  obtain ⟨hmem, hbound⟩ := fourierUnweight_timeSobolev (hμ ▸ hF) (hμ ▸ hG) hprimitive
  have hslice (a : ℝ) (ha : a ∈ Ioi t) :
      Integrable (q a) ∧ ‖fourierUnweight (F a)‖ = f a := by
    have hm := fieldTimeWeight_pos hh δ a
    have heq := ae_fourierUnweight_eq_field (hq a ha)
    have hi : Integrable (fun ξ ↦ fieldTimeWeight h δ a • q a ξ) :=
      (L1.integrable_coeFn (fourierUnweight (F a))).congr heq
    have hq₁ : Integrable (q a) := by
      simpa only [Pi.smul_def, smul_smul, inv_mul_cancel₀ hm.ne', one_smul] using
        hi.smul (fieldTimeWeight h δ a)⁻¹
    refine ⟨hq₁, ?_⟩
    have heqNorm : (fun ξ ↦ ‖fourierUnweight (F a) ξ‖) =ᵐ[volume]
        (fun ξ ↦ ‖fieldTimeWeight h δ a • q a ξ‖) := heq.fun_comp norm
    rw [L1.norm_eq_integral_norm, integral_congr_ae heqNorm]
    simp only [norm_smul, Real.norm_of_nonneg hm.le, integral_const_mul, f,
      lpNorm_one_eq_integral_norm hq₁.aestronglyMeasurable]
  have heq : (fun a ↦ ‖fourierUnweight (F a)‖) =ᵐ[μ] f :=
    (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun a ha ↦ (hslice a ha).2)
  have hnorm : MemLp (fun a ↦ ‖fourierUnweight (F a)‖) 2 μ := hμ.symm ▸ hmem.norm
  refine ⟨hnorm.ae_eq heq, ?_, fun a ha ↦ ⟨(hslice a ha).1, ?_⟩⟩
  · have hmajor := lpNorm_mono_real (f := fun a ↦ ‖fourierUnweight (F a)‖)
        (hF.norm.const_mul fourierSobolevConstant)
        (fun a ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
          norm_fourierUnweight_le (F a))
    rw [← toReal_eLpNorm, ← eLpNorm_congr_ae heq, toReal_eLpNorm]
    change _ ≤ lpNorm ((fourierSobolevConstant : ℝ) • fun a ↦ ‖F a‖) 2 μ at hmajor
    rwa [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg fourierSobolevConstant_nonneg,
      lpNorm_norm hF.aestronglyMeasurable] at hmajor
  · rw [← (hslice a ha).2, lpNorm_two_eq_sqrt_integral hF.aestronglyMeasurable,
      lpNorm_two_eq_sqrt_integral hG.aestronglyMeasurable, restrict_Ioi_eq_restrict_Ici]
    exact hbound a (le_of_lt ha)

/-- A jointly measurable square-integrable field has square-integrable slices
almost everywhere. The time L² norm of the spatial L² norms equals the joint norm. -/
theorem memLp_slice_two_and_lpNorm_eq_of_prod
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {v : α × β → E}
    (hv : Measurable v) (h₂ : MemLp v 2 (μ.prod ν)) :
    let g := fun a ↦ lpNorm (fun ξ ↦ v (a, ξ)) 2 ν
    (∀ᵐ a ∂μ, MemLp (fun ξ ↦ v (a, ξ)) 2 ν) ∧ MemLp g 2 μ ∧
      lpNorm g 2 μ = lpNorm v 2 (μ.prod ν) := by
  intro g
  have hsq := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).1 h₂
  have hslice (a : α) : AEStronglyMeasurable (fun ξ ↦ v (a, ξ)) ν :=
    (hv.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have heq (a : α) : g a = Real.sqrt (∫ ξ, ‖v (a, ξ)‖ ^ 2 ∂ν) :=
    lpNorm_two_eq_sqrt_integral (hslice a)
  have hmeas : AEStronglyMeasurable g μ := by
    rw [show g = (fun a ↦ Real.sqrt (∫ ξ, ‖v (a, ξ)‖ ^ 2 ∂ν)) from funext heq]
    exact (Real.continuous_sqrt.comp_stronglyMeasurable
      ((hv.norm.pow_const 2).stronglyMeasurable.integral_prod_right')).aestronglyMeasurable
  have hgsq (a : α) : ‖g a‖ ^ 2 = ∫ ξ, ‖v (a, ξ)‖ ^ 2 ∂ν := by
    rw [heq, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hmeas).2
    (hsq.integral_prod_left.congr (.of_forall fun a ↦ (hgsq a).symm))
  refine ⟨hsq.prod_right_ae.mono (fun a ha ↦
    (memLp_two_iff_integrable_sq_norm (hslice a)).2 ha), hg, ?_⟩
  rw [lpNorm_two_eq_sqrt_integral hmeas, lpNorm_two_eq_sqrt_integral h₂.aestronglyMeasurable]
  simp_rw [hgsq]
  rw [integral_prod _ hsq]

/-- The two field norms and the uniform Fourier L¹ bound used in the
nonproduct estimate, with a single constant on the open half-line.
The joint L² input is the outgoing-weighted profile from the regular estimate. -/
theorem field_bounds_for_nonproduct {h δ t : ℝ} (hh : 0 < h)
    {q : ℝ → Space → ℂ} {V : ℝ → Space → ℝ}
    {F G : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hF : MemLp F 2 (volume.restrict (Ioi t)))
    (hG : MemLp G 2 (volume.restrict (Ioi t)))
    (hprimitive : ∀ s a, t ≤ s → s ≤ a → F a - F s = ∫ r in s..a, G r)
    (hq : ∀ a ∈ Ioi t,
      F a =ᵐ[volume] fun ξ ↦ (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • q a ξ)
    (hv : Measurable (fun z : ℝ × Space ↦ V z.1 z.2 • q z.1 z.2))
    (h₂ : MemLp (fun z : ℝ × Space ↦ V z.1 z.2 • q z.1 z.2) 2
      ((volume.restrict (Ioi t)).prod volume)) :
    let μ := volume.restrict (Ioi t)
    let f := fun a ↦ fieldTimeWeight h δ a * lpNorm (q a) 1 volume
    let g := fun a ↦ lpNorm (fun ξ ↦ V a ξ • q a ξ) 2 volume
    let B := max (fourierSobolevConstant * (lpNorm F 2 μ + lpNorm G 2 μ))
      (lpNorm (fun z : ℝ × Space ↦ V z.1 z.2 • q z.1 z.2) 2 (μ.prod volume))
    (∀ᵐ a ∂μ, Integrable (q a) ∧ MemLp (fun ξ ↦ V a ξ • q a ξ) 2 volume) ∧
      MemLp f 2 μ ∧ MemLp g 2 μ ∧ lpNorm f 2 μ ≤ B ∧ lpNorm g 2 μ ≤ B ∧
      ∀ᵐ a ∂μ, f a ≤ B := by
  intro μ f g B
  obtain ⟨hf, hf₂, hfUniform⟩ := field_fourierL1_timeSobolev hh hF hG hprimitive hq
  obtain ⟨hslice, hg, hg₂⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hv h₂
  have hFle : fourierSobolevConstant * lpNorm F 2 μ ≤ B :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right lpNorm_nonneg)
      fourierSobolevConstant_nonneg).trans (le_max_left _ _)
  refine ⟨?_, hf, hg, hf₂.trans hFle, hg₂.le.trans (le_max_right _ _), ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hslice] with a ha hslicea
    exact ⟨(hfUniform a ha).1, hslicea⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact (hfUniform a ha).2.trans (le_max_left _ _)

private theorem memLp_two_of_ae_field_weight {q : Space → ℂ}
    {F : Lp ℂ 2 (volume : Measure Space)} {m : ℝ} (hm : 0 < m)
    (hF : F =ᵐ[volume] fun ξ ↦ (m * fourierSobolevWeight ξ) • q ξ) :
    MemLp q 2 volume := by
  have hc : Continuous fourierSobolevWeight := by
    unfold fourierSobolevWeight
    fun_prop
  have hpos (ξ : Space) : 0 < m * fourierSobolevWeight ξ :=
    mul_pos hm (fourierSobolevWeight_pos ξ)
  have hi := (continuous_const.mul hc).inv₀ (fun ξ ↦ (hpos ξ).ne')
  have hae : (fun ξ ↦ (m * fourierSobolevWeight ξ)⁻¹ • F ξ) =ᵐ[volume] q := by
    filter_upwards [hF] with ξ hξ
    rw [hξ, ← mul_smul, inv_mul_cancel₀ (hpos ξ).ne', one_smul]
  refine ((Lp.memLp F).const_smul m⁻¹).of_le
    ((hi.aestronglyMeasurable.smul (Lp.memLp F).aestronglyMeasurable).congr hae) ?_
  filter_upwards [hae] with ξ hξ
  rw [← hξ, Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos ξ).le),
    Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply inv_anti₀ hm
  apply le_mul_of_one_le_right hm.le
  exact one_le_pow₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))

/-- The inverse Fourier integral gives the continuous representative of the L²
inverse, with a continuous time path in the supremum norm. Its uniform spatial
bound is the reciprocal time multiplier times the mixed-norm bound. -/
theorem exists_continuous_inverseFourierField {h δ t : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {q : ℝ → Space → ℂ} {F G : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hF : MemLp F 2 (volume.restrict (Ioi t)))
    (hG : MemLp G 2 (volume.restrict (Ioi t)))
    (hprimitive : ∀ s a, t ≤ s → s ≤ a → F a - F s = ∫ r in s..a, G r)
    (hq : ∀ a ∈ Ioi t,
      F a =ᵐ[volume] fun ξ ↦ (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • q a ξ) :
    ∃ u : ℝ → Space →ᵇ ℂ, ContinuousOn u (Ici t) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ a ∈ Ioi t, (u a : Space → ℂ) = 𝓕⁻ (q a) ∧
        (∃ h₂ : MemLp (q a) 2 volume,
          ((𝓕⁻ h₂.toLp : Lp ℂ 2 (volume : Measure Space)) : Space → ℂ) =ᵐ[volume] u a) ∧
        ‖u a‖ ≤ (fieldTimeWeight h δ a)⁻¹ * (fourierSobolevConstant *
          (lpNorm F 2 (volume.restrict (Ioi t)) + lpNorm G 2 (volume.restrict (Ioi t)))) := by
  let μ := volume.restrict (Ioi t)
  let B := fourierSobolevConstant * (lpNorm F 2 μ + lpNorm G 2 μ)
  let T := Real.Lp.fourierTransformInvCLM Space ℂ
  let u := fun a ↦ (fieldTimeWeight h δ a)⁻¹ • T (fourierUnweight (F a))
  have hμ : μ = volume.restrict (Ici t) := restrict_Ioi_eq_restrict_Ici
  have hcont := continuousOn_Ici_of_intervalIntegral (hμ ▸ hG) hprimitive
  have hw : Continuous (fieldTimeWeight h δ) := by unfold fieldTimeWeight; fun_prop
  have hu : ContinuousOn u (Ici t) :=
    (hw.inv₀ (fun a ↦ (fieldTimeWeight_pos hh δ a).ne')).continuousOn.smul
      (T.continuous.comp_continuousOn (fourierUnweight.continuous.comp_continuousOn hcont))
  obtain ⟨_, _, hL1⟩ := field_fourierL1_timeSobolev hh hF hG hprimitive hq
  have hinv (a : ℝ) (ha : a ∈ Ioi t) : (u a : Space → ℂ) = 𝓕⁻ (q a) := by
    ext y
    change (fieldTimeWeight h δ a)⁻¹ • T (fourierUnweight (F a)) y = _
    rw [show T = Real.Lp.fourierTransformInvCLM Space ℂ by rfl,
      Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply,
      Real.fourierInv_congr_ae (ae_fourierUnweight_eq_field (hq a ha)),
      Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]
    apply integral_congr_ae
    exact .of_forall fun ξ ↦ by
      dsimp only
      rw [← smul_comm (𝐞 (inner ℝ ξ y)) (fieldTimeWeight h δ a)⁻¹,
        smul_smul, inv_mul_cancel₀ (fieldTimeWeight_pos hh δ a).ne', one_smul]
  have hB : 0 ≤ B := mul_nonneg fourierSobolevConstant_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)
  have hub (a : ℝ) (ha : a ∈ Ioi t) : ‖u a‖ ≤ (fieldTimeWeight h δ a)⁻¹ * B := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg
      (inv_nonneg.mpr (fieldTimeWeight_pos hh δ a).le) hB)).2
    intro y
    change ‖(u a : Space → ℂ) y‖ ≤ _
    rw [hinv a ha, Real.fourierInv_eq_fourier_neg]
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    have h := (hL1 a ha).2
    dsimp only at h
    rw [lpNorm_one_eq_integral_norm (hL1 a ha).1.aestronglyMeasurable] at h
    exact (le_inv_mul_iff₀ (fieldTimeWeight_pos hh δ a)).2 h
  have hdec : Tendsto (fun a ↦ (fieldTimeWeight h δ a)⁻¹) atTop (𝓝 0) := by
    convert tendsto_axis_correction hh hδ using 1
    ext a
    rw [fieldTimeWeight, mul_inv, ← Real.exp_neg,
      show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast,
      show -(100 * δ * a) = -100 * δ * a by ring]
    exact mul_comm _ _
  refine ⟨u, hu, ?_, fun a ha ↦ ⟨hinv a ha, ?_, hub a ha⟩⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun a ↦ norm_nonneg (u a)) ?_
      (by simpa only [zero_mul] using hdec.mul_const B)
    filter_upwards [eventually_gt_atTop t] with a ha
    exact hub a ha
  · have h₂ := memLp_two_of_ae_field_weight (fieldTimeWeight_pos hh δ a) (hq a ha)
    refine ⟨h₂, ?_⟩
    rw [hinv a ha]
    exact fourierInv_toLp_ae_eq (hL1 a ha).1 h₂

end NLW
