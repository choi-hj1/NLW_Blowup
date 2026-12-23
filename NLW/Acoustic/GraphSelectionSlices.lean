module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.FieldIntegrability
public import NLW.Scalar.SourceSchedule
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import NLW.Scalar.FieldControl
import NLW.Scalar.SourceSmallField
import NLW.Scalar.ThresholdMonotone
import NLW.Scalar.WeakRegular
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Fourier slices of the regular graph selection

The joint estimates for the regular inverse give Hilbert-valued time slices
of both the Fourier field and its time derivative at spatial order three.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

local notation "ST" => ℝ × Space
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "sob" => (fun (q : ℝ → Space → ℂ) (a : ℝ) (ξ : Space) ↦
  fourierSobolevWeight ξ • q a ξ)

private theorem measurable_sob {q : ℝ → Space → ℂ} (hq : Measurable (uncurry q)) :
    Measurable (uncurry (sob q)) := by
  have hw : Continuous fourierSobolevWeight := by unfold fourierSobolevWeight; fun_prop
  exact (hw.measurable.comp measurable_snd).smul hq

/-- A jointly measurable square-integrable profile on a tail has an almost
everywhere representative by spatial L² classes, square integrable in time
and locally Bochner integrable on the open tail. -/
theorem exists_memLp_fourier_slices {t : ℝ} {u : ℝ → Space → ℂ}
    (hu : Measurable (uncurry u)) (h₂ : MemLp (uncurry u) 2 (sourceTailMeasure t)) :
    ∃ P : ℝ → FourierL2, MemLp P 2 μ[t] ∧ LocallyIntegrableOn P (Ioi t) ∧
      ∀ᵐ a ∂μ[t], P a =ᵐ[volume] u a := by
  classical
  obtain ⟨hs, hn, _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hu h₂
  let P (a : ℝ) : FourierL2 := if ha : MemLp (u a) 2 volume then ha.toLp (u a) else 0
  have hrep : ∀ᵐ a ∂μ[t], P a =ᵐ[volume] u a := hs.mono fun a ha ↦ by
    change MemLp (u a) 2 volume at ha
    simpa only [P, dite_eq_left ha] using ha.coeFn_toLp
  have heq : (fun a ↦ ‖P a‖) =ᵐ[μ[t]] fun a ↦ lpNorm (u a) 2 volume :=
    hrep.mono fun a ha ↦ (Lp.norm_def (P a)).trans
      (congrArg ENNReal.toReal (eLpNorm_congr_ae ha))
  have hP : MemLp P 2 μ[t] :=
    (memLp_norm_iff (aestronglyMeasurable_of_ae_fourier_slice hu hrep)).1
      (hn.ae_eq heq.symm)
  refine ⟨P, hP, (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 ?_, hrep⟩
  intro J hJt hJ
  have : IsFiniteMeasure (volume.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hJ.measure_lt_top⟩
  exact (hP.mono_measure (Measure.restrict_mono hJt le_rfl)).integrable (by norm_num)

section Regular

variable {h δ C t : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "Wout" => (fun a (ξ : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (100 * δ * a) C (H a) (japaneseBracket ξ) *
    thresholdD4 (H a) (japaneseBracket ξ))
local notation "Wderiv" => (fun a (ξ : Space) ↦
  Wout a ξ * (japaneseBracket ξ + (H a)⁻¹)⁻¹)

/-- On a nonnegative tail the two regular inverse weights control the
unscaled order-three Fourier profiles in joint L². The reciprocal of
`fieldTimeWeight h δ` is bounded by `(h ^ 20)⁻¹` there. -/
theorem memLp_fourierSobolevWeight_of_graph_selection
    {q q' : ℝ → Space → ℂ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hΔ : ∀ᵐ a ∂μ[t], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hq : Measurable (uncurry q)) (hq' : Measurable (uncurry q'))
    (hw : MemLp (fun z : ST ↦ Wout z.1 z.2 • q z.1 z.2) 2 (sourceTailMeasure t))
    (hw' : MemLp (fun z : ST ↦ Wderiv z.1 z.2 • q' z.1 z.2) 2 (sourceTailMeasure t)) :
    MemLp (uncurry (sob q)) 2 (sourceTailMeasure t) ∧
      MemLp (uncurry (sob q')) 2 (sourceTailMeasure t) := by
  have htime : ∀ᵐ a ∂μ[t], a ∈ Ioi t := ae_restrict_mem measurableSet_Ioi
  have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure t) μ[t] :=
    Measure.quasiMeasurePreserving_fst
  have hbound : ∀ᵐ z : ST ∂sourceTailMeasure t,
      fourierSobolevWeight z.2 ≤ (h ^ 20)⁻¹ * Wout z.1 z.2 ∧
      fourierSobolevWeight z.2 ≤ (2 * (h ^ 20)⁻¹) * Wderiv z.1 z.2 := by
    filter_upwards [hfst.ae htime, hfst.ae hΔ] with z hz hzΔ
    have ha : 0 ≤ z.1 := ht.trans (le_of_lt hz)
    have hH : 0 < H z.1 := mul_pos hh (Real.exp_pos _)
    have hH₁ : H z.1 ≤ 1 := by
      have he : Real.exp (-δ * z.1) ≤ 1 := Real.exp_le_one_iff.mpr
        (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ ha))
      exact (mul_le_of_le_one_right hh.le he).trans hh₁
    have hA : 0 < fieldTimeWeight h δ z.1 :=
      mul_pos (Real.exp_pos _) (pow_pos hH _)
    have hi : (fieldTimeWeight h δ z.1)⁻¹ ≤ (h ^ 20)⁻¹ := by
      rw [fieldTimeWeight_inv_eq]
      have he : Real.exp (-(80 * δ * z.1)) ≤ 1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hδ) ha))
      exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hh.le _)) he
    have hW : 0 < Wout z.1 z.2 :=
      thresholdWeightOut_mul_thresholdD4_pos _ _ _ _ _ _ _
    have hD : 0 < Wderiv z.1 z.2 := mul_pos hW
      (inv_pos.mpr (add_pos (zero_lt_one.trans_le (one_le_japaneseBracket z.2)) (inv_pos.mpr hH)))
    obtain ⟨hu, hv⟩ := fieldControl_weight_le (K := K) (C := C) (F₀ := 100 * δ * z.1)
      hH hH₁ (one_le_japaneseBracket z.2) hzΔ
    change fieldTimeWeight h δ z.1 * fourierSobolevWeight z.2 ≤ Wout z.1 z.2 at hu
    have hv' : fieldTimeWeight h δ z.1 * fourierSobolevWeight z.2 ≤ 2 * Wderiv z.1 z.2 := by
      simpa only [fieldTimeWeight, sourceScheduleScale, fourierSobolevWeight,
        japaneseBracket, mul_assoc] using hv
    constructor
    · exact ((le_inv_mul_iff₀ hA).2 hu).trans (mul_le_mul_of_nonneg_right hi hW.le)
    · calc
        fourierSobolevWeight z.2 ≤ (fieldTimeWeight h δ z.1)⁻¹ * (2 * Wderiv z.1 z.2) :=
          (le_inv_mul_iff₀ hA).2 hv'
        _ ≤ (h ^ 20)⁻¹ * (2 * Wderiv z.1 z.2) :=
          mul_le_mul_of_nonneg_right hi (mul_nonneg (by norm_num) hD.le)
        _ = (2 * (h ^ 20)⁻¹) * Wderiv z.1 z.2 := by rw [mul_left_comm, ← mul_assoc]
  have transfer {u : ℝ → Space → ℂ} {w : ST → ℝ} {c : ℝ}
      (hu : Measurable (uncurry u)) (hc : 0 ≤ c)
      (hm : MemLp (fun z : ST ↦ w z • u z.1 z.2) 2 (sourceTailMeasure t))
      (hb : ∀ᵐ z ∂sourceTailMeasure t, fourierSobolevWeight z.2 ≤ c * w z) :
      MemLp (uncurry (sob u)) 2 (sourceTailMeasure t) := by
    refine hm.of_le_mul (c := c) (measurable_sob hu).aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    change ‖fourierSobolevWeight z.2 • u z.1 z.2‖ ≤ c * ‖w z • u z.1 z.2‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (fourierSobolevWeight_pos _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hz.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc)) (norm_nonneg _)
  have hc : 0 ≤ (h ^ 20)⁻¹ := inv_nonneg.mpr (pow_nonneg hh.le _)
  exact ⟨transfer hq hc hw (hbound.mono fun _ hz ↦ hz.1),
    transfer hq' (mul_nonneg (by norm_num) hc) hw' (hbound.mono fun _ hz ↦ hz.2)⟩

/-- Construct the field and derivative slice representatives required by the
regular graph selection. Both slices are square integrable in time, and
their spatial representatives agree almost everywhere with the joint data. -/
theorem exists_graph_selection_slices
    {q q' : ℝ → Space → ℂ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hΔ : ∀ᵐ a ∂μ[t], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hq : Measurable (uncurry q)) (hq' : Measurable (uncurry q'))
    (hw : MemLp (fun z : ST ↦ Wout z.1 z.2 • q z.1 z.2) 2 (sourceTailMeasure t))
    (hw' : MemLp (fun z : ST ↦ Wderiv z.1 z.2 • q' z.1 z.2) 2 (sourceTailMeasure t)) :
    ∃ P P' : ℝ → FourierL2,
      MemLp P 2 μ[t] ∧ MemLp P' 2 μ[t] ∧
      LocallyIntegrableOn P (Ioi t) ∧ LocallyIntegrableOn P' (Ioi t) ∧
      (∀ᵐ a ∂μ[t], P a =ᵐ[volume] sob q a) ∧
      (∀ᵐ a ∂μ[t], P' a =ᵐ[volume] sob q' a) := by
  obtain ⟨hu, hv⟩ := memLp_fourierSobolevWeight_of_graph_selection hh hh₁ hδ ht hΔ hq hq' hw hw'
  obtain ⟨P, hP, hPloc, hPrep⟩ := exists_memLp_fourier_slices (measurable_sob hq) hu
  obtain ⟨P', hP', hP'loc, hP'rep⟩ := exists_memLp_fourier_slices (measurable_sob hq') hv
  exact ⟨P, P', hP, hP', hPloc, hP'loc, hPrep, hP'rep⟩

end Regular


private theorem fourierSobolevWeight_hasTemperateGrowth :
    fourierSobolevWeight.HasTemperateGrowth := by
  rw [show fourierSobolevWeight = (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ)) by
    funext ξ
    unfold fourierSobolevWeight
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _

private theorem integral_inner_graph_selection_slice {t : ℝ} {q : ℝ → Space → ℂ}
    {P : ℝ → FourierL2} (hP : LocallyIntegrableOn P (Ioi t))
    (hrep : ∀ᵐ a ∂μ[t], P a =ᵐ[volume] sob q a)
    (ρ : 𝓢(Space, ℂ)) {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ioi t) :
    inner ℂ (ρ.toLp 2 volume) (∫ a, g a • P a) =
      ∫ a, g a • ∫ ξ, inner ℂ
        (SchwartzMap.smulLeftCLM ℂ fourierSobolevWeight ρ ξ) (q a ξ) := by
  let L : FourierL2 →L[ℝ] ℂ := (innerSL ℂ (ρ.toLp 2 volume)).restrictScalars ℝ
  have hi : Integrable (fun a ↦ g a • P a) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((support_smul_subset_left g P).trans (subset_tsupport g))).1
    exact (hP.integrableOn_compact_subset hgs hgc).continuousOn_smul hg.continuousOn hgc
  change L (∫ a, g a • P a) = _
  rw [← L.integral_comp_comm hi]
  have hzero (a : ℝ) (ha : a ∉ Ioi t) : g a = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ha' ↦ ha (hgs ha'))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi t)
      (f := fun a ↦ L (g a • P a)) (fun a ha ↦ by rw [hzero a ha, zero_smul, map_zero]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi t)
      (f := fun a ↦ g a • ∫ ξ, inner ℂ
        (SchwartzMap.smulLeftCLM ℂ fourierSobolevWeight ρ ξ) (q a ξ))
      (fun a ha ↦ by rw [hzero a ha, zero_smul])]
  apply integral_congr_ae
  filter_upwards [hrep] with a ha
  rw [map_smul]
  apply congrArg (fun z : ℂ ↦ g a • z)
  change inner ℂ (ρ.toLp 2 volume) (P a) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ρ.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume, ha] with ξ hξ hqξ
  rw [hξ, hqξ, SchwartzMap.smulLeftCLM_apply_apply fourierSobolevWeight_hasTemperateGrowth]
  change inner ℂ (ρ ξ) ((fourierSobolevWeight ξ : ℂ) • q a ξ) =
    inner ℂ ((fourierSobolevWeight ξ : ℂ) • ρ ξ) (q a ξ)
  exact (inner_smul_real_right (𝕜 := ℂ) (ρ ξ) (q a ξ) (fourierSobolevWeight ξ)).trans
    (inner_smul_real_left (𝕜 := ℂ) (ρ ξ) (q a ξ) (fourierSobolevWeight ξ)).symm

/-- A weak time derivative identity for the joint Fourier data tested against
Schwartz functions in the frequency variable gives the corresponding
Hilbert-valued identity for any locally integrable order-three representatives.
Schwartz multiplication by the order-three weight and density in spatial L²
allow the scalar identities to determine the Hilbert-valued integrals. -/
theorem graph_selection_slices_weak_derivative_of_schwartz
    {t : ℝ} {q q' : ℝ → Space → ℂ} {P P' : ℝ → FourierL2}
    (hP : LocallyIntegrableOn P (Ioi t)) (hP' : LocallyIntegrableOn P' (Ioi t))
    (hrep : ∀ᵐ a ∂μ[t], P a =ᵐ[volume] sob q a)
    (hrep' : ∀ᵐ a ∂μ[t], P' a =ᵐ[volume] sob q' a)
    (hweak : ∀ (φ : ℝ → ℝ) (ψ : 𝓢(Space, ℂ)),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • ∫ ξ, inner ℂ (ψ ξ) (q a ξ)) =
        -(∫ a, φ a • ∫ ξ, inner ℂ (ψ ξ) (q' a ξ))) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • P a) = -(∫ a, φ a • P' a) := by
  intro φ hφ hc hs
  apply (SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (μ := volume)
    (p := 2) (by norm_num)).eq_of_inner_right (𝕜 := ℂ)
  intro ρ
  change inner ℂ (ρ.toLp 2 volume) (∫ a, deriv φ a • P a) =
    inner ℂ (ρ.toLp 2 volume) (-(∫ a, φ a • P' a))
  rw [inner_neg_right,
    integral_inner_graph_selection_slice hP hrep ρ
      (contDiff_infty_iff_deriv.mp hφ).2.continuous hc.deriv (tsupport_deriv_subset.trans hs),
    integral_inner_graph_selection_slice hP' hrep' ρ hφ.continuous hc hs]
  exact hweak φ (SchwartzMap.smulLeftCLM ℂ fourierSobolevWeight ρ) hφ hc hs

end NLW
