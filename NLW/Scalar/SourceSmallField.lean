module

public import NLW.Scalar.PhysicalSource
public import NLW.Scalar.WeakRegular
public import NLW.Scalar.WeakFieldScale
public import Mathlib.Analysis.Fourier.FourierTransform

import NLW.Scalar.FieldControl
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Lattice

/-! # Continuous physical field and uniform decay on the late tail -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal FourierTransform Topology

local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)

private theorem weight_pos {h : ℝ} (hh : 0 < h) (δ a : ℝ) :
    0 < fieldTimeWeight h δ a := by
  unfold fieldTimeWeight
  positivity

/-- The reciprocal weight in the pointwise field estimate has exponential rate `80δ`. -/
theorem fieldTimeWeight_inv_eq (h δ a : ℝ) :
    (fieldTimeWeight h δ a)⁻¹ = (h ^ 20)⁻¹ * Real.exp (-(80 * δ * a)) := by
  have hw : fieldTimeWeight h δ a = h ^ 20 * Real.exp (80 * δ * a) := by
    rw [fieldTimeWeight, mul_pow, ← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
    congr 2
    norm_num
    ring
  rw [hw, mul_inv_rev, ← Real.exp_neg, mul_comm]

/-- The inverse weight tends to zero at late times. -/
theorem tendsto_inv_fieldTimeWeight_atTop (h : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun a => (fieldTimeWeight h δ a)⁻¹) atTop (𝓝 0) := by
  simp_rw [fieldTimeWeight_inv_eq]
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show 0 < 80 * δ by positivity))
  simpa only [Function.comp_apply, id_eq, mul_zero] using
    (tendsto_const_nhds (x := (h ^ 20)⁻¹)).mul hexp

private theorem continuousOn_of_local_ac {F : ℝ → FourierL2} {t : ℝ}
    (hF : ∀ s a, t < s → t < a → AbsolutelyContinuousOnInterval F s a) :
    ContinuousOn F (Ioi t) := by
  apply continuousOn_of_forall_continuousAt
  intro a ha
  obtain ⟨s, hs, hsa⟩ := exists_between (show t < a from ha)
  have hab := lt_add_one a
  have hsub : Ioo s (a + 1) ⊆ uIcc s (a + 1) := by
    rw [uIcc_of_le (hsa.trans hab).le]
    exact Ioo_subset_Icc_self
  exact ((hF s (a + 1) hs ((show t < a from ha).trans hab)).continuousOn a
    (hsub ⟨hsa, hab⟩)).continuousAt (mem_of_superset (Ioo_mem_nhds hsa hab) hsub)

private theorem continuousOn_of_weighted_primitive {F G : ℝ → FourierL2} {t : ℝ}
    (hG : LocallyIntegrableOn G (Ioi t))
    (hinc : ∀ s a, t < s → s ≤ a → F a - F s = ∫ r in s..a, G r) :
    ContinuousOn F (Ioi t) := by
  have hc : t < t + 1 := lt_add_one t
  obtain ⟨_, hac, _⟩ := time_primitive_Ioi hG hc
  apply ContinuousOn.congr ((continuousOn_of_local_ac hac).const_add (F (t + 1)))
  intro a ha
  change F a = F (t + 1) + ∫ r in (t + 1)..a, G r
  rcases le_total (t + 1) a with h | h
  · rw [← hinc _ _ hc h, add_comm, sub_add_cancel]
  · rw [intervalIntegral.integral_symm, ← hinc _ _ ha h, neg_sub, add_comm, sub_add_cancel]

/-- A continuous weighted Hilbert representative and the spatial Fourier `L¹` estimate
give a single jointly continuous inverse Fourier field. The bound is in the spatial
sup norm at every tail time, and slice agreement holds simultaneously at all spatial
points for almost every time. The original frequency slices are integrable there. -/
theorem exists_continuous_small_field_of_weighted_continuous
    {h δ t B : ℝ} {qHat : ℝ → Space → ℂ} {F : ℝ → FourierL2}
    (hh : 0 < h) (hδ : 0 < δ) (hF : ContinuousOn F (Ioi t))
    (hrep : ∀ᵐ a ∂μ[t], F a =ᵐ[volume] fun ξ =>
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • qHat a ξ)
    (hbound : ∀ᵐ a ∂μ[t], fieldTimeWeight h δ a * lpNorm (qHat a) 1 volume ≤ B) :
    ∃ q : ℝ → Space →ᵇ ℂ, ContinuousOn q (Ioi t) ∧
      ContinuousOn (fun z : ℝ × Space => q z.1 z.2) (Ioi t ×ˢ univ) ∧
      (∀ᵐ a ∂μ[t], Integrable (qHat a) ∧ ∀ y, q a y = 𝓕⁻ (qHat a) y) ∧
      (∀ a > t, ‖q a‖ ≤ (fieldTimeWeight h δ a)⁻¹ * B) ∧
      Tendsto (fun a => ‖q a‖) atTop (𝓝 0) := by
  let W (a : ℝ) := (fieldTimeWeight h δ a)⁻¹
  let U (a : ℝ) := W a • fourierUnweight (F a)
  let q (a : ℝ) := Real.Lp.fourierTransformInvCLM Space ℂ (U a)
  have hW : Continuous W := by
    unfold W
    simp_rw [fieldTimeWeight_inv_eq]
    fun_prop
  have hU : ContinuousOn U (Ioi t) :=
    hW.continuousOn.smul (fourierUnweight.continuous.comp_continuousOn hF)
  have hq : ContinuousOn q (Ioi t) :=
    (Real.Lp.fourierTransformInvCLM Space ℂ).continuous.comp_continuousOn hU
  have hslice : ∀ᵐ a ∂μ[t], U a =ᵐ[volume] qHat a := by
    filter_upwards [hrep] with a ha
    filter_upwards [Lp.coeFn_smul (W a) (fourierUnweight (F a)),
      ae_fourierUnweight (F a), ha] with ξ hu hw hr
    rw [show U a ξ = _ from hu, Pi.smul_apply, hw, hr,
      mul_comm (fieldTimeWeight h δ a) (fourierSobolevWeight ξ), mul_smul,
      smul_smul (fourierSobolevWeight ξ)⁻¹, inv_mul_cancel₀ (fourierSobolevWeight_pos ξ).ne',
      one_smul, smul_smul, show W a = (fieldTimeWeight h δ a)⁻¹ from rfl,
      inv_mul_cancel₀ (weight_pos hh δ a).ne', one_smul]
  have hphysical : ∀ᵐ a ∂μ[t], Integrable (qHat a) ∧ ∀ y, q a y = 𝓕⁻ (qHat a) y := by
    filter_upwards [hslice] with a ha
    refine ⟨(L1.integrable_coeFn (U a)).congr ha, fun y => ?_⟩
    change Real.Lp.fourierTransformInvCLM Space ℂ (U a) y = _
    rw [Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply]
    exact Real.fourierInv_congr_ae ha y
  have hAE : ∀ᵐ a ∂μ[t], ‖q a‖ ≤ W a * B := by
    filter_upwards [hphysical, hbound] with a ha hb
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro y
    rw [ha.2 y, Real.fourierInv_eq_fourier_neg]
    refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
    rw [← lpNorm_one_eq_integral_norm ha.1.aestronglyMeasurable]
    exact (le_inv_mul_iff₀ (weight_pos hh δ a)).mpr (by simpa only [mul_comm] using hb)
  have hall : ∀ a > t, ‖q a‖ ≤ W a * B := by
    have heq : EqOn (fun a => min ‖q a‖ (W a * B)) (fun a => ‖q a‖) (Ioi t) :=
      Measure.eqOn_open_of_ae_eq (hAE.mono fun _ ha => min_eq_left ha) isOpen_Ioi
        (hq.norm.inf (hW.continuousOn.mul continuousOn_const)) hq.norm
    exact fun a ha => min_eq_left_iff.mp (heq ha)
  refine ⟨q, hq, ?_, hphysical, hall, ?_⟩
  · exact continuous_eval.comp_continuousOn
      ((hq.comp continuous_fst.continuousOn (fun _ (hz : _ ∈ Ioi t ×ˢ (univ : Set Space)) => hz.1)).prodMk continuous_snd.continuousOn)
  · apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_gt_atTop t).mono fun a ha => hall a ha)
    simpa only [zero_mul] using (tendsto_inv_fieldTimeWeight_atTop h hδ).mul_const B

/-- The interval increments of the scaled weighted Fourier field give the continuous
representative used in the pointwise decay estimate on the open tail. -/
theorem exists_continuous_small_field_of_weighted_primitive
    {h δ t B : ℝ} {qHat : ℝ → Space → ℂ} {F G : ℝ → FourierL2}
    (hh : 0 < h) (hδ : 0 < δ) (hG : LocallyIntegrableOn G (Ioi t))
    (hinc : ∀ s a, t < s → s ≤ a → F a - F s = ∫ r in s..a, G r)
    (hrep : ∀ᵐ a ∂μ[t], F a =ᵐ[volume] fun ξ =>
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • qHat a ξ)
    (hbound : ∀ᵐ a ∂μ[t], fieldTimeWeight h δ a * lpNorm (qHat a) 1 volume ≤ B) :
    ∃ q : ℝ → Space →ᵇ ℂ, ContinuousOn q (Ioi t) ∧
      ContinuousOn (fun z : ℝ × Space => q z.1 z.2) (Ioi t ×ˢ univ) ∧
      (∀ᵐ a ∂μ[t], Integrable (qHat a) ∧ ∀ y, q a y = 𝓕⁻ (qHat a) y) ∧
      (∀ a > t, ‖q a‖ ≤ (fieldTimeWeight h δ a)⁻¹ * B) ∧
      Tendsto (fun a => ‖q a‖) atTop (𝓝 0) :=
  exists_continuous_small_field_of_weighted_continuous hh hδ
    (continuousOn_of_weighted_primitive hG hinc) hrep hbound

/-- Apply the time weight to an order-three Hilbert field using the weak product rule.
The resulting Bochner primitive has a jointly continuous inverse Fourier representative,
with the pointwise decay supplied by the spatial Fourier `L¹` estimate. -/
theorem exists_continuous_small_field_of_weak_time_deriv
    {h δ t B : ℝ} {qHat : ℝ → Space → ℂ} {Q Q' : ℝ → FourierL2}
    (hh : 0 < h) (hδ : 0 < δ)
    (hQ : LocallyIntegrableOn Q (Ioi t)) (hQ' : LocallyIntegrableOn Q' (Ioi t))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • Q a) = -(∫ a, φ a • Q' a))
    (hrep : ∀ᵐ a ∂μ[t], Q a =ᵐ[volume] fun ξ => fourierSobolevWeight ξ • qHat a ξ)
    (hbound : ∀ᵐ a ∂μ[t], fieldTimeWeight h δ a * lpNorm (qHat a) 1 volume ≤ B) :
    ∃ q : ℝ → Space →ᵇ ℂ, ContinuousOn q (Ioi t) ∧
      ContinuousOn (fun z : ℝ × Space => q z.1 z.2) (Ioi t ×ˢ univ) ∧
      (∀ᵐ a ∂μ[t], Integrable (qHat a) ∧ ∀ y, q a y = 𝓕⁻ (qHat a) y) ∧
      (∀ a > t, ‖q a‖ ≤ (fieldTimeWeight h δ a)⁻¹ * B) ∧
      Tendsto (fun a => ‖q a‖) atTop (𝓝 0) := by
  obtain ⟨hF, hG, hw⟩ :=
    weak_time_deriv_fieldTimeWeight_Ioi (h := h) (δ := δ) hQ hQ' hweak
  obtain ⟨P, hPF, hinc, _, _⟩ := exists_time_primitive_of_weak_deriv_Ioi hF hG hw
  have hPrep : ∀ᵐ a ∂μ[t], P a =ᵐ[volume] fun ξ =>
      (fieldTimeWeight h δ a * fourierSobolevWeight ξ) • qHat a ξ := by
    filter_upwards [hPF, hrep] with a hPa hQa
    rw [hPa]
    filter_upwards [Lp.coeFn_smul (fieldTimeWeight h δ a) (Q a), hQa] with ξ hξ hqξ
    simpa only [Pi.smul_apply, hqξ, smul_smul] using hξ
  exact exists_continuous_small_field_of_weighted_primitive hh hδ hG
    (fun s a hs hsa => hinc s a hs (hs.trans_le hsa)) hPrep hbound

private theorem locallyIntegrableOn_of_memLp_two {F : ℝ → FourierL2} {t : ℝ}
    (hF : MemLp F 2 μ[t]) : LocallyIntegrableOn F (Ioi t) := by
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
  intro K hKt hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  exact (hF.mono_measure (Measure.restrict_mono hKt le_rfl)).integrable (by norm_num)

private theorem memLp_two_of_weighted_slice {t : ℝ} {u : ℝ → Space → ℂ} {F : ℝ → FourierL2}
    (hu : Measurable (Function.uncurry u)) (hrep : ∀ᵐ a ∂μ[t], F a =ᵐ[volume] u a)
    (h₂ : MemLp (fun a => lpNorm (u a) 2 volume) 2 μ[t]) : MemLp F 2 μ[t] := by
  have heq : (fun a => ‖F a‖) =ᵐ[μ[t]] fun a => lpNorm (u a) 2 volume :=
    hrep.mono fun a ha => (Lp.norm_def (F a)).trans
      (congrArg ENNReal.toReal (eLpNorm_congr_ae ha))
  exact (memLp_norm_iff (aestronglyMeasurable_of_ae_fourier_slice hu hrep)).1
    (h₂.ae_eq heq.symm)

/-- The regular weighted inverse estimates and the scaled weak derivative identity imply the
pointwise small-field estimate of Section 9.4 on the whole open tail. The Hilbert representative is
obtained by integrating the weak derivative, and the mixed norm estimate supplies the uniform
constant. -/
theorem exists_continuous_small_field_of_regular_of_weak_deriv
    {h δ C t M : ℝ} {K : ℕ → ℝ} {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}
    {qHat qHat' : ℝ → Space → ℂ} {F G : ℝ → FourierL2}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hactive : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0))
    (hq : Measurable (Function.uncurry qHat)) (hq' : Measurable (Function.uncurry qHat')) :
    let ρ := μ[t].prod (volume : Measure Space)
    let H := fun a : ℝ => h * Real.exp (-δ * a)
    let A := fieldTimeWeight h δ
    let V := fun a (ξ : Space) =>
      thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a) C (H a)
        (japaneseBracket ξ) * thresholdD4 (H a) (japaneseBracket ξ)
    let w := fun a ξ => V a ξ • qHat a ξ
    let w' := fun a ξ => (V a ξ * (japaneseBracket ξ + (H a)⁻¹)⁻¹) • qHat' a ξ
    let B := (1 + fourierSobolevConstant * (2 + 80 * δ)) * M
    (∀ᵐ a ∂μ[t], ∀ i ∈ levels a, 0 ≤ Δ i a) →
    MemLp (Function.uncurry w) 2 ρ → MemLp (Function.uncurry w') 2 ρ →
    lpNorm (Function.uncurry w) 2 ρ + lpNorm (Function.uncurry w') 2 ρ ≤ M →
    (∀ᵐ a ∂μ[t], F a =ᵐ[volume] fun ξ => (A a * fourierSobolevWeight ξ) • qHat a ξ) →
    (∀ᵐ a ∂μ[t], G a =ᵐ[volume] fun ξ =>
      (A a * fourierSobolevWeight ξ) • (qHat' a ξ + (80 * δ) • qHat a ξ)) →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • F a) = -(∫ a, φ a • G a)) →
    ∃ q : ℝ → Space →ᵇ ℂ, ContinuousOn q (Ioi t) ∧
      ContinuousOn (fun z : ℝ × Space => q z.1 z.2) (Ioi t ×ˢ univ) ∧
      (∀ᵐ a ∂μ[t], Integrable (qHat a) ∧ ∀ y, q a y = 𝓕⁻ (qHat a) y) ∧
      (∀ a > t, ‖q a‖ ≤ (A a)⁻¹ * B) ∧ Tendsto (fun a => ‖q a‖) atTop (𝓝 0) := by
  intro ρ H A V w w' B hΔ hw hw' hM hFrep hGrep hweak
  have hH : Measurable H := by dsimp only [H]; fun_prop
  have hj : Measurable (fun z : ℝ × Space => japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hV : Measurable (Function.uncurry V) :=
    (measurable_thresholdWeightOut_schedule_of_finite_levels levels K C hactive
      (by fun_prop) hH).mul
      (measurable_const.add ((((hH.comp measurable_fst).pow_const 5).mul hj).pow_const 4))
  have hwM : Measurable (Function.uncurry w) := hV.smul hq
  have hw'M : Measurable (Function.uncurry w') :=
    (hV.mul ((hj.add (hH.comp measurable_fst).inv).inv)).smul hq'
  obtain ⟨hs, hg, _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hwM hw
  obtain ⟨hs', hg', _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hw'M hw'
  obtain ⟨_, h₂, _, h₂', _, _, _, _, _⟩ :=
    fieldControl_memLp_and_lpNorm_le hh hh₁ hδ.le ht hq hq' hΔ (hs.and hs') hg hg'
  have hA : Measurable A := by
    change Measurable (fun a : ℝ => Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ 20)
    fun_prop
  have hj₃ : Measurable (fun z : ℝ × Space => fourierSobolevWeight z.2) :=
    (show Continuous fourierSobolevWeight by unfold fourierSobolevWeight; fun_prop).measurable.comp
      measurable_snd
  have hscale := (hA.comp measurable_fst).mul hj₃
  have hF := locallyIntegrableOn_of_memLp_two
    (memLp_two_of_weighted_slice
      (u := fun a ξ => (A a * fourierSobolevWeight ξ) • qHat a ξ)
      (hscale.smul hq) hFrep h₂)
  have hG := locallyIntegrableOn_of_memLp_two
    (memLp_two_of_weighted_slice
      (u := fun a ξ => (A a * fourierSobolevWeight ξ) • (qHat' a ξ + (80 * δ) • qHat a ξ))
      (hscale.smul (hq'.add ((measurable_const (a := (80 * δ : ℝ))).smul hq))) hGrep h₂')
  obtain ⟨P, hPF, _, hac, _⟩ := exists_time_primitive_of_weak_deriv_Ioi hF hG hweak
  have hPrep : ∀ᵐ a ∂μ[t], P a =ᵐ[volume] fun ξ =>
      (A a * fourierSobolevWeight ξ) • qHat a ξ := by
    filter_upwards [hPF, hFrep] with a ha hrep
    exact ha.symm ▸ hrep
  obtain ⟨_, _, _, _, _, hbound, _, _⟩ :=
    field_spatial_and_mixed_norms_of_regular_of_weak_deriv hh hh₁ hδ.le ht
      hactive hq hq' hΔ hw hw' hM hFrep hGrep hweak
  exact exists_continuous_small_field_of_weighted_continuous hh hδ
    (continuousOn_of_local_ac hac) hPrep hbound

/-- Two continuous inverse Fourier representatives of the same slices coincide throughout
the open tail. Spatial values can be compared on the same set of full time measure. -/
theorem eqOn_continuous_fourier_field_representative
    {t : ℝ} {qHat : ℝ → Space → ℂ} {q₁ q₂ : ℝ → Space →ᵇ ℂ}
    (hc₁ : ContinuousOn q₁ (Ioi t)) (hc₂ : ContinuousOn q₂ (Ioi t))
    (h₁ : ∀ᵐ a ∂μ[t], ∀ y, q₁ a y = 𝓕⁻ (qHat a) y)
    (h₂ : ∀ᵐ a ∂μ[t], ∀ y, q₂ a y = 𝓕⁻ (qHat a) y) :
    EqOn q₁ q₂ (Ioi t) := by
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioi hc₁ hc₂
  filter_upwards [h₁, h₂] with a ha₁ ha₂
  ext y
  exact (ha₁ y).trans (ha₂ y).symm

/-- Hermitian Fourier slices make the continuous representative real at every tail time. -/
theorem continuous_fourier_field_im_eq_zero
    {t : ℝ} {qHat : ℝ → Space → ℂ} {q : ℝ → Space →ᵇ ℂ}
    (hc : ContinuousOn q (Ioi t))
    (hrep : ∀ᵐ a ∂μ[t], ∀ y, q a y = 𝓕⁻ (qHat a) y)
    (hherm : ∀ᵐ a ∂μ[t], hermitian_ae (qHat a)) :
    ∀ a > t, ∀ y, (q a y).im = 0 := by
  intro a ha y
  have hAE : (fun b => (q b y).im) =ᵐ[μ[t]] (fun _ => 0) := by
    filter_upwards [hrep, hherm] with b hb hh
    rw [hb y, hh.fourierInv_im_eq_zero]
  have hcont : ContinuousOn (fun b => (q b y).im) (Ioi t) :=
    Complex.continuous_im.comp_continuousOn
      ((continuous_eval_const y).comp_continuousOn hc)
  exact Measure.eqOn_open_of_ae_eq hAE isOpen_Ioi hcont continuousOn_const ha

/-- The decoded fixed-point source identity holds with the continuous field in place of
its inverse Fourier slices. A single full-measure set of times works for every spatial point. -/
theorem ae_sourceDecode_eq_of_fourier_field_representative
    {p : ℕ} {t : ℝ} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    {F : Lp ℂ 2 (sourceTailMeasure t)} {c : ℕ → ℝ → Space → ℂ} {R : ℝ × Space → ℂ}
    {qHat : Lp ℂ 2 (sourceTailMeasure t) → ℝ → Space → ℂ} {q : ℝ → Space → ℂ}
    (hEq : ∀ᵐ z ∂sourceTailMeasure t, sourceDecode H f W F z =
      R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) qHat (fun _ : Fin l ↦ F) z)
    (hR : ∀ᵐ a ∂μ[t], Integrable (fun ξ ↦ R (a, ξ)))
    (hc : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t], Integrable (c l a))
    (hq : ∀ᵐ a ∂μ[t], Integrable (qHat F a) ∧ ∀ y, q a y = 𝓕⁻ (qHat F a) y) :
    ∀ᵐ a ∂μ[t], Integrable (fun ξ ↦ sourceDecode H f W F (a, ξ)) ∧ ∀ y : Space,
      𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) y =
        𝓕⁻ (fun ξ ↦ R (a, ξ)) y -
          ∑ l ∈ Finset.Icc 2 p, H a ^ (-2 : ℝ) • (𝓕⁻ (c l a) y * q a y ^ l) := by
  filter_upwards [ae_integrable_and_fourierInv_sourceDecode_of_nonproduct_fixedPoint hEq hR hc
    (hq.mono fun _ ha => ha.1), hq] with a ha hqa
  exact ⟨ha.1, fun y => by rw [hqa.2 y]; exact ha.2 y⟩

end NLW
