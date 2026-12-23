module

public import NLW.Scalar.SpatialJetFamily
public import NLW.Scalar.TimeSobolev
public import NLW.Scalar.FieldIntegrability
public import NLW.Scalar.ShiftWeight

import NLW.Scalar.SpacetimeRegularity
import NLW.Scalar.SourceSmallField
import NLW.Scalar.WeakFieldScale
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! # Weak time differentiation of real inverse Fourier fields

Evaluating the inverse transform after removing the spatial weight is a bounded
real-linear functional. The Hilbert-valued weak time equation therefore applies
to each time slice of a spacetime test. Fubini then gives the spacetime equation.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform Topology

local notation "ST" => ℝ × Space
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)

private noncomputable def realFourierSliceEval (x : Space) : FourierL2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((BoundedContinuousFunction.evalCLM ℝ x).comp
    (((Real.Lp.fourierTransformInvCLM Space ℂ).restrictScalars ℝ).comp fourierUnweight))

private theorem realFourierSliceEval_eq {F : FourierL2} {f : Space → ℂ}
    (hf : F =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • f ξ) (x : Space) :
    realFourierSliceEval x F = (𝓕⁻ f x).re := by
  have hu : fourierUnweight F =ᵐ[volume] f := by
    refine (ae_fourierUnweight F).trans ?_
    filter_upwards [hf] with ξ hξ
    rw [hξ, ← mul_smul, inv_mul_cancel₀ (fourierSobolevWeight_pos ξ).ne', one_smul]
  have he : (Real.Lp.fourierTransformInvCLM Space ℂ (fourierUnweight F)) x = 𝓕⁻ f x := by
    rw [Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply]
    exact Real.fourierInv_congr_ae hu x
  exact congrArg Complex.re he

private theorem locallyIntegrableOn_realSpatialJet_nil_of_weighted
    {I : Set ℝ} (hI : IsOpen I) {u : ℝ → Space → ℂ} (hu : Measurable (uncurry u))
    {F : ℝ → FourierL2} (hF : LocallyIntegrableOn F I)
    (hrep : ∀ᵐ t ∂volume.restrict I, F t =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • u t ξ) :
    LocallyIntegrableOn (realSpatialJet u []) (I ×ˢ univ) volume := by
  simp only [show realSpatialJet u [] = fun z : ST ↦ (𝓕⁻ (u z.1) z.2).re from rfl]
  apply locallyIntegrableOn_re_fourierInv_slices hI hu
  apply (locallyIntegrableOn_iff hI.isLocallyClosed).2
  intro K hKI hK
  have hbound := ((hF.integrableOn_compact_subset hKI hK).norm).const_mul fourierSobolevConstant
  apply hbound.mono'
    ((hu.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
  filter_upwards [ae_mono (Measure.restrict_mono hKI le_rfl) hrep] with t ht
  change ‖∫ ξ, ‖u t ξ‖‖ ≤ fourierSobolevConstant * ‖F t‖
  rw [Real.norm_of_nonneg (integral_nonneg fun ξ ↦ norm_nonneg (u t ξ))]
  exact (integrable_fourier_of_ae_weighted ht).2

private theorem integrable_test_smul {X E : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {D : Set X}
    {f : X → E} {g : X → ℝ} (hf : LocallyIntegrableOn f D μ)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ D) :
    Integrable (fun x ↦ g x • f x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((support_smul_subset_left g f).trans (subset_tsupport g))).1
  exact (hf.integrableOn_compact_subset hs hc).smul_of_top_right
    (hg.memLp_top_of_hasCompactSupport hc _)

private theorem integral_mul_eq_eval {I : Set ℝ} {u : ℝ → Space → ℂ} {F : ℝ → FourierL2}
    (hF : LocallyIntegrableOn F I)
    (hrep : ∀ᵐ t ∂volume.restrict I, F t =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • u t ξ)
    (x : Space) {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ I) :
    (∫ t, realSpatialJet u [] (t, x) * g t) =
      realFourierSliceEval x (∫ t, g t • F t) := by
  have hzero {t : ℝ} (ht : t ∉ I) : g t = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx ↦ ht (hs hx)
  have hi := integrable_test_smul hF hg hc hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := I)
    (f := fun t ↦ realSpatialJet u [] (t, x) * g t)
    (fun t ht ↦ mul_eq_zero_of_right _ (hzero ht)),
    ← (realFourierSliceEval x).integral_comp_comm hi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := I)
      (f := fun t ↦ realFourierSliceEval x (g t • F t))
      (fun t ht ↦ by rw [hzero ht, zero_smul, map_zero])]
  apply integral_congr_ae
  filter_upwards [hrep] with t ht
  rw [map_smul, realFourierSliceEval_eq ht, realSpatialJet_nil, smul_eq_mul, mul_comm]

/-- The Hilbert-valued weak time derivative of the order-three Fourier field
gives the spacetime weak derivative of its real inverse transform. The result
applies to arbitrary smooth compactly supported spacetime tests on the domain. -/
theorem hasWeakSpacetimePartialOn_realSpatialJet_time_of_weak_deriv
    {I : Set ℝ} (hI : IsOpen I) {Ω : Set ST} (hΩI : Ω ⊆ I ×ˢ univ)
    {u v : ℝ → Space → ℂ} (hu : Measurable (uncurry u)) (hv : Measurable (uncurry v))
    {F G : ℝ → FourierL2} (hF : LocallyIntegrableOn F I) (hG : LocallyIntegrableOn G I)
    (hFrep : ∀ᵐ t ∂volume.restrict I, F t =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • u t ξ)
    (hGrep : ∀ᵐ t ∂volume.restrict I, G t =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • v t ξ)
    (hweak : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ I →
      (∫ t, deriv g t • F t) = -(∫ t, g t • G t)) :
    HasWeakSpacetimePartialOn Ω 0 (realSpatialJet u []) (realSpatialJet v []) := by
  have hU := (locallyIntegrableOn_realSpatialJet_nil_of_weighted hI hu hF hFrep).mono_set hΩI
  have hV := (locallyIntegrableOn_realSpatialJet_nil_of_weighted hI hv hG hGrep).mono_set hΩI
  refine ⟨hU, hV, ?_⟩
  intro φ hφ hc hs
  have hdsub : tsupport (spacetimeBasisPartial 0 φ) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ (spacetimeBasisDirection 0)
  have hdc : HasCompactSupport (spacetimeBasisPartial 0 φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) hdsub
  have hdcont : Continuous (spacetimeBasisPartial 0 φ) :=
    continuous_eval_const _ |>.comp ((contDiff_infty_iff_fderiv.mp hφ).2.continuous)
  have hfint : Integrable (fun z ↦ realSpatialJet u [] z * spacetimeBasisPartial 0 φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      integrable_test_smul hU hdcont hdc (hdsub.trans hs)
  have hgint : Integrable (fun z ↦ realSpatialJet v [] z * φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using integrable_test_smul hV hφ.continuous hc hs
  rw [Measure.volume_eq_prod ℝ Space] at hfint hgint ⊢
  rw [integral_prod_symm _ hfint, integral_prod_symm _ hgint, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    let g : ℝ → ℝ := fun t ↦ φ (t, x)
    have hg : ContDiff ℝ ∞ g := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hslice : tsupport g ⊆ (fun t : ℝ ↦ (t, x)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ (continuous_id.prodMk continuous_const)
    have hgc : HasCompactSupport g :=
      (hc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
        (fun t ht ↦ ⟨(t, x), hslice ht, rfl⟩)
    have hgs : tsupport g ⊆ I := fun t ht ↦ (hΩI (hs (hslice ht))).1
    have hderiv (t : ℝ) : deriv g t = spacetimeBasisPartial 0 φ (t, x) :=
      (hasDerivAt_spacetime_time_slice (hφ.differentiable (by simp) _)).deriv
    simp_rw [← hderiv]
    change (∫ t, realSpatialJet u [] (t, x) * deriv g t) =
      -(∫ t, realSpatialJet v [] (t, x) * g t)
    rw [integral_mul_eq_eval hF hFrep x (contDiff_infty_iff_deriv.mp hg).2.continuous
      hgc.deriv (tsupport_deriv_subset.trans hgs),
      integral_mul_eq_eval hG hGrep x hg.continuous hgc hgs,
      hweak g hg hgc hgs, map_neg]

private theorem locallyIntegrableOn_of_ae_fourier_slices
    {I : Set ℝ} (hI : IsOpen I) {f : ℝ → Space → ℂ} (hf : Measurable (uncurry f))
    {F : ℝ → FourierL2}
    (hrep : ∀ᵐ t ∂volume.restrict I, F t =ᵐ[volume] f t)
    (hmem : ∀ K ⊆ I, IsCompact K → MemLp (uncurry f) 2 ((volume.restrict K).prod volume)) :
    LocallyIntegrableOn F I := by
  apply (locallyIntegrableOn_iff hI.isLocallyClosed).2
  intro K hKI hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hr : ∀ᵐ t ∂volume.restrict K, F t =ᵐ[volume] f t :=
    ae_mono (Measure.restrict_mono hKI le_rfl) hrep
  obtain ⟨_, hnorm, _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hf (hmem K hKI hK)
  have heq : (fun t ↦ ‖F t‖) =ᵐ[volume.restrict K] fun t ↦ lpNorm (f t) 2 volume :=
    hr.mono fun t ht ↦ (Lp.norm_def (F t)).trans
      (congrArg ENNReal.toReal (eLpNorm_congr_ae ht))
  exact ((memLp_norm_iff (aestronglyMeasurable_of_ae_fourier_slice hf hr)).mp
    (hnorm.ae_eq heq.symm)).integrable (by norm_num)

private theorem memLp_time_mul_fourier_weight {A : ℝ → ℝ} (hA : Continuous A)
    {K : Set ℝ} (hK : IsCompact K) {u : ℝ → Space → ℂ}
    (hu : MemLp (fun z : ST ↦ japaneseBracket z.2 ^ (3 : ℕ) • u z.1 z.2)
      2 ((volume.restrict K).prod volume)) :
    MemLp (fun z : ST ↦ (A z.1 * fourierSobolevWeight z.2) • u z.1 z.2)
      2 ((volume.restrict K).prod volume) := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hA.norm.continuousOn
  have heq (z : ST) :
      (A z.1 * fourierSobolevWeight z.2) • u z.1 z.2 =
        A z.1 • (japaneseBracket z.2 ^ (3 : ℕ) • u z.1 z.2) := by
    rw [smul_smul]
    rfl
  refine hu.of_le_mul (c := M)
    ((((hA.measurable.comp measurable_fst).aestronglyMeasurable).smul
      hu.aestronglyMeasurable).congr (ae_of_all _ fun z ↦ (heq z).symm)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) hK.measurableSet)] with z hz
  rw [heq, norm_smul]
  exact mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ hz)) (norm_nonneg _)

/-- The scaled Hilbert weak derivative used in the small-field construction
implies the unscaled physical weak time equation. Local order-three Sobolev
bounds make both scaled Hilbert profiles locally integrable. Applying the
weak product rule with the reciprocal time weight cancels the scale derivative. -/
theorem hasWeakSpacetimePartialOn_realSpatialJet_time_of_scaled_weak_deriv
    {a₀ h δ : ℝ} (hh : 0 < h) {Ω : Set ST} (hΩ : Ω ⊆ Ioi a₀ ×ˢ univ)
    {u v : ℝ → Space → ℂ} (hu : Measurable (uncurry u)) (hv : Measurable (uncurry v))
    {F G : ℝ → FourierL2}
    (hFrep : ∀ᵐ t ∂volume.restrict (Ioi a₀), F t =ᵐ[volume] fun ξ ↦
      (fieldTimeWeight h δ t * fourierSobolevWeight ξ) • u t ξ)
    (hGrep : ∀ᵐ t ∂volume.restrict (Ioi a₀), G t =ᵐ[volume] fun ξ ↦
      (fieldTimeWeight h δ t * fourierSobolevWeight ξ) • (v t ξ + (80 * δ) • u t ξ))
    (hweak : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi a₀ →
      (∫ t, deriv g t • F t) = -(∫ t, g t • G t))
    (hU : ∀ K ⊆ Ioi a₀, IsCompact K →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ (3 : ℕ) • u z.1 z.2)
        2 ((volume.restrict K).prod volume))
    (hV : ∀ K ⊆ Ioi a₀, IsCompact K →
      MemLp (fun z : ST ↦ japaneseBracket z.2 ^ (3 : ℕ) • v z.1 z.2)
        2 ((volume.restrict K).prod volume)) :
    HasWeakSpacetimePartialOn Ω 0 (realSpatialJet u []) (realSpatialJet v []) := by
  let A := fieldTimeWeight h δ
  let W : ℝ → ℝ := fun t ↦ (A t)⁻¹
  have hA : Continuous A := by
    change Continuous (fun t : ℝ ↦ Real.exp (100 * δ * t) *
      (h * Real.exp (-δ * t)) ^ (20 : ℕ))
    fun_prop
  have hpos (t : ℝ) : 0 < A t := by
    dsimp only [A, fieldTimeWeight]
    positivity
  have hcoeff : Measurable (fun z : ST ↦ A z.1 * fourierSobolevWeight z.2) := by
    apply (hA.measurable.comp measurable_fst).mul
    exact ((lipschitzWith_japaneseBracket (E := Space)).continuous.pow 3).measurable.comp
      measurable_snd
  have hF := locallyIntegrableOn_of_ae_fourier_slices isOpen_Ioi
    (f := fun t ξ ↦ (A t * fourierSobolevWeight ξ) • u t ξ) (hcoeff.smul hu) hFrep
    (fun K hKI hK ↦ memLp_time_mul_fourier_weight hA hK (hU K hKI hK))
  have hG := locallyIntegrableOn_of_ae_fourier_slices isOpen_Ioi
    (f := fun t ξ ↦ (A t * fourierSobolevWeight ξ) • (v t ξ + (80 * δ) • u t ξ))
    (hcoeff.smul (hv.add ((measurable_const (a := (80 * δ : ℝ))).smul hu))) hGrep
    (fun K hKI hK ↦ by
      apply memLp_time_mul_fourier_weight (u := fun t ξ ↦ v t ξ + (80 * δ) • u t ξ) hA hK
      convert (hV K hKI hK).add ((hU K hKI hK).const_smul (80 * δ)) using 1
      ext z
      exact (smul_add _ _ _).trans (congrArg (_ + ·) (smul_comm _ _ _)))
  have hW : ContDiff ℝ ∞ W := by
    dsimp only [W, A]
    simp_rw [fieldTimeWeight_inv_eq]
    fun_prop
  have hdW (t : ℝ) : deriv W t = -(W t * (80 * δ)) := by
    have he (s : ℝ) : W s = (h ^ 20)⁻¹ * Real.exp (-(80 * δ * s)) :=
      fieldTimeWeight_inv_eq h δ s
    have hlin : HasDerivAt (fun s : ℝ ↦ -(80 * δ * s)) (-(80 * δ)) t := by
      simpa only [id_eq, mul_one, Pi.neg_def] using ((hasDerivAt_id t).const_mul (80 * δ)).neg
    have hexp := (hlin.exp.const_mul ((h ^ 20)⁻¹)).deriv
    rw [funext he, hexp]
    ring
  obtain ⟨hWF, hWG, hweakW⟩ := weak_time_deriv_smul_Ioi hW hF hG hweak
  have hcancel (t : ℝ) (ξ : Space) :
      W t * (A t * fourierSobolevWeight ξ) = fourierSobolevWeight ξ := by
    rw [← mul_assoc, show W t = (A t)⁻¹ from rfl, inv_mul_cancel₀ (hpos t).ne', one_mul]
  refine hasWeakSpacetimePartialOn_realSpatialJet_time_of_weak_deriv isOpen_Ioi hΩ
    hu hv hWF hWG ?_ ?_ hweakW
  · filter_upwards [hFrep] with t ht
    filter_upwards [Lp.coeFn_smul (W t) (F t), ht] with ξ hξ hFξ
    rw [hξ, Pi.smul_apply, hFξ, smul_smul, hcancel]
  · filter_upwards [hFrep, hGrep] with t htF htG
    filter_upwards [Lp.coeFn_add (W t • G t) (deriv W t • F t),
      Lp.coeFn_smul (W t) (G t), Lp.coeFn_smul (deriv W t) (F t), htF, htG] with
      ξ hadd hGξ hFξ htFξ htGξ
    rw [hadd, Pi.add_apply, hGξ, hFξ, Pi.smul_apply, Pi.smul_apply, htFξ, htGξ,
      smul_smul, hcancel, hdW, smul_add, neg_smul, ← smul_smul (W t),
      smul_comm (80 * δ) (A t * fourierSobolevWeight ξ), smul_smul (W t), hcancel,
      add_neg_cancel_right]

end NLW
