module

public import NLW.Statement
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Ring

/-! # Spatial weak derivatives of inverse Fourier fields

A coordinate moment suffices for differentiation along that coordinate. The
spacetime test identity uses locally integrable time bounds on the Fourier
slice norms and needs only joint measurability of the Fourier profile.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace ContDiff Topology

/-- The multiplier for a spatial coordinate derivative in Mathlib's inverse Fourier convention. -/
@[expose] noncomputable def spatialFourierFactor (i : Fin 3) (ξ : Space) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (ξ i : ℂ)

/-- Each coordinate Fourier symbol is continuous in frequency. -/
theorem continuous_spatialFourierFactor (i : Fin 3) : Continuous (spatialFourierFactor i) := by
  unfold spatialFourierFactor
  fun_prop

private theorem norm_spatialFourierFactor_mul (i : Fin 3) (ξ : Space) (c : ℂ) :
    ‖spatialFourierFactor i ξ * c‖ = ‖2 * (Real.pi : ℂ) * Complex.I‖ * (|ξ i| * ‖c‖) := by
  rw [spatialFourierFactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]

/-- An integrable coordinate moment makes the corresponding Fourier multiplier integrable. -/
theorem integrable_spatialFourierFactor {f : Space → ℂ}
    (hf : Integrable f) (i : Fin 3) (hi : Integrable (fun ξ ↦ |ξ i| * ‖f ξ‖)) :
    Integrable (fun ξ ↦ spatialFourierFactor i ξ * f ξ) := by
  refine (hi.const_mul ‖2 * (Real.pi : ℂ) * Complex.I‖).mono
    ((continuous_spatialFourierFactor i).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ ?_)
  exact (norm_spatialFourierFactor_mul i ξ (f ξ)).le.trans (Real.le_norm_self _)

/-- An integrable coordinate multiplier differentiates the actual inverse Fourier integral
along the corresponding coordinate direction. -/
theorem hasLineDerivAt_fourierInv_spatial {f : Space → ℂ} (hf : Integrable f)
    (i : Fin 3) (hi : Integrable (fun ξ ↦ spatialFourierFactor i ξ * f ξ)) (x : Space) :
    HasLineDerivAt ℝ (𝓕⁻ f) (𝓕⁻ (fun ξ ↦ spatialFourierFactor i ξ * f ξ) x)
      x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let e : Space := EuclideanSpace.basisFun (Fin 3) ℝ i
  let K (s : ℝ) (ξ : Space) : Circle := Real.fourierChar ⟪ξ, x + s • e⟫
  let F (s : ℝ) (ξ : Space) : ℂ := K s ξ • f ξ
  let G (s : ℝ) (ξ : Space) : ℂ := K s ξ • (spatialFourierFactor i ξ * f ξ)
  have hm (s : ℝ) : Continuous (K s) := Real.continuous_fourierChar.comp
    (continuous_id.inner continuous_const)
  have hF (s : ℝ) : Integrable (F s) := by
    refine hf.norm.mono ((hm s).aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ ?_)
    simp [F, Circle.norm_smul]
  have hG (s : ℝ) : AEStronglyMeasurable (G s) volume :=
    (hm s).aestronglyMeasurable.smul hi.aestronglyMeasurable
  have hdiff (ξ : Space) (s : ℝ) : HasDerivAt (fun r ↦ F r ξ) (G s ξ) s := by
    have hlin : HasDerivAt (fun r : ℝ ↦ ⟪ξ, x⟫ + r * ξ i) (ξ i) s := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id s).mul_const (ξ i)).const_add ⟪ξ, x⟫
    have hd := ((ContinuousLinearMap.mul ℝ ℂ).flip (f ξ)).hasFDerivAt.comp_hasDerivAt s
      ((Real.hasDerivAt_fourierChar (⟪ξ, x⟫ + s * ξ i)).scomp s hlin)
    simp only [F, G, K, Circle.smul_def, smul_eq_mul, inner_add_right, real_inner_smul_right,
      e, EuclideanSpace.inner_basisFun_real, spatialFourierFactor]
    convert hd using 1
    · funext r
      simp only [Function.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', mul_comm r (ξ i)]
    · simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', Complex.real_smul]
      ring
  have hbound : ∀ᵐ ξ ∂(volume : Measure Space), ∀ s ∈ (univ : Set ℝ),
      ‖G s ξ‖ ≤ ‖spatialFourierFactor i ξ * f ξ‖ :=
    ae_of_all _ fun ξ s _ ↦ by dsimp only [G]; rw [Circle.norm_smul]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0 : ℝ))
    (Filter.Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable)
    (hF 0) (hG 0) hbound hi.norm (ae_of_all _ fun ξ s _ ↦ hdiff ξ s)).2
  rw [HasLineDerivAt]
  simp_rw [Real.fourierInv_eq]
  simpa only [F, G, K, e, zero_smul, add_zero] using hd

/-- An integrable Fourier slice and an integrable absolute coordinate moment give the
inverse Fourier line derivative in that coordinate. -/
theorem hasLineDerivAt_fourierInv_spatial_of_integrable_moment {f : Space → ℂ}
    (hf : Integrable f) (i : Fin 3) (hi : Integrable (fun ξ ↦ |ξ i| * ‖f ξ‖)) (x : Space) :
    HasLineDerivAt ℝ (𝓕⁻ f) (𝓕⁻ (fun ξ ↦ spatialFourierFactor i ξ * f ξ) x)
      x (EuclideanSpace.basisFun (Fin 3) ℝ i) :=
  hasLineDerivAt_fourierInv_spatial hf i (integrable_spatialFourierFactor hf i hi) x

private theorem continuous_fourierInv_slice {f : Space → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  simpa only [Function.comp_def, ← Real.fourierInv_eq_fourier_neg] using
    hc.comp (continuous_neg : Continuous fun x : Space ↦ -x)

/-- Spatial integration by parts for any continuous real-linear image of the inverse
Fourier integral. Taking the identity map gives the complex-valued test identity. -/
theorem integral_clm_fourierInv_spatial_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (L : ℂ →L[ℝ] E)
    {f : Space → ℂ} (hf : Integrable f)
    (i : Fin 3) (hi : Integrable (fun ξ ↦ spatialFourierFactor i ξ * f ξ))
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i) • L (𝓕⁻ f x)) =
      -∫ x, φ x • L (𝓕⁻ (fun ξ ↦ spatialFourierFactor i ξ * f ξ) x) := by
  let e : Space := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hu := L.continuous.comp (continuous_fourierInv_slice hf)
  have hv := L.continuous.comp (continuous_fourierInv_slice hi)
  have hd : Continuous (fun x ↦ fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    ((hφ.continuous.smul hv).integrable_of_hasCompactSupport hc.smul_right)
    ((hd.smul hu).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e).smul_right)
    ((hφ.continuous.smul hu).integrable_of_hasCompactSupport hc.smul_right)
    (fun x _ ↦ L.hasFDerivAt.comp_hasDerivAt 0
      (hasLineDerivAt_fourierInv_spatial hf i hi x))
    (fun x _ ↦ ((hφ.differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt e)

/-- The spatial weak derivative identity requires only slice integrability and the
absolute moment in the differentiated coordinate. -/
theorem integral_clm_fourierInv_spatial_fderiv_of_integrable_moment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (L : ℂ →L[ℝ] E)
    {f : Space → ℂ} (hf : Integrable f)
    (i : Fin 3) (hi : Integrable (fun ξ ↦ |ξ i| * ‖f ξ‖))
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i) • L (𝓕⁻ f x)) =
      -∫ x, φ x • L (𝓕⁻ (fun ξ ↦ spatialFourierFactor i ξ * f ξ) x) :=
  integral_clm_fourierInv_spatial_fderiv L hf i (integrable_spatialFourierFactor hf i hi) hφ hc

/-- Spatial integration by parts for the real component of the inverse Fourier
integral, with the differentiated slice given by the coordinate multiplier. -/
theorem integral_re_fourierInv_mul_spatial_fderiv {f : Space → ℂ} (hf : Integrable f)
    (i : Fin 3) (hi : Integrable (fun ξ ↦ spatialFourierFactor i ξ * f ξ))
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, (𝓕⁻ f x).re * fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      -∫ x, (𝓕⁻ (fun ξ ↦ spatialFourierFactor i ξ * f ξ) x).re * φ x := by
  simpa only [Complex.reCLM_apply, smul_eq_mul, mul_comm] using
    integral_clm_fourierInv_spatial_fderiv Complex.reCLM hf i hi hφ hc

/-- The product of the inverse Fourier coordinate symbols along a derivative word,
applied to a Fourier slice. The empty word leaves the slice unchanged. -/
@[expose] noncomputable def spatialFourierWord : List (Fin 3) → (Space → ℂ) → Space → ℂ
  | [], f => f
  | i :: w, f => fun ξ ↦ spatialFourierFactor i ξ * spatialFourierWord w f ξ

/-- At each adjacent pair of integrable word entries, spatial differentiation gives
the next inverse Fourier line derivative. -/
theorem hasLineDerivAt_fourierInv_spatialFourierWord (f : Space → ℂ)
    (w : List (Fin 3)) (i : Fin 3) (x : Space)
    (hw : Integrable (spatialFourierWord w f))
    (hiw : Integrable (spatialFourierWord (i :: w) f)) :
    HasLineDerivAt ℝ (𝓕⁻ (spatialFourierWord w f))
      (𝓕⁻ (spatialFourierWord (i :: w) f) x) x (EuclideanSpace.basisFun (Fin 3) ℝ i) :=
  hasLineDerivAt_fourierInv_spatial hw i hiw x

/-- Adjacent integrable Fourier word entries satisfy the spatial weak derivative identity. -/
theorem integral_clm_fourierInv_word_spatial_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (L : ℂ →L[ℝ] E)
    (f : Space → ℂ) (w : List (Fin 3)) (i : Fin 3)
    (hw : Integrable (spatialFourierWord w f))
    (hiw : Integrable (spatialFourierWord (i :: w) f))
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i) •
      L (𝓕⁻ (spatialFourierWord w f) x)) =
      -∫ x, φ x • L (𝓕⁻ (spatialFourierWord (i :: w) f) x) :=
  integral_clm_fourierInv_spatial_fderiv L hw i hiw hφ hc

private theorem measurable_fourierInv_slices {f : ℝ → Space → ℂ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z : ℝ × Space ↦ 𝓕⁻ (f z.1) z.2) := by
  simp_rw [Real.fourierInv_eq']
  have hc : Continuous (fun q : (ℝ × Space) × Space ↦
      Complex.exp (↑(2 * Real.pi * ⟪q.2, q.1.2⟫) * Complex.I)) := by fun_prop
  have hm := (hc.measurable.smul (hf.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable
  exact hm.integral_prod_right'.measurable

private theorem norm_fourierInv_slice_le (f : Space → ℂ) (x : Space) :
    ‖𝓕⁻ f x‖ ≤ ∫ ξ, ‖f ξ‖ := by
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm f (-x)

/-- Locally integrable time bounds on the Fourier slice norms give local integrability
of the physical field on the spacetime strip. -/
theorem locallyIntegrableOn_fourierInv_slices {f : ℝ → Space → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hf : Measurable (Function.uncurry f))
    (hL : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖f t ξ‖) I volume) :
    LocallyIntegrableOn (fun z : ℝ × Space ↦ 𝓕⁻ (f z.1) z.2) (I ×ˢ univ) volume := by
  refine (locallyIntegrableOn_iff (hI.prod isOpen_univ).isLocallyClosed).mpr ?_
  intro K hK hc
  have h₁ := hc.image continuous_fst
  have h₂ := hc.image continuous_snd
  have hsub : Prod.fst '' K ⊆ I := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hK hz).1
  have ht := hL.integrableOn_compact_subset hsub h₁
  have hx : IntegrableOn (fun _ : Space ↦ (1 : ℝ)) (Prod.snd '' K) volume :=
    integrableOn_const h₂.measure_lt_top.ne
  have hbound := ht.mul_prod hx
  rw [Measure.prod_restrict] at hbound
  have hu : IntegrableOn (fun z : ℝ × Space ↦ 𝓕⁻ (f z.1) z.2)
      ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) volume := by
    refine hbound.mono
      (measurable_fourierInv_slices hf).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    simpa only [mul_one] using
      (norm_fourierInv_slice_le (f z.1) z.2).trans (Real.le_norm_self _)
  exact hu.mono_set fun z hz ↦ ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩

/-- The real component inherits local integrability on the time strip. -/
theorem locallyIntegrableOn_re_fourierInv_slices {f : ℝ → Space → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hf : Measurable (Function.uncurry f))
    (hL : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖f t ξ‖) I volume) :
    LocallyIntegrableOn (fun z : ℝ × Space ↦ (𝓕⁻ (f z.1) z.2).re) (I ×ˢ univ) volume :=
  Complex.reCLM.locallyIntegrableOn_comp (locallyIntegrableOn_fourierInv_slices hI hf hL)

private theorem integrable_smul_compact_test {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × Space → E} {ψ : ℝ × Space → ℝ} {Ω : Set (ℝ × Space)}
    (hu : LocallyIntegrableOn u Ω volume) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ω) : Integrable (fun z ↦ ψ z • u z) volume := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((support_smul_subset_left ψ u).trans (subset_tsupport ψ))).mp
  exact (hu.integrableOn_compact_subset hs hc).smul_of_top_right
    (hψ.memLp_top_of_hasCompactSupport hc _)

/-- A continuous real-linear image of the inverse Fourier field has the indicated
weak spatial derivative on an open time strip. Slice integrability is needed only
almost everywhere in time. The
test derivative is the spacetime Fréchet derivative in the direction `(0, eᵢ)`. -/
theorem integral_clm_fourierInv_spacetime_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (L : ℂ →L[ℝ] E)
    {f : ℝ → Space → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hf : Measurable (Function.uncurry f)) (i : Fin 3)
    (hSlice : ∀ᵐ t ∂volume.restrict I, Integrable (f t))
    (hMoment : ∀ᵐ t ∂volume.restrict I,
      Integrable (fun ξ ↦ spatialFourierFactor i ξ * f t ξ))
    (hL : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖f t ξ‖) I volume)
    (hLi : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖spatialFourierFactor i ξ * f t ξ‖) I volume)
    {φ : ℝ × Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ I ×ˢ univ) :
    (∫ z : ℝ × Space, fderiv ℝ φ z (0, EuclideanSpace.basisFun (Fin 3) ℝ i) •
      L (𝓕⁻ (f z.1) z.2)) =
      -∫ z : ℝ × Space, φ z • L (𝓕⁻ (fun ξ ↦ spatialFourierFactor i ξ * f z.1 ξ) z.2) := by
  let e : Space := EuclideanSpace.basisFun (Fin 3) ℝ i
  let v : ℝ × Space := (0, e)
  let Dφ := fun z ↦ fderiv ℝ φ z v
  let g (t : ℝ) (ξ : Space) := spatialFourierFactor i ξ * f t ξ
  have hg : Measurable (Function.uncurry g) :=
    ((continuous_spatialFourierFactor i).measurable.comp measurable_snd).mul hf
  have hu := L.locallyIntegrableOn_comp (locallyIntegrableOn_fourierInv_slices hI hf hL)
  have hv := L.locallyIntegrableOn_comp (locallyIntegrableOn_fourierInv_slices hI hg hLi)
  have hDφ : Continuous Dφ :=
    (hφ.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hsD : tsupport Dφ ⊆ I ×ˢ univ := (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hleft := integrable_smul_compact_test hu hDφ (hc.fderiv_apply ℝ v) hsD
  have hright := integrable_smul_compact_test hv hφ.continuous hc hs
  have hm' : (volume.restrict I).prod (volume : Measure Space) =
      (volume : Measure (ℝ × Space)).restrict (I ×ˢ univ) := by
    rw [Measure.volume_eq_prod ℝ Space, Measure.restrict_prod_eq_prod_univ]
  have restrict_test {ψ : ℝ × Space → ℝ} (hψ : tsupport ψ ⊆ I ×ˢ univ)
      (a : ℝ × Space → E) :
      (∫ z, ψ z • a z ∂(volume.restrict I).prod volume) = ∫ z, ψ z • a z := by
    rw [hm']
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
      by rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hψ h)), zero_smul]
  change (∫ z : ℝ × Space, Dφ z • L (𝓕⁻ (f z.1) z.2)) =
    -∫ z : ℝ × Space, φ z • L (𝓕⁻ (g z.1) z.2)
  rw [← restrict_test hsD, ← restrict_test hs]
  have hleft' : Integrable (fun z : ℝ × Space ↦ Dφ z • L (𝓕⁻ (f z.1) z.2))
      ((volume.restrict I).prod volume) := hm'.symm ▸ hleft.restrict
  have hright' : Integrable (fun z : ℝ × Space ↦ φ z • L (𝓕⁻ (g z.1) z.2))
      ((volume.restrict I).prod volume) := hm'.symm ▸ hright.restrict
  rw [integral_prod _ hleft', integral_prod _ hright',
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hSlice, hMoment] with t ht hgt
  have hφt : ContDiff ℝ 1 (fun x : Space ↦ φ (t, x)) :=
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have hct : HasCompactSupport (fun x : Space ↦ φ (t, x)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
    intro x hx
    exact ⟨(t, x), subset_tsupport _ hx, rfl⟩
  have hDt (x : Space) : fderiv ℝ (fun y : Space ↦ φ (t, y)) x e = Dφ (t, x) := by
    exact congrArg (fun L : Space →L[ℝ] ℝ ↦ L e)
      (((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right t x)).fderiv)
  have hh := integral_clm_fourierInv_spatial_fderiv L ht i hgt hφt hct
  change (∫ x, fderiv ℝ (fun y : Space ↦ φ (t, y)) x e • L (𝓕⁻ (f t) x)) =
    -∫ x, φ (t, x) • L (𝓕⁻ (g t) x) at hh
  simpa only [hDt] using hh

/-- The spacetime weak identity follows directly from the Fourier slice and the
absolute coordinate moment, with locally integrable time bounds on both. -/
theorem integral_clm_fourierInv_spacetime_fderiv_of_integrable_moment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (L : ℂ →L[ℝ] E)
    {f : ℝ → Space → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hf : Measurable (Function.uncurry f)) (i : Fin 3)
    (hSlice : ∀ᵐ t ∂volume.restrict I, Integrable (f t))
    (hMoment : ∀ᵐ t ∂volume.restrict I, Integrable (fun ξ ↦ |ξ i| * ‖f t ξ‖))
    (hL : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖f t ξ‖) I volume)
    (hLi : LocallyIntegrableOn (fun t ↦ ∫ ξ, |ξ i| * ‖f t ξ‖) I volume)
    {φ : ℝ × Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ I ×ˢ univ) :
    (∫ z : ℝ × Space, fderiv ℝ φ z (0, EuclideanSpace.basisFun (Fin 3) ℝ i) •
      L (𝓕⁻ (f z.1) z.2)) =
      -∫ z : ℝ × Space, φ z • L (𝓕⁻ (fun ξ ↦ spatialFourierFactor i ξ * f z.1 ξ) z.2) := by
  refine integral_clm_fourierInv_spacetime_fderiv L hI hf i hSlice ?_ hL ?_ hφ hc hs
  · exact hSlice.mp (hMoment.mono fun _ hm ht ↦ integrable_spatialFourierFactor ht i hm)
  · simp_rw [norm_spatialFourierFactor_mul, integral_const_mul]
    exact hLi.smul ‖2 * (Real.pi : ℂ) * Complex.I‖

/-- The real inverse Fourier field has the indicated weak spatial derivative on an
open time strip. Slice integrability is needed only almost everywhere in time. The
test derivative is the spacetime Fréchet derivative in the direction `(0, eᵢ)`. -/
theorem integral_re_fourierInv_mul_spacetime_fderiv {f : ℝ → Space → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hf : Measurable (Function.uncurry f)) (i : Fin 3)
    (hSlice : ∀ᵐ t ∂volume.restrict I, Integrable (f t))
    (hMoment : ∀ᵐ t ∂volume.restrict I,
      Integrable (fun ξ ↦ spatialFourierFactor i ξ * f t ξ))
    (hL : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖f t ξ‖) I volume)
    (hLi : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖spatialFourierFactor i ξ * f t ξ‖) I volume)
    {φ : ℝ × Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ I ×ˢ univ) :
    (∫ z : ℝ × Space, (𝓕⁻ (f z.1) z.2).re *
      fderiv ℝ φ z (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      -∫ z : ℝ × Space, (𝓕⁻ (fun ξ ↦ spatialFourierFactor i ξ * f z.1 ξ) z.2).re * φ z := by
  simpa only [Complex.reCLM_apply, smul_eq_mul, mul_comm] using
    integral_clm_fourierInv_spacetime_fderiv Complex.reCLM hI hf i hSlice hMoment hL hLi
      hφ hc hs

/-- Multiplying by all coordinate symbols in a word preserves joint measurability. -/
theorem measurable_spatialFourierWord {f : ℝ → Space → ℂ}
    (hf : Measurable (Function.uncurry f)) (w : List (Fin 3)) :
    Measurable (Function.uncurry (fun t ↦ spatialFourierWord w (f t))) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact ((continuous_spatialFourierFactor i).measurable.comp measurable_snd).mul ih

/-- Each adjacent pair of inverse Fourier word entries satisfies the weak spacetime
identity if both Fourier slice norms are locally integrable in time. -/
theorem integral_clm_fourierInv_word_spacetime_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (L : ℂ →L[ℝ] E)
    {f : ℝ → Space → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hf : Measurable (Function.uncurry f)) (w : List (Fin 3)) (i : Fin 3)
    (hw : ∀ᵐ t ∂volume.restrict I, Integrable (spatialFourierWord w (f t)))
    (hiw : ∀ᵐ t ∂volume.restrict I, Integrable (spatialFourierWord (i :: w) (f t)))
    (hL : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖spatialFourierWord w (f t) ξ‖) I volume)
    (hLi : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖spatialFourierWord (i :: w) (f t) ξ‖) I volume)
    {φ : ℝ × Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ I ×ˢ univ) :
    (∫ z : ℝ × Space, fderiv ℝ φ z (0, EuclideanSpace.basisFun (Fin 3) ℝ i) •
      L (𝓕⁻ (spatialFourierWord w (f z.1)) z.2)) =
      -∫ z : ℝ × Space, φ z • L (𝓕⁻ (spatialFourierWord (i :: w) (f z.1)) z.2) :=
  integral_clm_fourierInv_spacetime_fderiv L hI
    (measurable_spatialFourierWord hf w) i hw hiw hL hLi hφ hc hs

/-- Each adjacent pair of inverse Fourier word entries satisfies the weak spacetime
identity if both Fourier slice norms are locally integrable in time. -/
theorem integral_re_fourierInv_word_mul_spacetime_fderiv {f : ℝ → Space → ℂ} {I : Set ℝ}
    (hI : IsOpen I) (hf : Measurable (Function.uncurry f)) (w : List (Fin 3)) (i : Fin 3)
    (hw : ∀ᵐ t ∂volume.restrict I, Integrable (spatialFourierWord w (f t)))
    (hiw : ∀ᵐ t ∂volume.restrict I, Integrable (spatialFourierWord (i :: w) (f t)))
    (hL : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖spatialFourierWord w (f t) ξ‖) I volume)
    (hLi : LocallyIntegrableOn (fun t ↦ ∫ ξ, ‖spatialFourierWord (i :: w) (f t) ξ‖) I volume)
    {φ : ℝ × Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ I ×ˢ univ) :
    (∫ z : ℝ × Space, (𝓕⁻ (spatialFourierWord w (f z.1)) z.2).re *
      fderiv ℝ φ z (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) =
      -∫ z : ℝ × Space, (𝓕⁻ (spatialFourierWord (i :: w) (f z.1)) z.2).re * φ z :=
  integral_re_fourierInv_mul_spacetime_fderiv hI
    (measurable_spatialFourierWord hf w) i hw hiw hL hLi hφ hc hs

end NLW
