module

public import NLW.Scalar.WeightedSourceLocal
public import Mathlib.Analysis.Distribution.Sobolev

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Physical pairings for the weighted Fourier inverse

Spatial Plancherel identifies the output pairing. A negative-order source is decoded
as a spatial tempered distribution and evaluated on the conjugate test. Fubini then
identifies the joint Fourier integral with the time integral of this duality.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem fourierInv_conj_apply (f : Space → ℂ) (ξ : Space) :
    𝓕⁻ (fun x ↦ conj (f x)) ξ = conj (𝓕 f ξ) := by
  rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    simp only [smul_eq_mul, ← Complex.exp_conj, Complex.ofReal_neg, neg_mul,
      map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]

private theorem hasTemperateGrowth_bracket : Function.HasTemperateGrowth
    (fun ξ : Space ↦ japaneseBracket ξ) := by
  have heq (ξ : Space) : japaneseBracket ξ = (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [japaneseBracket, Real.sqrt_eq_rpow]
  simp_rw [heq]
  fun_prop

private theorem hasTemperateGrowth_complex_bracket : Function.HasTemperateGrowth
    (fun ξ : Space ↦ (japaneseBracket ξ : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal.comp hasTemperateGrowth_bracket

/-- Spatial inverse Fourier transform of the source with a given unweighted
`λ⁻¹` Fourier representative. -/
@[expose] noncomputable def physicalHnegOneSlice (G : L²) : 𝓢'(Space, ℂ) :=
  𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ
    (fun ξ : Space ↦ (japaneseBracket ξ : ℂ)) (G : 𝓢'(Space, ℂ)))

/-- The reconstructed spatial source lies in Mathlib's Sobolev space of order `-1`. -/
theorem memSobolev_physicalHnegOneSlice (G : L²) :
    TemperedDistribution.MemSobolev (-1) 2 (physicalHnegOneSlice G) := by
  apply TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mpr
  refine ⟨G, ?_⟩
  rw [physicalHnegOneSlice, FourierTransform.fourier_fourierInv_eq,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      hasTemperateGrowth_complex_bracket (by fun_prop)]
  have heq : (fun x : Space ↦ (japaneseBracket x : ℂ)) *
      (fun x ↦ (((1 + ‖x‖ ^ 2) ^ ((-1 : ℝ) / 2) : ℝ) : ℂ)) = 1 := by
    funext x
    simp only [Pi.mul_apply, Pi.one_apply, ← Complex.ofReal_mul]
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← japaneseBracket,
      mul_inv_cancel₀ (japaneseBracket_pos x).ne', Complex.ofReal_one]
  rw [heq]
  exact TemperedDistribution.smulLeftCLM_const 1 _ |>.trans (one_smul _ _)

/-- The negative-order inverse Fourier transform evaluated on a conjugated
Schwartz test recovers the raw Fourier pairing. -/
theorem physicalHnegOneSlice_apply {G : L²} {F : Space → ℂ}
    (hG : G =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ)⁻¹ • F ξ)
    (w : 𝓢(Space, ℂ)) (wbar : 𝓢(Space, ℂ)) (hbar : ∀ x, wbar x = conj (w x)) :
    physicalHnegOneSlice G wbar = ∫ ξ, F ξ * conj ((𝓕 w) ξ) := by
  rw [physicalHnegOneSlice, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hG] with ξ hξ
  have hconj : (𝓕⁻ wbar : 𝓢(Space, ℂ)) ξ = conj ((𝓕 w : 𝓢(Space, ℂ)) ξ) := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      show (wbar : Space → ℂ) = fun x ↦ conj (w x) from funext hbar]
    exact fourierInv_conj_apply _ _
  rw [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_complex_bracket, hξ, hconj]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
  calc
    ((japaneseBracket ξ : ℂ) * conj ((𝓕 w) ξ)) *
        ((japaneseBracket ξ : ℂ)⁻¹ * F ξ) =
      ((japaneseBracket ξ : ℂ) * (japaneseBracket ξ : ℂ)⁻¹) *
        (F ξ * conj ((𝓕 w) ξ)) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (japaneseBracket_pos ξ).ne'),
      one_mul]

/-- A spatial slice of a compactly supported smooth spacetime test is Schwartz. -/
@[expose] noncomputable def weightedPhysicalTestSlice (w : ST → ℂ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (a : ℝ) : 𝓢(Space, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x : Space ↦ w (a, x))
    ((hc.image continuous_snd).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx ↦ ⟨(a, x), subset_closure hx, rfl⟩)
        (hc.image continuous_snd).isClosed))
    (hw.comp (contDiff_const.prodMk contDiff_id))

/-- The spatial Schwartz test has the original pointwise values. -/
theorem weightedPhysicalTestSlice_apply {w : ST → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (a : ℝ) (x : Space) :
    weightedPhysicalTestSlice w hw hc a x = w (a, x) := rfl

/-- Complex conjugation preserves smoothness of the physical test. -/
theorem contDiff_weightedPhysicalTest_conj {w : ST → ℂ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun z ↦ conj (w z)) :=
  Complex.conjCLE.contDiff.comp hw

/-- Complex conjugation preserves compact support of the physical test. -/
theorem hasCompactSupport_weightedPhysicalTest_conj {w : ST → ℂ} (hc : HasCompactSupport w) :
    HasCompactSupport (fun z ↦ conj (w z)) :=
  hc.of_isClosed_subset isClosed_closure (tsupport_comp_subset (by simp) w)

/-- Physical evaluation of a time family of spatial sources on the conjugate
of a spacetime test. -/
@[expose] noncomputable def physicalHnegOneTest (G : ℝ → L²) {w : ST → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (a : ℝ) : ℂ :=
  physicalHnegOneSlice (G a)
    (weightedPhysicalTestSlice _ (contDiff_weightedPhysicalTest_conj hw)
      (hasCompactSupport_weightedPhysicalTest_conj hc) a)

private theorem spatial_plancherel_pair
    {u U : Space → ℂ} {v : L²} (hu : v =ᵐ[volume] u)
    (hU : (𝓕 v : L²) =ᵐ[volume] U) (p : 𝓢(Space, ℂ)) :
    (∫ x, u x * conj (p x)) = ∫ ξ, U ξ * conj ((𝓕 p) ξ) := by
  calc
    (∫ x, u x * conj (p x)) = inner ℂ (p.toLp 2) v := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu, p.coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0) volume]
        with x hux hpx
      rw [RCLike.inner_apply, hux, hpx]
    _ = inner ℂ (𝓕 (p.toLp 2) : L²) (𝓕 v : L²) := (Lp.inner_fourier_eq _ _).symm
    _ = _ := by
      rw [SchwartzMap.toLp_fourier_eq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hU, (𝓕 p).coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0) volume]
        with ξ hUξ hpξ
      rw [RCLike.inner_apply, hUξ, hpξ]

/-- Spatial Plancherel integrated over time identifies the joint Fourier pairing with
the physical integral. The slice hypotheses identify the Fourier representatives. -/
theorem integral_physical_eq_fourier_of_slice {μ : Measure ℝ} [SFinite μ]
    {u U p : ST → ℂ} {v : ℝ → L²}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hu : ∀ᵐ a ∂μ, v a =ᵐ[volume] fun x ↦ u (a, x))
    (hU : ∀ᵐ a ∂μ, (𝓕 (v a) : L²) =ᵐ[volume] fun ξ ↦ U (a, ξ))
    (hi : Integrable (fun z ↦ u z * conj (p z)) (μ.prod volume))
    (hI : Integrable (fun z ↦ U z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2)) (μ.prod volume)) :
    (∫ z, u z * conj (p z) ∂μ.prod volume) =
      ∫ z, U z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2) ∂μ.prod volume := by
  rw [integral_prod _ hi, integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [hu, hU] with a hua hUa
  exact spatial_plancherel_pair hua hUa (weightedPhysicalTestSlice p hp hpc a)

/-- Fubini expresses the raw source pairing as time-integrated physical
distributional duality. -/
theorem integral_fourier_eq_physicalHnegOneTest {μ : Measure ℝ} [SFinite μ]
    {F w : ST → ℂ} {G : ℝ → L²}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hG : ∀ᵐ a ∂μ, G a =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (a, ξ))
    (hI : Integrable (fun z ↦ F z * conj (𝓕 (fun x ↦ w (z.1, x)) z.2)) (μ.prod volume)) :
    Integrable (physicalHnegOneTest G hw hc) μ ∧
    (∫ z, F z * conj (𝓕 (fun x ↦ w (z.1, x)) z.2) ∂μ.prod volume) =
      ∫ a, physicalHnegOneTest G hw hc a ∂μ := by
  have he : (physicalHnegOneTest G hw hc) =ᵐ[μ]
      fun a ↦ ∫ ξ, F (a, ξ) * conj (𝓕 (fun x ↦ w (a, x)) ξ) := by
    filter_upwards [hG] with a ha
    exact physicalHnegOneSlice_apply ha (weightedPhysicalTestSlice w hw hc a)
      (weightedPhysicalTestSlice _ (contDiff_weightedPhysicalTest_conj hw)
        (hasCompactSupport_weightedPhysicalTest_conj hc) a) (fun _ ↦ rfl)
  refine ⟨hI.integral_prod_left.congr he.symm, ?_⟩
  exact (integral_prod _ hI).trans (integral_congr_ae he.symm)

private theorem integrable_physical_test_of_local {t : ℝ} {u p : ST → ℂ}
    (hu : ∀ b : ℝ, MemLp u 2 ((volume.restrict (Ioc t b)).prod volume))
    (hp : Continuous p) (hc : HasCompactSupport p) :
    Integrable (fun z ↦ u z * conj (p z)) (sourceTailMeasure t) := by
  obtain ⟨b, hb⟩ := (hc.image continuous_fst).bddAbove
  let S : Set ST := Iic b ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Iic.prod MeasurableSet.univ
  have hm : (sourceTailMeasure t).restrict S =
      (volume.restrict (Ioc t b)).prod (volume : Measure Space) := by
    rw [sourceTailMeasure, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  have hle : (sourceTailMeasure t).restrict S ≤ (volume : Measure ST) := by
    rw [hm]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hconj : MemLp (fun z ↦ conj (p z)) 2 ((sourceTailMeasure t).restrict S) :=
    ((Complex.conjCLE.continuous.comp hp).memLp_of_hasCompactSupport
      (μ := (volume : Measure ST)) (hasCompactSupport_weightedPhysicalTest_conj hc)).mono_measure hle
  have hInt := (hm.symm ▸ hu b : MemLp u 2 ((sourceTailMeasure t).restrict S)).integrable_mul hconj
  refine ((integrable_indicator_iff hS).mpr hInt).congr (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ S
  · exact indicator_of_mem hz _
  · have hzp : p z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h ↦ hz ⟨hb ⟨z, h, rfl⟩, mem_univ _⟩)
    simp only [indicator_of_notMem hz, hzp, map_zero, mul_zero]

private theorem ae_memLp_spatial_slice_of_local {t : ℝ} {Q : ST → ℂ}
    (hQ : ∀ b : ℝ, MemLp Q 2 ((volume.restrict (Ioc t b)).prod volume)) :
    ∀ᵐ a ∂volume.restrict (Ioi t), MemLp (fun x ↦ Q (a, x)) 2 volume := by
  rw [← iUnion_Ioc_eq_Ioi_self_iff.mpr (fun x _ ↦ exists_nat_ge x)]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro n
  have h := hQ n
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  filter_upwards [h.aestronglyMeasurable.prodMk_left,
    (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1] with a hm hia
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hia

/-- The local spacetime L² bounds on the unweighted `λ⁻¹` profile yield spatial
L² representatives at almost every time of the open tail. -/
theorem exists_physicalHnegOne_representatives {t : ℝ} {F : ST → ℂ}
    (hF : ∀ b : ℝ, MemLp (sourceHnegOneProfile F) 2
      ((volume.restrict (Ioc t b)).prod volume)) :
    ∃ G : ℝ → L², ∀ᵐ a ∂volume.restrict (Ioi t),
      G a =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (a, ξ) := by
  classical
  refine ⟨fun a ↦ if h : MemLp (fun ξ ↦ sourceHnegOneProfile F (a, ξ)) 2 volume then
    h.toLp _ else 0, ?_⟩
  filter_upwards [ae_memLp_spatial_slice_of_local hF] with a ha
  rw [dite_eq_left ha]
  exact ha.coeFn_toLp

/-- The real Fourier identity supplied by the weighted inverse is the physical weak
equation for the adjoint image `p` and the test `w`. The decoded output `u` is
locally in spacetime L² and `G` represents the unweighted negative-order source. -/
theorem weightedFourier_physical_weak_eq {t : ℝ} {u U F p w : ST → ℂ}
    {v G : ℝ → L²}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hu : ∀ b : ℝ, MemLp u 2 ((volume.restrict (Ioc t b)).prod volume))
    (hv : ∀ᵐ a ∂volume.restrict (Ioi t), v a =ᵐ[volume] fun x ↦ u (a, x))
    (hU : ∀ᵐ a ∂volume.restrict (Ioi t),
      (𝓕 (v a) : L²) =ᵐ[volume] fun ξ ↦ U (a, ξ))
    (hG : ∀ᵐ a ∂volume.restrict (Ioi t),
      G a =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (a, ξ)) :
    let lhs := fun z : ST ↦ U z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2)
    let rhs := fun z : ST ↦ F z * conj (𝓕 (fun x ↦ w (z.1, x)) z.2)
    Integrable lhs (sourceTailMeasure t) → Integrable rhs (sourceTailMeasure t) →
    (∫ z, (lhs z).re ∂sourceTailMeasure t) = (∫ z, (rhs z).re ∂sourceTailMeasure t) →
    Integrable (fun z ↦ u z * conj (p z)) (sourceTailMeasure t) ∧
    Integrable (physicalHnegOneTest G hw hwc) (volume.restrict (Ioi t)) ∧
      (∫ z, (u z * conj (p z)).re ∂sourceTailMeasure t) =
        ∫ a, (physicalHnegOneTest G hw hwc a).re ∂volume.restrict (Ioi t) := by
  intro lhs rhs hleft hright hEq
  have hi := integrable_physical_test_of_local hu hp.continuous hpc
  have he := integral_physical_eq_fourier_of_slice hp hpc hv hU hi hleft
  obtain ⟨hdual, hde⟩ := integral_fourier_eq_physicalHnegOneTest hw hwc hG hright
  refine ⟨hi, hdual, ?_⟩
  have hleft' := (integral_re hi).trans ((congrArg RCLike.re he).trans (integral_re hleft).symm)
  have hright' := (integral_re hright).trans ((congrArg RCLike.re hde).trans (integral_re hdual).symm)
  simpa only [RCLike.re_eq_complex_re] using hleft'.trans (hEq.trans hright')

/-- With a locally square-integrable source, the two Fourier pairing integrals
are exactly the two ordinary physical pairing integrals. -/
theorem weightedFourier_physical_integrals_of_source_memLp
    {t : ℝ} {u f U F p w : ST → ℂ} {v g : ℝ → L²}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hu : ∀ b : ℝ, MemLp u 2 ((volume.restrict (Ioc t b)).prod volume))
    (hf : ∀ b : ℝ, MemLp f 2 ((volume.restrict (Ioc t b)).prod volume))
    (hv : ∀ᵐ a ∂volume.restrict (Ioi t), v a =ᵐ[volume] fun x ↦ u (a, x))
    (hg : ∀ᵐ a ∂volume.restrict (Ioi t), g a =ᵐ[volume] fun x ↦ f (a, x))
    (hU : ∀ᵐ a ∂volume.restrict (Ioi t),
      (𝓕 (v a) : L²) =ᵐ[volume] fun ξ ↦ U (a, ξ))
    (hF : ∀ᵐ a ∂volume.restrict (Ioi t),
      (𝓕 (g a) : L²) =ᵐ[volume] fun ξ ↦ F (a, ξ)) :
    let lhs := fun z : ST ↦ U z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2)
    let rhs := fun z : ST ↦ F z * conj (𝓕 (fun x ↦ w (z.1, x)) z.2)
    Integrable lhs (sourceTailMeasure t) → Integrable rhs (sourceTailMeasure t) →
    Integrable (fun z ↦ u z * conj (p z)) (sourceTailMeasure t) ∧
    Integrable (fun z ↦ f z * conj (w z)) (sourceTailMeasure t) ∧
    (∫ z, u z * conj (p z) ∂sourceTailMeasure t) =
      (∫ z, lhs z ∂sourceTailMeasure t) ∧
    (∫ z, f z * conj (w z) ∂sourceTailMeasure t) =
      ∫ z, rhs z ∂sourceTailMeasure t := by
  intro lhs rhs hleft hright
  have hi := integrable_physical_test_of_local hu hp.continuous hpc
  have hfi := integrable_physical_test_of_local hf hw.continuous hwc
  exact ⟨hi, hfi, integral_physical_eq_fourier_of_slice hp hpc hv hU hi hleft,
    integral_physical_eq_fourier_of_slice hw hwc hg hF hfi hright⟩

/-- The spatial dilation that converts Mathlib's Fourier transform to the unitary angular-frequency
convention used in the paper. -/
@[expose] noncomputable def angularFourierDilation (f : Space → ℂ) (x : Space) : ℂ :=
  Real.sqrt ((2 * Real.pi) ^ 3) • f ((2 * Real.pi) • x)

/-- Mathlib's Fourier transform of the dilation has the paper's kernel and exact unitary
normalization. -/
theorem fourier_angularFourierDilation (f : Space → ℂ) (ξ : Space) :
    𝓕 (angularFourierDilation f) ξ =
      (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ •
        ∫ y : Space, Complex.exp ((↑(-⟪y, ξ⟫) : ℂ) * Complex.I) • f y := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := mul_pos (by norm_num) Real.pi_pos
  let k : Space → ℂ := fun y ↦ Complex.exp ((↑(-⟪y, ξ⟫) : ℂ) * Complex.I) • f y
  change 𝓕 (angularFourierDilation f) ξ = (Real.sqrt (c ^ 3))⁻¹ • ∫ y, k y
  calc
    𝓕 (angularFourierDilation f) ξ =
        Real.sqrt (c ^ 3) • ∫ x : Space, k (c • x) := by
      rw [Real.fourier_eq', ← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        simp only [angularFourierDilation, k, real_inner_smul_left, c]
        rw [smul_comm]
        ring_nf
    _ = _ := by
      have hroot := (Real.sqrt_pos.2 (pow_pos hc 3)).ne'
      have hsq : Real.sqrt (c ^ 3) * Real.sqrt (c ^ 3) = c ^ 3 := by
        rw [← pow_two, Real.sq_sqrt (pow_nonneg hc.le 3)]
      have hmul : Real.sqrt (c ^ 3) * (c ^ 3)⁻¹ = (Real.sqrt (c ^ 3))⁻¹ := calc
        _ = Real.sqrt (c ^ 3) * (Real.sqrt (c ^ 3) * Real.sqrt (c ^ 3))⁻¹ := by rw [hsq]
        _ = _ := by rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hroot, one_mul]
      rw [Measure.integral_comp_smul_of_nonneg volume k c (hR := hc.le),
        finrank_euclideanSpace_fin, smul_smul, hmul]

private theorem integral_angularFourierDilation_pair (u p : Space → ℂ) :
    (∫ x, angularFourierDilation u x * conj (angularFourierDilation p x)) =
      ∫ x, u x * conj (p x) := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := mul_pos (by norm_num) Real.pi_pos
  let q : Space → ℂ := fun x ↦ u x * conj (p x)
  calc
    (∫ x, angularFourierDilation u x * conj (angularFourierDilation p x)) =
        ∫ x : Space, c ^ 3 • q (c • x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        change (Real.sqrt (c ^ 3) • u (c • x)) * conj (Real.sqrt (c ^ 3) • p (c • x)) =
          c ^ 3 • (u (c • x) * conj (p (c • x)))
        simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
        have hsq : Real.sqrt (c ^ 3) * Real.sqrt (c ^ 3) = c ^ 3 := by
          rw [← pow_two, Real.sq_sqrt (pow_nonneg hc.le 3)]
        calc
          _ = ((Real.sqrt (c ^ 3) : ℂ) * (Real.sqrt (c ^ 3) : ℂ)) *
              (u (c • x) * conj (p (c • x))) := by ac_rfl
          _ = _ := by rw [← Complex.ofReal_mul, hsq]
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume q c (hR := hc.le),
        finrank_euclideanSpace_fin, smul_inv_smul₀ (pow_ne_zero _ hc.ne')]

/-- Apply the angular Fourier normalization on spatial slices, leaving time unchanged. -/
@[expose] noncomputable def angularSpacetimeDilation (w : ST → ℂ) (z : ST) : ℂ :=
  angularFourierDilation (fun x ↦ w (z.1, x)) z.2

/-- Spatial dilation in the angular convention preserves smoothness. -/
theorem contDiff_angularSpacetimeDilation {w : ST → ℂ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (angularSpacetimeDilation w) := by
  unfold angularSpacetimeDilation angularFourierDilation
  fun_prop

/-- Spatial dilation in the angular convention preserves compact support. -/
theorem hasCompactSupport_angularSpacetimeDilation {w : ST → ℂ} (hc : HasCompactSupport w) :
    HasCompactSupport (angularSpacetimeDilation w) := by
  let e : ST ≃ₜ ST :=
    (Homeomorph.refl ℝ).prodCongr
      (Homeomorph.smulOfNeZero (2 * Real.pi) (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  change HasCompactSupport (fun z ↦ Real.sqrt ((2 * Real.pi) ^ 3) • (w ∘ e) z)
  exact (hc.comp_homeomorph e).smul_left
    (f := fun _ : ST ↦ Real.sqrt ((2 * Real.pi) ^ 3))

/-- Plancherel on spatial slices and Fubini in time, in the paper's unitary angular-frequency
convention. The representatives of the transformed physical slices use the unitary spatial dilation
before Mathlib's transform. -/
theorem integral_physical_eq_angular_fourier_of_slice {μ : Measure ℝ} [SFinite μ]
    {u U p : ST → ℂ} {v : ℝ → L²}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hu : ∀ᵐ a ∂μ, v a =ᵐ[volume] angularFourierDilation (fun x ↦ u (a, x)))
    (hU : ∀ᵐ a ∂μ, (𝓕 (v a) : L²) =ᵐ[volume] fun ξ ↦ U (a, ξ))
    (hi : Integrable (fun z ↦ u z * conj (p z)) (μ.prod volume))
    (hI : Integrable (fun z ↦ U z *
      conj (𝓕 (angularFourierDilation (fun x ↦ p (z.1, x))) z.2)) (μ.prod volume)) :
    (∫ z, u z * conj (p z) ∂μ.prod volume) =
      ∫ z, U z * conj (𝓕 (angularFourierDilation (fun x ↦ p (z.1, x))) z.2)
        ∂μ.prod volume := by
  rw [integral_prod _ hi, integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [hu, hU] with a hua hUa
  exact (integral_angularFourierDilation_pair (fun x ↦ u (a, x)) (fun x ↦ p (a, x))).symm.trans
    (spatial_plancherel_pair hua hUa (weightedPhysicalTestSlice (angularSpacetimeDilation p)
      (contDiff_angularSpacetimeDilation hp) (hasCompactSupport_angularSpacetimeDilation hpc) a))

/-- The unitary spatial dilation acts continuously and complex linearly on Schwartz tests. -/
@[expose] noncomputable def angularSchwartzDilation :
    𝓢(Space, ℂ) →L[ℂ] 𝓢(Space, ℂ) :=
  (Real.sqrt ((2 * Real.pi) ^ 3) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.smulOfNeZero ℝ Space (2 * Real.pi)
        (mul_ne_zero (by norm_num) Real.pi_ne_zero)).toContinuousLinearEquiv

/-- The Schwartz dilation is the same pointwise operation as the function dilation. -/
theorem angularSchwartzDilation_apply (w : 𝓢(Space, ℂ)) (x : Space) :
    angularSchwartzDilation w x = angularFourierDilation w x := by
  change ((Real.sqrt ((2 * Real.pi) ^ 3) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.smulOfNeZero ℝ Space (2 * Real.pi)
        (mul_ne_zero (by norm_num) Real.pi_ne_zero)).toContinuousLinearEquiv w) x = _
  rw [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rfl

/-- The spatial source distribution obtained from the unweighted `λ⁻¹` representative
in the angular Fourier convention. -/
@[expose] noncomputable def angularPhysicalHnegOneSlice (G : L²) : 𝓢'(Space, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ angularSchwartzDilation (physicalHnegOneSlice G)

/-- Physical angular-coordinate source evaluation on the conjugate test. -/
@[expose] noncomputable def angularPhysicalHnegOneTest (G : ℝ → L²)
    {w : ST → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (a : ℝ) : ℂ :=
  angularPhysicalHnegOneSlice (G a)
    (weightedPhysicalTestSlice _ (contDiff_weightedPhysicalTest_conj hw)
      (hasCompactSupport_weightedPhysicalTest_conj hc) a)

private theorem angularPhysicalHnegOneTest_eq (G : ℝ → L²)
    {w : ST → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    angularPhysicalHnegOneTest G hw hc =
      physicalHnegOneTest G (contDiff_angularSpacetimeDilation hw)
        (hasCompactSupport_angularSpacetimeDilation hc) := by
  funext a
  unfold angularPhysicalHnegOneTest angularPhysicalHnegOneSlice physicalHnegOneTest
  rw [PointwiseConvergenceCLM.precomp_apply]
  apply congrArg (physicalHnegOneSlice (G a))
  ext x
  calc
    _ = angularFourierDilation (fun y ↦ conj (w (a, y))) x :=
      angularSchwartzDilation_apply _ _
    _ = _ := by
      simp only [angularSpacetimeDilation, angularFourierDilation,
        weightedPhysicalTestSlice_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- Fubini identifies the angular Fourier source integral with time-integrated
evaluation of the physical source distribution. -/
theorem integral_angular_fourier_eq_physicalHnegOneTest {μ : Measure ℝ} [SFinite μ]
    {F w : ST → ℂ} {G : ℝ → L²}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hG : ∀ᵐ a ∂μ, G a =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (a, ξ))
    (hI : Integrable (fun z ↦ F z *
      conj (𝓕 (angularFourierDilation (fun x ↦ w (z.1, x))) z.2)) (μ.prod volume)) :
    Integrable (angularPhysicalHnegOneTest G hw hc) μ ∧
    (∫ z, F z * conj (𝓕 (angularFourierDilation (fun x ↦ w (z.1, x))) z.2)
        ∂μ.prod volume) = ∫ a, angularPhysicalHnegOneTest G hw hc a ∂μ := by
  rw [angularPhysicalHnegOneTest_eq G hw hc]
  exact integral_fourier_eq_physicalHnegOneTest
    (contDiff_angularSpacetimeDilation hw) (hasCompactSupport_angularSpacetimeDilation hc) hG hI

/-- The real weighted Fourier identity for the unitary angular-frequency convention
is the physical distributional equation on the open time tail. -/
theorem weightedFourier_angular_physical_weak_eq {t : ℝ} {u U F p w : ST → ℂ}
    {v G : ℝ → L²}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hu : ∀ b : ℝ, MemLp u 2 ((volume.restrict (Ioc t b)).prod volume))
    (hv : ∀ᵐ a ∂volume.restrict (Ioi t),
      v a =ᵐ[volume] angularFourierDilation (fun x ↦ u (a, x)))
    (hU : ∀ᵐ a ∂volume.restrict (Ioi t), (𝓕 (v a) : L²) =ᵐ[volume] fun ξ ↦ U (a, ξ))
    (hG : ∀ᵐ a ∂volume.restrict (Ioi t),
      G a =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (a, ξ)) :
    let lhs := fun z : ST ↦ U z * conj (𝓕 (angularFourierDilation (fun x ↦ p (z.1, x))) z.2)
    let rhs := fun z : ST ↦ F z * conj (𝓕 (angularFourierDilation (fun x ↦ w (z.1, x))) z.2)
    Integrable lhs (sourceTailMeasure t) → Integrable rhs (sourceTailMeasure t) →
    (∫ z, (lhs z).re ∂sourceTailMeasure t) = (∫ z, (rhs z).re ∂sourceTailMeasure t) →
    Integrable (fun z ↦ u z * conj (p z)) (sourceTailMeasure t) ∧
    Integrable (angularPhysicalHnegOneTest G hw hwc) (volume.restrict (Ioi t)) ∧
      (∫ z, (u z * conj (p z)).re ∂sourceTailMeasure t) =
        ∫ a, (angularPhysicalHnegOneTest G hw hwc a).re ∂volume.restrict (Ioi t) := by
  intro lhs rhs hleft hright hEq
  have hi := integrable_physical_test_of_local hu hp.continuous hpc
  have he := integral_physical_eq_angular_fourier_of_slice hp hpc hv hU hi hleft
  obtain ⟨hdual, hde⟩ := integral_angular_fourier_eq_physicalHnegOneTest hw hwc hG hright
  have hleft' := (integral_re hi).trans ((congrArg RCLike.re he).trans (integral_re hleft).symm)
  have hright' := (integral_re hright).trans ((congrArg RCLike.re hde).trans (integral_re hdual).symm)
  refine ⟨hi, hdual, ?_⟩
  simpa only [RCLike.re_eq_complex_re] using hleft'.trans (hEq.trans hright')

/-- When the angular Fourier source is locally square integrable in physical space,
both complex pairing integrals in the Fourier identity have ordinary physical integrals. -/
theorem weightedFourier_angular_physical_integrals_of_source_memLp
    {t : ℝ} {u f U F p w : ST → ℂ} {v g : ℝ → L²}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hu : ∀ b : ℝ, MemLp u 2 ((volume.restrict (Ioc t b)).prod volume))
    (hf : ∀ b : ℝ, MemLp f 2 ((volume.restrict (Ioc t b)).prod volume))
    (hv : ∀ᵐ a ∂volume.restrict (Ioi t),
      v a =ᵐ[volume] angularFourierDilation (fun x ↦ u (a, x)))
    (hg : ∀ᵐ a ∂volume.restrict (Ioi t),
      g a =ᵐ[volume] angularFourierDilation (fun x ↦ f (a, x)))
    (hU : ∀ᵐ a ∂volume.restrict (Ioi t), (𝓕 (v a) : L²) =ᵐ[volume] fun ξ ↦ U (a, ξ))
    (hF : ∀ᵐ a ∂volume.restrict (Ioi t), (𝓕 (g a) : L²) =ᵐ[volume] fun ξ ↦ F (a, ξ)) :
    let lhs := fun z : ST ↦ U z * conj (𝓕 (angularFourierDilation (fun x ↦ p (z.1, x))) z.2)
    let rhs := fun z : ST ↦ F z * conj (𝓕 (angularFourierDilation (fun x ↦ w (z.1, x))) z.2)
    Integrable lhs (sourceTailMeasure t) → Integrable rhs (sourceTailMeasure t) →
    Integrable (fun z ↦ u z * conj (p z)) (sourceTailMeasure t) ∧
    Integrable (fun z ↦ f z * conj (w z)) (sourceTailMeasure t) ∧
    (∫ z, u z * conj (p z) ∂sourceTailMeasure t) =
      (∫ z, lhs z ∂sourceTailMeasure t) ∧
    (∫ z, f z * conj (w z) ∂sourceTailMeasure t) =
      ∫ z, rhs z ∂sourceTailMeasure t := by
  intro lhs rhs hleft hright
  have hi := integrable_physical_test_of_local hu hp.continuous hpc
  have hfi := integrable_physical_test_of_local hf hw.continuous hwc
  exact ⟨hi, hfi, integral_physical_eq_angular_fourier_of_slice hp hpc hv hU hi hleft,
    integral_physical_eq_angular_fourier_of_slice hw hwc hg hF hfi hright⟩

end NLW
