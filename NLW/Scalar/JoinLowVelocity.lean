module

public import NLW.Scalar.JoinLowField
public import NLW.Scalar.JoinWeakSpatial
public import NLW.Scalar.WeightedFourierPhysical

/-! # Distributional velocity of the localized low join

The kernel cutoff is `ρ`. The time-independent spatial multiplication after
the join uses `ψ`. A temporal cutoff is used only to construct compact tests
for the existing weak convolution calculus.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Convolution FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem time_support_subset_of_zero {T : Set ℝ} (hT : IsClosed T)
    {f : ST → ℂ} (hz : ∀ a ∉ T, ∀ x, f (a, x) = 0) :
    Prod.fst '' tsupport f ⊆ T := by
  rintro a ⟨z, hz', rfl⟩
  exact closure_minimal (fun z h => by
    by_contra h'
    exact h (hz z.1 h' z.2)) (hT.preimage continuous_fst) hz'

private theorem test_eq_zero_off_time {T : Set ℝ} {f : Tests}
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    {a : ℝ} (ha : a ∉ T) (x : Space) : f.val (a, x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun hz => ha (hf ⟨(a, x), hz, rfl⟩)

private theorem time_support_convolveTest (k : CompactTimeKernel Space)
    {T : Set ℝ} (hT : IsClosed T) {f : Tests}
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) :
    Prod.fst '' tsupport (k.convolveTest volume f : ST → ℂ) ⊆ T := by
  apply time_support_subset_of_zero hT
  intro a ha x
  simp only [CompactTimeKernel.convolveTest_apply, CompactTimeKernel.convolve,
    test_eq_zero_off_time hf ha, mul_zero, integral_zero]

private theorem time_support_spatial_mul (ψ : 𝓢(Space, ℂ)) {T : Set ℝ} (hT : IsClosed T)
    {f : Tests} (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) :
    Prod.fst '' tsupport (joinTestMul (ψ.smooth'.comp contDiff_snd) f : ST → ℂ) ⊆ T := by
  apply time_support_subset_of_zero hT
  intro a ha x
  change ψ x * f.val (a, x) = 0
  rw [test_eq_zero_off_time hf ha, mul_zero]

private theorem spacetimeTestDt_spatial_mul (ψ : 𝓢(Space, ℂ)) (f : Tests) :
    let M := joinTestMul (ψ.smooth'.comp contDiff_snd)
    spacetimeTestDt (M f) = M (spacetimeTestDt f) := by
  intro M
  apply Subtype.ext
  funext z
  rcases z with ⟨a, x⟩
  change spacetimeDt (fun z : ST => ψ z.2 * f.val z) (a, x) =
    ψ x * spacetimeDt f.val (a, x)
  have hf := f.property.1.differentiable (by simp)
  have hmul : Differentiable ℝ (fun z : ST => ψ z.2 * f.val z) := ((ψ.smooth'.comp contDiff_snd).mul f.property.1).differentiable (by simp)
  rw [spacetimeDt_eq_deriv hmul, spacetimeDt_eq_deriv hf]
  exact ((hf.comp (differentiable_id.prodMk (differentiable_const x)) a).hasDerivAt.const_mul
    (ψ x)).deriv

private theorem fourierInv_convolveTest_slice (k : CompactTimeKernel Space)
    (f : Tests) (a : ℝ) (ξ : Space) :
    (𝓕⁻ (joinSpatialTestSlice (k.convolveTest volume f) a) : 𝓢(Space, ℂ)) ξ =
      𝓕 (fun x => k.toFun (a, x)) (-ξ) *
        (𝓕⁻ (joinSpatialTestSlice f a) : 𝓢(Space, ℂ)) ξ := by
  have hk : Integrable (fun x => k.toFun (a, x)) := by
    obtain ⟨K, hK, hz⟩ := k.compact_support {a} isCompact_singleton
    exact (k.contDiff.continuous.comp (continuous_const (y := a).prodMk continuous_id)).integrable_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx => by
          by_contra hn
          exact hx (hz a (mem_singleton a) x hn)) hK.isClosed))
  have he : (joinSpatialTestSlice (k.convolveTest volume f) a : Space → ℂ) =
      (fun x => k.toFun (a, x)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (joinSpatialTestSlice f a) := by
    funext x
    rw [convolution_def]
    rfl
  rw [SchwartzMap.fourierInv_coe, he, Real.fourierInv_eq_fourier_neg,
    Real.fourier_mul_convolution_eq hk (joinSpatialTestSlice f a).integrable,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]


private theorem fourierInv_reflectSpace_convolveTest_slice (k : CompactTimeKernel Space)
    (f : Tests) (a : ℝ) (ξ : Space) :
    (𝓕⁻ (joinSpatialTestSlice (k.reflectSpace.convolveTest volume f) a) : 𝓢(Space, ℂ)) ξ =
      𝓕 (fun x => k.toFun (a, x)) ξ *
        (𝓕⁻ (joinSpatialTestSlice f a) : 𝓢(Space, ℂ)) ξ := by
  rw [fourierInv_convolveTest_slice, ← Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_comp_neg]
  simp only [CompactTimeKernel.reflectSpace, neg_neg]

private theorem reflectSpace_dt_toFun (k : CompactTimeKernel Space) :
    k.reflectSpace.dt.toFun = k.dt.reflectSpace.toFun := by
  funext z
  rcases z with ⟨a, x⟩
  change spacetimeDt k.reflectSpace.toFun (a, x) = spacetimeDt k.toFun (a, -x)
  rw [spacetimeDt_eq_deriv (k.reflectSpace.contDiff.differentiable (by simp)),
    spacetimeDt_eq_deriv (k.contDiff.differentiable (by simp))]
  rfl

private theorem reflectSpace_dt_convolveTest (k : CompactTimeKernel Space) (f : Tests) :
    k.reflectSpace.dt.convolveTest volume f = k.dt.reflectSpace.convolveTest volume f := by
  apply Subtype.ext
  funext z
  simp only [CompactTimeKernel.convolveTest_apply, CompactTimeKernel.convolve,
    reflectSpace_dt_toFun]

/-- Bilinear Fourier pairing with a multiplier on the field and a compact
physical test. The inverse transform acts on the test because the pairing
is bilinear. -/
@[expose] noncomputable def joinLowFourierTestPair (m : ST → ℂ) (U : ℝ → L²)
    (f : Tests) (a : ℝ) : ℂ :=
  ∫ ξ : Space, (m (a, ξ) * U a ξ) * (𝓕⁻ (joinSpatialTestSlice f a) : 𝓢(Space, ℂ)) ξ

private theorem inverse_l2_test_apply (U : ℝ → L²) (f : Tests) (a : ℝ) :
    (𝓕⁻ (U a : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f a) =
      joinLowFourierTestPair (fun _ => 1) U f a := by
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    joinLowFourierTestPair]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by dsimp only; rw [one_mul, smul_eq_mul, mul_comm]

private theorem hneg_one_test_apply (G : ℝ → L²) (f : Tests) (a : ℝ) :
    physicalHnegOneSlice (G a) (joinSpatialTestSlice f a) =
      joinLowFourierTestPair (fun z => (japaneseBracket z.2 : ℂ)) G f a := by
  have hreal : Function.HasTemperateGrowth (fun x : Space => japaneseBracket x) := by
    simp_rw [japaneseBracket, Real.sqrt_eq_rpow]
    fun_prop
  rw [physicalHnegOneSlice, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    joinLowFourierTestPair]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    dsimp only
    have hcomplex : Function.HasTemperateGrowth (fun x : Space => (japaneseBracket x : ℂ)) :=
      Complex.hasTemperateGrowth_ofReal.comp hreal
    rw [SchwartzMap.smulLeftCLM_apply_apply hcomplex,
      smul_eq_mul, smul_eq_mul]
    ac_rfl

private theorem fourier_test_pair_of_slice {m n : ST → ℂ} (U : ℝ → L²)
    {f g : Tests} {a : ℝ}
    (h : ∀ ξ : Space, (𝓕⁻ (joinSpatialTestSlice g a) : 𝓢(Space, ℂ)) ξ =
      n (a, ξ) * (𝓕⁻ (joinSpatialTestSlice f a) : 𝓢(Space, ℂ)) ξ) :
    joinLowFourierTestPair m U g a =
      joinLowFourierTestPair (fun z => n z * m z) U f a := by
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by dsimp only; rw [h]; ac_rfl

private theorem fourierInv_spatialTestSlice_zero {T : Set ℝ} {f : Tests}
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    {a : ℝ} (ha : a ∉ T) (ξ : Space) :
    (𝓕⁻ (joinSpatialTestSlice f a) : 𝓢(Space, ℂ)) ξ = 0 := by
  have h : joinSpatialTestSlice f a = 0 := by
    ext x
    exact test_eq_zero_off_time hf ha x
  rw [h, FourierTransform.fourierInv_zero]
  rfl

/-- The weak velocity of `ψ Pₛ w` is `ψ (Pₛ g' + (∂ₐ Pₛ) w)` on the
logarithmic tail. The input `W` is the Fourier representative of the field;
`G` is the Fourier representative of its weak velocity after division by
the Japanese bracket.
The conclusion tests the actual low multiplier and its first jet against
arbitrary compact spacetime tests, and includes integrability of the three
pairings. The final spatial cutoff is transposed onto the test. -/
theorem joinLowVelocity_weak_test_identity {h δ : ℝ} (hh : 0 < h)
    (ρ ψ : 𝓢(Space, ℂ)) (hρ : HasCompactSupport (ρ : Space → ℂ))
    {I : Set ℝ}
    (hlate : ∀ a ∈ I, 1 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (W G : ℝ → L²)
    (hW : ∀ f : Tests, Prod.fst '' tsupport (f : ST → ℂ) ⊆ I →
      Integrable (fun a => (𝓕⁻ (W a : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f a))
        (volume.restrict I))
    (hG : ∀ f : Tests, Prod.fst '' tsupport (f : ST → ℂ) ⊆ I →
      Integrable (fun a => physicalHnegOneSlice (G a) (joinSpatialTestSlice f a))
        (volume.restrict I))
    (hweak : ∀ f : Tests, Prod.fst '' tsupport (f : ST → ℂ) ⊆ I →
      (∫ a in I, (𝓕⁻ (W a : 𝓢'(Space, ℂ)))
        (joinSpatialTestSlice (spacetimeTestDt f) a)) =
      -(∫ a in I, physicalHnegOneSlice (G a) (joinSpatialTestSlice f a)))
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ I) :
    let M := joinTestMul (ψ.smooth'.comp contDiff_snd)
    let L := joinLowFourierTestPair (joinLowSymbol ρ h δ) W (M (spacetimeTestDt f))
    let V := joinLowFourierTestPair
      (fun z => joinLowSymbol ρ h δ z * (japaneseBracket z.2 : ℂ)) G (M f)
    let J := joinLowFourierTestPair (joinLowSymbolDt ρ h δ) W (M f)
    Integrable L (volume.restrict I) ∧ Integrable V (volume.restrict I) ∧
      Integrable J (volume.restrict I) ∧ (∫ a in I, L a) = -(∫ a in I, V a + J a) := by
  intro M L V J
  let T := Prod.fst '' tsupport (f : ST → ℂ)
  have hT : IsCompact T := f.property.2.image continuous_fst
  have hTI : T ⊆ I := hf
  have hTA : T ⊆ joinAdmissibleTimes h δ := by
    intro a ha
    have hH : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
    exact ⟨hH, (one_lt_inv₀ hH).mp
      ((Real.log_pos_iff (inv_nonneg.mpr hH.le)).mp (zero_lt_one.trans (hlate a (hTI ha))))⟩
  obtain ⟨c, hc, _, _, hs, hone⟩ := exists_join_time_cutoff hT hTA
  let k := localizedJoinKernel ρ hρ hh hc hs
  let P := k.reflectSpace.convolveTest volume
  let D := k.dt.reflectSpace.convolveTest volume
  have hMf : Prod.fst '' tsupport (M f : ST → ℂ) ⊆ T :=
    time_support_spatial_mul ψ hT.isClosed subset_rfl
  have hMdt : Prod.fst '' tsupport (M (spacetimeTestDt f) : ST → ℂ) ⊆ T :=
    time_support_spatial_mul ψ hT.isClosed (image_mono (tsupport_spacetimeDt_subset _))
  have hpair (g : Tests) (hg : Prod.fst '' tsupport (g : ST → ℂ) ⊆ T)
      (a : ℝ) (ξ : Space) :
      (𝓕⁻ (joinSpatialTestSlice (P g) a) : 𝓢(Space, ℂ)) ξ =
        joinLowSymbol ρ h δ (a, ξ) * (𝓕⁻ (joinSpatialTestSlice g a) : 𝓢(Space, ℂ)) ξ ∧
      (𝓕⁻ (joinSpatialTestSlice (D g) a) : 𝓢(Space, ℂ)) ξ =
        joinLowSymbolDt ρ h δ (a, ξ) * (𝓕⁻ (joinSpatialTestSlice g a) : 𝓢(Space, ℂ)) ξ := by
    by_cases ha : a ∈ T
    · have hj := fourier_localizedJoinKernel_first_jet ρ hρ hh hc hs (hlate a (hTI ha))
        (mem_interior_iff_mem_nhds.mp (hone ha)) ξ
      dsimp only at hj
      refine ⟨(fourierInv_reflectSpace_convolveTest_slice k g a ξ).trans ?_,
        (fourierInv_reflectSpace_convolveTest_slice k.dt g a ξ).trans ?_⟩
      · exact congrArg (· * _) hj.1
      · exact congrArg (· * _) hj.2
    · rw [fourierInv_spatialTestSlice_zero hg ha, mul_zero, mul_zero]
      exact ⟨fourierInv_spatialTestSlice_zero (time_support_convolveTest _ hT.isClosed hg) ha ξ,
        fourierInv_spatialTestSlice_zero (time_support_convolveTest _ hT.isClosed hg) ha ξ⟩
  have hL (a : ℝ) :
      (𝓕⁻ (W a : 𝓢'(Space, ℂ))) (joinSpatialTestSlice (P (M (spacetimeTestDt f))) a) =
        L a :=
    (inverse_l2_test_apply ..).trans (by
      simpa only [mul_one] using fourier_test_pair_of_slice (m := fun _ => 1) W
        (fun ξ => (hpair _ hMdt a ξ).1))
  have hV (a : ℝ) : physicalHnegOneSlice (G a) (joinSpatialTestSlice (P (M f)) a) = V a :=
    (hneg_one_test_apply ..).trans (fourier_test_pair_of_slice G (fun ξ => (hpair _ hMf a ξ).1))
  have hJ (a : ℝ) :
      (𝓕⁻ (W a : 𝓢'(Space, ℂ))) (joinSpatialTestSlice (D (M f)) a) = J a :=
    (inverse_l2_test_apply ..).trans (by
      simpa only [mul_one] using fourier_test_pair_of_slice (m := fun _ => 1) W
        (fun ξ => (hpair _ hMf a ξ).2))
  have hiL : Integrable L (volume.restrict I) :=
    (hW _ ((time_support_convolveTest _ hT.isClosed hMdt).trans hTI)).congr (ae_of_all _ hL)
  have hiV : Integrable V (volume.restrict I) :=
    (hG _ ((time_support_convolveTest _ hT.isClosed hMf).trans hTI)).congr (ae_of_all _ hV)
  have hiJ : Integrable J (volume.restrict I) :=
    (hW _ ((time_support_convolveTest _ hT.isClosed hMf).trans hTI)).congr (ae_of_all _ hJ)
  refine ⟨hiL, hiV, hiJ, ?_⟩
  have hd : spacetimeTestDt (P (M f)) = D (M f) + P (M (spacetimeTestDt f)) := by
    change spacetimeTestDt (k.reflectSpace.convolveTest volume (M f)) = _
    rw [CompactTimeKernel.spacetimeTestDt_convolveTest, reflectSpace_dt_convolveTest,
      spacetimeTestDt_spatial_mul]
  have hleft (a : ℝ) :
      (𝓕⁻ (W a : 𝓢'(Space, ℂ))) (joinSpatialTestSlice (spacetimeTestDt (P (M f))) a) =
        J a + L a := by
    rw [hd, ← hJ, ← hL]
    have hadd : joinSpatialTestSlice (D (M f) + P (M (spacetimeTestDt f))) a =
        joinSpatialTestSlice (D (M f)) a + joinSpatialTestSlice (P (M (spacetimeTestDt f))) a := by
      ext x
      rfl
    rw [hadd, map_add]
  have heq := hweak (P (M f)) ((time_support_convolveTest _ hT.isClosed hMf).trans hTI)
  simp_rw [hleft, hV] at heq
  rw [integral_add hiJ hiL] at heq
  rw [integral_add hiV hiJ, neg_add]
  apply (eq_add_neg_iff_add_eq).2
  exact (add_comm _ _).trans heq

end NLW
