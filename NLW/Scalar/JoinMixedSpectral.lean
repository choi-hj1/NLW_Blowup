module

public import NLW.Scalar.JoinTestExpansion
public import NLW.Scalar.JoinLowVelocity
public import NLW.Scalar.JoinRoughCycles
public import NLW.Scalar.TemporalPhysicalProducts

import NLW.Scalar.BackwardTestCoordinates
import NLW.Scalar.TerminalCoefficient

/-! # Fourier pairings for the time jets and transport of the scalar join

The spatial transform is taken slice by slice. The velocity is represented
in the spatial Sobolev space of order minus one and enters through one weak
time integration by parts.
-/

public section

noncomputable section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Convolution ENNReal FourierTransform LineDeriv SchwartzMap Topology

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "dx" => (volume : Measure Space)
local notation "λC" => (fun x : Space => (japaneseBracket x : ℂ))
local notation "J[" k "]" => CompactTimeKernel.convolveTest dx (CompactTimeKernel.reflectSpace k)

/-- The second time jet of the actual low multiplier, including the spatial
kernel cutoff. -/
@[expose] def joinLowSymbolDtt (ρ : S) (h δ : ℝ) (z : ST) : ℂ :=
  complexConvolution (↑(𝓕 ρ : S))
    (fun ξ => (joinSymbolDtt h δ (z.1, ξ) : ℂ)) z.2

/-- The second jet splits into the original cutoff jet and the second
time derivative of the truncation error. -/
theorem joinLowSymbolDtt_eq (ρ : S) {h δ a : ℝ} (hh : 0 < h)
    (ha : 1 < Real.log (sourceScheduleScale h δ a)⁻¹) (ξ : Space) :
    joinLowSymbolDtt ρ h δ (a, ξ) = (joinSymbolDtt h δ (a, ξ) : ℂ) +
      iteratedDeriv 2 (fun b => joinError ρ h δ b ξ) a := by
  have he := iteratedDeriv_joinError_eq ρ hh 2 ha ξ
  simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] at he ⊢
  rw [he, joinLowSymbolDtt]
  exact (add_sub_cancel ..).symm

/-- The second jet of the localized physical kernel has the actual low symbol
with both time derivatives on the original cutoff. -/
theorem fourier_localizedJoinKernel_second_jet (ρ : S)
    (hρ : HasCompactSupport (ρ : Space → ℂ)) {h δ : ℝ} (hh : 0 < h)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hs : tsupport c ⊆ joinAdmissibleTimes h δ)
    {a : ℝ} (ha : a ∈ joinAdmissibleTimes h δ)
    (hone : ∀ᶠ b in 𝓝 a, c b = 1) (ξ : Space) :
    let k := localizedJoinKernel ρ hρ hh hc hs
    𝓕 (fun x => k.dt.dt.toFun (a, x)) ξ = joinLowSymbolDtt ρ h δ (a, ξ) := by
  intro k
  obtain ⟨r, hr⟩ := exists_closedBall_tsupport_joinSymbol_jets hh
    (T := {a}) isCompact_singleton (singleton_subset_iff.mpr ha)
  have hcompactReal : HasCompactSupport (fun x : Space => joinSymbolDtt h δ (a, x)) :=
    (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure (hr a (mem_singleton a)).2.2
  have hcompact : HasCompactSupport (fun x : Space => (joinSymbolDtt h δ (a, x) : ℂ)) :=
    hcompactReal.comp_left Complex.ofReal_zero
  have hsmooth : ContDiff ℝ ∞ (fun x : Space => joinSymbolDtt h δ (a, x)) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_joinSymbolDtt_admissible hh).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ha, mem_univ x⟩)
  let P := hcompact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsmooth)
  have hP : (P : Space → ℂ) = fun x => (joinSymbolDtt h δ (a, x) : ℂ) := rfl
  have hk : (fun x => k.dt.dt.toFun (a, x)) = (joinPhysicalKernel ρ P : Space → ℂ) := by
    funext x
    rw [(localizedJoinKernel_time_jets ρ hρ hh hc hs ha hone x).2.2,
      joinPhysicalKernel_apply, hP]
  rw [hk, ← SchwartzMap.fourier_coe, fourier_joinPhysicalKernel,
    joinLowSymbolDtt, complexConvolution_eq, ← hP]
  exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 ρ) P ξ

/-- The inverse spatial Fourier transform of a compact spacetime test, for
bilinear pairing in time and frequency. -/
@[expose] def joinMixedFourierTest (f : Tests) (z : ST) : ℂ :=
  (𝓕⁻ (joinSpatialTestSlice f z.1) : S) z.2

private theorem mixed_test_fourier_convolve (k : CompactTimeKernel Space)
    (f : Tests) (a : ℝ) (ξ : Space) :
    joinMixedFourierTest (J[k] f) (a, ξ) =
      𝓕 (fun x => k.toFun (a, x)) ξ * joinMixedFourierTest f (a, ξ) := by
  have hk : Integrable (fun x => k.reflectSpace.toFun (a, x)) := by
    obtain ⟨K, hK, hz⟩ := k.reflectSpace.compact_support {a} isCompact_singleton
    exact (k.reflectSpace.contDiff.continuous.comp
      (continuous_const (y := a).prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK
          (fun x hx => by_contra fun hn => hx (hz a rfl x hn)))
  have he : (joinSpatialTestSlice (J[k] f) a : Space → ℂ) =
      (fun x => k.reflectSpace.toFun (a, x)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (joinSpatialTestSlice f a) := by
    funext x
    rw [convolution_def]
    rfl
  simp only [joinMixedFourierTest, SchwartzMap.fourierInv_coe]
  rw [he, Real.fourierInv_eq_fourier_neg,
    Real.fourier_mul_convolution_eq hk (joinSpatialTestSlice f a).integrable,
    Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_comp_neg]
  simp only [CompactTimeKernel.reflectSpace, neg_neg]

private theorem mixed_test_memLp {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) (f : Tests) :
    MemLp (fun z => (japaneseBracket z.2 ^ s : ℝ) • joinMixedFourierTest f z)
      2 (ν.prod dx) := by
  let A : ST ≃L[ℝ] ST := ContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ) (ContinuousLinearEquiv.neg ℝ)
  let g : Tests := ⟨f.val ∘ A, f.property.1.comp A.contDiff,
    f.property.2.comp_homeomorph A.toHomeomorph⟩
  let F := fun z : ST => (japaneseBracket z.2 ^ s : ℝ) • joinMixedFourierTest f z
  let U := backwardTestCoordinates s g.property.1 g.property.2
  have hFourier : joinMixedFourierTest f = fun z => 𝓕⁻ (fun x => f.val (z.1, x)) z.2 := by
    funext z
    unfold joinMixedFourierTest
    rw [SchwartzMap.fourierInv_coe]
    rfl
  have hF : AEStronglyMeasurable F (ν.prod dx) := by
    have hweight : Continuous (fun x : Space => japaneseBracket x ^ s) := by
      simpa only [Real.rpow_intCast] using continuous_japaneseBracket_rpow (s : ℝ)
    exact ((hweight.comp continuous_snd).measurable.smul
      (hFourier.symm ▸ measurable_fourierInv_spatial_slices (u := fun t x => f.val (t, x))
        f.property.1.continuous.measurable)).aestronglyMeasurable
  have hrep (t : ℝ) : ⇑(U t) =ᵐ[dx] (fun x => F (t, x)) := by
    have he : (𝓕 (backwardTestSlice g.property.1 g.property.2 t) : S) =
        𝓕⁻ (joinSpatialTestSlice f t) := by
      ext x
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
        Real.fourierInv_eq_fourier_comp_neg]
      rw [show (backwardTestSlice g.property.1 g.property.2 t : Space → ℂ) =
        (fun y => joinSpatialTestSlice f t (-y)) from funext fun y => by
          rw [backwardTestSlice_apply, joinSpatialTestSlice_apply]
          rfl]
    simpa only [U, F, he, joinMixedFourierTest] using
      backwardTestCoordinates_ae s g.property.1 g.property.2 t
  have hU : Continuous U := continuous_backwardTestCoordinates s g.property.1 g.property.2
  let T := Prod.fst '' tsupport f.val
  have hT : IsCompact T := f.property.2.image continuous_fst
  have hzero (t : ℝ) (ht : t ∉ T) : U t = 0 := by
    apply Lp.ext
    filter_upwards [hrep t, Lp.coeFn_zero ℂ 2 dx] with x hx hz
    have hh : joinSpatialTestSlice f t = 0 := by
      ext y
      change f.val (t, y) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hy => ht ⟨(t, y), hy, rfl⟩)
    simp only [hx, hz, F, joinMixedFourierTest, hh, FourierTransform.fourierInv_zero,
      zero_apply, Pi.zero_apply, smul_zero]
  have hi : Integrable (fun t => ‖U t‖ ^ 2) ν :=
    (hU.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hT (fun t ht => by
        by_contra hn
        apply ht
        change ‖U t‖ ^ 2 = 0
        rw [hzero t hn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]))
  apply (memLp_two_iff_integrable_sq_norm hF).2
  apply (integrable_prod_iff (hF.norm.pow 2)).2
  constructor
  · exact .of_forall fun t =>
      (memLp_two_iff_integrable_sq_norm (MemLp.ae_eq (hrep t) (Lp.memLp (U t))).aestronglyMeasurable).1
        (MemLp.ae_eq (hrep t) (Lp.memLp (U t)))
  · refine hi.congr (.of_forall fun t => ?_)
    have hnorm : ∫ x, ‖U t x‖ ^ 2 = ‖U t‖ ^ 2 := by
      have hn : 0 ≤ ∫ x, ‖U t x‖ ^ (2 : ℝ) :=
        integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
      rw [Lp.norm_def, toReal_eLpNorm,
        lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
          (Lp.memLp (U t)).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat] at hn ⊢
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
      norm_num
    change ‖U t‖ ^ 2 = ∫ x, |‖F (t, x)‖ ^ 2|
    rw [← hnorm]
    exact integral_congr_ae ((hrep t).mono fun x hx => by
      change ‖U t x‖ ^ 2 = |‖F (t, x)‖ ^ 2|
      rw [hx, abs_of_nonneg (sq_nonneg _)])

private theorem integrable_mixed_test {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    {V : ST → ℂ} (hV : MemLp V 2 (ν.prod dx)) (f : Tests) :
    Integrable (fun z => V z * joinMixedFourierTest f z) (ν.prod dx) :=
  hV.integrable_mul (by simpa only [zpow_zero, one_smul] using mixed_test_memLp (ν := ν) 0 f)

private theorem integrable_mixed_velocity_test {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    {G : ST → ℂ} (hG : MemLp G 2 (ν.prod dx)) (f : Tests) :
    Integrable (fun z => (λC z.2 * G z) * joinMixedFourierTest f z) (ν.prod dx) := by
  refine (hG.integrable_mul (mixed_test_memLp (ν := ν) 1 f)).congr (.of_forall fun z => ?_)
  simp only [zpow_one, Complex.real_smul]
  ac_rfl

private theorem mixed_physical_field_pair {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    {w W : ST → ℂ} {v : ℝ → L²}
    (hw : MemLp w 2 (ν.prod dx)) (hW : MemLp W 2 (ν.prod dx))
    (hv : ∀ᵐ a ∂ν, v a =ᵐ[dx] fun x => w (a, x))
    (hFourier : ∀ᵐ a ∂ν, (𝓕 (v a) : L²) =ᵐ[dx] fun x => W (a, x))
    (f : Tests) :
    (∫ z, w z * f.val z ∂(ν.prod dx)) =
      ∫ z, W z * joinMixedFourierTest f z ∂(ν.prod dx) := by
  have hf : MemLp f.val 2 (ν.prod dx) :=
    f.property.1.continuous.memLp_of_hasCompactSupport f.property.2
  have hi : Integrable (fun z => w z * f.val z) (ν.prod dx) := hw.integrable_mul hf
  rw [integral_prod _ hi, integral_prod _ (integrable_mixed_test hW f)]
  apply integral_congr_ae
  filter_upwards [hv, hFourier] with a ha hFa
  let p := joinSpatialTestSlice f a
  have he : (𝓕⁻ ((𝓕 (v a) : L²) : 𝓢'(Space, ℂ))) = (v a : 𝓢'(Space, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, FourierTransform.fourierInv_fourier_eq]
  have hp := congrArg (fun u : 𝓢'(Space, ℂ) => u p) he
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hp
  calc
    (∫ x, w (a, x) * f.val (a, x)) = ∫ x, p x • v a x := by
      exact integral_congr_ae (ha.mono fun x hx => by
        change w (a, x) * f.val (a, x) = p x • v a x
        rw [smul_eq_mul, hx]
        exact mul_comm _ _)
    _ = ∫ x, (𝓕⁻ p : S) x • (𝓕 (v a) : L²) x := hp.symm
    _ = ∫ x, W (a, x) * joinMixedFourierTest f (a, x) := by
      exact integral_congr_ae (hFa.mono fun x hx => by
        change (𝓕⁻ p : S) x • (𝓕 (v a) : L²) x = W (a, x) * (𝓕⁻ p : S) x
        rw [smul_eq_mul, hx]
        exact mul_comm _ _)

private theorem mixed_physical_velocity_pair {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    {G : ST → ℂ} {g : ℝ → L²}
    (hG : MemLp G 2 (ν.prod dx)) (hg : ∀ᵐ a ∂ν, g a =ᵐ[dx] fun ξ => G (a, ξ))
    (f : Tests) :
    Integrable (fun a => physicalHnegOneSlice (g a) (joinSpatialTestSlice f a)) ν ∧
    (∫ a, physicalHnegOneSlice (g a) (joinSpatialTestSlice f a) ∂ν) =
      ∫ z, (λC z.2 * G z) * joinMixedFourierTest f z ∂(ν.prod dx) := by
  have hi := integrable_mixed_velocity_test hG f
  have he : (fun a => physicalHnegOneSlice (g a) (joinSpatialTestSlice f a)) =ᵐ[ν]
      (fun a => ∫ x, (λC x * G (a, x)) * joinMixedFourierTest f (a, x)) := by
    filter_upwards [hg] with a ha
    have hreal : Function.HasTemperateGrowth (fun x : Space => japaneseBracket x) := by
      simp_rw [japaneseBracket, Real.sqrt_eq_rpow]
      fun_prop
    have hcomplex : Function.HasTemperateGrowth λC :=
      Complex.hasTemperateGrowth_ofReal.comp hreal
    rw [physicalHnegOneSlice, TemperedDistribution.fourierInv_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [ha] with ξ hξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hcomplex, hξ, smul_eq_mul, smul_eq_mul]
    change ((japaneseBracket ξ : ℂ) * joinMixedFourierTest f (a, ξ)) * G (a, ξ) =
      ((japaneseBracket ξ : ℂ) * G (a, ξ)) * joinMixedFourierTest f (a, ξ)
    ac_rfl
  exact ⟨hi.integral_prod_left.congr he.symm, (integral_congr_ae he).trans (integral_prod _ hi).symm⟩

private theorem mixed_convolve_time_support (k : CompactTimeKernel Space)
    {T : Set ℝ} (hT : IsClosed T) {f : Tests}
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) :
    Prod.fst '' tsupport (J[k] f : ST → ℂ) ⊆ T := by
  rintro a ⟨z, hz, rfl⟩
  apply closure_minimal _ (hT.preimage continuous_fst) hz
  intro y hy
  by_contra hn
  apply hy
  simp only [CompactTimeKernel.convolveTest_apply, CompactTimeKernel.convolve]
  have hf0 (x : Space) : f.val (y.1, x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => hn (hf ⟨(y.1, x), hx, rfl⟩))
  simp only [hf0, mul_zero, integral_zero]

private theorem mixed_fourierTest_eq_zero {T : Set ℝ} {f : Tests}
    (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) {a : ℝ} (ha : a ∉ T) (ξ : Space) :
    joinMixedFourierTest f (a, ξ) = 0 := by
  have hz : joinSpatialTestSlice f a = 0 := by
    ext x
    change f.val (a, x) = 0
    exact image_eq_zero_of_notMem_tsupport (fun hm => ha (hf ⟨(a, x), hm, rfl⟩))
  simp only [joinMixedFourierTest, hz, FourierTransform.fourierInv_zero, zero_apply]

private theorem mixed_fourierTest_convolve_eq (k : CompactTimeKernel Space) {T : Set ℝ}
    {f : Tests} (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    {m : ST → ℂ} (hm : ∀ a ∈ T, ∀ ξ, 𝓕 (fun x => k.toFun (a, x)) ξ = m (a, ξ))
    (z : ST) :
    joinMixedFourierTest (J[k] f) z = m z * joinMixedFourierTest f z := by
  rcases z with ⟨a, ξ⟩
  rw [mixed_test_fourier_convolve]
  by_cases ha : a ∈ T
  · rw [hm a ha]
  · rw [mixed_fourierTest_eq_zero hf ha, mul_zero, mul_zero]

/-- The three terms involving time jets of the physical join, in the order of (9.34). The velocity
coordinate `G` represents `λ⁻¹ 𝓕 g'`; the only time identity required of the physical field is the
weak first derivative. The transport term places the transpose of `T₁` on the test, including its
zeroth-order coefficient when instantiated with the first-order operator `Y₁`. All three joint
Fourier integrands are absolutely integrable. -/
theorem joinScalarOperator_mixed_spectral {h δ : ℝ} (hh : 0 < h)
    (ρ : S) (hρ : HasCompactSupport (ρ : Space → ℂ))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    {I : Set ℝ} (hlate : ∀ a ∈ I, 1 < Real.log (sourceScheduleScale h δ a)⁻¹)
    {w W G : ST → ℂ} {v g : ℝ → L²}
    (hw : MemLp w 2 ((volume.restrict I).prod dx))
    (hW : MemLp W 2 ((volume.restrict I).prod dx))
    (hG : MemLp G 2 ((volume.restrict I).prod dx))
    (hv : ∀ᵐ a ∂volume.restrict I, v a =ᵐ[dx] fun x => w (a, x))
    (hFourier : ∀ᵐ a ∂volume.restrict I, (𝓕 (v a) : L²) =ᵐ[dx] fun ξ => W (a, ξ))
    (hg : ∀ᵐ a ∂volume.restrict I, g a =ᵐ[dx] fun ξ => G (a, ξ))
    (hweak : ∀ p : Tests, Prod.fst '' tsupport (p : ST → ℂ) ⊆ I →
      (∫ z, w z * (spacetimeTestDt p).val z ∂((volume.restrict I).prod dx)) =
        -(∫ a in I, physicalHnegOneSlice (g a) (joinSpatialTestSlice p a)))
    (T₁ T₂ : JoinDifferentialOperator) {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ I)
    (hplateau : Prod.fst '' tsupport (f : ST → ℂ) ⊆ interior {a | χ a = 1}) :
    let μ := (volume.restrict I).prod dx
    let k := localizedJoinKernel ρ hρ hh hχ hs
    let u := spacetimeFieldPairing (hw.locallyIntegrable (by norm_num))
    let F₁ := fun z => ((joinLowSymbolDt ρ h δ z * λC z.2) * G z) * joinMixedFourierTest f z
    let F₂ := fun z => (joinLowSymbolDtt ρ h δ z * W z) * joinMixedFourierTest f z
    let F₃ := fun z => (joinLowSymbolDt ρ h δ z * W z) *
      joinMixedFourierTest (T₁.transpose.onTests f) z
    Integrable F₁ μ ∧ Integrable F₂ μ ∧ Integrable F₃ μ ∧
      -(u (spacetimeTestDt (J[k.dt] f))) = (∫ z, F₁ z ∂μ) ∧
      u (J[k.dt.dt] f) = (∫ z, F₂ z ∂μ) ∧
      u (J[k.dt] (T₁.transpose.onTests f)) = (∫ z, F₃ z ∂μ) ∧
      (∫ z, w z * (joinScalarOperator T₁ T₂ hU).joinCommutatorTest
          (fun a x => joinPhysicalKernelFamily ρ h δ (a, x)) f z ∂μ) =
        2 * (∫ z, F₁ z ∂μ) + (∫ z, F₂ z ∂μ) + (∫ z, F₃ z ∂μ) -
          u (spacetimeTestDt (T₁.bracketOnTests k f)) + u (T₂.bracketOnTests k f) := by
  intro μ k u F₁ F₂ F₃
  let T := Prod.fst '' tsupport (f : ST → ℂ)
  have hT : IsCompact T := f.property.2.image continuous_fst
  have h₁ (a : ℝ) (ha : a ∈ T) (ξ : Space) :
      𝓕 (fun x => k.dt.toFun (a, x)) ξ = joinLowSymbolDt ρ h δ (a, ξ) :=
    (fourier_localizedJoinKernel_first_jet ρ hρ hh hχ hs (hlate a (hf ha))
      (mem_interior_iff_mem_nhds.mp (hplateau ha)) ξ).2
  have h₂ (a : ℝ) (ha : a ∈ T) (ξ : Space) :
      𝓕 (fun x => k.dt.dt.toFun (a, x)) ξ = joinLowSymbolDtt ρ h δ (a, ξ) := by
    have hA : a ∈ joinAdmissibleTimes h δ :=
      hs (subset_closure (fun hz => by
        have hone := interior_subset (hplateau ha)
        change χ a = 1 at hone
        rw [hone] at hz
        exact one_ne_zero hz))
    exact fourier_localizedJoinKernel_second_jet ρ hρ hh hχ hs hA
      (mem_interior_iff_mem_nhds.mp (hplateau ha)) ξ
  have hTf : Prod.fst '' tsupport (T₁.transpose.onTests f : ST → ℂ) ⊆ T := by
    rw [JoinDifferentialOperator.onTests_apply]
    exact image_mono (T₁.transpose.tsupport_apply_subset _)
  have he₁ (z : ST) :
      (λC z.2 * G z) * joinMixedFourierTest (J[k.dt] f) z = F₁ z := by
    rw [mixed_fourierTest_convolve_eq k.dt (T := T) subset_rfl h₁]
    dsimp only [F₁]
    ac_rfl
  have he₂ (z : ST) : W z * joinMixedFourierTest (J[k.dt.dt] f) z = F₂ z := by
    rw [mixed_fourierTest_convolve_eq k.dt.dt (T := T) subset_rfl h₂]
    dsimp only [F₂]
    ac_rfl
  have he₃ (z : ST) : W z * joinMixedFourierTest (J[k.dt] (T₁.transpose.onTests f)) z = F₃ z := by
    rw [mixed_fourierTest_convolve_eq k.dt hTf h₁]
    dsimp only [F₃]
    ac_rfl
  have hi₁ := (integrable_mixed_velocity_test hG (J[k.dt] f)).congr (ae_of_all _ he₁)
  have hi₂ := (integrable_mixed_test hW (J[k.dt.dt] f)).congr (ae_of_all _ he₂)
  have hi₃ := (integrable_mixed_test hW (J[k.dt] (T₁.transpose.onTests f))).congr (ae_of_all _ he₃)
  have hp₁ : -(u (spacetimeTestDt (J[k.dt] f))) = ∫ z, F₁ z ∂μ := by
    rw [spacetimeFieldPairing_apply,
      hweak _ ((mixed_convolve_time_support k.dt hT.isClosed subset_rfl).trans hf), neg_neg]
    exact (mixed_physical_velocity_pair hG hg (J[k.dt] f)).2.trans (integral_congr_ae (ae_of_all _ he₁))
  have hp₂ : u (J[k.dt.dt] f) = ∫ z, F₂ z ∂μ :=
    (mixed_physical_field_pair hw hW hv hFourier _).trans (integral_congr_ae (ae_of_all _ he₂))
  have hp₃ : u (J[k.dt] (T₁.transpose.onTests f)) = ∫ z, F₃ z ∂μ :=
    (mixed_physical_field_pair hw hW hv hFourier _).trans (integral_congr_ae (ae_of_all _ he₃))
  refine ⟨hi₁, hi₂, hi₃, hp₁, hp₂, hp₃, ?_⟩
  rw [joinScalarOperator_physical_bracketTest T₁ T₂ hU ρ hρ hh hχ hs f (T := T)
    subset_rfl hplateau]
  change u (-(2 • spacetimeTestDt (J[k.dt] f)) + J[k.dt.dt] f +
    J[k.dt] (T₁.transpose.onTests f) - spacetimeTestDt (T₁.bracketOnTests k f) +
    T₂.bracketOnTests k f) = _
  rw [map_add, map_sub, map_add, map_add, map_neg, two_nsmul, map_add, neg_add, hp₁, hp₂, hp₃,
    two_mul]

private theorem mixed_test_spatialDeriv (f : Tests) (t : ℝ) (e : Space) :
    joinSpatialTestSlice (joinTestDeriv (0, e) f) t = ∂_{e} (joinSpatialTestSlice f t) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd := (f.property.1.differentiable (by simp) (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ f.val (t, x) (0, e) = fderiv ℝ (f.val ∘ Prod.mk t) x e
  rw [hd.fderiv]
  rfl

private theorem mixed_monomial_transpose (d : JoinSpatialMonomial)
    (u : 𝓢'(Space, ℂ)) (f : Tests) (t : ℝ) :
    d.applyDistribution u (joinSpatialTestSlice f t) =
      u (joinSpatialTestSlice (d.testTranspose f) t) := by
  have hneg (p : Tests) : joinSpatialTestSlice (-p) t = -joinSpatialTestSlice p t := by
    ext x
    rfl
  cases d <;> simp only [JoinSpatialMonomial.applyDistribution, JoinSpatialMonomial.testTranspose,
    LinearMap.id_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    TemperedDistribution.lineDerivOp_apply_apply,
    hneg, mixed_test_spatialDeriv, map_neg, neg_neg]

private theorem mixed_cycles_growth (d : JoinSpatialMonomial) :
    d.cyclesSymbol.HasTemperateGrowth := by
  have hi (i : Fin 3) : (fun x : Space => Complex.I * (x i : ℂ)).HasTemperateGrowth := by
    simp_rw [← EuclideanSpace.inner_basisFun_real]
    fun_prop
  have hd : d.symbol.HasTemperateGrowth := by
    cases d with
    | zero => exact Function.HasTemperateGrowth.const _
    | first i => exact hi i
    | second i j => exact (hi i).mul (hi j)
  have he : d.cyclesSymbol = (fun _ : Space => (((2 * Real.pi) ^ d.order : ℝ) : ℂ)) * d.symbol :=
    funext fun _ => Complex.real_smul
  rw [he]
  exact (Function.HasTemperateGrowth.const _).mul hd

private theorem mixed_cycles_bound (d : JoinSpatialMonomial) (x : Space) :
    ‖d.cyclesSymbol x‖ ≤ (2 * Real.pi) ^ d.order * japaneseBracket x ^ d.order := by
  rw [JoinSpatialMonomial.cyclesSymbol, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases d with
  | zero => simp [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order]
  | first i => simpa only [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order, pow_one] using
      (norm_join_spatial_derivative_symbols_le x i i).1
  | second i j => exact (norm_join_spatial_derivative_symbols_le x i j).2

/-- Move the coefficient monomial across a spatial pairing using an abstract
order-zero representative and the Fourier identities of the two tests. -/
private theorem joinMixedCoefficient_slice_pairing
    (d : JoinSpatialMonomial) (c₀ : ℂ) (a : S) {b : ST → ℂ} (hb : ContDiff ℝ ∞ b)
    (f : Tests) (t : ℝ) (hc : ∀ x, b (t, x) = backwardBesselPhysicalCoefficient c₀ a x)
    (u : L²) (v : Space → ℂ)
    (hu : ⇑u =ᵐ[dx] fun x => ((japaneseBracket x ^ (0 : ℤ) : ℝ) : ℂ) * v x)
    (φ ψ : S) (hφ : 𝓕 φ = joinSpatialTestSlice f t)
    (hψ : 𝓕 ψ = joinSpatialTestSlice ((d.coefficientOperator hb).transpose.onTests f) t) :
    let F := fun x => c₀ * (d.cyclesSymbol x * v x) +
      complexConvolution a (fun y => d.cyclesSymbol y * v y) x
    (∫ x, v x * ψ x) = ∫ x, F x * φ x := by
  intro F
  obtain ⟨_, q, hq, hqae⟩ := temporal_physical_product_slice 0 d.order c₀ a
    (mixed_cycles_growth d) (mixed_cycles_bound d) hu
  let w := backwardBesselReconstruct ((0 : ℤ) : ℝ) u
  let W := backwardBesselReconstruct ((0 - (d.order : ℤ) : ℤ) : ℝ) q
  have hmul : joinSpatialTestSlice (joinTestMul hb f) t =
      SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c₀ a)
        (joinSpatialTestSlice f t) := by
    ext x
    have hGrowth : (backwardBesselPhysicalCoefficient c₀ a).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const _).add (𝓕⁻ a : S).hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply hGrowth]
    change b (t, x) * f.val (t, x) = _
    rw [hc x, smul_eq_mul, joinSpatialTestSlice_apply]
  have he : W (joinSpatialTestSlice f t) =
      w (joinSpatialTestSlice ((d.coefficientOperator hb).transpose.onTests f) t) := by
    change backwardBesselReconstruct ((0 - (d.order : ℤ) : ℤ) : ℝ) q
      (joinSpatialTestSlice f t) = _
    rw [hq, TemperedDistribution.smulLeftCLM_apply_apply, ← hmul,
      ← d.applyDistribution_eq_multiplier, mixed_monomial_transpose,
      d.coefficientOperator_transpose_onTests hb f]
  calc
    (∫ x, v x * ψ x) = ∫ x, ψ x * v x :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    _ = 𝓕 w ψ := (temporal_fourier_reconstruct_pair 0 hu ψ).2.symm
    _ = w (joinSpatialTestSlice ((d.coefficientOperator hb).transpose.onTests f) t) :=
      (TemperedDistribution.fourier_apply w ψ).trans (congrArg (fun g : S => w g) hψ)
    _ = W (joinSpatialTestSlice f t) := he.symm
    _ = 𝓕 W φ := (congrArg (fun g : S => W g) hφ).symm.trans
      (TemperedDistribution.fourier_apply W φ).symm
    _ = ∫ x, φ x * F x :=
      (temporal_fourier_reconstruct_pair (0 - (d.order : ℤ)) hqae φ).2
    _ = ∫ x, F x * φ x := integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- Move a coefficient monomial from the transposed test onto the Fourier
profile. Use the zero and first monomials for the summands of the mixed
transport term and take `V = (∂ₐ Pₛ) W`. The coefficient's constant part
acts diagonally and its Schwartz part acts by spatial convolution. The
weighted integrability premise specifies the output Sobolev chart. -/
theorem joinMixedFourierTest_coefficientOperator {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    (d : JoinSpatialMonomial) (b₀ : ℝ → ℂ) (B : ℝ → S)
    {b : ST → ℂ} (hb : ContDiff ℝ ∞ b)
    (hbB : ∀ᵐ t ∂ν, ∀ x, b (t, x) = backwardBesselPhysicalCoefficient (b₀ t) (B t) x)
    {V : ST → ℂ} (hV : MemLp V 2 (ν.prod dx)) (f : Tests)
    (hF : MemLp (fun z =>
      (japaneseBracket z.2 ^ (-(d.order : ℤ)) : ℝ) •
        temporalFourierProduct b₀ (fun q => B q.1 q.2) (fun q => d.cyclesSymbol q.2) V z)
        2 (ν.prod dx)) :
    let F := temporalFourierProduct b₀ (fun q => B q.1 q.2) (fun q => d.cyclesSymbol q.2) V
    Integrable (fun z => F z * joinMixedFourierTest f z) (ν.prod dx) ∧
    (∫ z, V z * joinMixedFourierTest ((d.coefficientOperator hb).transpose.onTests f) z ∂(ν.prod dx)) =
      ∫ z, F z * joinMixedFourierTest f z ∂(ν.prod dx) := by
  intro F
  have hi : Integrable (fun z => F z * joinMixedFourierTest f z) (ν.prod dx) := by
    refine (hF.integrable_mul (mixed_test_memLp (ν := ν) (d.order : ℤ) f)).congr
      (.of_forall fun z => ?_)
    change ((japaneseBracket z.2 ^ (-(d.order : ℤ)) : ℝ) • F z) *
      ((japaneseBracket z.2 ^ (d.order : ℤ) : ℝ) • joinMixedFourierTest f z) = _
    rw [Complex.real_smul, Complex.real_smul, mul_mul_mul_comm, ← Complex.ofReal_mul,
      ← zpow_add₀ (japaneseBracket_pos _).ne', neg_add_cancel, zpow_zero, Complex.ofReal_one, one_mul]
  refine ⟨hi, ?_⟩
  rw [integral_prod _ (integrable_mixed_test hV _), integral_prod _ hi]
  apply integral_congr_ae
  have hv := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).1 hV
  filter_upwards [hv.prod_right_ae, hV.aestronglyMeasurable.prodMk_left, hbB] with t ht hmeas hbt
  have hVt : MemLp (fun x => V (t, x)) 2 dx := (memLp_two_iff_integrable_sq_norm hmeas).2 ht
  let u : L² := hVt.toLp _
  let φ : S := 𝓕⁻ (joinSpatialTestSlice f t)
  let ψ : S := 𝓕⁻ (joinSpatialTestSlice ((d.coefficientOperator hb).transpose.onTests f) t)
  have hu : ⇑u =ᵐ[dx] fun x => ((japaneseBracket x ^ (0 : ℤ) : ℝ) : ℂ) * V (t, x) := by
    refine hVt.coeFn_toLp.trans (ae_of_all _ fun x => ?_)
    change V (t, x) = ((japaneseBracket x ^ (0 : ℤ) : ℝ) : ℂ) * V (t, x)
    rw [zpow_zero, Complex.ofReal_one, one_mul]
  have hφ : 𝓕 φ = joinSpatialTestSlice f t := FourierTransform.fourier_fourierInv_eq _
  have hψ : 𝓕 ψ = joinSpatialTestSlice ((d.coefficientOperator hb).transpose.onTests f) t :=
    FourierTransform.fourier_fourierInv_eq _
  exact joinMixedCoefficient_slice_pairing d (b₀ t) (B t) hb f t hbt u
    (fun x => V (t, x)) hu φ ψ hφ hψ

local notation "Term" => JoinSpatialMonomial × {b : ST → ℂ // ContDiff ℝ ∞ b}

/-- The Cartesian transport expression has a Fourier profile given by the
sum of the coefficient convolutions. Apply this with the zero and first
monomials of `T₁` and input `V = (∂ₐ Pₛ) W` to rewrite the third
integral of `joinScalarOperator_mixed_spectral`. -/
theorem joinMixedFourierTest_joinSpatialOperator {ν : Measure ℝ}
    [IsFiniteMeasureOnCompacts ν] (terms : List Term)
    (b₀ : Term → ℝ → ℂ) (B : Term → ℝ → S) {V : ST → ℂ}
    (hV : MemLp V 2 (ν.prod dx)) (f : Tests)
    (hb : ∀ e ∈ terms, ∀ᵐ t ∂ν, ∀ x,
      e.2.val (t, x) = backwardBesselPhysicalCoefficient (b₀ e t) (B e t) x)
    (hF : ∀ e ∈ terms, MemLp (fun z =>
      (japaneseBracket z.2 ^ (-(e.1.order : ℤ)) : ℝ) •
        temporalFourierProduct (b₀ e) (fun q => B e q.1 q.2) (fun q => e.1.cyclesSymbol q.2) V z)
        2 (ν.prod dx)) :
    let F := fun e : Term =>
      temporalFourierProduct (b₀ e) (fun q => B e q.1 q.2) (fun q => e.1.cyclesSymbol q.2) V
    Integrable (fun z => (terms.map (fun e => F e z)).sum * joinMixedFourierTest f z) (ν.prod dx) ∧
      (∫ z, V z * joinMixedFourierTest ((joinSpatialOperator terms).transpose.onTests f) z
          ∂(ν.prod dx)) =
        ∫ z, (terms.map (fun e => F e z)).sum * joinMixedFourierTest f z ∂(ν.prod dx) := by
  intro F
  let P := fun e : Term => (e.1.coefficientOperator e.2.property).transpose.onTests f
  have hadd (p q : Tests) (z : ST) :
      joinMixedFourierTest (p + q) z = joinMixedFourierTest p z + joinMixedFourierTest q z := by
    have he : joinSpatialTestSlice (p + q) z.1 =
        joinSpatialTestSlice p z.1 + joinSpatialTestSlice q z.1 := by ext x; rfl
    simp only [joinMixedFourierTest, he, FourierTransform.fourierInv_add, add_apply]
  have hzero (z : ST) : joinMixedFourierTest 0 z = 0 := by
    have he : joinSpatialTestSlice (0 : Tests) z.1 = 0 := by ext x; rfl
    simp only [joinMixedFourierTest, he, FourierTransform.fourierInv_zero, zero_apply]
  have hP : (joinSpatialOperator terms).transpose.onTests f = (terms.map P).sum := by
    simp only [joinSpatialOperator_transpose_onTests, P,
      JoinSpatialMonomial.coefficientOperator_transpose_onTests]
  rw [hP]
  clear hP
  induction terms with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_mul, hzero, mul_zero]
    exact ⟨integrable_zero ST ℂ (ν.prod dx), trivial⟩
  | cons e es ih =>
    obtain ⟨hei, heq⟩ := joinMixedFourierTest_coefficientOperator e.1 (b₀ e) (B e)
      e.2.property (hb e List.mem_cons_self) hV f (hF e List.mem_cons_self)
    obtain ⟨hsi, hsq⟩ := ih (fun d hd => hb d (List.mem_cons_of_mem _ hd))
      (fun d hd => hF d (List.mem_cons_of_mem _ hd))
    have hrei : Integrable (fun z => F e z * joinMixedFourierTest f z) (ν.prod dx) := hei
    have hle : (∫ z, V z * joinMixedFourierTest (P e) z ∂(ν.prod dx)) =
        ∫ z, F e z * joinMixedFourierTest f z ∂(ν.prod dx) := heq
    simp only [List.map_cons, List.sum_cons, hadd, mul_add, add_mul]
    refine ⟨hrei.add hsi, ?_⟩
    rw [integral_add (integrable_mixed_test hV _) (integrable_mixed_test hV _),
      integral_add hrei hsi, hle, hsq]

end NLW
