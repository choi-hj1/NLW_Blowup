module

public import NLW.Scalar.HighSignedGenerator

import all NLW.Scalar.WeylPairOrder
import all NLW.Scalar.WindowFourierDecay
import all NLW.Scalar.HighSignedGenerator
import all NLW.Scalar.JoinCycleData
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity

/-! # Spatial Fourier reconstruction of the high signed generator -/

public section

namespace NLW

open MeasureTheory Filter Set FourierTransform
open scoped ContDiff NNReal InnerProductSpace Topology

private theorem integrable_signed_shift_norm {μ : Measure Space}
    (hm : Integrable (weylPairMoment (-1) (-1)) μ) :
    Integrable (fun z : Space ↦ ‖z‖) μ := by
  apply hm.mono' continuous_norm.aestronglyMeasurable
  refine .of_forall fun z ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hb : 1 ≤ 2 * japaneseBracket z := by linarith only [one_le_japaneseBracket z]
  calc
    ‖z‖ ≤ japaneseBracket z := norm_le_japaneseBracket z
    _ ≤ 2 * japaneseBracket z := by linarith only [one_le_japaneseBracket z]
    _ ≤ weylPairMoment (-1) (-1) z := by
      simpa only [weylPairMoment, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hb
          (by norm_num : (1 : ℝ) ≤ 6 + |(-1 : ℝ) - -1| + |-1|)

private theorem signed_synthesis_jets {μ : Measure Space} [IsFiniteMeasure μ]
    {a : Space → Space → ℂ} {P : Space × Space → ℂ} {j : ℝ}
    (ha : WeylAmplitudeBounds a j) (hj : j ≤ 1)
    (hm : Integrable (weylPairMoment (-1) (-1)) μ)
    (hP : Differentiable ℝ P)
    (hrec : ∀ y ξ, weylShiftSymbol μ a y ξ = P (y, ξ))
    (y ξ e : Space) :
    Integrable (signedFrequencyJet a y ξ e) μ ∧
    Integrable (signedSpaceJet a y ξ e) μ ∧
    fderiv ℝ P (y, ξ) (0, e) = (∫ z, signedFrequencyJet a y ξ e z ∂μ) ∧
    fderiv ℝ P (y, ξ) (e, 0) = ∫ z, signedSpaceJet a y ξ e z ∂μ := by
  have hd (z : Space) := (ha.contDiff z).differentiable (by norm_num)
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hmeas (x : Space) : Measurable (fun z ↦ a z x) :=
    ha.measurable.comp (measurable_id.prodMk measurable_const)
  have hm' : Measurable (fun z ↦ fderiv ℝ (a z) ξ e) :=
    measurable_weyl_fderiv_apply ha.measurable hd measurable_id measurable_const measurable_const
  have hC : 0 ≤ ha.C₁ := nonneg_of_le_bracket (ha.norm_fderiv_le 0 0) (norm_nonneg _)
  have hb (z x : Space) : ‖fderiv ℝ (a z) x e‖ ≤ ha.C₁ * ‖e‖ := by
    refine ((fderiv ℝ (a z) x).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right ((ha.norm_fderiv_le z x).trans ?_) (norm_nonneg _))
    refine mul_le_of_le_one_right hC ?_
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (sub_nonpos.mpr hj)
  have hi : Integrable (fun z ↦ a z ξ) μ :=
    (integrable_const _).mono' (hmeas ξ).aestronglyMeasurable (.of_forall fun z ↦ ha.norm_le z ξ)
  have hz : Integrable (fun z ↦ ‖z‖ * ‖a z ξ‖) μ :=
    ((integrable_signed_shift_norm hm).mul_const (ha.C₀ * japaneseBracket ξ ^ j)).mono'
      (continuous_norm.aestronglyMeasurable.mul (hmeas ξ).aestronglyMeasurable.norm)
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (ha.norm_le z ξ) (norm_nonneg _))
  have hfreq := hasDerivAt_weylShiftSymbol_frequency (μ := μ) (q := a)
    (ξ := ξ) (e := e) (y := y) (s := univ) (bound := fun _ ↦ ha.C₁ * ‖e‖)
    univ_mem (.of_forall fun t ↦ (hmeas (ξ + t • e)).aestronglyMeasurable)
    hi hm'.aestronglyMeasurable (.of_forall fun z t _ ↦ hb z _) (integrable_const _)
    (.of_forall fun z t _ ↦ hd z _)
  have hspace := hasDerivAt_weylShiftSymbol_space y ξ e hi hz
  simp_rw [hrec] at hfreq hspace
  have hline (x : Space) : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x)
  have hfreqP := (hP (y, ξ + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) y) (hline ξ))
  have hspaceP := (hP (y + (0 : ℝ) • e, ξ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (HasDerivAt.prodMk (hline y) (hasDerivAt_const (0 : ℝ) ξ))
  simp only [zero_smul, add_zero, Function.comp_def] at hfreqP hspaceP
  refine ⟨?_, ?_, hfreqP.unique hfreq, hspaceP.unique hspace⟩
  · unfold signedFrequencyJet
    refine (integrable_const (ha.C₁ * ‖e‖)).mono'
      (hp.aestronglyMeasurable.mul hm'.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    simpa only [norm_mul, norm_radianPhase, one_mul] using hb z ξ
  · unfold signedSpaceJet
    have hinner : Measurable (fun z : Space ↦ Complex.I * (inner ℝ e z : ℂ)) := by fun_prop
    refine (hz.const_mul ‖e‖).mono' (hp.aestronglyMeasurable.mul
      (hinner.aestronglyMeasurable.mul (hmeas ξ).aestronglyMeasurable)) (.of_forall fun z ↦ ?_)
    simp only [norm_mul, norm_radianPhase, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm e z) (norm_nonneg (a z ξ))

/-- Finite shift moments justify the four differentiated syntheses in the
first Weyl correction of the high signed generator. -/
theorem weyl_pair_shift_symbol_high_signed_of_synthesis
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {Q F : Space × Space → ℂ} {lam : Space × Space → ℝ}
    {H V : ℝ} (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hQ : Differentiable ℝ Q) (hF : Differentiable ℝ F)
    (hqrec : ∀ y ξ, weylShiftSymbol μ q y ξ = Q (y, ξ))
    (hfrec : ∀ y ξ, weylShiftSymbol ν f y ξ = F (y, ξ))
    (hH : H ≠ 0) (hl : ∀ w, lam w ≠ 0) (hd : Differentiable ℝ lam)
    (hcut : ∀ w ∈ tsupport Q, F =ᶠ[𝓝 w] fun z ↦ (highSignedProfile H V (lam z) : ℂ))
    (y ξ : Space) :
    weylPairShiftSymbol μ ν (fun p x ↦
      weylPairPoissonAmplitude q (fun z η ↦ (Complex.I / 2) * f z η) p x / Complex.I) y ξ =
      -(1 / 2 : ℂ) * highSignedHamilton (fun z ↦ (lam z : ℂ)) Q (y, ξ) +
        ((V / (2 * (H * lam (y, ξ)) ^ 2) : ℝ) : ℂ) *
          highSignedHamilton (fun z ↦ (lam z : ℂ)) Q (y, ξ) := by
  have hqj e := signed_synthesis_jets hq (by norm_num) hμ hQ hqrec y ξ e
  have hfj e := signed_synthesis_jets hf le_rfl hν hF hfrec y ξ e
  apply weyl_pair_shift_symbol_high_signed_cutoff y ξ
    (fun z x ↦ (hf.contDiff z).differentiable (by norm_num) x) _ hH (hl _) (hd _) (hcut _)
  exact weyl_pair_poisson_eq_neg_highSignedHamilton y ξ
    (fun e ↦ (hqj e).1) (fun e ↦ (hqj e).2.1)
    (fun e ↦ (hfj e).1) (fun e ↦ (hfj e).2.1)
    (fun e ↦ (hqj e).2.2.1) (fun e ↦ (hqj e).2.2.2)
    (fun e ↦ (hfj e).2.2.1) (fun e ↦ (hfj e).2.2.2)

/-- The upper scalar profile of the physical generator with a fixed cutoff
on its reciprocal part. The free part is kept at every covector. -/
@[expose] noncomputable def cutoffHighSignedProfile (χ : ℝ → ℝ)
    (H V : ℝ) (lam : Space × Space → ℝ) (w : Space × Space) : ℂ :=
  ((lam w + χ (H * lam w) * (V / H ^ 2 / lam w) : ℝ) : ℂ)

/-- The fixed cutoff is locally inactive throughout a high test whose
magnitude has passed the upper end of the cutoff transition. -/
theorem cutoffHighSignedProfile_eventuallyEq {χ : ℝ → ℝ} {H V k₀ : ℝ}
    {lam : Space × Space → ℝ} {w : Space × Space} (hl : ContinuousAt lam w)
    (hχ : ∀ k, k₀ < k → χ k = 1) (hw : k₀ < H * lam w) :
    cutoffHighSignedProfile χ H V lam =ᶠ[𝓝 w]
      fun z ↦ (highSignedProfile H V (lam z) : ℂ) := by
  filter_upwards [(hl.const_mul H).eventually (lt_mem_nhds hw)] with z hz
  simp only [cutoffHighSignedProfile, highSignedProfile, hχ _ hz, one_mul]

/-- Comparison measure for the compact symbol and the spatially constant
Fourier multiplier at zero shift. -/
@[expose] noncomputable def signedAtomShiftMeasure : Measure Space :=
  Measure.dirac 0 + radianShiftMeasure

/-- The zero-shift atom represents the exterior. The remaining density is the
spatial Fourier transform of the compact perturbation in radian coordinates. -/
@[expose] noncomputable def signedAtomShiftAmplitude (p : Space → ℂ)
    (a : Space → Space → ℂ) (z ξ : Space) : ℂ := by
  classical
  exact if z = 0 then p ξ else windowSpatialFourier a ((2 * Real.pi : ℝ)⁻¹ • z) ξ

private theorem signed_radian_ne_zero_ae : ∀ᵐ z ∂radianShiftMeasure, z ≠ 0 := by
  have hm : Measurable (fun x : Space ↦ (2 * Real.pi : ℝ) • x) :=
    continuous_const_smul _ |>.measurable
  rw [ae_iff]
  simp only [not_ne_iff]
  unfold radianShiftMeasure
  change (Measure.map _ volume) ({0} : Set Space) = 0
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpre : (fun x : Space ↦ (2 * Real.pi : ℝ) • x) ⁻¹' {0} = {0} := by
    ext x
    simp [smul_eq_zero, hc]
  rw [hpre, measure_singleton]

/-- The atom and Fourier density synthesize the physical exterior plus
the compact perturbation. -/
theorem weylShiftSymbol_signedAtomShiftAmplitude {a : Space → Space → ℂ}
    (p : Space → ℂ) (y ξ : Space)
    (ha : ContDiff ℝ 8 (fun x ↦ a x ξ)) (hs : HasCompactSupport (fun x ↦ a x ξ)) :
    Integrable (fun z ↦ signedAtomShiftAmplitude p a z ξ) signedAtomShiftMeasure ∧
    weylShiftSymbol signedAtomShiftMeasure (signedAtomShiftAmplitude p a) y ξ = p ξ + a y ξ := by
  classical
  obtain ⟨hi, he⟩ := weylShiftSymbol_radian_window_fourier y ξ ha hs
  have hAE : (fun z ↦ windowSpatialFourier a ((2 * Real.pi : ℝ)⁻¹ • z) ξ)
      =ᵐ[radianShiftMeasure] fun z ↦ signedAtomShiftAmplitude p a z ξ :=
    signed_radian_ne_zero_ae.mono fun z hz ↦ (ite_eq_right hz).symm
  have hd : Integrable (fun z ↦ signedAtomShiftAmplitude p a z ξ) (Measure.dirac 0) :=
    integrable_dirac eNorm_lt_top
  have hr := hi.congr hAE
  refine ⟨hd.add_measure hr, ?_⟩
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hphase {μ : Measure Space} (h : Integrable (fun z ↦ signedAtomShiftAmplitude p a z ξ) μ) :
      Integrable (fun z ↦ radianPhase y z * signedAtomShiftAmplitude p a z ξ) μ :=
    h.norm.mono' (hp.aestronglyMeasurable.mul h.aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul, norm_radianPhase, one_mul])
  rw [weylShiftSymbol, signedAtomShiftMeasure, integral_add_measure (hphase hd) (hphase hr),
    integral_dirac, ← he]
  congr 1
  · simp [radianPhase, signedAtomShiftAmplitude]
  · exact integral_congr_ae (hAE.mono fun z hz ↦ congrArg (radianPhase y z * ·) hz.symm)

/-- The free Hamilton symbol at one spatial slice. -/
@[expose] noncomputable def highSignedFreeSymbol (lam : Space × Space → ℝ)
    (Q : Space × Space → ℂ) (y ξ : Space) : ℂ :=
  -(1 / 2 : ℂ) * highSignedHamilton (fun w ↦ (lam w : ℂ)) Q (y, ξ)

/-- The spatial potential correction to the first signed Weyl term. -/
@[expose] noncomputable def highSignedPotentialSymbol (H V : ℝ)
    (lam : Space × Space → ℝ) (Q : Space × Space → ℂ) (y ξ : Space) : ℂ :=
  ((V / (2 * (H * lam (y, ξ)) ^ 2) : ℝ) : ℂ) *
    highSignedHamilton (fun w ↦ (lam w : ℂ)) Q (y, ξ)

/-- The radian Fourier amplitude of a compact symbol, without a shift atom. -/
@[expose] noncomputable def signedCompactAmplitude (a : Space → Space → ℂ)
    (z ξ : Space) : ℂ :=
  windowSpatialFourier a ((2 * Real.pi : ℝ)⁻¹ • z) ξ

private theorem measurable_signedCompactAmplitude {a : Space → Space → ℂ}
    (ha : Measurable (Function.uncurry a)) :
    Measurable (Function.uncurry (signedCompactAmplitude a)) := by
  let b (w : Space × Space) : Space × Space := ((2 * Real.pi : ℝ)⁻¹ • w.1, w.2)
  have hb : Measurable b :=
    (measurable_fst.fun_const_smul ((2 * Real.pi : ℝ)⁻¹)).prodMk measurable_snd
  have he : Function.uncurry (signedCompactAmplitude a) =
      Function.uncurry (windowSpatialFourier a) ∘ b := rfl
  rw [he]
  exact (measurable_window_spatial_fourier ha).comp hb

private theorem contDiff_highSignedHamilton {F Q : Space × Space → ℂ}
    (hF : ContDiff ℝ ∞ F) (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (highSignedHamilton F Q) := by
  have hD {u : Space × Space → ℂ} (hu : ContDiff ℝ ∞ u) (e : Space × Space) :
      ContDiff ℝ ∞ (fun w ↦ fderiv ℝ u w e) :=
    (hu.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ from le_rfl)).clm_apply contDiff_const
  unfold highSignedHamilton
  apply ContDiff.sum
  intro i hi
  exact ((hD hF _).mul (hD hQ _)).sub ((hD hF _).mul (hD hQ _))

private theorem highSignedHamilton_tsupport_subset {F Q : Space × Space → ℂ}
    (ξ : Space) :
    tsupport (fun y ↦ highSignedHamilton F Q (y, ξ)) ⊆
      (fun y : Space ↦ (y, ξ)) ⁻¹' tsupport Q := by
  refine closure_minimal ?_ ((isClosed_tsupport Q).preimage
    (continuous_id.prodMk continuous_const))
  intro y hy
  change (y, ξ) ∈ tsupport Q
  by_contra hyQ
  apply hy
  change highSignedHamilton F Q (y, ξ) = 0
  have he : fderiv ℝ Q (y, ξ) = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hyQ).fderiv_eq]
    simp
  simp [highSignedHamilton, he]

/-- Uniform relative spatial magnitude jets and uniform spatial jets of the
free Hamilton symbol yield an integrable inverse-square potential envelope.
Both estimates are uniform over all covectors. -/
theorem exists_signedCompactAmplitude_potential_bound
    {K : Set Space} (hK : IsCompact K) {D : ℝ} (hD : 1 ≤ D) :
    ∃ A : Space → ℝ, (∀ z, 0 ≤ A z) ∧ Integrable A radianShiftMeasure ∧
      Integrable (fun z ↦ ‖z‖ ^ 2 * A z) radianShiftMeasure ∧
      ∀ {lam : Space × Space → ℝ} {Q : Space × Space → ℂ}
        {H V B eta N : ℝ}, 0 ≤ B → 0 < eta * N →
        ContDiff ℝ ∞ lam → ContDiff ℝ ∞ Q → (∀ w, 0 < H * lam w) →
        (∀ w ∈ tsupport Q, w.1 ∈ K) →
        (∀ w ∈ tsupport Q, eta * N ≤ H * lam w) →
        (∀ w ∈ tsupport Q, ∀ i, 1 ≤ i → i ≤ 8 →
          ‖iteratedFDeriv ℝ i (fun y ↦ H * lam (y, w.2)) w.1‖ ≤ D * (H * lam w)) →
        (∀ ξ n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n
          (fun x ↦ highSignedHamilton (fun w ↦ (lam w : ℂ)) Q (x, ξ)) y‖ ≤ B) →
        ∀ z ξ, ‖signedCompactAmplitude (highSignedPotentialSymbol H V lam Q) z ξ‖ ≤
          (eta * N)⁻¹ ^ 2 * (|V| * B * A z) := by
  obtain ⟨W, hW, hi, hi₂, henv⟩ := exists_high_signed_potential_envelope_of_magnitude hK hD
  obtain ⟨hAi, hAi₂⟩ := integrable_radian_shift_envelope hi hi₂
  refine ⟨_, fun z ↦ hW _, hAi, hAi₂, ?_⟩
  intro lam Q H V B eta N hB hpos hlam hQ hk hs hbig hd hg z ξ
  have hG := contDiff_highSignedHamilton (Complex.ofRealCLM.contDiff.comp hlam) hQ
  exact henv (k := fun y ξ ↦ H * lam (y, ξ))
    (g := fun y ξ ↦ highSignedHamilton (fun w ↦ (lam w : ℂ)) Q (y, ξ))
    (V := V) hB hpos
    (fun ξ ↦ contDiff_const.mul (hlam.comp (contDiff_id.prodMk contDiff_const)))
    (fun y ξ ↦ hk (y, ξ))
    (fun ξ ↦ hG.comp (contDiff_id.prodMk contDiff_const))
    (fun ξ y hy ↦ hs (y, ξ) (highSignedHamilton_tsupport_subset ξ hy))
    (fun ξ y hy ↦ hbig (y, ξ) (highSignedHamilton_tsupport_subset ξ hy))
    (fun ξ i hi hi' y hy ↦ hd (y, ξ) (highSignedHamilton_tsupport_subset ξ hy) i hi hi')
    hg ((2 * Real.pi : ℝ)⁻¹ • z) ξ

private theorem hasCompactSupport_highSignedHamilton_slice {K : Set Space}
    (hK : IsCompact K) {Q F : Space × Space → ℂ} (hs : ∀ w ∈ tsupport Q, w.1 ∈ K)
    (ξ : Space) : HasCompactSupport (fun y ↦ highSignedHamilton F Q (y, ξ)) :=
  hK.of_isClosed_subset (isClosed_tsupport _)
    (fun y hy ↦ hs (y, ξ) (highSignedHamilton_tsupport_subset ξ hy))

/-- The first signed correction reconstructs as the two actual compact spatial
Fourier amplitudes. The low cutoff is inactive by the high support condition. -/
theorem weyl_pair_shift_symbol_high_signed_compact_reconstruction
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {Q : Space × Space → ℂ} {lam : Space × Space → ℝ}
    {K : Set Space} {H V k₀ : ℝ} {χ : ℝ → ℝ}
    (hK : IsCompact K) (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hQ : ContDiff ℝ ∞ Q) (hlam : ContDiff ℝ ∞ lam) (hχd : ContDiff ℝ ∞ χ)
    (hqrec : ∀ y ξ, weylShiftSymbol μ q y ξ = Q (y, ξ))
    (hfrec : ∀ y ξ, weylShiftSymbol ν f y ξ = cutoffHighSignedProfile χ H V lam (y, ξ))
    (hH : H ≠ 0) (hl : ∀ w, lam w ≠ 0)
    (hχ : ∀ k, k₀ < k → χ k = 1)
    (hs : ∀ w ∈ tsupport Q, w.1 ∈ K)
    (hbig : ∀ w ∈ tsupport Q, k₀ < H * lam w)
    (y ξ : Space) :
    weylPairShiftSymbol μ ν (fun p x ↦
      weylPairPoissonAmplitude q (fun z η ↦ (Complex.I / 2) * f z η) p x / Complex.I) y ξ =
      weylShiftSymbol radianShiftMeasure (signedCompactAmplitude (highSignedFreeSymbol lam Q)) y ξ +
      weylShiftSymbol radianShiftMeasure
        (signedCompactAmplitude (highSignedPotentialSymbol H V lam Q)) y ξ := by
  have hF : ContDiff ℝ ∞ (cutoffHighSignedProfile χ H V lam) := by
    apply Complex.ofRealCLM.contDiff.comp
    exact hlam.add ((hχd.comp (contDiff_const.mul hlam)).mul (contDiff_const.div hlam hl))
  have hG := contDiff_highSignedHamilton (Complex.ofRealCLM.contDiff.comp hlam) hQ
  have hg := hG.comp (contDiff_id.prodMk (contDiff_const (c := ξ)))
  have hc := hasCompactSupport_highSignedHamilton_slice hK
    (F := fun w ↦ (lam w : ℂ)) hs ξ
  have ha : ContDiff ℝ ∞ (fun x ↦ (((V / (2 * (H * lam (x, ξ)) ^ 2) : ℝ) : ℂ))) := by
    apply Complex.ofRealCLM.contDiff.comp
    refine contDiff_const.div
      (contDiff_const.mul ((contDiff_const.mul (hlam.comp
        (contDiff_id.prodMk contDiff_const))).pow 2)) (fun x ↦ ?_)
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero hH (hl (x, ξ))))
  unfold signedCompactAmplitude
  rw [(weylShiftSymbol_radian_window_fourier (g := highSignedFreeSymbol lam Q) y ξ
    ((contDiff_const.mul hg).of_le (by simp)) hc.mul_left).2,
    (weylShiftSymbol_radian_window_fourier (g := highSignedPotentialSymbol H V lam Q) y ξ
    ((ha.mul hg).of_le (by simp)) hc.mul_left).2]
  exact weyl_pair_shift_symbol_high_signed_of_synthesis hq hf hμ hν
    (hQ.differentiable (by simp)) (hF.differentiable (by simp)) hqrec hfrec hH hl
    (hlam.differentiable (by simp))
    (fun w hw ↦ cutoffHighSignedProfile_eventuallyEq hlam.continuous.continuousAt hχ (hbig w hw)) y ξ

/-- Polynomial weight of the continuous part of the signed shift measure. -/
@[expose] noncomputable def signedShiftWeight (z : Space) : ℝ≥0 :=
  ⟨(japaneseBracket z ^ (12 : ℕ))⁻¹, inv_nonneg.mpr (by positivity [japaneseBracket_pos z])⟩

private theorem measurable_signedShiftWeight : Measurable signedShiftWeight := by
  have h : Measurable (fun z : Space ↦ (japaneseBracket z ^ (12 : ℕ))⁻¹) :=
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const 12).inv
  have he : signedShiftWeight = (fun z ↦ ((japaneseBracket z ^ (12 : ℕ))⁻¹).toNNReal) := by
    funext z
    apply NNReal.eq
    exact (Real.coe_toNNReal _ (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _))).symm
  rw [he]
  exact h.real_toNNReal

/-- A common finite shift measure for the high test and cutoff generator,
with a separate atom for the exterior and a polynomial weight on the compact
part. -/
@[expose] noncomputable def highSignedShiftMeasure : Measure Space :=
  Measure.dirac 0 + radianShiftMeasure.withDensity (fun z ↦ signedShiftWeight z)

/-- The compact Fourier density is divided by the chosen shift weight. The
value at the atom is exactly the spatially constant exterior. -/
@[expose] noncomputable def highSignedShiftAmplitude (p : Space → ℂ)
    (a : Space → Space → ℂ) (z ξ : Space) : ℂ :=
  (japaneseBracket z ^ (12 : ℕ)) • signedAtomShiftAmplitude p a z ξ

/-- The common finite shift measure has the moment required by the
order-minus-one Weyl remainder. -/
theorem integrable_highSignedShiftMeasure_moment :
    Integrable (weylPairMoment (-1) (-1)) highSignedShiftMeasure := by
  unfold highSignedShiftMeasure
  refine (integrable_dirac eNorm_lt_top).add_measure ?_
  apply (integrable_withDensity_iff_integrable_smul measurable_signedShiftWeight).2
  have hi : Integrable (fun z : Space ↦ (2 : ℝ) ^ 7 * japaneseBracket z ^ (-5 : ℤ))
      radianShiftMeasure := by
    unfold radianShiftMeasure
    apply measurableEmbedding_radianShift.integrable_map_iff.mpr
    exact (integrable_comp_smul_iff volume _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)).2
      (integrable_weyl_moment_majorant.const_mul _)
  apply hi.congr
  refine .of_forall fun z ↦ ?_
  change (2 : ℝ)^7 * japaneseBracket z ^ (-5 : ℤ) =
    (japaneseBracket z ^ (12 : ℕ))⁻¹ * weylPairMoment (-1) (-1) z
  have hpow : (6 : ℝ) + |(-1 : ℝ) - -1| + |-1| = (7 : ℕ) := by norm_num
  rw [weylPairMoment, hpow, Real.rpow_natCast, mul_pow]
  have he : japaneseBracket z ^ (-5 : ℤ) =
      (japaneseBracket z ^ (12 : ℕ))⁻¹ * japaneseBracket z ^ (7 : ℕ) := by
    rw [← zpow_natCast (japaneseBracket z) 12, ← zpow_natCast (japaneseBracket z) 7,
      ← zpow_neg, ← zpow_add₀ (japaneseBracket_pos z).ne']
    rfl
  rw [he, mul_left_comm]

/-- The polynomial normalization of the shift measure preserves synthesis of
the actual compact symbol and its exterior. -/
theorem weylShiftSymbol_highSignedShiftAmplitude {a : Space → Space → ℂ}
    (p : Space → ℂ) (y ξ : Space)
    (ha : ContDiff ℝ 8 (fun x ↦ a x ξ)) (hs : HasCompactSupport (fun x ↦ a x ξ)) :
    Integrable (fun z ↦ highSignedShiftAmplitude p a z ξ) highSignedShiftMeasure ∧
    weylShiftSymbol highSignedShiftMeasure (highSignedShiftAmplitude p a) y ξ = p ξ + a y ξ := by
  have hcancel (z : Space) : (signedShiftWeight z : ℝ≥0) • highSignedShiftAmplitude p a z ξ =
      signedAtomShiftAmplitude p a z ξ := by
    change (japaneseBracket z ^ (12 : ℕ))⁻¹ •
      ((japaneseBracket z ^ (12 : ℕ)) • signedAtomShiftAmplitude p a z ξ) = _
    exact inv_smul_smul₀ (pow_ne_zero _ (japaneseBracket_pos z).ne') _
  have hatom : highSignedShiftAmplitude p a 0 ξ = signedAtomShiftAmplitude p a 0 ξ := by
    simp [highSignedShiftAmplitude, japaneseBracket]
  obtain ⟨hi, he⟩ := weylShiftSymbol_signedAtomShiftAmplitude p y ξ ha hs
  rw [signedAtomShiftMeasure, integrable_add_measure] at hi
  have hr : Integrable (fun z ↦ highSignedShiftAmplitude p a z ξ)
      (radianShiftMeasure.withDensity (fun z ↦ signedShiftWeight z)) :=
    (integrable_withDensity_iff_integrable_smul measurable_signedShiftWeight).2
      (hi.2.congr (.of_forall fun z ↦ (hcancel z).symm))
  have hd : Integrable (fun z ↦ highSignedShiftAmplitude p a z ξ) (Measure.dirac 0) :=
    integrable_dirac eNorm_lt_top
  refine ⟨hd.add_measure hr, ?_⟩
  rw [← he]
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hphase {μ : Measure Space} {a : Space → ℂ} (h : Integrable a μ) :
      Integrable (fun z ↦ radianPhase y z * a z) μ :=
    h.norm.mono' (hp.aestronglyMeasurable.mul h.aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul, norm_radianPhase, one_mul])
  rw [weylShiftSymbol, highSignedShiftMeasure, integral_add_measure (hphase hd) (hphase hr),
    integral_dirac, integral_withDensity_eq_integral_smul measurable_signedShiftWeight,
    weylShiftSymbol, signedAtomShiftMeasure, integral_add_measure (hphase hi.1) (hphase hi.2),
    integral_dirac, hatom]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change signedShiftWeight z • (radianPhase y z * highSignedShiftAmplitude p a z ξ) = _
    rw [← mul_smul_comm, hcancel]

private theorem japaneseBracket_radian_le (l : Space) :
    japaneseBracket ((2 * Real.pi : ℝ) • l) ≤ (2 * Real.pi) * japaneseBracket l := by
  have hc : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hc' : 0 ≤ 2 * Real.pi := zero_le_one.trans hc
  rw [japaneseBracket, japaneseBracket, norm_smul, Real.norm_of_nonneg hc']
  refine (Real.sqrt_le_iff).2 ?_
  constructor
  · positivity
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖l‖ ^ 2)]
  nlinarith only [one_le_pow₀ hc (n := 2)]

private theorem signedShiftWeight_fourier_bound {E : Type*} [NormedAddCommGroup E]
    {a : Space → E} {B : ℝ} (z : Space)
    (h : ∀ l, ‖a l‖ ≤ B * japaneseBracket l ^ (-12 : ℤ)) :
    japaneseBracket z ^ (12 : ℕ) *
      ‖a ((2 * Real.pi : ℝ)⁻¹ • z)‖ ≤ (2 * Real.pi) ^ (12 : ℕ) * B := by
  let l := (2 * Real.pi : ℝ)⁻¹ • z
  have hz : (2 * Real.pi : ℝ) • l = z := smul_inv_smul₀ (by positivity) z
  have hle := japaneseBracket_radian_le l
  rw [hz] at hle
  calc
    _ ≤ ((2 * Real.pi) * japaneseBracket l) ^ (12 : ℕ) * ‖a l‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (japaneseBracket_pos _).le hle _) (norm_nonneg _)
    _ ≤ ((2 * Real.pi) * japaneseBracket l) ^ (12 : ℕ) *
        (B * japaneseBracket l ^ (-12 : ℤ)) :=
      mul_le_mul_of_nonneg_left (h l) (by positivity [japaneseBracket_pos l])
    _ = _ := by
      rw [mul_pow, show (-12 : ℤ) = -(12 : ℤ) by rfl, zpow_neg]
      field_simp [ne_of_gt (japaneseBracket_pos l)]

private noncomputable def signedFourierConstant (K : Set Space) : ℝ :=
  2 ^ (12 : ℕ) * (1 + 2 ^ (12 : ℕ)) * (13 : ℝ) * volume.real K

private theorem signedFourierConstant_nonneg (K : Set Space) : 0 ≤ signedFourierConstant K := by
  unfold signedFourierConstant
  positivity

private theorem norm_signed_fourier_le {K : Set Space} (hK : IsCompact K)
    {a : Space → ℂ} {M : ℝ}
    (ha : ContDiff ℝ 12 a) (hs : tsupport a ⊆ K)
    (hb : ∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n a y‖ ≤ M) (l : Space) :
    ‖𝓕 a l‖ ≤ signedFourierConstant K * M * japaneseBracket l ^ (-12 : ℤ) := by
  rw [show (-12 : ℤ) = -(12 : ℤ) by rfl, zpow_neg,
    ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (japaneseBracket_pos l) (12 : ℕ))).2
  rw [mul_comm (‖𝓕 a l‖)]
  simpa only [signedFourierConstant, Nat.reduceAdd, Nat.cast_ofNat] using
    join_cycle_pow_mul_norm_fourier_le hK 12 ha hs hb l

private theorem norm_signed_fourier_clm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E]
    {K : Set Space} (hK : IsCompact K) {a : Space → Space →L[ℝ] E} {M : ℝ}
    (ha : ContDiff ℝ 12 a) (hs : tsupport a ⊆ K) (hM : 0 ≤ M)
    (hb : ∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n a y‖ ≤ M)
    (hscalar : ∀ (b : Space → E) (L : ℝ), 0 ≤ L → ContDiff ℝ 12 b → tsupport b ⊆ K →
      (∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n b y‖ ≤ L) →
      ∀ l, ‖𝓕 b l‖ ≤ signedFourierConstant K * L * japaneseBracket l ^ (-12 : ℤ))
    (l : Space) :
    ‖𝓕 a l‖ ≤ signedFourierConstant K * M * japaneseBracket l ^ (-12 : ℤ) := by
  apply norm_fourier_window_clm_le
    (ha.continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) hs))
    l (by positivity [signedFourierConstant_nonneg K, japaneseBracket_pos l])
  intro e
  have hse : tsupport (fun y ↦ a y e) ⊆ K := by
    refine closure_minimal (fun y hy ↦ hs (subset_tsupport _ ?_)) hK.isClosed
    exact fun h ↦ hy (by change a y e = 0; simp [h])
  calc
    _ ≤ signedFourierConstant K * (‖e‖ * M) * japaneseBracket l ^ (-12 : ℤ) :=
      hscalar _ _ (mul_nonneg (norm_nonneg _) hM) (ha.clm_apply contDiff_const) hse
        (fun n hn y ↦ (norm_iteratedFDeriv_clm_apply_const (c := e) ha.contDiffAt
          (by exact_mod_cast hn)).trans
            (mul_le_mul_of_nonneg_left (hb n hn y) (norm_nonneg _))) l
    _ = _ := by ring

private theorem signed_compact_bounds {K : Set Space} (hK : IsCompact K)
    {a : Space → Space → ℂ} {L j : ℝ} (hL : 0 ≤ L)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (hs : ∀ ξ, tsupport (fun y ↦ a y ξ) ⊆ K)
    (h₀ : ∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ a x ξ) y‖ ≤
      L * japaneseBracket ξ ^ j)
    (h₁ : ∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (a x) ξ) y‖ ≤
      L * japaneseBracket ξ ^ (j - 1))
    (h₂ : ∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (a x)) ξ) y‖ ≤
      L * japaneseBracket ξ ^ (j - 2))
    (l ξ : Space) :
    ‖windowSpatialFourier a l ξ‖ ≤ signedFourierConstant K *
      (L * japaneseBracket ξ ^ j) * japaneseBracket l ^ (-12 : ℤ) ∧
    ‖fderiv ℝ (windowSpatialFourier a l) ξ‖ ≤ signedFourierConstant K *
      (L * japaneseBracket ξ ^ (j - 1)) * japaneseBracket l ^ (-12 : ℤ) ∧
    ‖fderiv ℝ (fderiv ℝ (windowSpatialFourier a l)) ξ‖ ≤ signedFourierConstant K *
      (L * japaneseBracket ξ ^ (j - 2)) * japaneseBracket l ^ (-12 : ℤ) := by
  have hz (y : Space) (hy : y ∉ K) : a y = 0 := by
    funext ξ
    exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ a x ξ) (fun h ↦ hy (hs ξ h))
  have hs₁ : tsupport (fun y ↦ fderiv ℝ (a y) ξ) ⊆ K :=
    closure_minimal (fun y hy ↦ by
      by_contra h
      exact hy (by simp only [hz y h, fderiv_zero, Pi.zero_apply])) hK.isClosed
  have hs₂ : tsupport (fun y ↦ fderiv ℝ (fderiv ℝ (a y)) ξ) ⊆ K :=
    closure_minimal (fun y hy ↦ by
      by_contra h
      exact hy (by simp only [hz y h, fderiv_zero, Pi.zero_apply])) hK.isClosed
  have ha₁ := contDiff_window_z_fderiv ha
  have ha₂ := contDiff_window_z_fderiv (q := fun y ↦ fderiv ℝ (a y)) ha₁
  obtain ⟨hd, hd₂⟩ := window_spatial_fourier_z_derivatives hK ha hs l ξ
  rw [hd.fderiv, hd₂.fderiv]
  exact ⟨norm_signed_fourier_le hK
      ((ha.of_le (by simp : (12 : ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk contDiff_const))
      (hs ξ) (fun n hn y ↦ h₀ n hn y ξ) l,
    norm_signed_fourier_clm_le hK
      ((ha₁.of_le (by simp : (12 : ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk contDiff_const))
      hs₁ (by positivity [japaneseBracket_pos ξ]) (fun n hn y ↦ h₁ n hn y ξ)
      (fun _ _ _ hb hs hj ↦ norm_signed_fourier_le hK hb hs hj) l,
    norm_signed_fourier_clm_le hK
      ((ha₂.of_le (by simp : (12 : ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk contDiff_const))
      hs₂ (by positivity [japaneseBracket_pos ξ]) (fun n hn y ↦ h₂ n hn y ξ)
      (fun _ _ hB hb hs hj ↦ norm_signed_fourier_clm_le hK hb hs hB hj
        (fun _ _ _ hc ht hk ↦ norm_signed_fourier_le hK hc ht hk)) l⟩

private theorem measurable_highSignedShiftAmplitude {a : Space → Space → ℂ} {p : Space → ℂ}
    (ha : Measurable (Function.uncurry a)) (hp : Measurable p) :
    Measurable (Function.uncurry (highSignedShiftAmplitude p a)) := by
  classical
  let k (w : Space × Space) : ℝ := japaneseBracket w.1 ^ (12 : ℕ)
  have hk : Measurable k :=
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.pow_const 12).comp
      measurable_fst
  let b (w : Space × Space) := ((2 * Real.pi : ℝ)⁻¹ • w.1, w.2)
  have hb : Measurable b := (measurable_fst.fun_const_smul _).prodMk measurable_snd
  have hc : Measurable (fun w : Space × Space ↦
      windowSpatialFourier a (b w).1 (b w).2) :=
    (measurable_window_spatial_fourier ha).comp hb
  have hd : Measurable (fun w : Space × Space ↦
      if w.1 = 0 then p w.2 else windowSpatialFourier a (b w).1 (b w).2) :=
    (hp.comp measurable_snd).ite (measurableSet_eq_fun measurable_fst measurable_const) hc
  exact hk.smul hd

/-- Spatial jets through order twelve and covector jets through order two
give uniform amplitude coefficients for the compact Fourier part and the
zero-shift exterior. The coefficient is independent of the covector scale. -/
theorem exists_highSignedShiftAmplitude_bounds {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Space → Space → ℂ} {p : Space → ℂ} {L j : ℝ}, 0 ≤ L →
      ContDiff ℝ ∞ (Function.uncurry a) → (∀ ξ, tsupport (fun y ↦ a y ξ) ⊆ K) →
      (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ a x ξ) y‖ ≤
        L * japaneseBracket ξ ^ j) →
      (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (a x) ξ) y‖ ≤
        L * japaneseBracket ξ ^ (j - 1)) →
      (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (a x)) ξ) y‖ ≤
        L * japaneseBracket ξ ^ (j - 2)) →
      ContDiff ℝ 2 p →
      (∀ ξ, ‖p ξ‖ ≤ L * japaneseBracket ξ ^ j) →
      (∀ ξ, ‖fderiv ℝ p ξ‖ ≤ L * japaneseBracket ξ ^ (j - 1)) →
      (∀ ξ, ‖fderiv ℝ (fderiv ℝ p) ξ‖ ≤ L * japaneseBracket ξ ^ (j - 2)) →
      ∃ b : WeylAmplitudeBounds (highSignedShiftAmplitude p a) j,
        b.C₀ = C * L ∧ b.C₁ = C * L ∧ b.C₂ = C * L := by
  classical
  let D : ℝ := (2 * Real.pi) ^ (12 : ℕ) * signedFourierConstant K
  have hD : 0 ≤ D := by dsimp [D]; positivity [signedFourierConstant_nonneg K]
  refine ⟨1 + D, by positivity, ?_⟩
  intro a p L j hL ha hs h₀ h₁ h₂ hp hp₀ hp₁ hp₂
  have hdiff (l ξ : Space) := window_spatial_fourier_z_derivatives hK ha hs l ξ
  have hreg (l : Space) : ContDiff ℝ 2 (windowSpatialFourier a l) := by
    have hfirst : Differentiable ℝ (windowSpatialFourier a l) :=
      fun ξ ↦ (hdiff l ξ).1.differentiableAt
    have hsecond : Differentiable ℝ (fderiv ℝ (windowSpatialFourier a l)) :=
      fun ξ ↦ (hdiff l ξ).2.differentiableAt
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨hfirst, by simp, contDiff_one_iff_fderiv.mpr ⟨hsecond, ?_⟩⟩
    have ha₂ := contDiff_window_z_fderiv (q := fun y ↦ fderiv ℝ (a y))
      (contDiff_window_z_fderiv ha)
    have hz (y : Space) (hy : y ∉ K) : a y = 0 := by
      funext ξ
      exact image_eq_zero_of_notMem_tsupport (f := fun x ↦ a x ξ) (fun h ↦ hy (hs ξ h))
    rw [show fderiv ℝ (fderiv ℝ (windowSpatialFourier a l)) =
      (fun ξ ↦ 𝓕 (fun y ↦ fderiv ℝ (fderiv ℝ (a y)) ξ) l) from
      funext fun ξ ↦ (hdiff l ξ).2.fderiv]
    exact (show Differentiable ℝ (fun ξ ↦ 𝓕 (fun y ↦ fderiv ℝ (fderiv ℝ (a y)) ξ) l) from
      fun ξ ↦ (hasFDerivAt_window_fourier (q := fun y ↦ fderiv ℝ (fderiv ℝ (a y))) hK
        (ha₂.of_le (by simp)) (fun y hy z ↦ by
          simp only [hz y hy, fderiv_zero, Pi.zero_apply]) l ξ).differentiableAt).continuous
  have hzero : highSignedShiftAmplitude p a 0 = p := by
    funext ξ
    simp [highSignedShiftAmplitude, signedAtomShiftAmplitude, japaneseBracket]
  have hne (z : Space) (hz : z ≠ 0) :
      highSignedShiftAmplitude p a z =
        (japaneseBracket z ^ (12 : ℕ)) • windowSpatialFourier a ((2 * Real.pi : ℝ)⁻¹ • z) := by
    funext ξ
    simp only [highSignedShiftAmplitude, signedAtomShiftAmplitude, ite_eq_right hz, Pi.smul_apply]
  have hmeas := measurable_highSignedShiftAmplitude ha.continuous.measurable hp.continuous.measurable
  have hb (z : Space) : ContDiff ℝ 2 (highSignedShiftAmplitude p a z) := by
    by_cases hz : z = 0
    · rwa [hz, hzero]
    · rw [hne z hz]
      exact contDiff_const.smul (hreg _)
  have hcompact (z ξ : Space) :=
    signed_compact_bounds hK hL ha hs h₀ h₁ h₂ z ξ
  have hpow (k : ℝ) (ξ : Space) : 0 ≤ L * japaneseBracket ξ ^ k :=
    mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
  have hsmall (k : ℝ) (ξ : Space) :
      L * japaneseBracket ξ ^ k ≤ ((1 + D) * L) * japaneseBracket ξ ^ k := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (hpow k ξ) (le_add_of_nonneg_right hD)
  have hlarge (k : ℝ) (ξ : Space) :
      (2 * Real.pi) ^ (12 : ℕ) * (signedFourierConstant K * (L * japaneseBracket ξ ^ k)) ≤
        ((1 + D) * L) * japaneseBracket ξ ^ k := by
    rw [← mul_assoc, show (2 * Real.pi) ^ (12 : ℕ) * signedFourierConstant K = D from rfl,
      mul_assoc _ L]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hpow k ξ)
  let b : WeylAmplitudeBounds (highSignedShiftAmplitude p a) j := {
    measurable := hmeas
    contDiff := hb
    C₀ := (1 + D) * L
    C₁ := (1 + D) * L
    C₂ := (1 + D) * L
    norm_le := fun z ξ ↦ by
      by_cases hz : z = 0
      · rw [hz, hzero]
        exact (hp₀ ξ).trans (hsmall _ ξ)
      · rw [hne z hz, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos z).le _)]
        exact (signedShiftWeight_fourier_bound z (fun l ↦ (hcompact l ξ).1)).trans (hlarge _ ξ)
    norm_fderiv_le := fun z ξ ↦ by
      by_cases hz : z = 0
      · rw [hz, hzero]
        exact (hp₁ ξ).trans (hsmall _ ξ)
      · rw [hne z hz, fderiv_const_smul_field, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos z).le _)]
        exact (signedShiftWeight_fourier_bound z (fun l ↦ (hcompact l ξ).2.1)).trans (hlarge _ ξ)
    norm_second_fderiv_le := fun z ξ ↦ by
      by_cases hz : z = 0
      · rw [hz, hzero]
        exact (hp₂ ξ).trans (hsmall _ ξ)
      · rw [hne z hz]
        simp_rw [fderiv_const_smul_field]
        rw [Pi.smul_apply]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos z).le _)]
        exact (signedShiftWeight_fourier_bound
          (a := fun l ↦ fderiv ℝ (fderiv ℝ (windowSpatialFourier a l)) ξ)
          z (fun l ↦ (hcompact l ξ).2.2)).trans (hlarge _ ξ) }
  exact ⟨b, rfl, rfl, rfl⟩

/-- Eight spatial jets of a compact family give a single integrable envelope
for its Fourier amplitudes, uniform in the unbounded covector variable. -/
theorem exists_signedCompactAmplitude_bound {K : Set Space} (hK : IsCompact K) :
    ∃ A : Space → ℝ, (∀ z, 0 ≤ A z) ∧ Integrable A radianShiftMeasure ∧
      Integrable (fun z ↦ ‖z‖ ^ 2 * A z) radianShiftMeasure ∧
      ∀ {a : Space → Space → ℂ}, (∀ ξ, ContDiff ℝ ∞ (fun y ↦ a y ξ)) →
      (∀ ξ, tsupport (fun y ↦ a y ξ) ⊆ K) →
      (∀ {L : ℝ}, 0 ≤ L →
        (∀ n ≤ 8, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ a x ξ) y‖ ≤ L) →
        ∀ z ξ, ‖signedCompactAmplitude a z ξ‖ ≤ L * A z) := by
  obtain ⟨C, _, _, _, henv⟩ := exists_window_spatial_fourier_envelopes hK
  let W (l : Space) := C * 1 * japaneseBracket l ^ (-8 : ℤ)
  have hw : ∀ (a : Space → ℂ), ContDiff ℝ ∞ a → tsupport a ⊆ K →
      (∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n a y‖ ≤ 1) →
      ∃ U : Space → ℝ, (∀ l, U l = W l) ∧ (∀ l, 0 ≤ U l) ∧
        Integrable U ∧ Integrable (fun l ↦ ‖l‖ ^ 2 * U l) ∧
        ∀ l, ‖windowSpatialFourier (fun y _ ↦ a y) l 0‖ ≤ U l := by
    intro a ha hs hb
    obtain ⟨U, _, he, _, _, hp, hbound, hi, hi₂, _, _, _⟩ :=
      henv (q := fun y _ ↦ a y) (by norm_num : (0 : ℝ) ≤ 1)
        (ha.comp contDiff_fst) (fun _ ↦ hs) (fun n hn y _ ↦ hb n hn y)
        (fun n hn y z ↦ by simp) (fun n hn y z ↦ by simp)
    exact ⟨U, fun l ↦ (he l).1, fun l ↦ (hp l).1, hi, hi₂, fun l ↦ (hbound l 0).1⟩
  obtain ⟨U, he, hp, hi, hi₂, _⟩ := hw 0 (show ContDiff ℝ ∞ (0 : Space → ℂ) from contDiff_const)
    (by simp [tsupport]) (fun n hn y ↦ by simp)
  have heq : U = W := funext he
  subst U
  have hi₂' : Integrable (fun l ↦ ‖(2 * Real.pi : ℝ) • l‖ ^ 2 * W l) :=
    (hi₂.const_mul ((2 * Real.pi) ^ (2 : ℕ))).congr (.of_forall fun l ↦ by
      change (2 * Real.pi) ^ 2 * (‖l‖ ^ 2 * W l) = ‖(2 * Real.pi : ℝ) • l‖ ^ 2 * W l
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      ring)
  obtain ⟨hj, hj₂⟩ := integrable_radian_shift_envelope hi hi₂'
  refine ⟨_, fun z ↦ hp _, hj, hj₂, ?_⟩
  intro a ha hs L hL hb z ξ
  obtain ⟨U, _, he, _, _, _, hu, _, _, _, _, _⟩ :=
    henv (q := fun y _ ↦ a y ξ) hL ((ha ξ).comp contDiff_fst)
      (fun _ ↦ hs ξ) (fun n hn y _ ↦ hb n hn y ξ)
      (fun n hn y z ↦ by simpa using hL) (fun n hn y z ↦ by simpa using hL)
  refine ((hu ((2 * Real.pi : ℝ)⁻¹ • z) 0).1.trans_eq ?_)
  rw [(he _).1]
  dsimp only [W]
  ring

private theorem integrable_signed_pairing_kernel {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {s : X → Space} {a : X → Space → ℂ} {A : X → ℝ}
    (hs : Measurable s) (ha : Measurable (Function.uncurry a))
    (hA : Integrable A μ) (hbound : ∀ z x, ‖a z x‖ ≤ A z)
    (v g : SchwartzMap Space ℂ) :
    Integrable (fun p : X × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (v (p.2 - s p.1) * star (g p.2))) (μ.prod volume) := by
  let f (p : X × Space) := a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
    (v (p.2 - s p.1) * star (g p.2))
  have hf : Measurable f :=
    (ha.comp (measurable_fst.prodMk (measurable_snd.sub
      ((hs.comp measurable_fst).fun_const_smul _)))).mul
        (((v.continuous.measurable.comp (measurable_snd.sub (hs.comp measurable_fst)))).mul
          ((continuous_star.comp g.continuous).measurable.comp measurable_snd))
  let B := SchwartzMap.seminorm ℝ 0 0 g
  have hB (z : X) (x : Space) : ‖f (z, x)‖ ≤ (B * A z) * ‖v (x - s z)‖ := by
    have hA₀ := (norm_nonneg _).trans (hbound z x)
    simp only [f, norm_mul, norm_star]
    calc
      _ = (‖g x‖ * ‖a z (x - (1 / 2 : ℝ) • s z)‖) * ‖v (x - s z)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (SchwartzMap.norm_le_seminorm ℝ g x) (hbound z _) (norm_nonneg _)
          (le_trans (norm_nonneg _) (SchwartzMap.norm_le_seminorm ℝ g x))) (norm_nonneg _)
  have hv : Integrable (v : Space → ℂ) :=
    memLp_one_iff_integrable.mp (v.memLp 1 (by norm_num) volume)
  have hshift (z : X) : Integrable (fun x ↦ ‖v (x - s z)‖) :=
    hv.norm.comp_sub_right _
  have hfi (z : X) : Integrable (fun x ↦ f (z, x)) :=
    ((hshift z).const_mul _).mono' (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hB z))
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  refine ⟨.of_forall hfi, ?_⟩
  refine ((hA.const_mul B).mul_const (∫ x, ‖v x‖)).mono'
    hf.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _)), ← integral_sub_right_eq_self
    (fun x ↦ ‖v x‖) (s z), ← integral_const_mul]
  exact integral_mono (hfi z).norm ((hshift z).const_mul _) (hB z)

private theorem measurable_signed_poisson {q f : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1) :
    Measurable (Function.uncurry (fun p x ↦ weylPairPoissonAmplitude q f p x / Complex.I)) := by
  have h := (measurable_weyl_pair_taylor hq hf).sub
    ((measurable_weyl_pair_taylor hf hq).comp
      ((measurable_swap.comp measurable_fst).prodMk measurable_snd))
  convert h using 1
  funext p
  exact (weyl_pair_taylor_sub_swap q f p.1 p.2).2.symm

private theorem norm_signed_poisson_le {q f : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (p : Space × Space) (x : Space) :
    ‖weylPairPoissonAmplitude q f p x / Complex.I‖ ≤
      (hq.C₁ * hf.C₀) * ‖p.2‖ + (hq.C₀ * hf.C₁) * ‖p.1‖ := by
  have hCq₀ := nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _)
  have hq₀ : ‖q p.1 x‖ ≤ hq.C₀ := by
    simpa only [Real.rpow_zero, mul_one] using hq.norm_le p.1 x
  have hq₁ : ‖fderiv ℝ (q p.1) x p.2‖ ≤
      (hq.C₁ * (japaneseBracket x)⁻¹) * ‖p.2‖ := by
    apply ((fderiv ℝ (q p.1) x).le_opNorm p.2).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [zero_sub, Real.rpow_neg (japaneseBracket_pos x).le, Real.rpow_one] using
      hq.norm_fderiv_le p.1 x
  have hf₀ : ‖f p.2 x‖ ≤ hf.C₀ * japaneseBracket x := by
    simpa only [Real.rpow_one] using hf.norm_le p.2 x
  have hf₁ : ‖fderiv ℝ (f p.2) x p.1‖ ≤ hf.C₁ * ‖p.1‖ := by
    apply ((fderiv ℝ (f p.2) x).le_opNorm p.1).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [sub_self, Real.rpow_zero, mul_one] using hf.norm_fderiv_le p.2 x
  simp only [norm_div, Complex.norm_I, div_one, weylPairPoissonAmplitude]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul]
  refine add_le_add (((mul_le_mul_of_nonneg_right hq₁ (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hf₀ ((norm_nonneg _).trans hq₁))).trans_eq ?_)
    ((mul_le_mul hq₀ hf₁ (norm_nonneg _) hCq₀).trans_eq (mul_assoc _ _ _).symm)
  field_simp [(japaneseBracket_pos x).ne']

private theorem integrable_signed_poisson_dom {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {q f : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν) :
    Integrable (fun p : Space × Space ↦
      (hq.C₁ * hf.C₀) * ‖p.2‖ + (hq.C₀ * hf.C₁) * ‖p.1‖) (μ.prod ν) := by
  exact ((integrable_const (hq.C₁ * hf.C₀)).mul_prod (integrable_signed_shift_norm hν)).add
    (((integrable_signed_shift_norm hμ).const_mul (hq.C₀ * hf.C₁)).mul_prod
      (integrable_const (1 : ℝ)) |>.congr (.of_forall fun p ↦ mul_one _))

private theorem measurable_signedCompactAmplitude_family {a : ℝ → Space → Space → ℂ}
    (ha : Measurable (fun w : ℝ × Space × Space ↦ a w.1 w.2.1 w.2.2)) :
    Measurable (fun w : ℝ × Space × Space ↦ signedCompactAmplitude (a w.1) w.2.1 w.2.2) := by
  change Measurable (fun w : ℝ × Space × Space ↦
    𝓕 (fun y ↦ a w.1 y w.2.2) ((2 * Real.pi : ℝ)⁻¹ • w.2.1))
  simp_rw [Real.fourier_eq']
  have hk : Measurable (fun p : (ℝ × Space × Space) × Space ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ p.2 ((2 * Real.pi : ℝ)⁻¹ • p.1.2.1)) * Complex.I)) := by
    fun_prop
  exact ((hk.smul (ha.comp (measurable_fst.fst.prodMk
    (measurable_snd.prodMk measurable_fst.snd.snd)))).stronglyMeasurable.integral_prod_right').measurable

private theorem signed_high_free_slice {K : Set Space} {lam : Space × Space → ℝ}
    {Q : Space × Space → ℂ} (hl : ContDiff ℝ ∞ lam) (hQ : ContDiff ℝ ∞ Q)
    (hs : ∀ w ∈ tsupport Q, w.1 ∈ K) (ξ : Space) :
    ContDiff ℝ ∞ (fun y ↦ highSignedFreeSymbol lam Q y ξ) ∧
      tsupport (fun y ↦ highSignedFreeSymbol lam Q y ξ) ⊆ K := by
  refine ⟨contDiff_const.mul ((contDiff_highSignedHamilton
    (Complex.ofRealCLM.contDiff.comp hl) hQ).comp (contDiff_id.prodMk contDiff_const)), ?_⟩
  refine tsupport_mul_subset_right.trans ?_
  exact fun y hy ↦ hs (y, ξ) (highSignedHamilton_tsupport_subset ξ hy)

private theorem signed_free_amplitude_bound {K : Set Space} {W : Space → ℝ}
    (hW : ∀ {a : Space → Space → ℂ}, (∀ ξ, ContDiff ℝ ∞ (fun y ↦ a y ξ)) →
      (∀ ξ, tsupport (fun y ↦ a y ξ) ⊆ K) →
      ∀ {L : ℝ}, 0 ≤ L →
        (∀ i ≤ 8, ∀ y ξ, ‖iteratedFDeriv ℝ i (fun x ↦ a x ξ) y‖ ≤ L) →
        ∀ z ξ, ‖signedCompactAmplitude a z ξ‖ ≤ L * W z)
    {lam : Space × Space → ℝ} {Q : Space × Space → ℂ} {B : ℝ}
    (hl : ContDiff ℝ ∞ lam) (hQ : ContDiff ℝ ∞ Q)
    (hs : ∀ w ∈ tsupport Q, w.1 ∈ K) (hB : 0 ≤ B)
    (hjet : ∀ ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i
      (fun x ↦ highSignedHamilton (fun w ↦ (lam w : ℂ)) Q (x, ξ)) y‖ ≤ B)
    (z ξ : Space) :
    ‖signedCompactAmplitude (highSignedFreeSymbol lam Q) z ξ‖ ≤ (B / 2) * W z := by
  let g (y ξ : Space) := highSignedHamilton (fun w ↦ (lam w : ℂ)) Q (y, ξ)
  have hg := contDiff_highSignedHamilton (Complex.ofRealCLM.contDiff.comp hl) hQ
  have hb := hW (a := g) (fun ξ ↦ hg.comp (contDiff_id.prodMk contDiff_const))
    (fun ξ y hy ↦ hs (y, ξ) (highSignedHamilton_tsupport_subset ξ hy))
    hB (fun i hi y ξ ↦ hjet ξ i hi y) z ξ
  have he : signedCompactAmplitude (highSignedFreeSymbol lam Q) z ξ =
      -(1 / 2 : ℂ) * signedCompactAmplitude g z ξ := by
    simp only [signedCompactAmplitude, windowSpatialFourier, Real.fourier_eq', highSignedFreeSymbol]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by simp only [g, smul_eq_mul, mul_left_comm]
  rw [he, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  calc
    _ ≤ (1 / 2) * (B * W z) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

/-- Radian shift measure is sigma finite because dilation is a measurable
embedding of Lebesgue space. -/
instance sigmaFinite_radianShiftMeasure : SigmaFinite radianShiftMeasure :=
  measurableEmbedding_radianShift.sigmaFinite_map

private theorem signed_pairing_integrability {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {q f b₀ b₁ : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (v : SchwartzMap Space ℂ) {A₀ A₁ : Space → ℝ}
    (h₀ : Measurable (Function.uncurry b₀)) (h₁ : Measurable (Function.uncurry b₁))
    (hi₀ : Integrable A₀ radianShiftMeasure) (hi₁ : Integrable A₁ radianShiftMeasure)
    (hb₀ : ∀ z x, ‖b₀ z x‖ ≤ A₀ z) (hb₁ : ∀ z x, ‖b₁ z x‖ ≤ A₁ z) :
    (∀ ξ, Integrable (fun p ↦ weylPairPoissonAmplitude q f p ξ / Complex.I) (μ.prod ν)) ∧
    (∀ ξ, Integrable (fun z ↦ b₀ z ξ) radianShiftMeasure) ∧
    (∀ ξ, Integrable (fun z ↦ b₁ z ξ) radianShiftMeasure) ∧
    Integrable (fun p : (Space × Space) × Space ↦
      (weylPairPoissonAmplitude q f p.1
        (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) / Complex.I) *
        (v (p.2 - (p.1.1 + p.1.2)) * star (v p.2))) ((μ.prod ν).prod volume) ∧
    Integrable (fun p : Space × Space ↦
      b₀ p.1 (p.2 - (1 / 2 : ℝ) • p.1) * (v (p.2 - p.1) * star (v p.2)))
      (radianShiftMeasure.prod volume) ∧
    Integrable (fun p : Space × Space ↦
      b₁ p.1 (p.2 - (1 / 2 : ℝ) • p.1) * (v (p.2 - p.1) * star (v p.2)))
      (radianShiftMeasure.prod volume) := by
  have hm := measurable_signed_poisson hq hf
  have hdom := integrable_signed_poisson_dom hq hf hμ hν
  have hbound := norm_signed_poisson_le hq hf
  exact ⟨fun ξ ↦ hdom.mono'
      ((hm.comp (measurable_id.prodMk (measurable_const (a := ξ)))).aestronglyMeasurable)
      (.of_forall fun p ↦ hbound p ξ),
    fun ξ ↦ hi₀.mono' ((h₀.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (.of_forall fun z ↦ hb₀ z ξ),
    fun ξ ↦ hi₁.mono' ((h₁.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (.of_forall fun z ↦ hb₁ z ξ),
    integrable_signed_pairing_kernel (measurable_fst.add measurable_snd) hm hdom hbound v v,
    integrable_signed_pairing_kernel measurable_id h₀ hi₀ hb₀ v v,
    integrable_signed_pairing_kernel measurable_id h₁ hi₁ hb₁ v v⟩

private theorem exists_signed_free_family_envelope
    {Q : ℕ → ℝ → Space × Space → ℂ} {lam : ℕ → ℝ → Space × Space → ℝ}
    {K : Set Space} {B : ℝ} (hK : IsCompact K)
    (hQ : ∀ n t, ContDiff ℝ ∞ (Q n t)) (hl : ∀ n t, ContDiff ℝ ∞ (lam n t))
    (hs : ∀ n t, ∀ w ∈ tsupport (Q n t), w.1 ∈ K) (hB : 0 ≤ B)
    (hjet : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i
      (fun x ↦ highSignedHamilton (fun w ↦ (lam n t w : ℂ)) (Q n t) (x, ξ)) y‖ ≤ B) :
    let b (n : ℕ) (t : ℝ) := signedCompactAmplitude (highSignedFreeSymbol (lam n t) (Q n t))
    ∃ A : Space → ℝ, Integrable A radianShiftMeasure ∧
      (∀ n t, Measurable (Function.uncurry (b n t))) ∧
      ∀ n t z x, ‖b n t z x‖ ≤ A z := by
  obtain ⟨W, _, hWi, _, hWb⟩ := exists_signedCompactAmplitude_bound hK
  refine ⟨fun z ↦ (B / 2) * W z, hWi.const_mul _, ?_, ?_⟩
  · intro n t
    have hm : Continuous (Function.uncurry (highSignedFreeSymbol (lam n t) (Q n t))) :=
      continuous_const.mul (contDiff_highSignedHamilton
        (Complex.ofRealCLM.contDiff.comp (hl n t)) (hQ n t)).continuous
    change Measurable (Function.uncurry
      (signedCompactAmplitude (highSignedFreeSymbol (lam n t) (Q n t))))
    exact measurable_signedCompactAmplitude hm.measurable
  · intro n t z ξ
    change ‖signedCompactAmplitude (highSignedFreeSymbol (lam n t) (Q n t)) z ξ‖ ≤ (B / 2) * W z
    exact signed_free_amplitude_bound (K := K) (W := W) hWb
      (lam := lam n t) (Q := Q n t) (B := B) (hl n t) (hQ n t) (hs n t) hB (hjet n t) z ξ

private theorem exists_signed_potential_family_envelope
    {Q : ℕ → ℝ → Space × Space → ℂ} {lam : ℕ → ℝ → Space × Space → ℝ}
    {H V : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {K : Set Space} {D B eta Vmax : ℝ}
    (hK : IsCompact K) (hD : 1 ≤ D) (hB : 0 ≤ B) (hV : ∀ n t, |V n t| ≤ Vmax)
    (hpos : ∀ n, 0 < eta * N n)
    (hQ : ∀ n t, ContDiff ℝ ∞ (Q n t)) (hl : ∀ n t, ContDiff ℝ ∞ (lam n t))
    (hH : ∀ n t, 0 < H n t) (hlp : ∀ n t w, 0 < lam n t w)
    (hs : ∀ n t, ∀ w ∈ tsupport (Q n t), w.1 ∈ K)
    (hbig : ∀ n t, ∀ w ∈ tsupport (Q n t), eta * N n ≤ H n t * lam n t w)
    (hrel : ∀ n t, ∀ w ∈ tsupport (Q n t), ∀ i, 1 ≤ i → i ≤ 8 →
      ‖iteratedFDeriv ℝ i (fun y ↦ H n t * lam n t (y, w.2)) w.1‖ ≤
        D * (H n t * lam n t w))
    (hjet : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i
      (fun x ↦ highSignedHamilton (fun w ↦ (lam n t w : ℂ)) (Q n t) (x, ξ)) y‖ ≤ B) :
    ∃ A : Space → ℝ, (∀ z, 0 ≤ A z) ∧ Integrable A radianShiftMeasure ∧
      ∀ n t z x, ‖signedCompactAmplitude (highSignedPotentialSymbol (H n t) (V n t)
        (lam n t) (Q n t)) z x‖ ≤ (eta * N n)⁻¹ ^ 2 * A z := by
  obtain ⟨A, hA₀, hAi, _, hAb⟩ := exists_signedCompactAmplitude_potential_bound hK hD
  have hVm : 0 ≤ Vmax := (abs_nonneg _).trans (hV 0 0)
  refine ⟨fun z ↦ (Vmax * B) * A z, fun z ↦ mul_nonneg (mul_nonneg hVm hB) (hA₀ z),
    hAi.const_mul _, ?_⟩
  intro n t z x
  refine (hAb hB (hpos n) (hl n t) (hQ n t)
    (fun w ↦ mul_pos (hH n t) (hlp n t w)) (hs n t) (hbig n t)
    (hrel n t) (hjet n t) z x).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hV n t) hB) (hA₀ z)) (sq_nonneg _)

/-- The integrated tested commutator of the fixed-cutoff generator has the
free Hamilton contribution as its only surviving first correction. The
spatial jet assumptions run over all covectors and use no time derivatives. -/
theorem tendsto_integral_high_signed_of_compact_reconstruction
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : ℕ → ℝ → Space → Space → ℂ}
    {Q : ℕ → ℝ → Space × Space → ℂ} {lam : ℕ → ℝ → Space × Space → ℝ}
    {H V : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {χ : ℝ → ℝ}
    {v : ℕ → ℝ → SchwartzMap Space ℂ} {K : Set Space}
    {eta k₀ C B D Vmax : ℝ}
    (hK : IsCompact K) (hχd : ContDiff ℝ ∞ χ) (hχ : ∀ k, k₀ < k → χ k = 1)
    (hQ : ∀ n t, ContDiff ℝ ∞ (Q n t)) (hl : ∀ n t, ContDiff ℝ ∞ (lam n t))
    (hH : ∀ n t, 0 < H n t) (hlp : ∀ n t w, 0 < lam n t w)
    (hs : ∀ n t, ∀ w ∈ tsupport (Q n t), w.1 ∈ K)
    (heta : 0 < eta) (hN : Tendsto N atTop atTop)
    (hNpos : ∀ n, 0 < eta * N n) (hNcut : ∀ n, k₀ < eta * N n)
    (hbig : ∀ n t, ∀ w ∈ tsupport (Q n t), eta * N n ≤ H n t * lam n t w)
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hV : ∀ n t, |V n t| ≤ Vmax)
    (hrel : ∀ n t, ∀ w ∈ tsupport (Q n t), ∀ i, 1 ≤ i → i ≤ 8 →
      ‖iteratedFDeriv ℝ i (fun y ↦ H n t * lam n t (y, w.2)) w.1‖ ≤
        D * (H n t * lam n t w))
    (hjet : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i
      (fun x ↦ highSignedHamilton (fun w ↦ (lam n t w : ℂ)) (Q n t) (x, ξ)) y‖ ≤ B)
    (hpotm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦
      highSignedPotentialSymbol (H n w.1) (V n w.1) (lam n w.1) (Q n w.1) w.2.1 w.2.2))
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) 0)
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 1)
    (hfi : ∀ n t, WeylAmplitudeBounds (fun z x ↦ (Complex.I / 2) * f n t z x) 1)
    (hqr : ∀ n t y ξ, weylShiftSymbol μ (q n t) y ξ = Q n t (y, ξ))
    (hfr : ∀ n t y ξ, weylShiftSymbol ν (f n t) y ξ =
      cutoffHighSignedProfile χ (H n t) (V n t) (lam n t) (y, ξ))
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hC : 0 ≤ C)
    (hcoeff : ∀ n t, 2 * ((((hq n t).C₂ * (hfi n t).C₀ + (hq n t).C₀ * (hfi n t).C₂) / 8 +
        (hq n t).C₁ * (hfi n t).C₁ / 4) *
      ((∫ z, weylPairMoment (-1) (-1) z ∂μ) * (∫ z, weylPairMoment (-1) (-1) z ∂ν))) ≤ C)
    (hv : free_of_bounded_frequencies (τ.prod volume) (fun n p ↦ v n p.1 p.2))
    (hvm : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (hvs : ∀ n t, HasCompactSupport (v n t : Space → ℂ))
    (hRm : ∀ n, AEStronglyMeasurable (fun p : ℝ × Space ↦
      weylCommutatorRemainder μ ν (q n p.1)
        (fun z x ↦ (Complex.I / 2) * f n p.1 z x) (v n p.1) p.2) (τ.prod volume)) :
    let g := fun n t z x ↦ (Complex.I / 2) * f n t z x
    Tendsto (fun n ↦ ∫ t,
      ((∫ x, (weylFourierOp μ (q n t) (weylFourierOp ν (g n t) (v n t)) x -
        weylFourierOp ν (g n t) (weylFourierOp μ (q n t) (v n t)) x) * star (v n t x)) -
      ∫ x, weylFourierOp radianShiftMeasure
        (signedCompactAmplitude (highSignedFreeSymbol (lam n t) (Q n t))) (v n t) x *
          star (v n t x)) ∂τ) atTop (𝓝 0) := by
  let b₀ (n : ℕ) (p : ℝ × Space × Space) :=
    signedCompactAmplitude (highSignedFreeSymbol (lam n p.1) (Q n p.1)) p.2.1 p.2.2
  let b₁ (n : ℕ) (p : ℝ × Space × Space) :=
    signedCompactAmplitude (highSignedPotentialSymbol (H n p.1) (V n p.1)
      (lam n p.1) (Q n p.1)) p.2.1 p.2.2
  obtain ⟨A, hA₀, hAi, hpot⟩ :=
    exists_signed_potential_family_envelope hK hD hB hV hNpos hQ hl hH hlp hs hbig hrel hjet
  obtain ⟨W, hWi, hm₀, hfree⟩ := exists_signed_free_family_envelope hK hQ hl hs hB hjet
  have hm₁ (n : ℕ) : Measurable (b₁ n) :=
    measurable_signedCompactAmplitude_family (a := fun t ↦
      highSignedPotentialSymbol (H n t) (V n t) (lam n t) (Q n t)) (hpotm n)
  have hm₁' (n : ℕ) (t : ℝ) :
      Measurable (Function.uncurry (fun z x ↦ b₁ n (t, z, x))) :=
    (hm₁ n).comp (measurable_const.prodMk measurable_id)
  have hInt (n : ℕ) (t : ℝ) := signed_pairing_integrability
    (hq n t) (hfi n t) hμ hν (v n t) (hm₀ n t) (hm₁' n t) hWi
    (hAi.const_mul ((eta * N n)⁻¹ ^ 2)) (hfree n t) (hpot n t)
  exact tendsto_integral_high_signed_commutator_sub_free (b₀ := b₀) (b₁ := b₁)
    hq hfi hμ hν hC hcoeff hv hvm hvs hRm
    hm₁ hA₀ hAi
    (fun n ↦ .of_forall fun t ↦ .of_forall fun z ↦ hpot n t z) heta hN
    (fun n t ↦ (hInt n t).1) (fun n t ↦ (hInt n t).2.1) (fun n t ↦ (hInt n t).2.2.1)
    (fun n t y ξ ↦ weyl_pair_shift_symbol_high_signed_compact_reconstruction hK (hq n t) (hf n t)
      hμ hν (hQ n t) (hl n t) hχd (hqr n t) (hfr n t) (hH n t).ne'
      (fun w ↦ (hlp n t w).ne') hχ (hs n t)
      (fun w hw ↦ (hNcut n).trans_le (hbig n t w hw)) y ξ)
    (fun n t ↦ (hInt n t).2.2.2.1) (fun n t ↦ (hInt n t).2.2.2.2.1)
    (fun n t ↦ (hInt n t).2.2.2.2.2)

/-- The exterior and the perturbation of the fixed-cutoff generator. -/
@[expose] noncomputable def highSignedExterior (χ : ℝ → ℝ) (H V : ℝ)
    (p : Space → ℝ) (ξ : Space) : ℂ :=
  cutoffHighSignedProfile χ H V (fun w ↦ p w.2) (0, ξ)

/-- The perturbation is obtained by subtracting the exterior dispersion
profile at the same frequency and the same scale. -/
@[expose] noncomputable def highSignedCompactGenerator (χ : ℝ → ℝ) (H V : ℝ)
    (lam : Space × Space → ℝ) (p : Space → ℝ) (y ξ : Space) : ℂ :=
  cutoffHighSignedProfile χ H V lam (y, ξ) - highSignedExterior χ H V p ξ

/-- The zero exterior of a compact spatial test leaves only its radian
Fourier density. -/
@[expose] noncomputable def highSignedTestAmplitude (Q : Space × Space → ℂ) :
    Space → Space → ℂ :=
  highSignedShiftAmplitude 0 (fun y ξ ↦ Q (y, ξ))

/-- The current-weighted generator without the scalar factor of one half
times the imaginary unit. -/
@[expose] noncomputable def highSignedGeneratorAmplitude (χ : ℝ → ℝ) (H V : ℝ)
    (lam : Space × Space → ℝ) (p : Space → ℝ) : Space → Space → ℂ :=
  highSignedShiftAmplitude (highSignedExterior χ H V p)
    (highSignedCompactGenerator χ H V lam p)

private theorem contDiff_cutoffHighSignedProfile {s : ℕ∞ω} {χ : ℝ → ℝ} {H V : ℝ}
    {lam : Space × Space → ℝ} (hl : ContDiff ℝ s lam) (hχ : ContDiff ℝ s χ)
    (hp : ∀ w, lam w ≠ 0) : ContDiff ℝ s (cutoffHighSignedProfile χ H V lam) := by
  apply Complex.ofRealCLM.contDiff.comp
  exact hl.add ((hχ.comp (contDiff_const.mul hl)).mul (contDiff_const.div hl hp))

private theorem highSignedCompactGenerator_support {K : Set Space} (hK : IsClosed K)
    {χ : ℝ → ℝ} {H V : ℝ} {lam : Space × Space → ℝ} {p : Space → ℝ}
    (hext : ∀ y ∉ K, ∀ ξ, lam (y, ξ) = p ξ) (ξ : Space) :
    tsupport (fun y ↦ highSignedCompactGenerator χ H V lam p y ξ) ⊆ K := by
  refine closure_minimal (fun y hy ↦ ?_) hK
  by_contra hout
  exact hy (by simp [highSignedCompactGenerator, highSignedExterior, cutoffHighSignedProfile,
    hext y hout ξ])

private theorem highSignedCompactGenerator_smooth {K : Set Space}
    (hK : IsCompact K) {χ : ℝ → ℝ} {H V : ℝ} {lam : Space × Space → ℝ} {p : Space → ℝ}
    (hext : ∀ y ∉ K, ∀ ξ, lam (y, ξ) = p ξ)
    (hl : ContDiff ℝ ∞ lam) (hχ : ContDiff ℝ ∞ χ) (hp : ∀ w, lam w ≠ 0) :
    ContDiff ℝ ∞ (highSignedExterior χ H V p) ∧
      ContDiff ℝ ∞ (Function.uncurry (highSignedCompactGenerator χ H V lam p)) := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := not_forall.mp (fun h ↦ hK.ne_univ (eq_univ_of_forall h))
  have houter : (fun ξ ↦ lam (y, ξ)) = p := funext (hext y hy)
  have hpc : ContDiff ℝ ∞ p := by
    rw [← houter]
    exact hl.comp (contDiff_const.prodMk contDiff_id)
  have hp₀ (w : Space × Space) : p w.2 ≠ 0 := by rw [← hext y hy]; exact hp (y, w.2)
  have hb : ContDiff ℝ ∞ (highSignedExterior χ H V p) :=
    (contDiff_cutoffHighSignedProfile (hpc.comp contDiff_snd) hχ hp₀).comp
      (contDiff_const.prodMk contDiff_id)
  exact ⟨hb, (contDiff_cutoffHighSignedProfile hl hχ hp).sub (hb.comp contDiff_snd)⟩

private theorem highSignedTest_support {K : Set Space}
    {Q : Space × Space → ℂ} (hs : ∀ w ∈ tsupport Q, w.1 ∈ K)
    (ξ : Space) : tsupport (fun y ↦ Q (y, ξ)) ⊆ K := by
  have he : tsupport (fun y ↦ Q (y, ξ)) ⊆ (fun y : Space ↦ (y, ξ)) ⁻¹' tsupport Q :=
    closure_minimal (fun y hy ↦ subset_tsupport Q hy)
      ((isClosed_tsupport Q).preimage (continuous_id.prodMk continuous_const))
  exact fun y hy ↦ hs (y, ξ) (he hy)

/-- Synthesis of the actual test amplitude recovers the evaluated test. -/
theorem weylShiftSymbol_highSignedTestAmplitude {K : Set Space} (hK : IsCompact K)
    {Q : Space × Space → ℂ} (hQ : ContDiff ℝ ∞ Q) (hs : ∀ w ∈ tsupport Q, w.1 ∈ K)
    (y ξ : Space) :
    weylShiftSymbol highSignedShiftMeasure (highSignedTestAmplitude Q) y ξ = Q (y, ξ) := by
  simpa only [highSignedTestAmplitude, Pi.zero_apply, zero_add] using
    (weylShiftSymbol_highSignedShiftAmplitude (a := fun y ξ ↦ Q (y, ξ)) 0 y ξ
      ((hQ.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))
      (hK.of_isClosed_subset (isClosed_tsupport _) (highSignedTest_support hs ξ))).2

/-- Synthesis of the actual generator amplitude recovers the physical
fixed-cutoff symbol on every covector. -/
theorem weylShiftSymbol_highSignedGeneratorAmplitude {K : Set Space} (hK : IsCompact K)
    {χ : ℝ → ℝ} {H V : ℝ} {lam : Space × Space → ℝ} {p : Space → ℝ}
    (hext : ∀ y ∉ K, ∀ ξ, lam (y, ξ) = p ξ)
    (hl : ContDiff ℝ ∞ lam) (hχ : ContDiff ℝ ∞ χ) (hp : ∀ w, lam w ≠ 0) (y ξ : Space) :
    weylShiftSymbol highSignedShiftMeasure (highSignedGeneratorAmplitude χ H V lam p) y ξ =
      cutoffHighSignedProfile χ H V lam (y, ξ) := by
  have hreg := (highSignedCompactGenerator_smooth (H := H) (V := V) hK hext hl hχ hp).2
  have h := (weylShiftSymbol_highSignedShiftAmplitude (a := highSignedCompactGenerator χ H V lam p)
    (highSignedExterior χ H V p) y ξ ((hreg.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))
    (hK.of_isClosed_subset (isClosed_tsupport _)
      (highSignedCompactGenerator_support (χ := χ) (H := H) (V := V) hK.isClosed hext ξ))).2
  simpa only [highSignedGeneratorAmplitude, highSignedCompactGenerator, ← add_sub_assoc,
    add_sub_cancel_left] using h

/-- The shift measure of the physical quantization is finite. -/
instance isFiniteMeasure_highSignedShiftMeasure : IsFiniteMeasure highSignedShiftMeasure := by
  apply (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).1
  apply integrable_highSignedShiftMeasure_moment.mono' aestronglyMeasurable_const
  refine .of_forall fun z ↦ ?_
  have hb : 1 ≤ 2 * japaneseBracket z := by linarith only [one_le_japaneseBracket z]
  simpa only [norm_one, weylPairMoment] using
    Real.one_le_rpow hb (by norm_num : (0 : ℝ) ≤ 6 + |(-1 : ℝ) - -1| + |-1|)


private noncomputable def signedScaleBounds {a : Space → Space → ℂ} {j : ℝ}
    (ha : WeylAmplitudeBounds a j) (c : ℂ) :
    WeylAmplitudeBounds (fun z x ↦ c * a z x) j where
  measurable := ha.measurable.const_mul c
  contDiff z := contDiff_const.mul (ha.contDiff z)
  C₀ := ‖c‖ * ha.C₀
  C₁ := ‖c‖ * ha.C₁
  C₂ := ‖c‖ * ha.C₂
  norm_le z x := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha.norm_le z x) (norm_nonneg _)
  norm_fderiv_le z x := by
    change ‖fderiv ℝ (fun w ↦ c • a z w) x‖ ≤ _
    rw [fderiv_fun_const_smul ((ha.contDiff z).differentiable (by norm_num) x)]
    exact (ContinuousLinearMap.opNorm_smul_le c _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ha.norm_fderiv_le z x) (norm_nonneg _))
  norm_second_fderiv_le z x := by
    change ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ c • a z u) w) x‖ ≤ _
    have hd (w : Space) : DifferentiableAt ℝ (a z) w :=
      (ha.contDiff z).differentiable (by norm_num) w
    simp_rw [fderiv_fun_const_smul (hd _)]
    have hd₂ := ((ha.contDiff z).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    rw [fderiv_fun_const_smul hd₂]
    exact (ContinuousLinearMap.opNorm_smul_le c _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ha.norm_second_fderiv_le z x) (norm_nonneg _))

/-- For spatial symbol jets uniform over the unbounded covector variable, the
integrated physical generator error tends to zero. The proof uses only spatial
derivatives and the common compact support. -/
theorem tendsto_integral_high_signed_physical_generator
    {τ : Measure ℝ} [SFinite τ]
    {p : ℕ → ℝ → Space → ℝ}
    {Q : ℕ → ℝ → Space × Space → ℂ} {lam : ℕ → ℝ → Space × Space → ℝ}
    {H V : ℕ → ℝ → ℝ} {N : ℕ → ℝ} {χ : ℝ → ℝ}
    {v : ℕ → ℝ → SchwartzMap Space ℂ} {K : Set Space}
    {eta k₀ L B D Vmax : ℝ}
    (hK : IsCompact K) (hχd : ContDiff ℝ ∞ χ) (hχ : ∀ k, k₀ < k → χ k = 1)
    (hQ : ∀ n t, ContDiff ℝ ∞ (Q n t)) (hl : ∀ n t, ContDiff ℝ ∞ (lam n t))
    (hH : ∀ n t, 0 < H n t) (hlp : ∀ n t w, 0 < lam n t w)
    (hs : ∀ n t, ∀ w ∈ tsupport (Q n t), w.1 ∈ K)
    (hext : ∀ n t y, y ∉ K → ∀ ξ, lam n t (y, ξ) = p n t ξ)
    (hL : 0 ≤ L)
    (hqjet : ∀ n t,
      (∀ i ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ i (fun x ↦ Q n t (x, ξ)) y‖ ≤ L) ∧
      (∀ i ≤ 12, ∀ y ξ,
        ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ (fun w ↦ Q n t (x, w)) ξ) y‖ ≤
          L * japaneseBracket ξ ^ (-1 : ℝ)) ∧
      (∀ i ≤ 12, ∀ y ξ,
        ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ (fderiv ℝ (fun w ↦ Q n t (x, w))) ξ) y‖ ≤
          L * japaneseBracket ξ ^ (-2 : ℝ)))
    (hfjet : ∀ n t,
      let a := highSignedCompactGenerator χ (H n t) (V n t) (lam n t) (p n t)
      (∀ i ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ i (fun x ↦ a x ξ) y‖ ≤ L * japaneseBracket ξ) ∧
      (∀ i ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ (a x) ξ) y‖ ≤ L) ∧
      (∀ i ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ (fderiv ℝ (a x)) ξ) y‖ ≤
        L * japaneseBracket ξ ^ (-1 : ℝ)))
    (hejet : ∀ n t,
      let a := highSignedExterior χ (H n t) (V n t) (p n t)
      (∀ ξ, ‖a ξ‖ ≤ L * japaneseBracket ξ) ∧
      (∀ ξ, ‖fderiv ℝ a ξ‖ ≤ L) ∧
      (∀ ξ, ‖fderiv ℝ (fderiv ℝ a) ξ‖ ≤ L * japaneseBracket ξ ^ (-1 : ℝ)))
    (heta : 0 < eta) (hN : Tendsto N atTop atTop)
    (hNpos : ∀ n, 0 < eta * N n) (hNcut : ∀ n, k₀ < eta * N n)
    (hbig : ∀ n t, ∀ w ∈ tsupport (Q n t), eta * N n ≤ H n t * lam n t w)
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hV : ∀ n t, |V n t| ≤ Vmax)
    (hrel : ∀ n t, ∀ w ∈ tsupport (Q n t), ∀ i, 1 ≤ i → i ≤ 8 →
      ‖iteratedFDeriv ℝ i (fun y ↦ H n t * lam n t (y, w.2)) w.1‖ ≤
        D * (H n t * lam n t w))
    (hjet : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i
      (fun x ↦ highSignedHamilton (fun w ↦ (lam n t w : ℂ)) (Q n t) (x, ξ)) y‖ ≤ B)
    (hpotm : ∀ n, Measurable (fun w : ℝ × Space × Space ↦
      highSignedPotentialSymbol (H n w.1) (V n w.1) (lam n w.1) (Q n w.1) w.2.1 w.2.2))
    (hv : free_of_bounded_frequencies (τ.prod volume) (fun n p ↦ v n p.1 p.2))
    (hvm : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (hvs : ∀ n t, HasCompactSupport (v n t : Space → ℂ))
    (hRm : ∀ n, AEStronglyMeasurable (fun w : ℝ × Space ↦
      weylCommutatorRemainder highSignedShiftMeasure highSignedShiftMeasure
        (highSignedTestAmplitude (Q n w.1))
        (fun z x ↦ (Complex.I / 2) * highSignedGeneratorAmplitude χ
          (H n w.1) (V n w.1) (lam n w.1) (p n w.1) z x) (v n w.1) w.2) (τ.prod volume)) :
    let μ := highSignedShiftMeasure
    let ν := highSignedShiftMeasure
    let q := fun n t ↦ highSignedTestAmplitude (Q n t)
    let g := fun n t z x ↦ (Complex.I / 2) *
      highSignedGeneratorAmplitude χ (H n t) (V n t) (lam n t) (p n t) z x
    Tendsto (fun n ↦ ∫ t,
      ((∫ x, (weylFourierOp μ (q n t) (weylFourierOp ν (g n t) (v n t)) x -
        weylFourierOp ν (g n t) (weylFourierOp μ (q n t) (v n t)) x) * star (v n t x)) -
      ∫ x, weylFourierOp radianShiftMeasure
        (signedCompactAmplitude (highSignedFreeSymbol (lam n t) (Q n t))) (v n t) x *
          star (v n t x)) ∂τ) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, henv⟩ := exists_highSignedShiftAmplitude_bounds hK
  have hqa (n : ℕ) (t : ℝ) := henv (a := fun y ξ ↦ Q n t (y, ξ)) (p := 0) (j := 0) hL
    (hQ n t) (highSignedTest_support (hs n t))
    (by simpa only [Real.rpow_zero, mul_one] using (hqjet n t).1)
    (by simpa only [zero_sub] using (hqjet n t).2.1)
    (by simpa only [zero_sub] using (hqjet n t).2.2)
    (show ContDiff ℝ 2 (0 : Space → ℂ) from contDiff_const)
    (fun ξ ↦ by simp [hL])
    (fun ξ ↦ by simpa using mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
    (fun ξ ↦ by
      rw [show fderiv ℝ (fderiv ℝ (0 : Space → ℂ)) ξ = 0 by rw [fderiv_zero, fderiv_zero]; rfl,
        ContinuousLinearMap.opNorm_zero]
      exact mul_nonneg hL (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
  have hfa (n : ℕ) (t : ℝ) := by
    have hreg := highSignedCompactGenerator_smooth (H := H n t) (V := V n t)
      hK (hext n t) (hl n t) hχd (fun w ↦ (hlp n t w).ne')
    exact henv (a := highSignedCompactGenerator χ (H n t) (V n t) (lam n t) (p n t))
      (p := highSignedExterior χ (H n t) (V n t) (p n t)) (j := 1) hL hreg.2
      (highSignedCompactGenerator_support hK.isClosed (hext n t))
      (by simpa only [Real.rpow_one] using (hfjet n t).1)
      (by simpa only [sub_self, Real.rpow_zero, mul_one] using (hfjet n t).2.1)
      (by simpa only [show (1 : ℝ) - 2 = -1 by norm_num] using (hfjet n t).2.2)
      (hreg.1.of_le (by simp)) (by simpa only [Real.rpow_one] using (hejet n t).1)
      (by simpa only [sub_self, Real.rpow_zero, mul_one] using (hejet n t).2.1)
      (by simpa only [show (1 : ℝ) - 2 = -1 by norm_num] using (hejet n t).2.2)
  choose hqa hqC using hqa
  choose hfa hfC using hfa
  let hfi n t := signedScaleBounds (hfa n t) (Complex.I / 2)
  let M := ∫ z, weylPairMoment (-1) (-1) z ∂highSignedShiftMeasure
  let c := ‖(Complex.I / 2 : ℂ)‖ * (C * L)
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) (mul_nonneg hC hL)
  have hM : 0 ≤ M * M := mul_self_nonneg _
  refine tendsto_integral_high_signed_of_compact_reconstruction hK hχd hχ hQ hl hH hlp hs
    heta hN hNpos hNcut hbig hD hB hV hrel hjet hpotm hqa hfa hfi
    (fun n t ↦ weylShiftSymbol_highSignedTestAmplitude hK (hQ n t) (hs n t))
    (fun n t ↦ weylShiftSymbol_highSignedGeneratorAmplitude hK (hext n t) (hl n t)
      hχd (fun w ↦ (hlp n t w).ne'))
    integrable_highSignedShiftMeasure_moment integrable_highSignedShiftMeasure_moment
    (C := 2 * (((C * L * c + C * L * c) / 8 + C * L * c / 4) * (M * M)))
    (by positivity) ?_ hv hvm hvs hRm
  intro n t
  obtain ⟨hq₀, hq₁, hq₂⟩ := hqC n t
  obtain ⟨hf₀, hf₁, hf₂⟩ := hfC n t
  simp only [hfi, signedScaleBounds, hq₀, hq₁, hq₂, hf₀, hf₁, hf₂, c, M, le_refl]

end NLW
