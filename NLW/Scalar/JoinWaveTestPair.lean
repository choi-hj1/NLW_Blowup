module

public import NLW.Scalar.JoinWaveSelection
public import NLW.Scalar.JoinOuterCutoff
public import NLW.Scalar.JoinRegularCutoff

import NLW.Scalar.JoinedErrorWeights
import Mathlib.Tactic.Ring

/-! # Test pairings for the localized joining inverse -/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "ν[" a "]" => Measure.restrict (volume : Measure ℝ) (Ioi a)
local notation "FT" => backwardWaveSpatialFourier

private theorem tail_prod (a : ℝ) :
    μ[a] = (ν[a]).prod (volume : Measure Space) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]

private theorem ae_memLp_join_slice {a : ℝ} {v : ST → ℂ} (hv : MemLp v 2 μ[a]) :
    ∀ᵐ s ∂ν[a], MemLp (fun ξ ↦ v (s, ξ)) 2 volume := by
  rw [tail_prod] at hv
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  filter_upwards [hv.aestronglyMeasurable.prodMk_left,
    ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1] with s hm hs
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hs

private theorem memLp_join_test {a : ℝ} {φ : ST → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {j : ℤ} (hj : j ≤ 4) :
    MemLp (fun q ↦ japaneseBracket q.2 ^ j • FT φ q) 2 μ[a] := by
  simpa only [backwardWaveSpatialFourier, one_mul] using
    memLp_weighted_spatial_fourier_wave hφ hφc a (w := fun _ ↦ 1)
      measurable_const continuousOn_const hj

private theorem inner_real_weight_transfer (r : ℝ) (u v : ℂ) :
    inner ℂ (r • u) v = inner ℂ u (r • v) := by
  simp only [Complex.real_smul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Compact smooth tests pair integrably with the unweighted displacement. -/
theorem joinWaveSelection_integrable_fieldPairing {a : ℝ} {φ v : ST → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hv : MemLp v 2 μ[a]) :
    Integrable (fun q ↦ inner ℂ (FT φ q) (v q)) μ[a] := by
  have ht : MemLp (FT φ) 2 μ[a] := by
    simpa only [zpow_zero, one_smul] using memLp_join_test (a := a) hφ hφc (j := 0) (by decide)
  refine (L2.integrable_inner (𝕜 := ℂ) (ht.toLp _) (hv.toLp _)).congr ?_
  filter_upwards [ht.coeFn_toLp, hv.coeFn_toLp] with q hq hq'
  rw [hq, hq']

/-- A lower bound on the real coordinate multiplier allows one to recover the
unweighted displacement from its weighted regular coordinate. -/
theorem joinWaveSelection_memLp_of_regularWeight {a : ℝ} {W : ST → ℝ} {v : ST → ℂ}
    (hW : Measurable W) {c : ℝ} (hc : 0 < c) (hle : ∀ᵐ q ∂μ[a], c ≤ W q)
    (hv : MemLp (fun q ↦ W q • v q) 2 μ[a]) : MemLp v 2 μ[a] := by
  have he : (fun q ↦ (W q)⁻¹ • (W q • v q)) =ᵐ[μ[a]] v := by
    filter_upwards [hle] with q hq
    rw [smul_smul, inv_mul_cancel₀ (hc.trans_le hq).ne', one_smul]
  have hm := (hW.inv.aestronglyMeasurable.smul hv.aestronglyMeasurable).congr he
  refine (hv.norm.const_smul c⁻¹).mono' hm ?_
  filter_upwards [hle, he] with q hq heq
  rw [← heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans hq))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hq) (norm_nonneg _)

/-- The dual test weight is the reciprocal of the weight of the displacement
coordinate. The lower bound allows the unweighted compact test to dominate it. -/
theorem joinWaveSelection_memLp_coordinateTest {a : ℝ} {W : ST → ℝ} {φ : ST → ℂ}
    (hW : Measurable W) {c : ℝ} (hc : 0 < c) (hle : ∀ᵐ q ∂μ[a], c ≤ W q)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    MemLp (fun q ↦ (W q)⁻¹ • FT φ q) 2 μ[a] := by
  have ht : MemLp (FT φ) 2 μ[a] := by
    simpa only [zpow_zero, one_smul] using memLp_join_test (a := a) hφ hφc (j := 0) (by decide)
  refine (ht.norm.const_smul c⁻¹).mono' (hW.inv.aestronglyMeasurable.smul ht.aestronglyMeasurable) ?_
  filter_upwards [hle] with q hq
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans hq))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hq) (norm_nonneg _)

/-- The observable on a weighted displacement coordinate is the Hilbert-space
pairing with the reciprocally weighted Fourier test. -/
noncomputable def joinWaveSelectionCoordinateTest {a : ℝ} (W : ST → ℝ) (φ : ST → ℂ)
    (hφ : MemLp (fun q ↦ (W q)⁻¹ • FT φ q) 2 μ[a]) :
    Lp ℂ 2 μ[a] →L[ℂ] ℂ :=
  innerSL ℂ (hφ.toLp _)

/-- Evaluation on a regular coordinate cancels the two reciprocal weights. -/
theorem joinWaveSelectionCoordinateTest_apply {a : ℝ} {W : ST → ℝ}
    {φ v : ST → ℂ} {u : Lp ℂ 2 μ[a]}
    (hpos : ∀ᵐ q ∂μ[a], 0 < W q)
    (hφ : MemLp (fun q ↦ (W q)⁻¹ • FT φ q) 2 μ[a])
    (hu : u =ᵐ[μ[a]] fun q ↦ W q • v q) :
    joinWaveSelectionCoordinateTest W φ hφ u = joinWaveSelectionPairing a φ v := by
  change inner ℂ (hφ.toLp _) u = _
  rw [L2.inner_def, joinWaveSelectionPairing]
  apply integral_congr_ae
  filter_upwards [hpos, hφ.coeFn_toLp, hu] with q hq ht hv
  rw [ht, hv, inner_real_weight_transfer, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]

private theorem join_cutoff_test_smooth (χ : 𝓢(Space, ℂ)) {φ : ST → ℂ}
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun q : ST ↦ χ q.2 * φ q) :=
  ((χ.smooth ⊤ : ContDiff ℝ ∞ (χ : Space → ℂ)).comp contDiff_snd).mul hφ

/-- For a real exterior cutoff, the actual convolution acting on the field
moves to multiplication of the physical test. The identity is obtained on
Schwartz slices through their inverse Fourier transforms and then integrated. -/
theorem joinWaveSelection_pairing_joinOuterCutoff {a : ℝ} (χ : 𝓢(Space, ℂ))
    (hχ : ∀ x, (χ x).im = 0) {φ v : ST → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hv : Measurable v)
    (hpre : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ • v q) 2 μ[a])
    (hpost : MemLp (joinOuterCutoff χ v) 2 μ[a]) :
    joinWaveSelectionPairing a φ (joinOuterCutoff χ v) =
      joinWaveSelectionPairing a (fun q ↦ χ q.2 * φ q) v := by
  let φcut : ST → ℂ := fun q ↦ χ q.2 * φ q
  have hcut := join_cutoff_test_smooth χ hφ
  have hcutc : HasCompactSupport φcut := hφc.mul_left
  have hl := joinWaveSelection_integrable_fieldPairing hφ hφc hpost
  have hr : Integrable (fun q ↦ inner ℂ (FT φcut q) (v q)) μ[a] := by
    have ht := memLp_join_test (a := a) (j := 1) hcut hcutc (by decide)
    refine (L2.integrable_inner (𝕜 := ℂ) (ht.toLp _) (hpre.toLp _)).congr ?_
    filter_upwards [ht.coeFn_toLp, hpre.coeFn_toLp] with q hq hq'
    rw [hq, hq', zpow_one, inner_real_weight_transfer, smul_smul,
      mul_inv_cancel₀ (japaneseBracket_pos q.2).ne', one_smul]
  have hs := ae_memLp_join_slice hpre
  rw [joinWaveSelectionPairing, joinWaveSelectionPairing, tail_prod]
  rw [tail_prod] at hl hr
  rw [integral_prod _ hl, integral_prod _ hr]
  apply integral_congr_ae
  filter_upwards [hs] with s hvs
  let p := weightedPhysicalTestSlice φ hφ hφc s
  let pbar := weightedPhysicalTestSlice _ (contDiff_weightedPhysicalTest_conj hφ)
    (hasCompactSupport_weightedPhysicalTest_conj hφc) s
  obtain ⟨hcs, he⟩ := physicalHnegOneSlice_joinOuterCutoff χ
    (hv.comp (measurable_const.prodMk measurable_id)) hvs
  have hleft := physicalHnegOneSlice_apply hcs.coeFn_toLp p pbar (fun _ ↦ rfl)
  let pcut := weightedPhysicalTestSlice φcut hcut hcutc s
  have hright := physicalHnegOneSlice_apply hvs.coeFn_toLp pcut
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ pbar) (fun x ↦ by
      rw [SchwartzMap.pairing_apply_apply]
      change χ x * conj (φ (s, x)) = conj (χ x * φ (s, x))
      rw [map_mul, Complex.conj_eq_iff_im.mpr (hχ x)])
  simp only [SchwartzMap.fourier_coe] at hleft hright
  change (∫ ξ, (joinOuterCutoff χ v (s, ξ)) * conj (𝓕 (p : Space → ℂ) ξ)) =
    ∫ ξ, v (s, ξ) * conj (𝓕 (pcut : Space → ℂ) ξ)
  exact hleft.symm.trans ((he pbar).trans hright)


/-- The final cutoff is invisible on tests supported where it is one. -/
theorem joinWaveSelection_pairing_joinOuterCutoff_local {a : ℝ} (χ : 𝓢(Space, ℂ))
    (hχ : ∀ x, (χ x).im = 0) {φ v : ST → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hlocal : ∀ q ∈ tsupport φ, χ q.2 = 1) (hv : Measurable v)
    (hpre : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ • v q) 2 μ[a])
    (hpost : MemLp (joinOuterCutoff χ v) 2 μ[a]) :
    joinWaveSelectionPairing a φ (joinOuterCutoff χ v) = joinWaveSelectionPairing a φ v := by
  rw [joinWaveSelection_pairing_joinOuterCutoff χ hχ hφ hφc hv hpre hpost]
  congr 1
  funext q
  by_cases hq : q ∈ tsupport φ
  · rw [hlocal q hq, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]

/-- The encoded regular displacement after convolution evaluates on the
physically cut test, including when the pre-cutoff field is of order minus one. -/
theorem joinWaveSelectionCoordinateTest_joinOuterCutoff {a : ℝ} {W : ST → ℝ}
    (hW : Measurable W) {c : ℝ} (hc : 0 < c) (hle : ∀ᵐ q ∂μ[a], c ≤ W q)
    (χ : 𝓢(Space, ℂ)) (hχ : ∀ x, (χ x).im = 0)
    {φ v : ST → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hv : Measurable v) (hpre : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ • v q) 2 μ[a])
    {u : Lp ℂ 2 μ[a]} (hu : u =ᵐ[μ[a]] fun q ↦ W q • joinOuterCutoff χ v q) :
    joinWaveSelectionCoordinateTest W φ
      (joinWaveSelection_memLp_coordinateTest hW hc hle hφ hφc) u =
      joinWaveSelectionPairing a (fun q ↦ χ q.2 * φ q) v := by
  have hpos := hle.mono fun _ hq ↦ hc.trans_le hq
  rw [joinWaveSelectionCoordinateTest_apply hpos _ hu]
  exact joinWaveSelection_pairing_joinOuterCutoff χ hχ hφ hφc hv hpre
    (joinWaveSelection_memLp_of_regularWeight hW hc hle ((Lp.memLp u).ae_eq hu))

/-- The complete adjoint preserves the support of the original test. -/
theorem tsupport_joinWaveSelectionAdjoint_subset
    (B : ST → Space) (b : ℝ) (d : Fin 3 → Fin 3 → ST → ℝ)
    (H V₀ : ℝ → ℝ) (W₀ : ST → ℝ) (ψ : ST → ℂ) :
    tsupport (joinWaveSelectionAdjoint B b d H V₀ W₀ ψ) ⊆ tsupport ψ := by
  refine closure_minimal (fun q hq ↦ ?_) isClosed_closure
  by_contra hn
  have hp := image_eq_zero_of_notMem_tsupport
    (fun h ↦ hn (tsupport_backwardTestWave_subset B (backwardHalfDivergenceShift B (-b)) d ψ h))
  exact hq (by rw [joinWaveSelectionAdjoint, hp, image_eq_zero_of_notMem_tsupport hn,
    mul_zero, add_zero])

/-- The localized lower-order coefficient preserves compactly supported smooth
tests, as does the principal adjoint. -/
theorem joinWaveSelection_test_regular
    {B : ST → Space} (hB : ContDiff ℝ ∞ B) (b : ℝ)
    {d : Fin 3 → Fin 3 → ST → ℝ} (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {H V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {χ : Space → ℝ}
    (ht : ContDiff ℝ ∞ (fun s ↦ H s ^ (-2 : ℤ) * V₀ s))
    (hW₀ : ContDiff ℝ ∞ W₀) (hχ : ContDiff ℝ ∞ χ)
    {ψ : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    let P := backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ
    let K := fun q : ST ↦ joinWavePhysicalCoefficient H χ V₀ W₀ q.1 q.2 * ψ q
    let adj := joinWaveSelectionAdjoint B b d H V₀ W₀ ψ
    (ContDiff ℝ ∞ P ∧ HasCompactSupport P) ∧
      (ContDiff ℝ ∞ K ∧ HasCompactSupport K) ∧
      (ContDiff ℝ ∞ adj ∧ HasCompactSupport adj) := by
  intro P K adj
  have hp := contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB (-b)) hd hψ
  have hpc := hasCompactSupport_backwardTestWave B (backwardHalfDivergenceShift B (-b)) d hψc
  have hk : ContDiff ℝ ∞ (fun q : ST ↦ ((H q.1 ^ (-2 : ℤ) * V₀ q.1 + W₀ q : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((ht.comp contDiff_fst).add hW₀)
  have hkm : ContDiff ℝ ∞ (fun q : ST ↦ (χ q.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp contDiff_snd)
  have hK : ContDiff ℝ ∞ K := by
    simpa only [K, joinWavePhysicalCoefficient, Complex.ofReal_mul] using (hkm.mul hk).mul hψ
  have hKc : HasCompactSupport K := hψc.mul_left
  exact ⟨⟨hp, hpc⟩, ⟨hK, hKc⟩, ⟨hp.add (hk.mul hψ),
    hψc.of_isClosed_subset isClosed_closure
      (tsupport_joinWaveSelectionAdjoint_subset B b d H V₀ W₀ ψ)⟩⟩

/-- The localized symbol is bounded by the Fourier `L¹` norm of its
kernel cutoff. This bound is independent of the exterior spatial cutoff. -/
theorem norm_localizedJoinSymbol_le_fourierL1 (ρ : 𝓢(Space, ℂ)) (h δ s : ℝ) (ξ : Space) :
    ‖localizedJoinSymbol ρ h δ s ξ‖ ≤ ∫ y, ‖(𝓕 ρ : 𝓢(Space, ℂ)) y‖ := by
  rw [localizedJoinSymbol_eq, complexConvolution]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (𝓕 ρ : 𝓢(Space, ℂ)).integrable.norm
  exact ae_of_all _ fun y ↦ by
    change ‖(𝓕 ρ : 𝓢(Space, ℂ)) y * (joinSymbol h δ (s, ξ - y) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (joinSymbol_mem_Icc (s, ξ - y)).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (joinSymbol_mem_Icc (s, ξ - y)).2

/-- Both actual source multipliers preserve the `X₀` profile. -/
theorem joinWaveSelection_memLp_splitSource {a h δ : ℝ} {H : ℝ → ℝ}
    {W : ST → ℝ} {F : ST → ℂ} (ρ : 𝓢(Space, ℂ))
    (hF : MemLp (sourceX0Profile H W F) 2 μ[a]) :
    MemLp (sourceX0Profile H W (fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F q)) 2 μ[a] ∧
      MemLp (sourceX0Profile H W (joinBackwardSource ρ h δ F)) 2 μ[a] := by
  let m : ST → ℂ := fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2
  let C : ℝ := ∫ y, ‖(𝓕 ρ : 𝓢(Space, ℂ)) y‖
  have hm : Measurable m :=
    (Complex.continuous_ofReal.measurable.comp (measurable_joinSymbol h δ)).add
      (measurable_joinError ρ h δ)
  have hb : ∀ q, ‖m q‖ ≤ C := fun q ↦ norm_localizedJoinSymbol_le_fourierL1 ρ h δ q.1 q.2
  have hcomm (f : ST → ℂ) :
      sourceX0Profile H W (fun q ↦ f q * F q) = fun q ↦ f q * sourceX0Profile H W F q := by
    funext q
    simp only [sourceX0Profile, Complex.real_smul]
    ring
  have hmul (f : ST → ℂ) (hf : Measurable f) (D : ℝ) (hD : ∀ q, ‖f q‖ ≤ D) :
      MemLp (sourceX0Profile H W (fun q ↦ f q * F q)) 2 μ[a] := by
    rw [hcomm]
    refine (hF.norm.const_smul D).mono' (hf.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    exact ae_of_all _ fun q ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hD q) (norm_nonneg _)
  refine ⟨hmul m hm C hb, ?_⟩
  have he : joinBackwardSource ρ h δ F = fun q ↦ (1 - m q) * F q := by
    funext q
    simp only [joinBackwardSource, m, localizedJoinSymbol]
    ring
  rw [he]
  exact hmul (fun q ↦ 1 - m q) (measurable_const.sub hm) (1 + C) fun q ↦
    (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_right (hb q) 1)


private theorem measurable_join_d4 {H : ℝ → ℝ} (hH : Measurable H) :
    Measurable (fun q : ST ↦ d4 (H q.1) (japaneseBracket q.2)) :=
  measurable_const.add ((((hH.comp measurable_fst).pow_const (5 : ℕ)).mul
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)).pow_const (4 : ℕ))

private theorem one_le_join_d4 (H freq : ℝ) : 1 ≤ d4 H freq := by
  rw [d4]
  exact le_add_of_nonneg_right (Even.pow_nonneg (by decide) _)

/-- A regular displacement with the fourth-order factor has unweighted
square-integrable Fourier profile whenever its remaining weight is bounded below. -/
theorem joinWaveSelection_memLp_field_of_d4 {a : ℝ} {H : ℝ → ℝ} {U : ST → ℝ}
    (hH : Measurable H) (hU : Measurable U) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ᵐ q ∂μ[a], c ≤ U q) {v : ST → ℂ}
    (hv : MemLp (fun q ↦ (U q * d4 (H q.1) (japaneseBracket q.2)) • v q) 2 μ[a]) :
    MemLp v 2 μ[a] := by
  refine joinWaveSelection_memLp_of_regularWeight (hU.mul (measurable_join_d4 hH)) hc ?_ hv
  filter_upwards [hlo] with q hq
  exact hq.trans (le_mul_of_one_le_right (hc.le.trans hq) (one_le_join_d4 _ _))

private theorem integrable_join_test_slice {φ : ST → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (s : ℝ) : Integrable (fun x ↦ φ (s, x)) :=
  (weightedPhysicalTestSlice φ hφ hφc s).integrable

/-- All the test integrability conditions in the joined weak equation follow
from the source norms and the fourth-order displacement norms of the branches. -/
theorem joinWaveSelection_integrable_testPairs
    {a h δ : ℝ} (ρ : 𝓢(Space, ℂ))
    {B : ST → Space} (hB : ContDiff ℝ ∞ B) (b : ℝ)
    {d : Fin 3 → Fin 3 → ST → ℝ} (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {H V₀ : ℝ → ℝ} {χ : Space → ℝ} {W₀ : ST → ℝ}
    (ht : ContDiff ℝ ∞ (fun s ↦ H s ^ (-2 : ℤ) * V₀ s))
    (hW₀ : ContDiff ℝ ∞ W₀) (hχ : ContDiff ℝ ∞ χ) (hH : Measurable H)
    {W U V : ST → ℝ} (hW : Measurable W) (hU : Measurable U) (hV : Measurable V)
    {c : ℝ} (hc : 0 < c)
    (hsrc : ∀ᵐ q ∂μ[a], c ≤ sourceTimeWeight H q.1 * W q)
    (hUlo : ∀ᵐ q ∂μ[a], c ≤ U q) (hVlo : ∀ᵐ q ∂μ[a], c ≤ V q)
    {w z F' E₁ E₂ ψ : ST → ℂ}
    (hF' : MemLp (sourceX0Profile H W F') 2 μ[a])
    (hE₁ : MemLp (sourceX0Profile H W E₁) 2 μ[a])
    (hE₂ : MemLp (sourceX0Profile H W E₂) 2 μ[a])
    (hw : MemLp (fun q ↦ (U q * d4 (H q.1) (japaneseBracket q.2)) • w q) 2 μ[a])
    (hz : MemLp (fun q ↦ (V q * d4 (H q.1) (japaneseBracket q.2)) • z q) 2 μ[a])
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    let P := backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ
    let K := fun q : ST ↦ joinWavePhysicalCoefficient H χ V₀ W₀ q.1 q.2 * ψ q
    let adj := joinWaveSelectionAdjoint B b d H V₀ W₀ ψ
    (∀ᵐ s ∂ν[a], Integrable (fun x ↦ ψ (s, x)) ∧
      Integrable (fun x ↦ P (s, x)) ∧ Integrable (fun x ↦ K (s, x))) ∧
    (∀ v ∈ ({(fun q ↦ localizedJoinSymbol ρ h δ q.1 q.2 * F' q),
      joinBackwardSource ρ h δ F', E₁, E₂} : Set (ST → ℂ)),
      Integrable (fun q ↦ inner ℂ (FT ψ q) (v q)) μ[a]) ∧
    Integrable (fun q ↦ inner ℂ (FT (fun p ↦ (χ p.2 : ℂ) * adj p) q) (w q)) μ[a] ∧
    Integrable (fun q ↦ inner ℂ (FT P q) (z q)) μ[a] ∧
    Integrable (fun q ↦ inner ℂ (FT K q) (z q)) μ[a] := by
  intro P K adj
  obtain ⟨⟨hp, hpc⟩, ⟨hk, hkc⟩, ⟨hadj, hadjc⟩⟩ :=
    joinWaveSelection_test_regular hB b hd ht hW₀ hχ hψ hψc
  have hcut : ContDiff ℝ ∞ (fun q : ST ↦ (χ q.2 : ℂ) * adj q) :=
    (Complex.ofRealCLM.contDiff.comp (hχ.comp contDiff_snd)).mul hadj
  have hcutc : HasCompactSupport (fun q : ST ↦ (χ q.2 : ℂ) * adj q) := hadjc.mul_left
  have hw₂ := joinWaveSelection_memLp_field_of_d4 hH hU hc hUlo hw
  have hz₂ := joinWaveSelection_memLp_field_of_d4 hH hV hc hVlo hz
  refine ⟨ae_of_all _ (fun s ↦ ⟨integrable_join_test_slice hψ hψc s,
    integrable_join_test_slice hp hpc s, integrable_join_test_slice hk hkc s⟩),
    ?_, joinWaveSelection_integrable_fieldPairing hcut hcutc hw₂,
    joinWaveSelection_integrable_fieldPairing hp hpc hz₂,
    joinWaveSelection_integrable_fieldPairing hk hkc hz₂⟩
  obtain ⟨hl, hh⟩ := joinWaveSelection_memLp_splitSource ρ hF'
  have hpair {v : ST → ℂ} (hv : MemLp (sourceX0Profile H W v) 2 μ[a]) :=
    joinWaveSelection_integrable_sourcePairing hH hW hc hsrc hv hψ hψc
  intro v hv
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact hpair hl
  · exact hpair hh
  · exact hpair hE₁
  · exact hpair hE₂


/-- The test observable for the actual fourth-order displacement coordinate
is bounded on its encoded Hilbert space. -/
noncomputable def joinWaveSelectionRegularTest {a : ℝ} {H : ℝ → ℝ} {U : ST → ℝ}
    (hH : Measurable H) (hU : Measurable U) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᵐ q ∂μ[a], c ≤ U q) {φ : ST → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Lp ℂ 2 μ[a] →L[ℂ] ℂ :=
  joinWaveSelectionCoordinateTest
    (fun q ↦ U q * d4 (H q.1) (japaneseBracket q.2)) φ
    (joinWaveSelection_memLp_coordinateTest (hU.mul (measurable_join_d4 hH)) hc
      (hle.mono fun _ hq ↦ hq.trans (le_mul_of_one_le_right (hc.le.trans hq) (one_le_join_d4 _ _)))
      hφ hφc)

/-- Both exterior cutoff interfaces use the same convolution in the cycles convention. -/
theorem joinRegularCutoff_eq_joinOuterCutoff (χ : 𝓢(Space, ℂ)) (v : ST → ℂ) :
    joinRegularCutoff χ v = joinOuterCutoff χ v := rfl

/-- The fourth-order coordinate of the actual exterior convolution pairs with
the full adjoint as the uncut branch paired against the local adjoint with its
physical cutoff. The weight before localization can differ from the weight
after localization. -/
theorem joinWaveSelectionRegularTest_adjoint_local
    {a : ℝ} {B : ST → Space} (hB : ContDiff ℝ ∞ B) (b : ℝ)
    {d : Fin 3 → Fin 3 → ST → ℝ} (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {H V₀ : ℝ → ℝ} {W₀ : ST → ℝ} (hH : Measurable H)
    (ht : ContDiff ℝ ∞ (fun s ↦ H s ^ (-2 : ℤ) * V₀ s)) (hW₀ : ContDiff ℝ ∞ W₀)
    (χ : 𝓢(Space, ℂ)) (hχ : ∀ x, (χ x).im = 0)
    {ψ : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hlocal : ∀ q ∈ tsupport ψ, χ q.2 = 1)
    {U V : ST → ℝ} (hU : Measurable U) (hV : Measurable V)
    {c : ℝ} (hc : 0 < c) (hUlo : ∀ᵐ q ∂μ[a], c ≤ U q) (hVlo : ∀ᵐ q ∂μ[a], c ≤ V q)
    {v : ST → ℂ} (hv : Measurable v)
    (hvreg : MemLp (fun q ↦ (V q * d4 (H q.1) (japaneseBracket q.2)) • v q) 2 μ[a])
    {u : Lp ℂ 2 μ[a]} (hu : u =ᵐ[μ[a]]
      fun q ↦ (U q * d4 (H q.1) (japaneseBracket q.2)) • joinRegularCutoff χ v q) :
    let adj := joinWaveSelectionAdjoint B b d H V₀ W₀ ψ
    ∃ (hadj : ContDiff ℝ ∞ adj) (hadjc : HasCompactSupport adj),
      joinWaveSelectionRegularTest hH hU hc hUlo hadj hadjc u =
        joinWaveSelectionPairing a (fun q ↦ χ q.2 * adj q) v ∧
      joinWaveSelectionRegularTest hH hU hc hUlo hadj hadjc u =
        joinWaveSelectionPairing a adj v := by
  intro adj
  rw [joinRegularCutoff_eq_joinOuterCutoff] at hu
  have hχr : ContDiff ℝ ∞ (fun x ↦ (χ x).re) :=
    Complex.reCLM.contDiff.comp (χ.smooth ⊤)
  obtain ⟨_, _, hadj, hadjc⟩ := joinWaveSelection_test_regular hB b hd ht hW₀ hχr hψ hψc
  have hv₂ := joinWaveSelection_memLp_field_of_d4 hH hV hc hVlo hvreg
  have hvneg : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ • v q) 2 μ[a] := by
    have hm := (lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_snd : Measurable (Prod.snd : ST → Space))).inv
    refine hv₂.of_le (hm.smul hv).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos q.2).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_japaneseBracket q.2))
  have hlo : ∀ᵐ q ∂μ[a], c ≤ U q * d4 (H q.1) (japaneseBracket q.2) :=
    hUlo.mono fun q hq ↦ hq.trans (le_mul_of_one_le_right (hc.le.trans hq) (one_le_join_d4 _ _))
  have hrep := joinWaveSelectionCoordinateTest_joinOuterCutoff
    (hU.mul (measurable_join_d4 hH)) hc hlo χ hχ hadj hadjc hv hvneg hu
  refine ⟨hadj, hadjc, hrep, ?_⟩
  change joinWaveSelectionCoordinateTest _ _ _ u = _
  rw [joinWaveSelectionCoordinateTest_apply (hlo.mono fun _ hq ↦ hc.trans_le hq) _ hu]
  exact joinWaveSelection_pairing_joinOuterCutoff_local χ hχ hadj hadjc
    (fun q hq ↦ hlocal q (tsupport_joinWaveSelectionAdjoint_subset B b d H V₀ W₀ ψ hq))
    hv hvneg (joinWaveSelection_memLp_of_regularWeight (hU.mul (measurable_join_d4 hH)) hc hlo
      ((Lp.memLp u).ae_eq hu))


private theorem ae_join_time_mem (a : ℝ) : ∀ᵐ q ∂μ[a], q.1 ∈ Ioi a := by
  rw [tail_prod]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

/-- The actual regular low displacement profile controls the unweighted
Fourier displacement on a nonnegative tail. This applies before or after
the final spatial convolution, at the corresponding threshold. -/
theorem joinWaveSelection_memLp_low_displacement
    {A t K : ℕ → ℝ} {a h δ γ threshold : ℝ}
    (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    {v : ST → ℂ} (hv : MemLp (joinRegularProfile hstarts t K γ h δ threshold 0 v) 2 μ[a]) :
    MemLp v 2 μ[a] := by
  let U : ST → ℝ := fun q ↦ smoothScheduleWeight hstarts t K γ h δ threshold q.1
    (japaneseBracket q.2)
  have hH : Measurable (sourceScheduleScale h δ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hU : Measurable U :=
    (measurable_pos_smooth_schedule_thresholdWeight ht hstarts K γ h δ threshold).1
  have hUlo : ∀ᵐ q ∂μ[a], 1 ≤ U q := by
    filter_upwards [ae_join_time_mem a] with q hq
    have htime := ha.trans (le_of_lt (mem_Ioi.mp hq))
    apply Real.one_le_exp
    exact add_nonneg (mul_nonneg hγ htime) (Finset.sum_nonneg fun i _ ↦
      (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ htime).1)
  apply joinWaveSelection_memLp_field_of_d4 hH hU zero_lt_one hUlo
  refine hv.ae_eq (ae_of_all _ fun q ↦ ?_)
  rw [joinRegularProfile, sourceTemporalWeightedProfile, pow_zero, mul_one, smul_smul]
  change (d4 _ _ * U q) • v q = (U q * d4 _ _) • v q
  rw [mul_comm]

/-- On the late tail the `X₀` time weight and any source frequency weight
bounded below by one have product bounded below by one. -/
theorem joinWaveSelection_one_le_sourceWeight {a : ℝ} {H : ℝ → ℝ} {W : ST → ℝ}
    (hL : ∀ s ∈ Ioi a, 1 ≤ Real.log (H s)⁻¹) (hW : ∀ᵐ q ∂μ[a], 1 ≤ W q) :
    ∀ᵐ q ∂μ[a], 1 ≤ sourceTimeWeight H q.1 * W q := by
  filter_upwards [ae_join_time_mem a, hW] with q hq hw
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (hL _ hq) (by norm_num)) hw

/-- The order-zero terminal time weight is bounded below by one on the late
nonnegative tail under the schedule's sign conditions. -/
theorem joinWaveSelection_one_le_backwardWaveWeight_zero
    {A t : ℕ → ℝ} {a h δ γ : ℝ}
    (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (ha : 0 ≤ a) (hL : ∀ s ∈ Ioi a, 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹) :
    ∀ᵐ q ∂μ[a], 1 ≤ backwardWaveWeight h δ γ A t 0 q.1 := by
  filter_upwards [ae_join_time_mem a] with q hq
  have htime : 0 ≤ q.1 := ha.trans (le_of_lt (mem_Ioi.mp hq))
  have he : 0 ≤ smoothLevelLimit γ (δ / 32) A t q.1 := by
    rw [← sourceFullExponent_eq_smoothLevelLimit ht hstarts, sourceFullExponent]
    exact add_nonneg (mul_nonneg hγ htime) (Finset.sum_nonneg fun i _ ↦
      (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ htime).1)
  rw [backwardWaveWeight, zpow_zero, mul_one]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (hL _ hq) (by norm_num))
    (Real.one_le_exp he)


/-- The actual fourth-order terminal displacement controls its unweighted
Fourier profile on the late nonnegative tail. -/
theorem joinWaveSelection_memLp_terminal_displacement
    {A t : ℕ → ℝ} {a h δ γ : ℝ}
    (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hlim : Tendsto A atTop atTop) (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    (hL : ∀ s ∈ Ioi a, 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    {z : ST → ℂ} (hz : MemLp (fun q ↦ (backwardWaveWeight h δ γ A t 0 q.1 *
      d4 (sourceScheduleScale h δ q.1) (japaneseBracket q.2)) • z q) 2 μ[a]) :
    MemLp z 2 μ[a] := by
  have hH : Measurable (sourceScheduleScale h δ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  exact joinWaveSelection_memLp_field_of_d4 hH
    ((measurable_backwardWaveWeight ht hlim 0).comp measurable_fst) zero_lt_one
    (joinWaveSelection_one_le_backwardWaveWeight_zero hstarts ht hA hδ hγ ha hL) hz

end NLW
