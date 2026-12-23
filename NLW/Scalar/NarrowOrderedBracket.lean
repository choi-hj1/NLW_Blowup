module

public import NLW.Scalar.NarrowWindowComposition

import all NLW.Scalar.NarrowWindowComposition
import all NLW.Scalar.WeylPairOrder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! # Ordered first correction for narrow-window Weyl symbols -/

public section

namespace NLW

noncomputable section

open Filter MeasureTheory Set WithLp FourierTransform
open scoped ContDiff FourierTransform InnerProductSpace RealInnerProductSpace Topology

local notation "V" => (volume : Measure Space)
local notation "Σ₀" => (V + Measure.dirac (0 : Space))
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "L²" => Lp ℂ 2 V
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)

private def covectorInclusion : Space →L[ℝ] Space × Space :=
  ContinuousLinearMap.inr ℝ Space Space

private theorem hasFDerivAt_covectorSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space × Space → E} (hg : Differentiable ℝ g) (y z : Space) :
    HasFDerivAt (fun w ↦ g (y, w)) ((fderiv ℝ g (y, z)).comp covectorInclusion) z := by
  have h : HasFDerivAt (fun w : Space ↦ ((y, 0) : Space × Space) + covectorInclusion w)
      covectorInclusion z := covectorInclusion.hasFDerivAt.const_add _
  have h' : HasFDerivAt (fun w : Space ↦ (y, w)) covectorInclusion z := by
    simpa [covectorInclusion] using h
  exact (hg (y, z)).hasFDerivAt.comp z h'

private theorem contDiff_directionalJet {g : Space × Space → ℂ}
    (hg : ContDiff ℝ 12 g) (e : Space × Space) :
    ContDiff ℝ 11 (fun t ↦ fderiv ℝ g t e) :=
  (ContinuousLinearMap.apply ℝ ℂ e).contDiff.comp (hg.fderiv_right (by norm_num))

private theorem directionalJet_bound {g : Space × Space → ℂ} {L : ℝ}
    (hg : ContDiff ℝ 12 g)
    (hJ : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n g t‖ ≤ L)
    {e : Space × Space} (he : ‖e‖ ≤ 1) {n : ℕ} (hn : n ≤ 11) (t : Space × Space) :
    ‖iteratedFDeriv ℝ n (fun t ↦ fderiv ℝ g t e) t‖ ≤ L := by
  have h₁₁ : (n : ℕ∞ω) ≤ 11 := by exact_mod_cast hn
  calc
    _ ≤ ‖ContinuousLinearMap.apply ℝ ℂ e‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ g) t‖ :=
      (ContinuousLinearMap.apply ℝ ℂ e).norm_iteratedFDeriv_comp_left
        (hg.fderiv_right (show (11 : ℕ∞ω) + 1 ≤ 12 by norm_num)).contDiffAt h₁₁
    _ ≤ _ := by
      rw [norm_iteratedFDeriv_fderiv]
      have hA : ‖ContinuousLinearMap.apply ℝ ℂ e‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro u
        exact (u.le_opNorm e).trans (by simpa only [mul_one, one_mul] using
          (mul_le_mul_of_nonneg_left he (norm_nonneg u)))
      exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans (hJ _ (by omega) t)

private theorem covectorJet_exterior {K : Set Space} {q : Space → Space → ℂ} {y₀ : Space}
    (hq : Differentiable ℝ (Function.uncurry q))
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (e : Space) :
    ∀ y ∉ K, ∀ z, fderiv ℝ (Function.uncurry q) (y, z) (0, e) =
      fderiv ℝ (Function.uncurry q) (y₀, z) (0, e) := by
  intro y hy z
  have h : (fun w ↦ q y w) = fun w ↦ q y₀ w := funext (he y hy)
  have h' := congrArg (fun f : Space → ℂ ↦ fderiv ℝ f z e) h
  change (fderiv ℝ (fun w ↦ Function.uncurry q (y, w)) z) e =
    (fderiv ℝ (fun w ↦ Function.uncurry q (y₀, w)) z) e at h'
  rw [(hasFDerivAt_covectorSlice hq y z).fderiv, (hasFDerivAt_covectorSlice hq y₀ z).fderiv] at h'
  exact h'

private theorem spatialJet_exterior {K : Set Space} (hK : IsClosed K)
    {q : Space → Space → ℂ} {y₀ : Space}
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) {y : Space} (hy : y ∉ K) (z e : Space) :
    fderiv ℝ (Function.uncurry q) (y, z) (e, 0) = 0 := by
  have hh : Function.uncurry q =ᶠ[𝓝 (y, z)] (fun t : Space × Space ↦ q y₀ t.2) := by
    have hu : ∀ᶠ t : Space × Space in 𝓝 (y, z), t.1 ∈ Kᶜ :=
      (continuous_fst.tendsto (y, z)).eventually (hK.isOpen_compl.mem_nhds hy)
    exact hu.mono (fun t ht ↦ he t.1 ht t.2)
  rw [hh.fderiv_eq]
  by_cases hd : DifferentiableAt ℝ (fun t : Space × Space ↦ q y₀ t.2) (y, z)
  · have h : DifferentiableAt ℝ (fun w : Space ↦ q y₀ w) z := by
      have h' := hd.comp z ((differentiableAt_const (c := y)).prodMk differentiableAt_id)
      exact h'
    have H : HasFDerivAt (fun t : Space × Space ↦ q y₀ t.2)
        ((fderiv ℝ (fun w ↦ q y₀ w) z).comp (ContinuousLinearMap.snd ℝ Space Space)) (y, z) :=
      h.hasFDerivAt.comp (y, z) (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt
    rw [H.fderiv]
    exact map_zero (fderiv ℝ (fun w ↦ q y₀ w) z)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

private theorem hasFDerivAt_frozenDensity {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space}
    (hq : ContDiff ℝ 1 (Function.uncurry q))
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (l z : Space) :
    ∃ D : Space →L[ℝ] ℂ,
      HasFDerivAt (windowSpatialFourier (fun y w ↦ q y w - q y₀ w) l) D z ∧
      ∀ e, D e = windowSpatialFourier
        (fun y w ↦ fderiv ℝ (Function.uncurry q) (y, w) (0, e) -
          fderiv ℝ (Function.uncurry q) (y₀, w) (0, e)) l z := by
  let g : Space × Space → ℂ := fun t ↦ q t.1 t.2 - q y₀ t.2
  have hg : ContDiff ℝ 1 g := hq.sub (hq.comp (contDiff_const.prodMk contDiff_snd))
  have hG (y w : Space) : fderiv ℝ g (y, w) =
      fderiv ℝ (Function.uncurry q) (y, w) -
        (fderiv ℝ (Function.uncurry q) (y₀, w)).comp
          (covectorInclusion.comp (ContinuousLinearMap.snd ℝ Space Space)) := by
    have ha : HasFDerivAt (fun t : Space × Space ↦ q y₀ t.2)
        ((fderiv ℝ (Function.uncurry q) (y₀, w)).comp
          (covectorInclusion.comp (ContinuousLinearMap.snd ℝ Space Space))) (y, w) := by
      exact (hasFDerivAt_covectorSlice (hq.differentiable (by norm_num)) y₀ w).comp (y, w)
        (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt
    exact (((hq.differentiable (by norm_num)) (y, w)).hasFDerivAt.sub ha).fderiv
  let phase (y : Space) := Complex.exp (↑(-2 * Real.pi * ⟪y, l⟫_ℝ) * Complex.I)
  let F (w y : Space) := phase y • g (y, w)
  let D (w y : Space) := phase y • (fderiv ℝ g (y, w)).comp covectorInclusion
  have hF (w y : Space) : HasFDerivAt (F · y) (D w y) w :=
    (hasFDerivAt_covectorSlice (hg.differentiable (by norm_num)) y w).const_smul (phase y)
  have hp : Continuous phase := by dsimp [phase]; fun_prop
  have hDc : Continuous (Function.uncurry D) := by
    have hgc := hg.continuous_fderiv (by norm_num)
    change Continuous (fun t : Space × Space ↦ phase t.2 •
      (fderiv ℝ g (t.2, t.1)).comp covectorInclusion)
    exact (hp.comp continuous_snd).smul
      (((ContinuousLinearMap.compL ℝ Space (Space × Space) ℂ).flip covectorInclusion).continuous.comp
        (hgc.comp (continuous_snd.prodMk continuous_fst)))
  have hd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := V) (F := F)
    (u := univ) (k := K) (s := K) (Filter.univ_mem : (univ : Set Space) ∈ 𝓝 z)
    hK hK.measurableSet (hK.measure_ne_top (μ := V)) Subset.rfl
    ((hp.comp continuous_snd).smul
      (hg.continuous.comp (continuous_snd.prodMk continuous_fst))).continuousOn
    (fun y _ w _ ↦ (hF w y).differentiableAt.differentiableWithinAt)
    (by
      simp_rw [(fun w y ↦ (hF w y).fderiv)]
      exact hDc.continuousOn)
  have hEq : (fun w ↦ ∫ y in K, F w y) =
      windowSpatialFourier (fun y w ↦ q y w - q y₀ w) l := by
    funext w
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
      simp [F, g, he y hy])]
    exact (Real.fourier_eq' (fun y ↦ g (y, w)) l).symm
  simp only [(fun w y ↦ (hF w y).fderiv)] at hd
  refine ⟨_, hEq ▸ hd, fun e ↦ ?_⟩
  have hDz : Continuous (D z) := hDc.comp (continuous_const.prodMk continuous_id)
  have hI : Integrable (D z) (Measure.restrict V K) := hDz.continuousOn.integrableOn_compact hK
  rw [ContinuousLinearMap.integral_apply hI e]
  have hDe (y : Space) : D z y e = phase y •
      (fderiv ℝ (Function.uncurry q) (y, z) (0, e) -
        fderiv ℝ (Function.uncurry q) (y₀, z) (0, e)) := by
    simp [D, hG, covectorInclusion]
  simp_rw [hDe]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
    simp [covectorJet_exterior (hq.differentiable (by norm_num)) he e y hy z])]
  exact (Real.fourier_eq' (fun y ↦
    fderiv ℝ (Function.uncurry q) (y, z) (0, e) -
      fderiv ℝ (Function.uncurry q) (y₀, z) (0, e)) l).symm

private theorem hasFDerivAt_windowEntry {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} (H : ℝ)
    (hq : ContDiff ℝ 1 (Function.uncurry q))
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (l z : Space) :
    ∃ D : Space →L[ℝ] ℂ, HasFDerivAt (narrowWindowEntryAmplitude q y₀ H l) D z ∧
      ∀ e, D e = (2 * Real.pi * H) • narrowWindowEntryAmplitude
        (fun y w ↦ fderiv ℝ (Function.uncurry q) (y, w) (0, e)) y₀ H l z := by
  let h := 2 * Real.pi * H
  let S : Space →L[ℝ] Space := h • ContinuousLinearMap.id ℝ Space
  by_cases hl : l = 0
  · subst l
    have hd := (hasFDerivAt_covectorSlice (hq.differentiable (by norm_num)) y₀ (S z)).comp z
      S.hasFDerivAt
    refine ⟨((fderiv ℝ (Function.uncurry q) (y₀, S z)).comp covectorInclusion).comp S,
      ?_, fun e ↦ ?_⟩
    · convert hd using 1
      funext x
      simp [narrowWindowEntryAmplitude, S, h]
    · simp [narrowWindowEntryAmplitude, S, h, covectorInclusion]
  · obtain ⟨D, hD, hDe⟩ := hasFDerivAt_frozenDensity hK hq he l (S z)
    refine ⟨D.comp S, ?_, fun e ↦ ?_⟩
    · convert hD.comp z S.hasFDerivAt using 1
      funext x
      simp [narrowWindowEntryAmplitude, hl, S, h]
    · simpa [narrowWindowEntryAmplitude, hl, S, h, map_smul] using
        congrArg (fun v : ℂ ↦ h • v) (hDe e)

private theorem fderiv_windowEntry_apply {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} (H : ℝ)
    (hq : ContDiff ℝ 1 (Function.uncurry q))
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (l z e : Space) :
    fderiv ℝ (narrowWindowEntryAmplitude q y₀ H l) z e =
      (2 * Real.pi * H) • narrowWindowEntryAmplitude
        (fun y w ↦ fderiv ℝ (Function.uncurry q) (y, w) (0, e)) y₀ H l z := by
  obtain ⟨D, hD, hDe⟩ := hasFDerivAt_windowEntry hK H hq he l z
  rw [hD.fderiv, hDe]

private theorem norm_windowEntry_spatialJet {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} (hy₀ : y₀ ∉ K) (H : ℝ)
    (hq : ContDiff ℝ 1 (Function.uncurry q))
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (l z e : Space) :
    narrowWindowEntryAmplitude (fun y w ↦ fderiv ℝ (Function.uncurry q) (y, w) (e, 0))
        y₀ H l z =
      (2 * (Real.pi : ℂ) * Complex.I) *
        (⟪e, l⟫_ℝ : ℂ) * narrowWindowEntryAmplitude q y₀ H l z := by
  by_cases hl : l = 0
  · subst l
    simp [narrowWindowEntryAmplitude, spatialJet_exterior hK.isClosed he hy₀]
  let w := (2 * Real.pi * H) • z
  let g (y : Space) := q y w - q y₀ w
  have hg : ContDiff ℝ 1 g := (hq.comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const
  have hs : HasCompactSupport g :=
    hK.of_isClosed_subset isClosed_closure (compact_symbol_support hK he w)
  have hi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hs
  have h'i : Integrable (fderiv ℝ g) :=
    (hg.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hs.fderiv (𝕜 := ℝ))
  have hd (y : Space) : fderiv ℝ g y e = fderiv ℝ (Function.uncurry q) (y, w) (e, 0) := by
    let S := ContinuousLinearMap.inl ℝ Space Space
    have h : HasFDerivAt (fun x : Space ↦ S x + (0, w)) S y :=
      S.hasFDerivAt.add_const _
    have hj := (((hq.differentiable (by norm_num)) (S y + (0, w))).hasFDerivAt.comp y h).sub_const
      (q y₀ w)
    simpa [g, S, Function.comp_def] using congrArg (fun T : Space →L[ℝ] ℂ ↦ T e) hj.fderiv
  have h₀ (z : Space) : fderiv ℝ (Function.uncurry q) (y₀, z) (e, 0) = 0 :=
    spatialJet_exterior hK.isClosed he hy₀ z e
  simp only [narrowWindowEntryAmplitude, hl, ite_false, h₀, sub_zero]
  change 𝓕 (fun y ↦ fderiv ℝ (Function.uncurry q) (y, w) (e, 0)) l = _ * 𝓕 g l
  simp_rw [← hd]
  rw [← Real.fourier_continuousLinearMap_apply h'i, Real.fourier_fderiv hi
    (hg.differentiable (by norm_num)) h'i]
  rw [VectorFourier.fourierSMulRight_apply]
  change -(2 * (Real.pi : ℂ) * Complex.I) • (-⟪l, e⟫_ℝ) • (𝓕 g l) = _
  simp only [Complex.real_smul, Complex.ofReal_neg, smul_eq_mul]
  rw [real_inner_comm]
  ring

local notation "basis₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)

private theorem clm_eq_sum_coordinates (T : Space →L[ℝ] ℂ) :
    T = ∑ j : Fin 3, (innerSL ℝ (basis₃ j)).smulRight (T (basis₃ j)) := by
  ext1 x
  change T x = (ContinuousLinearMap.apply ℝ ℂ x) (∑ j : Fin 3,
    (innerSL ℝ (basis₃ j)).smulRight (T (basis₃ j)))
  rw [map_sum]
  change T x = ∑ j : Fin 3, ⟪basis₃ j, x⟫_ℝ • T (basis₃ j)
  simp_rw [← OrthonormalBasis.repr_apply_apply, ← map_smul, ← map_sum,
    OrthonormalBasis.sum_repr]

private theorem twiceDifferentiable_windowEntry {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} (H : ℝ)
    (hq : ContDiff ℝ 12 (Function.uncurry q))
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (l : Space) :
    ContDiff ℝ 2 (narrowWindowEntryAmplitude q y₀ H l) := by
  let a := narrowWindowEntryAmplitude q y₀ H l
  have hq' := hq.of_le (by norm_num : (1 : ℕ∞ω) ≤ 12)
  have had (z : Space) : DifferentiableAt ℝ a z :=
    (hasFDerivAt_windowEntry hK H hq' he l z).choose_spec.1.differentiableAt
  have hf (q : Space → Space → ℂ)
      (hq : ContDiff ℝ 1 (Function.uncurry q))
      (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) :
      ContDiff ℝ 1 (narrowWindowEntryAmplitude q y₀ H l) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z ↦ (hasFDerivAt_windowEntry hK H hq he l z).choose_spec.1.differentiableAt, ?_⟩
    have hd (i : Fin 3) : Continuous (fun z ↦ fderiv ℝ (narrowWindowEntryAmplitude q y₀ H l) z
        (basis₃ i)) := by
      have hc : Continuous (fun t : Space × Space ↦
          fderiv ℝ (Function.uncurry q) t (0, basis₃ i)) :=
        (ContinuousLinearMap.apply ℝ ℂ ((0, basis₃ i) : Space × Space)).continuous.comp
          (hq.continuous_fderiv (by norm_num))
      rw [show (fun z ↦ fderiv ℝ (narrowWindowEntryAmplitude q y₀ H l) z (basis₃ i)) =
        fun z ↦ (2 * Real.pi * H) • narrowWindowEntryAmplitude
          (fun y w ↦ fderiv ℝ (Function.uncurry q) (y, w) (0, basis₃ i)) y₀ H l z from
        funext fun z ↦ fderiv_windowEntry_apply hK H hq he l z (basis₃ i)]
      by_cases h : l = 0
      · subst l
        simp only [narrowWindowEntryAmplitude, ite_true]
        exact (hc.comp (f := fun z : Space ↦ (y₀, (2 * Real.pi * H) • z)) (by fun_prop)).const_smul (2 * Real.pi * H)
      · simp only [narrowWindowEntryAmplitude, h, ite_false]
        exact ((continuous_window_spatial_fourier_of_compact_support hK
          (a := fun y w ↦ fderiv ℝ (Function.uncurry q) (y, w) (0, basis₃ i) -
            fderiv ℝ (Function.uncurry q) (y₀, w) (0, basis₃ i))
          (hc.sub (hc.comp (continuous_const.prodMk continuous_snd)))
          (compact_symbol_support hK (covectorJet_exterior (hq.differentiable (by norm_num)) he (basis₃ i)))).comp
            (f := fun z : Space ↦ (l, (2 * Real.pi * H) • z)) (by fun_prop)).const_smul (2 * Real.pi * H)
    have heq := funext fun z ↦ clm_eq_sum_coordinates
      (fderiv ℝ (narrowWindowEntryAmplitude q y₀ H l) z)
    rw [heq]
    exact continuous_finsetSum _ fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space ℂ (innerSL ℝ (basis₃ i))).continuous.comp (hd i)
  have hc (i : Fin 3) : ContDiff ℝ 1 (fun z ↦ fderiv ℝ a z (basis₃ i)) := by
    simp_rw [a, fderiv_windowEntry_apply hK H hq' he]
    exact (hf _ ((contDiff_directionalJet hq (0, basis₃ i)).of_le (by norm_num))
      (covectorJet_exterior (hq.differentiable (by norm_num)) he (basis₃ i))).const_smul _
  change ContDiff ℝ (1 + 1) a
  refine contDiff_succ_iff_fderiv.mpr ⟨had, by norm_num, ?_⟩
  rw [funext fun z ↦ clm_eq_sum_coordinates (fderiv ℝ a z)]
  exact ContDiff.sum fun i _ ↦
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space ℂ (innerSL ℝ (basis₃ i))).contDiff.comp (hc i)

private theorem windowEntry_derivative_envelopes {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} {H L : ℝ} (hH : 0 < H) (hL : 0 ≤ L)
    (hq : ContDiff ℝ 12 (Function.uncurry q))
    (hJ : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (he : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (l z : Space) :
    let a := narrowWindowEntryAmplitude q y₀ H l
    let h := 2 * Real.pi * H
    let B := narrowWindowEnvelopeConstant K * L * japaneseBracket l ^ (-8 : ℤ)
    ‖a z‖ ≤ B ∧ ‖fderiv ℝ a z‖ ≤ h * B ∧
      ‖fderiv ℝ (fderiv ℝ a) z‖ ≤ h ^ 2 * B := by
  dsimp only
  let a := narrowWindowEntryAmplitude q y₀ H l
  let h := 2 * Real.pi * H
  let B := narrowWindowEnvelopeConstant K * L * japaneseBracket l ^ (-8 : ℤ)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (narrowWindowEnvelopeConstant_nonneg K) hL)
    (zpow_nonneg (japaneseBracket_pos l).le _)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hq₁₀ := hq.of_le (by norm_num : (10 : ℕ∞ω) ≤ 12)
  have hq₁ := hq.of_le (by norm_num : (1 : ℕ∞ω) ≤ 12)
  have h0 (z w : Space) := scale_narrowWindowEntryAmplitude hK hH hq₁₀
    (fun n hn ↦ hJ n (by omega)) he l z w
  refine ⟨(h0 z z).1, norm_fderiv_le_of_lip' ℝ (mul_nonneg hh hB)
    (.of_forall fun w ↦ (h0 w z).2), ?_⟩
  apply norm_fderiv_le_of_lip' ℝ (mul_nonneg (sq_nonneg h) hB)
  refine .of_forall fun w ↦ ?_
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro e h₁
  have hJ' (n : ℕ) (hn : n ≤ 11) (t : Space × Space) :=
    directionalJet_bound hq hJ (e := (0, e)) (by simp [h₁]) hn t
  have hjet := scale_narrowWindowEntryAmplitude hK hH
    ((contDiff_directionalJet hq (0, e)).of_le (by norm_num))
    (fun n hn t ↦ hJ' n (by omega) t)
    (covectorJet_exterior (hq.differentiable (by norm_num)) he e) l w z
  change ‖fderiv ℝ a w e - fderiv ℝ a z e‖ ≤ _
  simp only [a, fderiv_windowEntry_apply hK H hq₁ he,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (show 0 ≤ 2 * Real.pi * H from hh)]
  exact (mul_le_mul_of_nonneg_left hjet.2 hh).trans_eq (by
    change h * (h * B * ‖w - z‖) = h ^ 2 * B * ‖w - z‖
    ring)

private def secondShiftMoment (l : Space) : ℝ :=
  (1 + ‖l‖) ^ 2 * japaneseBracket l ^ (-8 : ℤ)

private theorem continuous_secondShiftMoment : Continuous secondShiftMoment :=
  ((continuous_const.add continuous_norm).pow 2).mul
    (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
      (fun l ↦ Or.inl (japaneseBracket_pos l).ne'))

/-- The decay envelope for a compact spatial perturbation has a finite second
absolute shift moment against volume and the exterior atom. -/
theorem integrable_narrowWindow_second_shift_moment :
    Integrable (fun l : Space ↦ (1 + ‖l‖) ^ 2 * japaneseBracket l ^ (-8 : ℤ)) Σ₀ := by
  refine ((integrable_shift_weight (-6) (by norm_num)).const_mul 4).mono'
    continuous_secondShiftMoment.aestronglyMeasurable (.of_forall fun l ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * japaneseBracket l) ^ 2 * japaneseBracket l ^ (-8 : ℤ) := by
      gcongr
      linarith only [one_le_japaneseBracket l, norm_le_japaneseBracket l]
    _ = 4 * japaneseBracket l ^ (-6 : ℤ) := by
      rw [mul_pow, mul_assoc, ← zpow_natCast (japaneseBracket l) 2,
        ← zpow_add₀ (japaneseBracket_pos l).ne']
      norm_num

/-- The second-moment mass of the compact Fourier envelope above a positive
shift radius is bounded by the inverse square of that radius. -/
theorem narrowWindow_second_shift_moment_tail_le {R : ℝ} (hR : 0 < R) :
    (∫ l : Space in {l | R ≤ ‖l‖}, (1 + ‖l‖) ^ 2 * japaneseBracket l ^ (-8 : ℤ) ∂Σ₀) ≤
      (4 / R ^ 2) * ∫ l : Space, japaneseBracket l ^ (-4 : ℤ) ∂Σ₀ := by
  let s : Set Space := {l | R ≤ ‖l‖}
  let w (l : Space) := japaneseBracket l ^ (-4 : ℤ)
  have hs : MeasurableSet s := isClosed_le continuous_const continuous_norm |>.measurableSet
  have hw : Integrable w Σ₀ := integrable_shift_weight (-4) le_rfl
  have hm : Integrable secondShiftMoment Σ₀ := integrable_narrowWindow_second_shift_moment
  have hw₀ (l : Space) : 0 ≤ (4 / R ^ 2) * w l := by dsimp [w]; positivity
  calc
    _ ≤ ∫ l in s, (4 / R ^ 2) * w l ∂Σ₀ := by
      refine setIntegral_mono_on hm.integrableOn (hw.const_mul _).integrableOn hs fun l hl ↦ ?_
      have h : R ≤ japaneseBracket l := (show R ≤ ‖l‖ from hl).trans (norm_le_japaneseBracket l)
      have h₁ : 1 + ‖l‖ ≤ 2 * japaneseBracket l := by
        linarith only [one_le_japaneseBracket l, norm_le_japaneseBracket l]
      dsimp only [secondShiftMoment, w]
      -- Multiply by the positive radius squared before comparing powers.
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity : 0 < R ^ 2)).2
      calc
        _ ≤ (2 * japaneseBracket l) ^ 2 * japaneseBracket l ^ (-8 : ℤ) *
            japaneseBracket l ^ (2 : ℕ) := by
          gcongr
        _ = 4 * ((japaneseBracket l ^ (2 : ℕ) * japaneseBracket l ^ (-8 : ℤ)) *
            japaneseBracket l ^ (2 : ℕ)) := by ring
        _ = _ := by
          simp only [← zpow_natCast (japaneseBracket l) 2, ← zpow_add₀ (japaneseBracket_pos l).ne']
          norm_num
    _ ≤ ∫ l, (4 / R ^ 2) * w l ∂Σ₀ :=
      setIntegral_le_integral (hw.const_mul _) (.of_forall hw₀)
    _ = _ := integral_const_mul _ _

/-- A uniform scalar remainder constant including the absolute second shift moment
of the Fourier envelope against volume plus the exterior atom. -/
@[expose] def narrowWindowOrderedRemainderConstant (K : Set Space) : ℝ :=
  (2 * Real.pi) ^ 2 * (1 + 2 * (4112 * (9 * volume.real K))) ^ 2 *
    (∫ l : Space, (1 + ‖l‖) ^ 2 * japaneseBracket l ^ (-8 : ℤ) ∂Σ₀) ^ 2

private theorem narrowWindowOrderedRemainderConstant_nonneg (K : Set Space) :
    0 ≤ narrowWindowOrderedRemainderConstant K := by unfold narrowWindowOrderedRemainderConstant; positivity

private theorem norm_windowEntry_pair_remainder_le {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} {H L M : ℝ}
    (hH : 0 < H) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ContDiff ℝ 12 (Function.uncurry q)) (hf : ContDiff ℝ 12 (Function.uncurry f))
    (hQ : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (hF : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry f) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    (p : Space × Space) (x : Space) :
    let a := narrowWindowEntryAmplitude q y₀ H
    let b := narrowWindowEntryAmplitude f y₀ H
    ‖weylPairRemainderAmplitude a b p x‖ ≤
      ((2 * Real.pi * H) ^ 2 * narrowWindowEnvelopeConstant K ^ 2 * L * M) *
        (secondShiftMoment p.1 * secondShiftMoment p.2) := by
  dsimp only
  let a := narrowWindowEntryAmplitude q y₀ H
  let b := narrowWindowEntryAmplitude f y₀ H
  let h := 2 * Real.pi * H
  let D := narrowWindowEnvelopeConstant K * L * japaneseBracket p.1 ^ (-8 : ℤ)
  let E := narrowWindowEnvelopeConstant K * M * japaneseBracket p.2 ^ (-8 : ℤ)
  have hqB (z : Space) := windowEntry_derivative_envelopes hK hH hL hq hQ hqe p.1 z
  have hfB (z : Space) := windowEntry_derivative_envelopes hK hH hM hf hF hfe p.2 z
  have hD : 0 ≤ D := (norm_nonneg _).trans (hqB x).1
  have hE : 0 ≤ E := (norm_nonneg _).trans (hfB x).1
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hTaylor := norm_weyl_shift_remainder_le
    (twiceDifferentiable_windowEntry hK H hq hqe p.1)
    (twiceDifferentiable_windowEntry hK H hf hfe p.2) x p.1 p.2
    (Q₁ := h * D) (Q₂ := h ^ 2 * D) (F₁ := h * E) (F₂ := h ^ 2 * E)
    (fun _ _ ↦ (hqB _).2.1) (fun _ _ ↦ (hqB _).2.2)
    (fun _ _ ↦ (hfB _).2.1) (fun _ _ ↦ (hfB _).2.2)
  have h₁ : ‖p.1‖ ≤ 1 + ‖p.1‖ := le_add_of_nonneg_left zero_le_one
  have h₂ : ‖p.2‖ ≤ 1 + ‖p.2‖ := le_add_of_nonneg_left zero_le_one
  have hsq (v w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
      (w ^ 2 + v ^ 2) / 8 + w * v / 4 ≤ (1 + v) ^ 2 * (1 + w) ^ 2 := by
    have ha : v ≤ (1 + v) * (1 + w) := by nlinarith only [hw, mul_nonneg hv hw]
    have hb : w ≤ (1 + v) * (1 + w) := by nlinarith only [hv, mul_nonneg hv hw]
    have hc := mul_le_mul ha hb hw (by positivity : 0 ≤ (1 + v) * (1 + w))
    nlinarith only [pow_le_pow_left₀ hv ha 2, pow_le_pow_left₀ hw hb 2, hc,
      sq_nonneg ((1 + v) * (1 + w))]
  calc
    _ ≤ (h ^ 2 * D * ‖p.2‖ ^ 2 * ‖b p.2 x‖ +
        ‖a p.1 x‖ * (h ^ 2 * E) * ‖p.1‖ ^ 2) / 8 +
          h * D * (h * E) * ‖p.2‖ * ‖p.1‖ / 4 := by
      simpa only [weylPairRemainderAmplitude, weylPairTaylorAmplitude, weylComposeAmplitude,
        neg_smul, ← sub_eq_add_neg, ← sub_sub, a, b, mul_assoc] using hTaylor
    _ ≤ (h ^ 2 * D * ‖p.2‖ ^ 2 * E + D * (h ^ 2 * E) * ‖p.1‖ ^ 2) / 8 +
          h * D * (h * E) * ‖p.2‖ * ‖p.1‖ / 4 := by
      gcongr
      · exact (hfB x).1
      · exact (hqB x).1
    _ = h ^ 2 * D * E * ((‖p.2‖ ^ 2 + ‖p.1‖ ^ 2) / 8 + ‖p.2‖ * ‖p.1‖ / 4) := by ring
    _ ≤ h ^ 2 * D * E * ((1 + ‖p.1‖) ^ 2 * (1 + ‖p.2‖) ^ 2) :=
      mul_le_mul_of_nonneg_left (hsq _ _ (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = _ := by dsimp [h, D, E, secondShiftMoment]; ring

/-- The spatial directional derivative of a scalar physical symbol. -/
@[expose] def narrowWindowSpatialJet (q : Space → Space → ℂ) (e y z : Space) : ℂ :=
  fderiv ℝ (Function.uncurry q) (y, z) (e, 0)

/-- The covector directional derivative of a scalar physical symbol. -/
@[expose] def narrowWindowCovectorJet (q : Space → Space → ℂ) (e y z : Space) : ℂ :=
  fderiv ℝ (Function.uncurry q) (y, z) (0, e)

/-- The linear term in the ordered midpoint product. At each coordinate the
first summand differentiates the left factor in the covector and the right
factor in space. The negative summand has the opposite derivative placement.
The physical Fourier convention gives the coefficient `H / (2 * I)`. -/
theorem narrowWindow_weylShiftCorrection_eq_ordered_bracket {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} (hy₀ : y₀ ∉ K) (H : ℝ)
    (hq : ContDiff ℝ 1 (Function.uncurry q)) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    (p : Space × Space) (z : Space) :
    let a := narrowWindowEntryAmplitude q y₀ H
    let b := narrowWindowEntryAmplitude f y₀ H
    weylShiftCorrection (a p.1) (b p.2) z p.1 p.2 =
      ((H : ℂ) / (2 * Complex.I)) * ∑ j : Fin 3,
        (narrowWindowEntryAmplitude (narrowWindowCovectorJet q (basis₃ j)) y₀ H p.1 z *
          narrowWindowEntryAmplitude (narrowWindowSpatialJet f (basis₃ j)) y₀ H p.2 z -
        narrowWindowEntryAmplitude (narrowWindowSpatialJet q (basis₃ j)) y₀ H p.1 z *
          narrowWindowEntryAmplitude (narrowWindowCovectorJet f (basis₃ j)) y₀ H p.2 z) := by
  dsimp only
  let a := narrowWindowEntryAmplitude q y₀ H
  let b := narrowWindowEntryAmplitude f y₀ H
  have hsum (T : Space →L[ℝ] ℂ) (v : Space) :
      T v = ∑ j : Fin 3, (⟪basis₃ j, v⟫_ℝ : ℂ) * T (basis₃ j) := by
    conv_lhs => rw [← OrthonormalBasis.sum_repr basis₃ v, map_sum]
    simp only [map_smul, OrthonormalBasis.repr_apply_apply, Complex.real_smul]
  change weylShiftCorrection (a p.1) (b p.2) z p.1 p.2 = _
  rw [weylShiftCorrection, hsum (fderiv ℝ (a p.1) z) p.2,
    hsum (fderiv ℝ (b p.2) z) p.1]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, a, b]
  apply Finset.sum_congr rfl
  intro j _
  have hxs := norm_windowEntry_spatialJet hK hy₀ H hq hqe p.1 z (basis₃ j)
  have hys := norm_windowEntry_spatialJet hK hy₀ H hf hfe p.2 z (basis₃ j)
  change narrowWindowEntryAmplitude (narrowWindowSpatialJet q (basis₃ j)) y₀ H p.1 z = _ at hxs
  change narrowWindowEntryAmplitude (narrowWindowSpatialJet f (basis₃ j)) y₀ H p.2 z = _ at hys
  have hxz := fderiv_windowEntry_apply hK H hq hqe p.1 z (basis₃ j)
  have hyz := fderiv_windowEntry_apply hK H hf hfe p.2 z (basis₃ j)
  change _ = (2 * Real.pi * H) •
    narrowWindowEntryAmplitude (narrowWindowCovectorJet q (basis₃ j)) y₀ H p.1 z at hxz
  change _ = (2 * Real.pi * H) •
    narrowWindowEntryAmplitude (narrowWindowCovectorJet f (basis₃ j)) y₀ H p.2 z at hyz
  rw [hxs, hys, hxz, hyz]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  field_simp [Complex.I_ne_zero]

private theorem ae_windowEntry_principal {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} {H L M : ℝ} (hH : 0 < H)
    (hq : ContDiff ℝ 10 (Function.uncurry q)) (hf : ContDiff ℝ 10 (Function.uncurry f))
    (hQ : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (hF : ∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry f) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    {v : Space → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 V) :
    let a := narrowWindowEntryAmplitude q y₀ H
    let b := narrowWindowEntryAmplitude f y₀ H
    let m := fun x (p : Space × Space) ↦ x - (1 / 2 : ℝ) • (p.1 + p.2)
    let P := fun x (p : Space × Space) ↦ a p.1 (m x p) * b p.2 (m x p) * v (x - (p.1 + p.2))
    (∀ᵐ x ∂V, Integrable (P x) (Σ₀.prod Σ₀)) ∧
    (∀ᵐ x ∂V, (∫ p, P x p ∂(Σ₀.prod Σ₀)) =
      weylFourierOp Σ₀ (narrowWindowEntryAmplitude (fun y z ↦ q y z * f y z) y₀ H) v x) ∧
    (∀ᵐ x ∂V, weylFourierOp Σ₀ a (weylFourierOp Σ₀ b v) x - (∫ p, P x p ∂(Σ₀.prod Σ₀)) =
      weylPairIntegral Σ₀ Σ₀ (fun p z ↦ weylComposeAmplitude a b p.1 p.2 z - a p.1 z * b p.2 z) v x) := by
  dsimp only
  let w (l : Space) := japaneseBracket l ^ (-8 : ℤ)
  let D := narrowWindowEnvelopeConstant K * L
  let E := narrowWindowEnvelopeConstant K * M
  have hw : Measurable w :=
    (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
      (fun l ↦ Or.inl (japaneseBracket_pos l).ne')).measurable
  have hwI := integrable_shift_weight (-8) (by norm_num)
  obtain ⟨hc, hI⟩ := weyl_compose_ae_of_envelopes
    (measurable_narrowWindowEntryAmplitude hK H hq.continuous hqe)
    (measurable_narrowWindowEntryAmplitude hK H hf.continuous hfe)
    (hw.const_mul D) (hw.const_mul E) (hwI.const_mul D) (hwI.const_mul E)
    (fun l z ↦ (scale_narrowWindowEntryAmplitude hK hH hq hQ hqe l z z).1)
    (fun l z ↦ (scale_narrowWindowEntryAmplitude hK hH hf hF hfe l z z).1) hv hv₂
  refine ⟨hI, ?_, hc⟩
  filter_upwards [hI] with x hi
  exact narrowWindow_principal_product hK H hq.continuous hf.continuous hqe hfe
    (integrable_narrowWindow_density hK hq hQ hqe)
    (integrable_narrowWindow_density hK hf hF hfe) hv x hi

private theorem lpNorm_ordered_pair_remainder {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} {H L M : ℝ}
    (hH : 0 < H) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ContDiff ℝ 12 (Function.uncurry q)) (hf : ContDiff ℝ 12 (Function.uncurry f))
    (hQ : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (hF : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry f) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    {v : Space → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 V) :
    let a := narrowWindowEntryAmplitude q y₀ H
    let b := narrowWindowEntryAmplitude f y₀ H
    let r := weylPairRemainderAmplitude a b
    (∀ᵐ x ∂V, Integrable (fun p : Space × Space ↦
      r p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) (Σ₀.prod Σ₀)) ∧
    MemLp (weylPairIntegral Σ₀ Σ₀ r v) 2 V ∧
    lpNorm (weylPairIntegral Σ₀ Σ₀ r v) 2 V ≤
      narrowWindowOrderedRemainderConstant K * H ^ 2 * L * M * lpNorm v 2 V := by
  dsimp only
  let a := narrowWindowEntryAmplitude q y₀ H
  let b := narrowWindowEntryAmplitude f y₀ H
  let C := (2 * Real.pi * H) ^ 2 * narrowWindowEnvelopeConstant K ^ 2 * L * M
  let B (p : Space × Space) := C * (secondShiftMoment p.1 * secondShiftMoment p.2)
  have ha := measurable_narrowWindowEntryAmplitude hK H hq.continuous hqe
  have hb := measurable_narrowWindowEntryAmplitude hK H hf.continuous hfe
  have h₁ : Measurable (fun t : (Space × Space) × Space ↦ t.1.1) :=
    measurable_fst.comp measurable_fst
  have h₂ : Measurable (fun t : (Space × Space) × Space ↦ t.1.2) :=
    measurable_snd.comp measurable_fst
  have hAD := measurable_weyl_fderiv_apply ha
    (fun l ↦ (twiceDifferentiable_windowEntry hK H hq hqe l).differentiable (by norm_num))
    h₁ measurable_snd h₂
  have hBD := measurable_weyl_fderiv_apply hb
    (fun l ↦ (twiceDifferentiable_windowEntry hK H hf hfe l).differentiable (by norm_num))
    h₂ measurable_snd h₁
  have hA := ha.comp (h₁.prodMk measurable_snd)
  have hB := hb.comp (h₂.prodMk measurable_snd)
  have hr : Measurable (Function.uncurry (weylPairRemainderAmplitude a b)) := by
    exact (measurable_weyl_pair_compose ha hb).sub ((hA.mul hB).add
      (((hAD.mul hB).sub (hA.mul hBD)).const_smul (1 / 2 : ℝ)))
  have hw := continuous_secondShiftMoment.measurable
  have hi : Integrable secondShiftMoment Σ₀ := integrable_narrowWindow_second_shift_moment
  have hKmeas : Measurable (fun t : Space × (Space × Space) ↦
      weylPairRemainderAmplitude a b t.2 (t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2)) *
        v (t.1 - (t.2.1 + t.2.2))) :=
    (hr.comp (f := fun t : Space × (Space × Space) ↦ (t.2, t.1 - (1 / 2 : ℝ) • (t.2.1 + t.2.2)))
      (by fun_prop)).mul (hv.comp (by fun_prop))
  obtain ⟨hI, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (K := fun x (p : Space × Space) ↦ weylPairRemainderAmplitude a b p
      (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2)))
    (s := fun p : Space × Space ↦ p.1 + p.2)
    (B := B) (measurable_fst.add measurable_snd) hKmeas
    (((hw.comp measurable_fst).mul (hw.comp measurable_snd)).const_mul C)
    ((hi.mul_prod hi).const_mul C)
    (fun p ↦ by unfold B C secondShiftMoment; positivity) hv hv₂
    (fun x p ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_windowEntry_pair_remainder_le hK hH hL hM hq hf hQ hF hqe hfe p _) (norm_nonneg _))
  refine ⟨hI, hm, hn.trans_eq ?_⟩
  dsimp only [B]
  rw [integral_const_mul, integral_prod_mul]
  unfold C narrowWindowOrderedRemainderConstant narrowWindowEnvelopeConstant secondShiftMoment
  ring

private theorem firstJet_data {K : Set Space} (hK : IsCompact K)
    {q : Space → Space → ℂ} {y₀ : Space} (hy₀ : y₀ ∉ K) {L : ℝ}
    (hq : ContDiff ℝ 12 (Function.uncurry q))
    (hQ : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (i : Fin 3) :
    let qx := narrowWindowSpatialJet q (basis₃ i)
    let qz := narrowWindowCovectorJet q (basis₃ i)
    (ContDiff ℝ 10 (Function.uncurry qx) ∧ ContDiff ℝ 10 (Function.uncurry qz)) ∧
    ((∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry qx) t‖ ≤ L) ∧
      (∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry qz) t‖ ≤ L)) ∧
    ((∀ y ∉ K, ∀ z, qx y z = qx y₀ z) ∧ (∀ y ∉ K, ∀ z, qz y z = qz y₀ z)) := by
  dsimp only
  refine ⟨⟨(contDiff_directionalJet hq (basis₃ i, 0)).of_le (by norm_num),
    (contDiff_directionalJet hq (0, basis₃ i)).of_le (by norm_num)⟩,
    ⟨fun n hn' t ↦ directionalJet_bound hq hQ (e := (basis₃ i, 0)) (by simp)
        (by omega) t,
      fun n hn' t ↦ directionalJet_bound hq hQ (e := (0, basis₃ i)) (by simp)
        (by omega) t⟩,
    ⟨fun y hy z ↦ (spatialJet_exterior hK.isClosed hqe hy z _).trans
        (spatialJet_exterior hK.isClosed hqe hy₀ z _).symm,
      covectorJet_exterior (hq.differentiable (by norm_num)) hqe _⟩⟩

/-- Ordered scalar Poisson bracket with the covector derivative on the left in the positive term. -/
@[expose] def narrowWindowScalarOrderedBracket (q f : Space → Space → ℂ) (y z : Space) : ℂ :=
  ∑ j : Fin 3,
    (narrowWindowCovectorJet q (basis₃ j) y z * narrowWindowSpatialJet f (basis₃ j) y z -
      narrowWindowSpatialJet q (basis₃ j) y z * narrowWindowCovectorJet f (basis₃ j) y z)

private theorem narrowWindowEntryAmplitude_finset_linear {ι : Type*} {K : Set Space}
    (hK : IsCompact K) {s : Finset ι} {q : ι → Space → Space → ℂ} {y₀ : Space}
    (hqc : ∀ i ∈ s, Continuous (Function.uncurry (q i)))
    (hqe : ∀ i ∈ s, ∀ y ∉ K, ∀ z, q i y z = q i y₀ z)
    (c : ι → ℂ) (H : ℝ) (l z : Space) :
    narrowWindowEntryAmplitude (fun y z ↦ ∑ i ∈ s, c i * q i y z) y₀ H l z =
      ∑ i ∈ s, c i * narrowWindowEntryAmplitude (q i) y₀ H l z := by
  by_cases hl : l = 0
  · simp only [narrowWindowEntryAmplitude, hl, ite_true]
  simp only [narrowWindowEntryAmplitude, hl, ite_false]
  let w := (2 * Real.pi * H) • z
  let phase (y : Space) := Complex.exp (↑(-2 * Real.pi * ⟪y, l⟫_ℝ) * Complex.I)
  have hI (i : ι) (hi : i ∈ s) :
      Integrable (fun y ↦ phase y * (q i y w - q i y₀ w)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (by dsimp [phase]; fun_prop : Continuous phase).mul
        (((hqc i hi).comp (continuous_id.prodMk continuous_const)).sub continuous_const)
    · apply hK.of_isClosed_subset isClosed_closure
      apply closure_minimal _ hK.isClosed
      intro y hy
      by_contra hn
      exact hy (by simp [hqe i hi y hn])
  change 𝓕 (fun y ↦ (∑ i ∈ s, c i * q i y w) - ∑ i ∈ s, c i * q i y₀ w) l =
    ∑ i ∈ s, c i * 𝓕 (fun y ↦ q i y w - q i y₀ w) l
  simp only [Real.fourier_eq', smul_eq_mul]
  calc
    _ = ∫ y, ∑ i ∈ s, c i * (phase y * (q i y w - q i y₀ w)) := by
      apply integral_congr_ae
      refine .of_forall fun y ↦ ?_
      simp only [phase, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i hi ↦ (hI i hi).const_mul (c i))]
      simp only [integral_const_mul, phase]

private theorem ae_narrowWindowEntry_finset_linear {ι : Type*} {K : Set Space}
    (hK : IsCompact K) {s : Finset ι} {q : ι → Space → Space → ℂ} {y₀ : Space}
    (hqc : ∀ i ∈ s, Continuous (Function.uncurry (q i)))
    (hqe : ∀ i ∈ s, ∀ y ∉ K, ∀ z, q i y z = q i y₀ z)
    (c : ι → ℂ) (H : ℝ) {v : Space → ℂ}
    (hi : ∀ i ∈ s, ∀ᵐ x ∂V, Integrable (fun l ↦ narrowWindowEntryAmplitude (q i) y₀ H l
      (x - (1 / 2 : ℝ) • l) * v (x - l)) Σ₀) :
    weylFourierOp Σ₀ (narrowWindowEntryAmplitude (fun y z ↦ ∑ i ∈ s, c i * q i y z) y₀ H) v
      =ᵐ[V] fun x ↦ ∑ i ∈ s, c i * weylFourierOp Σ₀ (narrowWindowEntryAmplitude (q i) y₀ H) v x := by
  classical
  filter_upwards [(Filter.eventually_all_finset s).2 hi] with x hx
  simp only [weylFourierOp, narrowWindowEntryAmplitude_finset_linear hK hqc hqe,
    Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i hi ↦ (hx i hi).const_mul (c i))]
  simp only [integral_const_mul]

private theorem ae_narrowWindowEntry_sub {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} (H : ℝ)
    (hq : Continuous (Function.uncurry q)) (hf : Continuous (Function.uncurry f))
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    {v : Space → ℂ}
    (hi : ∀ᵐ x ∂V, Integrable (fun l ↦ narrowWindowEntryAmplitude q y₀ H l
      (x - (1 / 2 : ℝ) • l) * v (x - l)) Σ₀)
    (hj : ∀ᵐ x ∂V, Integrable (fun l ↦ narrowWindowEntryAmplitude f y₀ H l
      (x - (1 / 2 : ℝ) • l) * v (x - l)) Σ₀) :
    weylFourierOp Σ₀ (narrowWindowEntryAmplitude (fun y z ↦ q y z - f y z) y₀ H) v
      =ᵐ[V] fun x ↦ weylFourierOp Σ₀ (narrowWindowEntryAmplitude q y₀ H) v x -
        weylFourierOp Σ₀ (narrowWindowEntryAmplitude f y₀ H) v x := by
  let Q (i : Fin 2) := if i = 0 then q else f
  let c (i : Fin 2) : ℂ := if i = 0 then 1 else -1
  have hQc (i : Fin 2) : Continuous (Function.uncurry (Q i)) := by
    fin_cases i <;> simpa [Q]
  have hQe (i : Fin 2) : ∀ y ∉ K, ∀ z, Q i y z = Q i y₀ z := by
    fin_cases i <;> simpa [Q]
  have hQi (i : Fin 2) : ∀ᵐ x ∂V, Integrable (fun l ↦ narrowWindowEntryAmplitude (Q i) y₀ H l
      (x - (1 / 2 : ℝ) • l) * v (x - l)) Σ₀ := by
    fin_cases i
    · exact hi
    · exact hj
  simpa [Fin.sum_univ_two, Q, c, sub_eq_add_neg] using
    (ae_narrowWindowEntry_finset_linear (s := Finset.univ) hK (fun i _ ↦ hQc i)
      (fun i _ ↦ hQe i) c H (fun i _ ↦ hQi i))

private theorem ae_windowEntry_first_correction {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} (hy₀ : y₀ ∉ K) {H L M : ℝ}
    (hH : 0 < H) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ContDiff ℝ 12 (Function.uncurry q)) (hf : ContDiff ℝ 12 (Function.uncurry f))
    (hQ : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (hF : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry f) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    {v : Space → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 V) :
    let a := narrowWindowEntryAmplitude q y₀ H
    let b := narrowWindowEntryAmplitude f y₀ H
    let T := fun p z ↦ weylShiftCorrection (a p.1) (b p.2) z p.1 p.2
    (∀ᵐ x ∂V, Integrable (fun p : Space × Space ↦
      T p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) (Σ₀.prod Σ₀)) ∧
    (weylPairIntegral Σ₀ Σ₀ T v =ᵐ[V] fun x ↦ ((H : ℂ) / (2 * Complex.I)) *
      weylFourierOp Σ₀ (narrowWindowEntryAmplitude (narrowWindowScalarOrderedBracket q f) y₀ H) v x) := by
  dsimp only
  let qx (i : Fin 3) := narrowWindowSpatialJet q (basis₃ i)
  let qz (i : Fin 3) := narrowWindowCovectorJet q (basis₃ i)
  let fx (i : Fin 3) := narrowWindowSpatialJet f (basis₃ i)
  let fz (i : Fin 3) := narrowWindowCovectorJet f (basis₃ i)
  let g (i : Fin 3) (y z : Space) := qz i y z * fx i y z
  let k (i : Fin 3) (y z : Space) := qx i y z * fz i y z
  let d (i : Fin 3) (y z : Space) := g i y z - k i y z
  let C := (H : ℂ) / (2 * Complex.I)
  let X (x : Space) (p : Space × Space) := x - (1 / 2 : ℝ) • (p.1 + p.2)
  let G (i : Fin 3) (x : Space) (p : Space × Space) :=
    narrowWindowEntryAmplitude (qz i) y₀ H p.1 (X x p) *
      narrowWindowEntryAmplitude (fx i) y₀ H p.2 (X x p) * v (x - (p.1 + p.2))
  let J (i : Fin 3) (x : Space) (p : Space × Space) :=
    narrowWindowEntryAmplitude (qx i) y₀ H p.1 (X x p) *
      narrowWindowEntryAmplitude (fz i) y₀ H p.2 (X x p) * v (x - (p.1 + p.2))
  have hdQ (i : Fin 3) := firstJet_data hK hy₀ hq hQ hqe i
  have hdF (i : Fin 3) := firstJet_data hK hy₀ hf hF hfe i
  have hg (i : Fin 3) := ae_windowEntry_principal hK hH (hdQ i).1.2 (hdF i).1.1
    (hdQ i).2.1.2 (hdF i).2.1.1 (hdQ i).2.2.2 (hdF i).2.2.1 hv hv₂
  have hj (i : Fin 3) := ae_windowEntry_principal hK hH (hdQ i).1.1 (hdF i).1.2
    (hdQ i).2.1.1 (hdF i).2.1.2 (hdQ i).2.2.1 (hdF i).2.2.2 hv hv₂
  have hgc (i : Fin 3) : ContDiff ℝ 10 (Function.uncurry (g i)) :=
    (hdQ i).1.2.mul (hdF i).1.1
  have hkc (i : Fin 3) : ContDiff ℝ 10 (Function.uncurry (k i)) :=
    (hdQ i).1.1.mul (hdF i).1.2
  have hge (i : Fin 3) (y : Space) (hy : y ∉ K) (z : Space) :
      g i y z = g i y₀ z := by simp only [g, qz, fx, (hdQ i).2.2.2 y hy z, (hdF i).2.2.1 y hy z]
  have hke (i : Fin 3) (y : Space) (hy : y ∉ K) (z : Space) :
      k i y z = k i y₀ z := by simp only [k, qx, fz, (hdQ i).2.2.1 y hy z, (hdF i).2.2.2 y hy z]
  have hgi (i : Fin 3) := (memLp_narrowWindowEntry hK hH (hgc i)
    (scalar_product_jet hL hM (hdQ i).1.2 (hdF i).1.1 (hdQ i).2.1.2 (hdF i).2.1.1)
    (hge i) hv₂).1
  have hki (i : Fin 3) := (memLp_narrowWindowEntry hK hH (hkc i)
    (scalar_product_jet hL hM (hdQ i).1.1 (hdF i).1.2 (hdQ i).2.1.1 (hdF i).2.1.2)
    (hke i) hv₂).1
  have hdi (i : Fin 3) : ∀ᵐ x ∂V, Integrable (fun l ↦ narrowWindowEntryAmplitude (d i) y₀ H l
      (x - (1 / 2 : ℝ) • l) * v (x - l)) Σ₀ := by
    refine (memLp_narrowWindowEntry hK (q := d i) (y₀ := y₀) (L := 2 * ((2 : ℝ)^10 * L * M))
      hH ((hgc i).sub (hkc i)) ?_
      (fun y hy z ↦ by simp only [d, hge i y hy z, hke i y hy z]) hv₂).1
    intro n hn t
    rw [show Function.uncurry (d i) = Function.uncurry (g i) - Function.uncurry (k i) by rfl,
      iteratedFDeriv_sub_apply ((hgc i).contDiffAt.of_le (by exact_mod_cast hn))
        ((hkc i).contDiffAt.of_le (by exact_mod_cast hn))]
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (scalar_product_jet hL hM (hdQ i).1.2 (hdF i).1.1 (hdQ i).2.1.2 (hdF i).2.1.1 n hn t)
      (scalar_product_jet hL hM (hdQ i).1.1 (hdF i).1.2 (hdQ i).2.1.1 (hdF i).2.1.2 n hn t))
  have hsum := ae_narrowWindowEntry_finset_linear (s := Finset.univ) hK
    (q := d) (fun i _ ↦ ((hgc i).sub (hkc i)).continuous)
    (fun i _ y hy z ↦ by simp only [d, hge i y hy z, hke i y hy z]) (fun _ ↦ 1) H
    (fun i _ ↦ hdi i)
  have hsub (i : Fin 3) := ae_narrowWindowEntry_sub hK H (hgc i).continuous (hkc i).continuous
    (hge i) (hke i) (hgi i) (hki i)
  have hpoint (x : Space) (p : Space × Space) :
      weylShiftCorrection (narrowWindowEntryAmplitude q y₀ H p.1)
        (narrowWindowEntryAmplitude f y₀ H p.2) (X x p) p.1 p.2 * v (x - (p.1 + p.2)) =
      C * ∑ i, (G i x p - J i x p) := by
    rw [narrowWindow_weylShiftCorrection_eq_ordered_bracket hK hy₀ H
      (hq.of_le (by norm_num)) (hf.of_le (by norm_num)) hqe hfe p (X x p)]
    simp only [G, J, qx, qz, fx, fz, C, sub_mul, Finset.sum_mul, mul_assoc]
  have hGI : ∀ᵐ x ∂V, ∀ i, Integrable (G i x) (Σ₀.prod Σ₀) :=
    ae_all_iff.2 fun i ↦ (hg i).1
  have hJI : ∀ᵐ x ∂V, ∀ i, Integrable (J i x) (Σ₀.prod Σ₀) :=
    ae_all_iff.2 fun i ↦ (hj i).1
  refine ⟨?_, ?_⟩
  · filter_upwards [hGI, hJI] with x hgx hjx
    exact ((integrable_finsetSum _ (fun i _ ↦ (hgx i).sub (hjx i))).const_mul C).congr
      (.of_forall fun p ↦ (hpoint x p).symm)
  · filter_upwards [hGI, hJI, ae_all_iff.2 (fun i ↦ (hg i).2.1),
      ae_all_iff.2 (fun i ↦ (hj i).2.1), hsum, ae_all_iff.2 hsub]
      with x hgx hjx hga hja hs ht
    simp only [one_mul] at hs
    unfold weylPairIntegral
    change (∫ p : Space × Space, weylShiftCorrection
      (narrowWindowEntryAmplitude q y₀ H p.1) (narrowWindowEntryAmplitude f y₀ H p.2)
        (X x p) p.1 p.2 * v (x - (p.1 + p.2)) ∂(Σ₀.prod Σ₀)) = C * _
    simp_rw [hpoint x]
    rw [integral_const_mul]
    congr 1
    have hsumI := integral_finsetSum Finset.univ (f := fun i : Fin 3 ↦ G i x - J i x)
      (fun i _ ↦ (hgx i).sub (hjx i))
    simp only [Pi.sub_apply] at hsumI
    rw [hsumI]
    calc
      _ = ∑ i, weylFourierOp Σ₀ (narrowWindowEntryAmplitude (d i) y₀ H) v x := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_sub (hgx i) (hjx i)]
        have hi : (∫ p, G i x p ∂(Σ₀.prod Σ₀)) =
            weylFourierOp Σ₀ (narrowWindowEntryAmplitude (g i) y₀ H) v x := hga i
        have hj' : (∫ p, J i x p ∂(Σ₀.prod Σ₀)) =
            weylFourierOp Σ₀ (narrowWindowEntryAmplitude (k i) y₀ H) v x := hja i
        rw [hi, hj']
        exact (ht i).symm
      _ = _ := hs.symm

private theorem lpNorm_narrowWindow_scalar_ordered_product {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} (hy₀ : y₀ ∉ K) {H L M : ℝ}
    (hH : 0 < H) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ContDiff ℝ 12 (Function.uncurry q)) (hf : ContDiff ℝ 12 (Function.uncurry f))
    (hQ : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (hF : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry f) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    {v : Space → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 V) :
    let a := narrowWindowEntryAmplitude q y₀ H
    let b := narrowWindowEntryAmplitude f y₀ H
    let c := narrowWindowEntryAmplitude (fun y z ↦ q y z * f y z) y₀ H
    let d := narrowWindowEntryAmplitude (narrowWindowScalarOrderedBracket q f) y₀ H
    let r := weylFourierOp Σ₀ a (weylFourierOp Σ₀ b v) - weylFourierOp Σ₀ c v -
      ((H : ℂ) / (2 * Complex.I)) • weylFourierOp Σ₀ d v
    MemLp r 2 V ∧ lpNorm r 2 V ≤ narrowWindowOrderedRemainderConstant K * H ^ 2 * L * M * lpNorm v 2 V := by
  dsimp only
  let a := narrowWindowEntryAmplitude q y₀ H
  let b := narrowWindowEntryAmplitude f y₀ H
  let c := narrowWindowEntryAmplitude (fun y z ↦ q y z * f y z) y₀ H
  let d := narrowWindowEntryAmplitude (narrowWindowScalarOrderedBracket q f) y₀ H
  obtain ⟨hi, hp, hc⟩ := ae_windowEntry_principal hK hH (hq.of_le (by norm_num))
    (hf.of_le (by norm_num)) (fun n hn ↦ hQ n (by omega)) (fun n hn ↦ hF n (by omega)) hqe hfe hv hv₂
  obtain ⟨hTi, hT⟩ := ae_windowEntry_first_correction hK hy₀ hH hL hM hq hf hQ hF hqe hfe hv hv₂
  obtain ⟨hRi, hRm, hRn⟩ := lpNorm_ordered_pair_remainder hK hH hL hM hq hf hQ hF hqe hfe hv hv₂
  have heq : weylFourierOp Σ₀ a (weylFourierOp Σ₀ b v) - weylFourierOp Σ₀ c v -
        ((H : ℂ) / (2 * Complex.I)) • weylFourierOp Σ₀ d v =ᵐ[V]
      weylPairIntegral Σ₀ Σ₀ (weylPairRemainderAmplitude a b) v := by
    filter_upwards [hp, hc, hTi, hT, hRi] with x hpx hcx hti htx hri
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hpx, hcx, ← htx]
    unfold weylPairIntegral
    rw [← integral_sub (by
      apply (hri.add hti).congr
      exact .of_forall fun p ↦ by
        simp only [Pi.add_apply, weylPairRemainderAmplitude, weylPairTaylorAmplitude]
        ring) hti]
    apply integral_congr_ae
    exact .of_forall fun p ↦ by
      simp only [weylPairRemainderAmplitude, weylPairTaylorAmplitude, a, b]
      ring
  exact ⟨(memLp_congr_ae heq).mpr hRm, by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae heq, toReal_eLpNorm]
    exact hRn⟩

private theorem narrowWindowScalarOrderedBracket_data {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → ℂ} {y₀ : Space} (hy₀ : y₀ ∉ K) {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ContDiff ℝ 12 (Function.uncurry q)) (hf : ContDiff ℝ 12 (Function.uncurry f))
    (hQ : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry q) t‖ ≤ L)
    (hF : ∀ n ≤ 12, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry f) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z) :
    ContDiff ℝ 10 (Function.uncurry (narrowWindowScalarOrderedBracket q f)) ∧
    (∀ n ≤ 10, ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry (narrowWindowScalarOrderedBracket q f)) t‖ ≤
      3 * (2 * ((2 : ℝ)^10 * L * M))) ∧
    (∀ y ∉ K, ∀ z, narrowWindowScalarOrderedBracket q f y z = narrowWindowScalarOrderedBracket q f y₀ z) := by
  let A (i : Fin 3) := firstJet_data hK hy₀ hq hQ hqe i
  let B (i : Fin 3) := firstJet_data hK hy₀ hf hF hfe i
  let g (i : Fin 3) (t : Space × Space) := narrowWindowCovectorJet q (basis₃ i) t.1 t.2 *
    narrowWindowSpatialJet f (basis₃ i) t.1 t.2
  let k (i : Fin 3) (t : Space × Space) := narrowWindowSpatialJet q (basis₃ i) t.1 t.2 *
    narrowWindowCovectorJet f (basis₃ i) t.1 t.2
  have hg (i : Fin 3) : ContDiff ℝ 10 (g i) := (A i).1.2.mul (B i).1.1
  have hk (i : Fin 3) : ContDiff ℝ 10 (k i) := (A i).1.1.mul (B i).1.2
  have hdiff (i : Fin 3) : ContDiff ℝ 10 (g i - k i) := (hg i).sub (hk i)
  change ContDiff ℝ 10 (fun t ↦ ∑ i, (g i - k i) t) ∧ _ ∧ _
  refine ⟨ContDiff.sum (fun i _ ↦ hdiff i), ?_, ?_⟩
  · intro n hn t
    have hN : (n : ℕ∞ω) ≤ 10 := by exact_mod_cast hn
    change ‖iteratedFDeriv ℝ n (fun t ↦ ∑ i, (g i - k i) t) t‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ (hdiff i).contDiffAt.of_le hN)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, 2 * ((2 : ℝ)^10 * L * M) := by
        apply Finset.sum_le_sum
        intro i _
        rw [iteratedFDeriv_sub_apply ((hg i).contDiffAt.of_le hN) ((hk i).contDiffAt.of_le hN)]
        have hG := scalar_product_jet hL hM (A i).1.2 (B i).1.1 (A i).2.1.2 (B i).2.1.1 n hn t
        have hK' := scalar_product_jet hL hM (A i).1.1 (B i).1.2 (A i).2.1.1 (B i).2.1.2 n hn t
        refine (norm_sub_le _ _).trans ?_
        change (‖iteratedFDeriv ℝ n (g i) t‖ + ‖iteratedFDeriv ℝ n (k i) t‖) ≤ _
        change ‖iteratedFDeriv ℝ n (g i) t‖ ≤ _ at hG
        change ‖iteratedFDeriv ℝ n (k i) t‖ ≤ _ at hK'
        linarith only [hG, hK']
      _ = _ := by simp [nsmul_eq_mul]
  · intro y hy z
    unfold narrowWindowScalarOrderedBracket
    apply Finset.sum_congr rfl
    intro i _
    have hgx := (A i).2.2.1 y hy z
    have hgz := (A i).2.2.2 y hy z
    have hkx := (B i).2.2.1 y hy z
    have hkz := (B i).2.2.2 y hy z
    rw [hgx, hgz, hkx, hkz]

/-- Ordered matrix Poisson bracket in physical covectors. Matrix multiplication
contracts the middle index in its original order. -/
@[expose] def narrowWindowOrderedBracket (q f : Space → Space → Mat₂) (y z : Space) : Mat₂ :=
  fun i k ↦ ∑ j : Fin 2, narrowWindowScalarOrderedBracket (fun y z ↦ q y z i j) (fun y z ↦ f y z j k) y z

private theorem matrix_sum_entry_jets {K : Set Space} {y₀ : Space}
    {g : Fin 2 → Fin 2 → Fin 2 → Space → Space → ℂ} {D : ℝ}
    (hc : ∀ i j k, ContDiff ℝ 10 (Function.uncurry (g i j k)))
    (hJ : ∀ i j k n, n ≤ 10 → ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry (g i j k)) t‖ ≤ D)
    (he : ∀ i j k, ∀ y ∉ K, ∀ z, g i j k y z = g i j k y₀ z) :
    let p (y z : Space) : Mat₂ := fun i k ↦ ∑ j, g i j k y z
    (∀ i k, ContDiff ℝ 10 (fun t : Space × Space ↦ p t.1 t.2 i k)) ∧
    (∀ n ≤ 10, ∀ t i k, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ p s.1 s.2 i k) t‖ ≤ 2 * D) ∧
    (∀ y ∉ K, ∀ z, p y z = p y₀ z) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i k
    simpa only [Fin.sum_univ_two, Function.uncurry] using (hc i 0 k).add (hc i 1 k)
  · intro n hn t i k
    simp only [Fin.sum_univ_two]
    change ‖iteratedFDeriv ℝ n (Function.uncurry (g i 0 k) + Function.uncurry (g i 1 k)) t‖ ≤ _
    have hN : (n : ℕ∞ω) ≤ 10 := by exact_mod_cast hn
    rw [iteratedFDeriv_add_apply ((hc i 0 k).contDiffAt.of_le hN) ((hc i 1 k).contDiffAt.of_le hN)]
    exact (norm_add_le _ _).trans (by linarith only [hJ i 0 k n hn t, hJ i 1 k n hn t])
  · intro y hy z
    ext i k
    simp only [he _ _ _ y hy z]

private theorem ae_windowEntry_sum_two {K : Set Space} (hK : IsCompact K)
    {q : Fin 2 → Space → Space → ℂ} {y₀ : Space} {H D : ℝ} (hH : 0 < H)
    (hc : ∀ i, ContDiff ℝ 10 (Function.uncurry (q i)))
    (hJ : ∀ i n, n ≤ 10 → ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry (q i)) t‖ ≤ D)
    (he : ∀ i, ∀ y ∉ K, ∀ z, q i y z = q i y₀ z)
    {v : Space → ℂ} (hv : MemLp v 2 V) :
    weylFourierOp Σ₀ (narrowWindowEntryAmplitude (fun y z ↦ ∑ i, q i y z) y₀ H) v
      =ᵐ[V] weylFourierOp Σ₀ (narrowWindowEntryAmplitude (q 0) y₀ H) v +
        weylFourierOp Σ₀ (narrowWindowEntryAmplitude (q 1) y₀ H) v := by
  simpa only [Fin.sum_univ_two, one_mul, Pi.add_def] using
    (ae_narrowWindowEntry_finset_linear (s := Finset.univ) hK
      (fun i _ ↦ (hc i).continuous) (fun i _ ↦ he i) (fun _ ↦ 1) H
      (fun i _ ↦ (memLp_narrowWindowEntry hK hH (hc i) (hJ i) (he i) hv).1))

private theorem ae_ordered_fourier_rows_sub {X Y Z : L²} {α : ℂ}
    {a b c : Fin 2 → Fin 2 → Space → ℂ}
    (hX : X =ᵐ[V] (a 0 0 + a 0 1) + (a 1 0 + a 1 1))
    (hY : Y =ᵐ[V] (b 0 0 + b 1 0) + (b 0 1 + b 1 1))
    (hZ : Z =ᵐ[V] (c 0 0 + c 1 0) + (c 0 1 + c 1 1)) :
    let r (j k : Fin 2) := a j k - b j k - α • c j k
    (X - Y - α • Z : L²) =ᵐ[V] (r 0 0 + r 0 1) + (r 1 0 + r 1 1) := by
  dsimp only
  filter_upwards [Lp.coeFn_sub (X - Y) (α • Z), Lp.coeFn_sub X Y, Lp.coeFn_smul α Z,
    hX, hY, hZ] with x hsub habs hsm ha hb hc
  rw [hsub]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at habs hsm ha hb hc ⊢
  rw [habs, hsm, ha, hb, hc]
  ring

private theorem norm_matrix_of_fourier_ordered_rows {U : PairL²} {C : ℝ}
    (hC : 0 ≤ C) {R : Fin 2 → Fin 2 → Fin 2 → Space → ℂ}
    (hU : ∀ i, (𝓕 (U i) : L²) =ᵐ[V] (R i 0 0 + R i 0 1) + (R i 1 0 + R i 1 1))
    (hR : ∀ i j k, MemLp (R i j k) 2 V ∧ lpNorm (R i j k) 2 V ≤ C) :
    ‖U‖ ≤ 8 * C := by
  have hrow (i : Fin 2) : ‖U i‖ ≤ 4 * C := by
    rw [← Lp.norm_fourier_eq, Lp.norm_def, eLpNorm_congr_ae (hU i), toReal_eLpNorm]
    have h₀ := lpNorm_add_le ((hR i 0 0).1.add (hR i 0 1).1)
      (g := R i 1 0 + R i 1 1) (by norm_num)
    have h₁ := lpNorm_add_le (hR i 0 0).1 (g := R i 0 1) (by norm_num)
    have h₂ := lpNorm_add_le (hR i 1 0).1 (g := R i 1 1) (by norm_num)
    change lpNorm ((R i 0 0 + R i 0 1) + (R i 1 0 + R i 1 1)) 2 V ≤ _
    linarith only [h₀, h₁, h₂, (hR i 0 0).2, (hR i 0 1).2, (hR i 1 0).2, (hR i 1 1).2]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hrow 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hrow 1) 2, sq_nonneg C]

private theorem ae_windowMatrix_sum_product_row {K : Set Space} (hK : IsCompact K)
    {g : Fin 2 → Fin 2 → Fin 2 → Space → Space → ℂ} {y₀ : Space} {H D : ℝ}
    (hH : 0 < H)
    (hc : ∀ i j k, ContDiff ℝ 10 (Function.uncurry (g i j k)))
    (hJ : ∀ i j k n, n ≤ 10 → ∀ t, ‖iteratedFDeriv ℝ n (Function.uncurry (g i j k)) t‖ ≤ D)
    (he : ∀ i j k, ∀ y ∉ K, ∀ z, g i j k y z = g i j k y₀ z)
    {W : PairL² →L[ℂ] PairL²}
    (hW : ∀ u v, ⟪v, W u⟫_ℂ =
      narrowWindowWeylPairing y₀ H (fun y z i k ↦ ∑ j, g i j k y z) u v)
    (u : PairL²) (i : Fin 2) :
    let v (k : Fin 2) : L² := 𝓕 (u k)
    let F (j k : Fin 2) := weylFourierOp Σ₀ (narrowWindowEntryAmplitude (g i j k) y₀ H) (v k)
    (𝓕 ((W u) i) : L²) =ᵐ[V] (F 0 0 + F 1 0) + (F 0 1 + F 1 1) := by
  dsimp only
  obtain ⟨hpc, hpJ, hpe⟩ := matrix_sum_entry_jets hc hJ he
  have hrow := narrowWindow_matrix_row_ae hK (q := fun y z i k ↦ ∑ j, g i j k y z) hH hpc hpJ hpe hW u i
  have hC (k : Fin 2) := ae_windowEntry_sum_two hK (q := fun j ↦ g i j k) hH
    (fun j ↦ hc i j k) (fun j ↦ hJ i j k) (fun j ↦ he i j k) (Lp.memLp (𝓕 (u k) : L²))
  filter_upwards [hrow, hC 0, hC 1] with x hx h₀ h₁
  simp only [Fin.sum_univ_two] at hx
  simp only [Fin.sum_univ_two, Pi.add_apply] at h₀ h₁
  simp only [Pi.add_apply]
  rw [hx]
  exact congrArg₂ (· + ·) h₀ h₁

private theorem ae_windowMatrix_comp_fourier_row {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → Mat₂} {y₀ : Space} {H L M : ℝ} (hH : 0 < H)
    (hq : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hf : ∀ i j, ContDiff ℝ 10 (fun t : Space × Space ↦ f t.1 t.2 i j))
    (hQ : ∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤ L)
    (hF : ∀ n ≤ 10, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ f s.1 s.2 i j) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    {A B : PairL² →L[ℂ] PairL²}
    (hA : ∀ u v, ⟪v, A u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v)
    (hB : ∀ u v, ⟪v, B u⟫_ℂ = narrowWindowWeylPairing y₀ H f u v)
    (u : PairL²) (i : Fin 2) :
    let v (k : Fin 2) : L² := 𝓕 (u k)
    let S (j k : Fin 2) := weylFourierOp Σ₀
      (narrowWindowEntryAmplitude (fun y z ↦ f y z j k) y₀ H) (v k)
    let F (j k : Fin 2) := weylFourierOp Σ₀
      (narrowWindowEntryAmplitude (fun y z ↦ q y z i j) y₀ H) (S j k)
    (𝓕 ((A (B u)) i) : L²) =ᵐ[V] (F 0 0 + F 0 1) + (F 1 0 + F 1 1) := by
  dsimp only
  let v (k : Fin 2) : L² := 𝓕 (u k)
  let Q (a b : Fin 2) (y z : Space) := q y z a b
  let F (j k : Fin 2) (y z : Space) := f y z j k
  let a (a b : Fin 2) := narrowWindowEntryAmplitude (Q a b) y₀ H
  let b (j k : Fin 2) := narrowWindowEntryAmplitude (F j k) y₀ H
  let S (j k : Fin 2) := weylFourierOp Σ₀ (b j k) (v k)
  have hQe (a b : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      Q a b y z = Q a b y₀ z := congrArg (fun G : Mat₂ ↦ G a b) (hqe y hy z)
  have hFe (j k : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      F j k y z = F j k y₀ z := congrArg (fun G : Mat₂ ↦ G j k) (hfe y hy z)
  have hvm (k : Fin 2) := (Lp.stronglyMeasurable (v k)).measurable
  have hS (j k : Fin 2) : MemLp (S j k) 2 V :=
    (memLp_narrowWindowEntry hK (q := F j k) (y₀ := y₀) hH (hf j k) (fun n hn t ↦ hF n hn t j k)
      (hFe j k) (Lp.memLp (v k))).2
  have hSm (j k : Fin 2) : Measurable (S j k) :=
    measurable_weylFourierOp (measurable_narrowWindowEntryAmplitude hK (q := F j k) (y₀ := y₀) H
      (hf j k).continuous (hFe j k)) (hvm k)
  have hArow := narrowWindow_matrix_row_ae hK hH hq hQ hqe hA (B u) i
  have hBrow (j : Fin 2) : (𝓕 ((B u) j) : L²) =ᵐ[V] (S j 0 + S j 1) := by
    change (𝓕 ((B u) j) : L²) =ᵐ[V] (fun x ↦ S j 0 x + S j 1 x)
    simpa only [Fin.sum_univ_two, S, v, b, F] using
      narrowWindow_matrix_row_ae hK hH hf hF hfe hB u j
  have hBA (i j : Fin 2) :
      weylFourierOp Σ₀ (a i j) (𝓕 ((B u) j) : L²) =ᵐ[V]
        weylFourierOp Σ₀ (a i j) (S j 0) + weylFourierOp Σ₀ (a i j) (S j 1) := by
    refine (ae_weylFourierOp_congr (Lp.stronglyMeasurable _).measurable
      ((hSm j 0).add (hSm j 1)) (hBrow j)).trans ?_
    exact ae_weylFourierOp_add_input
      (memLp_narrowWindowEntry hK (q := Q i j) (y₀ := y₀) hH (hq i j)
        (fun n hn t ↦ hQ n hn t i j) (hQe i j) (hS j 0)).1
      (memLp_narrowWindowEntry hK (q := Q i j) (y₀ := y₀) hH (hq i j)
        (fun n hn t ↦ hQ n hn t i j) (hQe i j) (hS j 1)).1
  filter_upwards [hArow, hBA i 0, hBA i 1] with x hx h₀ h₁
  simp only [Fin.sum_univ_two] at hx
  simp only [Pi.add_apply] at h₀ h₁ ⊢
  rw [hx]
  exact congrArg₂ (· + ·) h₀ h₁

private theorem norm_narrowWindow_ordered_product {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → Mat₂} {y₀ : Space} (hy₀ : y₀ ∉ K)
    {H L M : ℝ} (hH : 0 < H) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hf : ∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ f t.1 t.2 i j))
    (hQ : ∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤ L)
    (hF : ∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ f s.1 s.2 i j) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z)
    {A B P C : PairL² →L[ℂ] PairL²}
    (hA : ∀ u v, ⟪v, A u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v)
    (hB : ∀ u v, ⟪v, B u⟫_ℂ = narrowWindowWeylPairing y₀ H f u v)
    (hP : ∀ u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ H (fun y z ↦ q y z * f y z) u v)
    (hC : ∀ u v, ⟪v, C u⟫_ℂ = narrowWindowWeylPairing y₀ H (narrowWindowOrderedBracket q f) u v) :
    ‖A.comp B - P - ((H : ℂ) / (2 * Complex.I)) • C‖ ≤
      8 * (narrowWindowOrderedRemainderConstant K * H ^ 2 * L * M) := by
  let Q (i j : Fin 2) (y z : Space) := q y z i j
  let F (j k : Fin 2) (y z : Space) := f y z j k
  let D (i j k : Fin 2) := narrowWindowScalarOrderedBracket (Q i j) (F j k)
  let T := narrowWindowOrderedRemainderConstant K * H ^ 2 * L * M
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg (mul_nonneg
    (narrowWindowOrderedRemainderConstant_nonneg K) (sq_nonneg H)) hL) hM
  have hq₁₀ (i j : Fin 2) := (hq i j).of_le (by norm_num : (10 : ℕ∞ω) ≤ 12)
  have hf₁₀ (i j : Fin 2) := (hf i j).of_le (by norm_num : (10 : ℕ∞ω) ≤ 12)
  have hQ₁₀ (n : ℕ) (hn : n ≤ 10) := hQ n (by omega)
  have hF₁₀ (n : ℕ) (hn : n ≤ 10) := hF n (by omega)
  have hQe (i j : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      Q i j y z = Q i j y₀ z := congrArg (fun G : Mat₂ ↦ G i j) (hqe y hy z)
  have hFe (j k : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      F j k y z = F j k y₀ z := congrArg (fun G : Mat₂ ↦ G j k) (hfe y hy z)
  have hD (i j k : Fin 2) := narrowWindowScalarOrderedBracket_data hK (q := Q i j) (f := F j k)
    hy₀ hL hM (hq i j) (hf j k)
    (fun n hn t ↦ hQ n hn t i j) (fun n hn t ↦ hF n hn t j k) (hQe i j) (hFe j k)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 8 * T)
  intro u
  let v (k : Fin 2) : L² := 𝓕 (u k)
  let a (i j : Fin 2) := narrowWindowEntryAmplitude (Q i j) y₀ H
  let b (j k : Fin 2) := narrowWindowEntryAmplitude (F j k) y₀ H
  let c (i j k : Fin 2) := narrowWindowEntryAmplitude (fun y z ↦ Q i j y z * F j k y z) y₀ H
  let d (i j k : Fin 2) := narrowWindowEntryAmplitude (D i j k) y₀ H
  let α := (H : ℂ) / (2 * Complex.I)
  let S (j k : Fin 2) := weylFourierOp Σ₀ (b j k) (v k)
  let R (i j k : Fin 2) := weylFourierOp Σ₀ (a i j) (S j k) - weylFourierOp Σ₀ (c i j k) (v k) -
    α • weylFourierOp Σ₀ (d i j k) (v k)
  have hvm (k : Fin 2) := (Lp.stronglyMeasurable (v k)).measurable
  have hR (i j k : Fin 2) : MemLp (R i j k) 2 V ∧ lpNorm (R i j k) 2 V ≤ T * ‖u‖ := by
    obtain ⟨hr, hn⟩ := lpNorm_narrowWindow_scalar_ordered_product hK hy₀ (q := Q i j) (f := F j k)
      hH hL hM (hq i j) (hf j k) (fun n hn t ↦ hQ n hn t i j) (fun n hn t ↦ hF n hn t j k)
      (hQe i j) (hFe j k) (hvm k) (Lp.memLp (v k))
    refine ⟨hr, hn.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (by
      rw [← toReal_eLpNorm, ← Lp.norm_def]
      change ‖(𝓕 (u k) : L²)‖ ≤ _
      rw [Lp.norm_fourier_eq]
      exact PiLp.norm_apply_le u k) hT
  have hX (i : Fin 2) := ae_windowMatrix_comp_fourier_row hK hH hq₁₀ hf₁₀ hQ₁₀ hF₁₀ hqe hfe hA hB u i
  have hY (i : Fin 2) := ae_windowMatrix_sum_product_row hK
    (g := fun i j k y z ↦ Q i j y z * F j k y z) hH
    (fun i j k ↦ (hq₁₀ i j).mul (hf₁₀ j k))
    (fun i j k ↦ scalar_product_jet hL hM (hq₁₀ i j) (hf₁₀ j k)
      (fun n hn t ↦ hQ₁₀ n hn t i j) (fun n hn t ↦ hF₁₀ n hn t j k))
    (fun i j k y hy z ↦ by rw [hQe i j y hy z, hFe j k y hy z]) hP u i
  have hZ (i : Fin 2) := ae_windowMatrix_sum_product_row hK (g := D) hH
    (fun i j k ↦ (hD i j k).1) (fun i j k ↦ (hD i j k).2.1)
    (fun i j k ↦ (hD i j k).2.2) hC u i
  let U := (A.comp B - P - α • C) u
  have hU (i : Fin 2) : (𝓕 (U i) : L²) =ᵐ[V] (R i 0 0 + R i 0 1) + (R i 1 0 + R i 1 1) := by
    have heq : (𝓕 (U i) : L²) = (𝓕 ((A (B u)) i) - 𝓕 ((P u) i)) - α • 𝓕 ((C u) i) := by
      change (𝓕 (((A (B u)) i - (P u) i) - α • (C u) i) : L²) = _
      rw [fourier_sub, fourier_sub, fourier_smul]
    rw [heq]
    exact ae_ordered_fourier_rows_sub (α := α)
      (a := fun j k ↦ weylFourierOp Σ₀ (a i j) (S j k))
      (b := fun j k ↦ weylFourierOp Σ₀ (c i j k) (v k))
      (c := fun j k ↦ weylFourierOp Σ₀ (d i j k) (v k))
      (hX i) (hY i) (hZ i)
  exact (norm_matrix_of_fourier_ordered_rows (R := R) (mul_nonneg hT (norm_nonneg u)) hU hR).trans_eq
    (by rw [← mul_assoc])

/-- Explicit matrix operator norm bound in terms of the uniform physical jet bounds
`L` and `M`. Each of the four operators represents its narrow-window pairing. -/
theorem exists_narrowWindow_ordered_product_bound {K : Set Space} (hK : IsCompact K)
    {q f : Space → Space → Mat₂} {y₀ : Space} (hy₀ : y₀ ∉ K)
    {H L M : ℝ} (hH : 0 < H) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hq : ∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ q t.1 t.2 i j))
    (hf : ∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ f t.1 t.2 i j))
    (hQ : ∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤ L)
    (hF : ∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ f s.1 s.2 i j) t‖ ≤ M)
    (hqe : ∀ y ∉ K, ∀ z, q y z = q y₀ z) (hfe : ∀ y ∉ K, ∀ z, f y z = f y₀ z) :
    ∃ A B P C : PairL² →L[ℂ] PairL²,
      (∀ u v, ⟪v, A u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v) ∧
      (∀ u v, ⟪v, B u⟫_ℂ = narrowWindowWeylPairing y₀ H f u v) ∧
      (∀ u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ H (fun y z ↦ q y z * f y z) u v) ∧
      (∀ u v, ⟪v, C u⟫_ℂ = narrowWindowWeylPairing y₀ H (narrowWindowOrderedBracket q f) u v) ∧
      ‖A.comp B - P - ((H : ℂ) / (2 * Complex.I)) • C‖ ≤
        8 * (narrowWindowOrderedRemainderConstant K * H ^ 2 * L * M) := by
  let Q (i j : Fin 2) (y z : Space) := q y z i j
  let F (j k : Fin 2) (y z : Space) := f y z j k
  let D (i j k : Fin 2) := narrowWindowScalarOrderedBracket (Q i j) (F j k)
  have hq₁₀ (i j : Fin 2) := (hq i j).of_le (by norm_num : (10 : ℕ∞ω) ≤ 12)
  have hf₁₀ (i j : Fin 2) := (hf i j).of_le (by norm_num : (10 : ℕ∞ω) ≤ 12)
  have hQ₁₀ (n : ℕ) (hn : n ≤ 10) := hQ n (by omega)
  have hF₁₀ (n : ℕ) (hn : n ≤ 10) := hF n (by omega)
  have hQe (i j : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      Q i j y z = Q i j y₀ z := congrArg (fun G : Mat₂ ↦ G i j) (hqe y hy z)
  have hFe (j k : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      F j k y z = F j k y₀ z := congrArg (fun G : Mat₂ ↦ G j k) (hfe y hy z)
  have hD (i j k : Fin 2) := narrowWindowScalarOrderedBracket_data hK (q := Q i j) (f := F j k)
    hy₀ hL hM (hq i j) (hf j k)
    (fun n hn t ↦ hQ n hn t i j) (fun n hn t ↦ hF n hn t j k) (hQe i j) (hFe j k)
  obtain ⟨hdc, hdJ, hde⟩ := matrix_sum_entry_jets (g := D)
    (fun i j k ↦ (hD i j k).1) (fun i j k n hn t ↦ (hD i j k).2.1 n hn t)
    (fun i j k ↦ (hD i j k).2.2)
  obtain ⟨hpf, hpJ⟩ := matrix_product_jets hL hM hq₁₀ hf₁₀ hQ₁₀ hF₁₀
  have hpe (y : Space) (hy : y ∉ K) (z : Space) :
      q y z * f y z = q y₀ z * f y₀ z := by rw [hqe y hy, hfe y hy]
  obtain ⟨A, hA⟩ := exists_narrowWindow_representative hK hH hL hq₁₀ hQ₁₀ hqe
  obtain ⟨B, hB⟩ := exists_narrowWindow_representative hK hH hM hf₁₀ hF₁₀ hfe
  obtain ⟨P, hP⟩ := exists_narrowWindow_representative hK hH (by positivity) hpf hpJ hpe
  obtain ⟨C, hC⟩ := exists_narrowWindow_representative hK hH (q := narrowWindowOrderedBracket q f)
    (by positivity) hdc hdJ hde
  exact ⟨A, B, P, C, hA, hB, hP, hC,
    norm_narrowWindow_ordered_product hK hy₀ hH hL hM hq hf hQ hF hqe hfe hA hB hP hC⟩

/-- The ordered narrow-window product has first correction `H / (2 * I)`
times the quantized physical Poisson bracket. Both symbols may lose a factor
`H ^ (-1/100)` in their joint jets. The operator-norm error before any
division by `H` is bounded by `C * H ^ (2 - 2/100)`. -/
theorem exists_narrowWindow_matrix_weyl_ordered_bracket {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q f : Space → Space → Mat₂} {y₀ : Space} {H : ℝ},
      y₀ ∉ K → 0 < H →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ q t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ f t.1 t.2 i j)) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ q s.1 s.2 i j) t‖ ≤
        L * H ^ (-(1 / 100 : ℝ))) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun s : Space × Space ↦ f s.1 s.2 i j) t‖ ≤
        M * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, q y z = q y₀ z) → (∀ y ∉ K, ∀ z, f y z = f y₀ z) →
      ∃ A B P D : PairL² →L[ℂ] PairL²,
        (∀ u v, ⟪v, A u⟫_ℂ = narrowWindowWeylPairing y₀ H q u v) ∧
        (∀ u v, ⟪v, B u⟫_ℂ = narrowWindowWeylPairing y₀ H f u v) ∧
        (∀ u v, ⟪v, P u⟫_ℂ = narrowWindowWeylPairing y₀ H (fun y z ↦ q y z * f y z) u v) ∧
        (∀ u v, ⟪v, D u⟫_ℂ = narrowWindowWeylPairing y₀ H (narrowWindowOrderedBracket q f) u v) ∧
        ‖A.comp B - P - ((H : ℂ) / (2 * Complex.I)) • D‖ ≤ C * H ^ (2 - 2 / 100 : ℝ) := by
  refine ⟨8 * narrowWindowOrderedRemainderConstant K * L * M, by
    positivity [narrowWindowOrderedRemainderConstant_nonneg K], ?_⟩
  intro q f y₀ H hy₀ hH hq hf hQ hF hqe hfe
  obtain ⟨A, B, P, D, hA, hB, hP, hD, h⟩ := exists_narrowWindow_ordered_product_bound hK hy₀
    hH (mul_nonneg hL (Real.rpow_nonneg hH.le _)) (mul_nonneg hM (Real.rpow_nonneg hH.le _))
    hq hf hQ hF hqe hfe
  refine ⟨A, B, P, D, hA, hB, hP, hD, h.trans_eq ?_⟩
  rw [show (2 - 2 / 100 : ℝ) = 2 + (-(1 / 100) + -(1 / 100)) by norm_num,
    Real.rpow_add hH, Real.rpow_add hH, Real.rpow_two]
  ring

end

end NLW
