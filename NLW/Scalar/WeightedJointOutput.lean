module

public import NLW.Scalar.WeightedFourierPhysical
public import NLW.Scalar.WeightedLevelInverse

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Joint physical output of the weighted Fourier inverse

Spatial inverse Plancherel on compact smooth approximants extends to joint
square-integrable Fourier profiles. Fubini identifies the slices of the limit.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "J[" μ "]" => Lp ℂ 2 (Measure.prod μ (volume : Measure Space))

private theorem sq_lpNorm_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (h : MemLp f 2 μ) :
    (lpNorm f 2 μ) ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private theorem ae_spatial_memLp {μ : Measure ℝ} [SFinite μ] {f : ST → ℂ}
    (hf : MemLp f 2 (μ.prod volume)) :
    ∀ᵐ a ∂μ, MemLp (fun x ↦ f (a, x)) 2 volume := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1] with a hm hia
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hia

/-- A spatial L² slice, chosen using the function's own representative. -/
noncomputable def jointSpatialSlice (f : ST → ℂ) (a : ℝ) : L² := by
  classical
  exact if h : MemLp (fun x ↦ f (a, x)) 2 volume then h.toLp _ else 0

/-- The chosen slice represents the spatial profile whenever it belongs to L². -/
theorem jointSpatialSlice_ae {f : ST → ℂ} {a : ℝ}
    (h : MemLp (fun x ↦ f (a, x)) 2 volume) :
    jointSpatialSlice f a =ᵐ[volume] fun x ↦ f (a, x) := by
  unfold jointSpatialSlice
  rw [dite_eq_left h]
  exact h.coeFn_toLp

private theorem lpNorm_slice_eq {f : ST → ℂ} {a : ℝ} {v : L²}
    (h : v =ᵐ[volume] fun x ↦ f (a, x)) :
    lpNorm (fun x ↦ f (a, x)) 2 volume = ‖v‖ := by
  rw [← toReal_eLpNorm, Lp.norm_def, eLpNorm_congr_ae h]

private theorem sq_integral_eq_of_slice_norm {μ : Measure ℝ} [SFinite μ]
    {f g : ST → ℂ} (hf : MemLp f 2 (μ.prod volume))
    (hg : AEStronglyMeasurable g (μ.prod volume))
    (hgs : ∀ᵐ a ∂μ, MemLp (fun x ↦ g (a, x)) 2 volume)
    (he : ∀ᵐ a ∂μ, lpNorm (fun x ↦ g (a, x)) 2 volume =
      lpNorm (fun x ↦ f (a, x)) 2 volume) :
    MemLp g 2 (μ.prod volume) ∧ lpNorm g 2 (μ.prod volume) = lpNorm f 2 (μ.prod volume) := by
  have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have heq : (fun a ↦ ∫ x, ‖g (a, x)‖ ^ 2) =ᵐ[μ] fun a ↦ ∫ x, ‖f (a, x)‖ ^ 2 := by
    filter_upwards [ae_spatial_memLp hf, hgs, he] with a hfa hga ha
    rw [← sq_lpNorm_eq hfa, ← sq_lpNorm_eq hga, ha]
  have hgm := hg.norm.pow 2
  have hIg : Integrable (fun z ↦ ‖g z‖ ^ 2) (μ.prod volume) := by
    refine (integrable_prod_iff hgm).mpr ⟨hgs.mono fun a ha ↦
      (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha, ?_⟩
    change Integrable (fun a ↦ ∫ x : Space, ‖‖g (a, x)‖ ^ 2‖) μ
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (hI.integral_prod_left.congr heq.symm)
  have hgl := (memLp_two_iff_integrable_sq_norm hg).mpr hIg
  refine ⟨hgl, ?_⟩
  have hs : lpNorm g 2 (μ.prod volume) ^ 2 = lpNorm f 2 (μ.prod volume) ^ 2 := by
    rw [sq_lpNorm_eq hgl, sq_lpNorm_eq hf, integral_prod _ hI, integral_prod _ hIg]
    exact integral_congr_ae heq
  exact (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp hs

private theorem eLpNorm_spatial_lpNorm {μ : Measure ℝ} [SFinite μ]
    {f : ST → ℂ} (hf : MemLp f 2 (μ.prod volume)) :
    eLpNorm (fun a ↦ lpNorm (fun x ↦ f (a, x)) 2 volume) 2 μ =
      eLpNorm f 2 (μ.prod volume) := by
  have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hJ := hI.integral_prod_left
  have he : (fun a ↦ lpNorm (fun x ↦ f (a, x)) 2 volume ^ 2) =ᵐ[μ]
      fun a ↦ ∫ x, ‖f (a, x)‖ ^ 2 :=
    (ae_spatial_memLp hf).mono fun _ ha ↦ sq_lpNorm_eq ha
  have hm : AEStronglyMeasurable (fun a ↦ lpNorm (fun x ↦ f (a, x)) 2 volume) μ := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable hJ.aestronglyMeasurable).congr
    filter_upwards [he] with a ha
    rw [← ha, Real.sqrt_sq lpNorm_nonneg]
  -- Work with finite norms so that the ordinary integral form of Fubini applies.
  have hL : MemLp (fun a ↦ lpNorm (fun x ↦ f (a, x)) 2 volume) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hm).mpr (by
      simpa only [Real.norm_of_nonneg lpNorm_nonneg] using hJ.congr he.symm)
  have hn : lpNorm (fun a ↦ lpNorm (fun x ↦ f (a, x)) 2 volume) 2 μ =
      lpNorm f 2 (μ.prod volume) := by
    apply (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg lpNorm_nonneg]
    rw [← Real.rpow_mul_natCast (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
    rw [sq_lpNorm_eq hf, integral_prod _ hI]
    exact integral_congr_ae he
  rw [← toReal_eLpNorm, ← toReal_eLpNorm] at hn
  simpa only [ENNReal.ofReal_toReal hL.eLpNorm_ne_top, ENNReal.ofReal_toReal hf.eLpNorm_ne_top] using
    congrArg ENNReal.ofReal hn

private noncomputable def inverseSliceIntegral (f : ST → ℂ) (z : ST) : ℂ :=
  𝓕⁻ (fun ξ ↦ f (z.1, ξ)) z.2

private theorem stronglyMeasurable_inverseSliceIntegral {f : ST → ℂ}
    (hf : Continuous f) : StronglyMeasurable (inverseSliceIntegral f) := by
  have hm : StronglyMeasurable (fun q : ST × Space ↦
      Complex.exp ((↑(2 * Real.pi * inner ℝ q.2 q.1.2) : ℂ) * Complex.I) *
        f (q.1.1, q.2)) := (by fun_prop : Continuous _).stronglyMeasurable
  have hi := hm.integral_prod_right' (ν := (volume : Measure Space))
  convert hi using 1
  funext z
  simp only [inverseSliceIntegral, Real.fourierInv_eq', smul_eq_mul]

private theorem inverseSliceIntegral_ae {f : ST → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (a : ℝ) :
    (𝓕⁻ (jointSpatialSlice f a) : L²) =ᵐ[volume] fun x ↦ inverseSliceIntegral f (a, x) := by
  let p := weightedPhysicalTestSlice f hf hc a
  have hp : MemLp (fun x ↦ f (a, x)) 2 volume := p.memLp 2 two_ne_zero volume
  have h : jointSpatialSlice f a = p.toLp 2 :=
    Lp.ext ((jointSpatialSlice_ae hp).trans (p.coeFn_toLp two_ne_zero volume).symm)
  rw [h, SchwartzMap.toLp_fourierInv_eq]
  exact ((𝓕⁻ p).coeFn_toLp two_ne_zero volume).trans (ae_of_all _ fun x ↦ by
    change (𝓕⁻ p : 𝓢(Space, ℂ)) x = 𝓕⁻ (fun y ↦ f (a, y)) x
    exact congrFun (SchwartzMap.fourierInv_coe p) x)

private theorem inverseSliceIntegral_sub {f g : ST → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    inverseSliceIntegral (f - g) = inverseSliceIntegral f - inverseSliceIntegral g := by
  funext z
  have hp : Integrable (fun x : Space ↦ f (z.1, x)) :=
    (weightedPhysicalTestSlice f hf hfc z.1).integrable
  have hq : Integrable (fun x : Space ↦ g (z.1, x)) :=
    (weightedPhysicalTestSlice g hg hgc z.1).integrable
  simp only [inverseSliceIntegral, Pi.sub_apply, Real.fourierInv_eq_fourier_neg, Real.fourier_eq, smul_sub]
  rw [integral_sub ((Real.fourierIntegral_convergent_iff (-z.2)).2 hp)
    ((Real.fourierIntegral_convergent_iff (-z.2)).2 hq)]

private theorem inverseSliceIntegral_memLp {μ : Measure ℝ} [SFinite μ] {f : ST → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h : MemLp f 2 (μ.prod volume)) :
    MemLp (inverseSliceIntegral f) 2 (μ.prod volume) ∧
      lpNorm (inverseSliceIntegral f) 2 (μ.prod volume) = lpNorm f 2 (μ.prod volume) := by
  refine sq_integral_eq_of_slice_norm h
    (stronglyMeasurable_inverseSliceIntegral hf.continuous).aestronglyMeasurable
    (ae_of_all _ fun a ↦ (Lp.memLp _).ae_eq (inverseSliceIntegral_ae hf hc a)) ?_
  filter_upwards [ae_spatial_memLp h] with a ha
  rw [lpNorm_slice_eq (inverseSliceIntegral_ae hf hc a), lpNorm_slice_eq (jointSpatialSlice_ae ha)]
  exact (Lp.fourierTransformₗᵢ Space ℂ).symm.norm_map _

private theorem ae_slice_dist_eq {μ : Measure ℝ} [SFinite μ] (f g : J[μ]) :
    (fun a ↦ dist (jointSpatialSlice f a) (jointSpatialSlice g a)) =ᵐ[μ]
      fun a ↦ lpNorm (fun x ↦ (f - g) (a, x)) 2 volume := by
  filter_upwards [ae_spatial_memLp (Lp.memLp f), ae_spatial_memLp (Lp.memLp g),
    ae_ae_eq_curry_of_prod (Lp.coeFn_sub f g)] with a hf hg hsub
  rw [dist_eq_norm]
  exact (lpNorm_slice_eq ((Lp.coeFn_sub _ _).trans
    (((jointSpatialSlice_ae hf).sub (jointSpatialSlice_ae hg)).trans hsub.symm))).symm

private theorem exists_subseq_tendsto_jointSpatialSlice {μ : Measure ℝ} [SFinite μ]
    {f : ℕ → J[μ]} {g : J[μ]} (h : Tendsto f atTop (𝓝 g)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ a ∂μ,
      Tendsto (fun k ↦ jointSpatialSlice (f (n k)) a) atTop (𝓝 (jointSpatialSlice g a)) := by
  have hn : Tendsto (fun k ↦ eLpNorm (⇑(f k - g)) 2 (μ.prod volume)) atTop (𝓝 0) := by
    have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).mp h
    simpa only [eLpNorm_congr_ae (Lp.coeFn_sub _ _)] using hh
  have hmeasure : TendstoInMeasure μ
      (fun k a ↦ dist (jointSpatialSlice (f k) a) (jointSpatialSlice g a))
      atTop (0 : ℝ → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    have he (k : ℕ) := (eLpNorm_congr_ae (ae_slice_dist_eq (f k) g)).trans
      (eLpNorm_spatial_lpNorm (Lp.memLp (f k - g)))
    simpa only [sub_zero, he] using hn
  obtain ⟨n, hmono, hn⟩ := hmeasure.exists_seq_tendsto_ae
  exact ⟨n, hmono, hn.mono fun a ha ↦ tendsto_iff_dist_tendsto_zero.mpr ha⟩

private theorem slice_ae_of_joint_ae {μ : Measure ℝ} [SFinite μ] {f g : ST → ℂ}
    (hf : MemLp f 2 (μ.prod volume)) (hg : MemLp g 2 (μ.prod volume))
    (h : f =ᵐ[μ.prod volume] g) :
    ∀ᵐ a ∂μ, jointSpatialSlice f a = jointSpatialSlice g a := by
  filter_upwards [ae_spatial_memLp hf, ae_spatial_memLp hg, ae_ae_eq_curry_of_prod h] with a ha hb hab
  exact Lp.ext ((jointSpatialSlice_ae ha).trans (hab.trans (jointSpatialSlice_ae hb).symm))

/-- Spatial inverse Plancherel produces a joint L² class with the correct
inverse-transform slices at almost every time. -/
theorem exists_joint_inverse_fourier {μ : Measure ℝ} [SFinite μ]
    [IsFiniteMeasureOnCompacts μ] (f : J[μ]) :
    ∃ u : J[μ], ‖u‖ = ‖f‖ ∧ ∀ᵐ a ∂μ,
      jointSpatialSlice u a = 𝓕⁻ (jointSpatialSlice f a) := by
  obtain ⟨F, hF, hlim⟩ := (mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (μ := μ.prod (volume : Measure Space))
      (F := ℂ) (p := 2) (by simp) f))
  choose p hp hpc hps using hF
  have hm (n : ℕ) : MemLp (p n) 2 (μ.prod volume) :=
    (Lp.memLp (F n)).ae_eq (hp n)
  have hInv (n : ℕ) := (inverseSliceIntegral_memLp (hps n) (hpc n) (hm n)).1
  let U : ℕ → J[μ] := fun n ↦ (hInv n).toLp _
  have hdist (n m : ℕ) : dist (U n) (U m) = dist (F n) (F m) := by
    simp only [Lp.dist_def]
    rw [eLpNorm_congr_ae ((hInv n).coeFn_toLp.sub (hInv m).coeFn_toLp),
      eLpNorm_congr_ae ((hp n).sub (hp m)), ← inverseSliceIntegral_sub (hps n) (hpc n) (hps m) (hpc m)]
    exact (inverseSliceIntegral_memLp ((hps n).sub (hps m)) ((hpc n).sub (hpc m))
      ((hm n).sub (hm m))).2
  have hU : CauchySeq U := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    exact ⟨N, fun n hn m hm ↦ (hdist n m).trans_lt (hN n hn m hm)⟩
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hU
  have hnorm (n : ℕ) : ‖U n‖ = ‖F n‖ := by
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_congr_ae (hp n), toReal_eLpNorm]
    exact (inverseSliceIntegral_memLp (hps n) (hpc n) (hm n)).2
  refine ⟨u, tendsto_nhds_unique hu.norm (by simpa only [hnorm] using hlim.norm), ?_⟩
  have hs (n : ℕ) : ∀ᵐ a ∂μ, jointSpatialSlice (U n) a = 𝓕⁻ (jointSpatialSlice (F n) a) := by
    filter_upwards [slice_ae_of_joint_ae (Lp.memLp (U n)) (hInv n) (hInv n).coeFn_toLp,
      slice_ae_of_joint_ae (Lp.memLp (F n)) (hm n) (hp n), ae_spatial_memLp (hInv n)]
      with a hUa hFa ha
    rw [hUa, hFa]
    exact Lp.ext ((jointSpatialSlice_ae ha).trans (inverseSliceIntegral_ae (hps n) (hpc n) a).symm)
  obtain ⟨n, hn, hns⟩ := exists_subseq_tendsto_jointSpatialSlice hu
  obtain ⟨m, hm', hms⟩ := exists_subseq_tendsto_jointSpatialSlice (hlim.comp hn.tendsto_atTop)
  filter_upwards [hns, hms, ae_all_iff.mpr hs] with a hua hfa hsa
  have h₁ := hua.comp hm'.tendsto_atTop
  have hcont : Continuous (𝓕⁻ : L² → L²) := (Lp.fourierTransformₗᵢ Space ℂ).symm.continuous
  have h₂ := hcont.continuousAt.tendsto.comp hfa
  exact tendsto_nhds_unique h₁ (by simpa only [Function.comp_def, ← hsa] using h₂)

private theorem jointLp_ext {μ : Measure ℝ} [SFinite μ] {f g : J[μ]}
    (h : ∀ᵐ a ∂μ, jointSpatialSlice f a = jointSpatialSlice g a) : f = g := by
  apply dist_eq_zero.mp
  have he : (fun a ↦ dist (jointSpatialSlice f a) (jointSpatialSlice g a)) =ᵐ[μ]
      (0 : ℝ → ℝ) :=
    h.mono fun _ ha ↦ dist_eq_zero.mpr ha
  rw [Lp.dist_def, ← eLpNorm_congr_ae (Lp.coeFn_sub f g), ← eLpNorm_spatial_lpNorm (Lp.memLp (f - g)),
    ← eLpNorm_congr_ae (ae_slice_dist_eq f g), eLpNorm_congr_ae he, eLpNorm_zero,
    ENNReal.toReal_zero]

private theorem ae_jointSpatialSlice_add {μ : Measure ℝ} [SFinite μ] (f g : J[μ]) :
    ∀ᵐ a ∂μ, jointSpatialSlice (f + g : J[μ]) a =
      jointSpatialSlice f a + jointSpatialSlice g a := by
  filter_upwards [ae_spatial_memLp (Lp.memLp (f + g)), ae_spatial_memLp (Lp.memLp f),
    ae_spatial_memLp (Lp.memLp g), ae_ae_eq_curry_of_prod (Lp.coeFn_add f g)]
    with a hfg hf hg he
  exact Lp.ext ((jointSpatialSlice_ae hfg).trans (he.trans
    ((Lp.coeFn_add _ _).trans ((jointSpatialSlice_ae hf).add (jointSpatialSlice_ae hg))).symm))

private theorem ae_jointSpatialSlice_smul {μ : Measure ℝ} [SFinite μ]
    (c : ℂ) (f : J[μ]) :
    ∀ᵐ a ∂μ, jointSpatialSlice (c • f : J[μ]) a = c • jointSpatialSlice f a := by
  filter_upwards [ae_spatial_memLp (Lp.memLp (c • f)), ae_spatial_memLp (Lp.memLp f),
    ae_ae_eq_curry_of_prod (Lp.coeFn_smul c f)] with a hcf hf he
  exact Lp.ext ((jointSpatialSlice_ae hcf).trans (he.trans
    ((Lp.coeFn_smul c _).trans ((jointSpatialSlice_ae hf).const_smul c)).symm))

/-- Spatial inverse Fourier transform on joint L², as a complex-linear
isometry that leaves the time variable unchanged. -/
noncomputable def jointInverseFourier (μ : Measure ℝ) [SFinite μ]
    [IsFiniteMeasureOnCompacts μ] : J[μ] →ₗᵢ[ℂ] J[μ] where
  toFun f := (exists_joint_inverse_fourier f).choose
  map_add' f g := by
    let q := fun F : J[μ] ↦ (exists_joint_inverse_fourier F).choose
    have hq (F : J[μ]) := (exists_joint_inverse_fourier F).choose_spec.2
    apply jointLp_ext
    filter_upwards [hq (f + g), hq f, hq g, ae_jointSpatialSlice_add f g,
      ae_jointSpatialSlice_add (q f) (q g)] with a hfg hf hg hsum hqsum
    change jointSpatialSlice (q (f + g)) a = jointSpatialSlice (q f + q g : J[μ]) a
    rw [hfg, hqsum, hf, hg, hsum, FourierTransform.fourierInv_add]
  map_smul' c f := by
    let q := fun F : J[μ] ↦ (exists_joint_inverse_fourier F).choose
    have hq (F : J[μ]) := (exists_joint_inverse_fourier F).choose_spec.2
    apply jointLp_ext
    filter_upwards [hq (c • f), hq f, ae_jointSpatialSlice_smul c f,
      ae_jointSpatialSlice_smul c (q f)] with a hcf hf hsmul hqsmul
    change jointSpatialSlice (q (c • f)) a = jointSpatialSlice (c • q f : J[μ]) a
    rw [hcf, hqsmul, hf, hsmul, FourierTransform.fourierInv_smul]
  norm_map' f := (exists_joint_inverse_fourier f).choose_spec.1

/-- The joint inverse map acts by the ordinary spatial L² inverse Fourier
transform on almost every slice. -/
theorem ae_jointSpatialSlice_jointInverseFourier {μ : Measure ℝ} [SFinite μ]
    [IsFiniteMeasureOnCompacts μ] (f : J[μ]) :
    ∀ᵐ a ∂μ, jointSpatialSlice (jointInverseFourier μ f) a =
      𝓕⁻ (jointSpatialSlice f a) :=
  (exists_joint_inverse_fourier f).choose_spec.2


private theorem spatial_neg_preserving :
    MeasurePreserving (fun x : Space ↦ -x) volume volume :=
  (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving

private theorem spatial_integral_neg (f : Space → ℂ) :
    (∫ x, f (-x)) = ∫ x, f x :=
  spatial_neg_preserving.integral_comp measurableEmbedding_neg f

private noncomputable def spatialConj : L² →L[ℝ] L² :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

private noncomputable def spatialReflect : L² →ₗᵢ[ℝ] L² :=
  Lp.compMeasurePreservingₗᵢ ℝ _ spatial_neg_preserving

private theorem spatialConj_ae (v : L²) :
    spatialConj v =ᵐ[volume] fun x ↦ conj (v x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp' v

private theorem spatialReflect_ae (v : L²) :
    spatialReflect v =ᵐ[volume] fun x ↦ v (-x) :=
  Lp.coeFn_compMeasurePreserving v spatial_neg_preserving

private theorem inverse_conj_reflect (g : Space → ℂ) (x : Space) :
    𝓕⁻ (fun y ↦ conj (g (-y))) x = conj (𝓕⁻ g x) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_conj]
  conv_lhs =>
    rw [← spatial_integral_neg (fun y : Space ↦
      Complex.exp ((↑(2 * Real.pi * inner ℝ y x) : ℂ) * Complex.I) • conj (g (-y)))]
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by
    simp only [neg_neg, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul]

private theorem schwartz_inverse_ae (g : 𝓢(Space, ℂ)) :
    (𝓕⁻ (g.toLp 2) : L²) =ᵐ[volume] 𝓕⁻ (g : Space → ℂ) := by
  rw [SchwartzMap.toLp_fourierInv_eq, ← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ g).coeFn_toLp two_ne_zero volume

private theorem spatialInv_conjReflect (v : L²) :
    (𝓕⁻ (spatialConj (spatialReflect v)) : L²) = spatialConj (𝓕⁻ v) := by
  have hd := Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure Space))
    (F := ℂ) (p := 2) (by simp)
  have hcont := (Lp.fourierTransformₗᵢ Space ℂ).symm.continuous
  refine congrFun (Continuous.ext_on hd
    (hcont.comp (spatialConj.continuous.comp spatialReflect.continuous))
    (spatialConj.continuous.comp hcont) ?_) v
  intro f hf
  obtain ⟨g, hfg, hc, hs⟩ := hf
  let q := hc.toSchwartzMap hs
  let gc := fun x : Space ↦ conj (g (-x))
  have hgc : HasCompactSupport gc :=
    (hc.comp_homeomorph (Homeomorph.neg Space)).comp_left (map_zero conj)
  let qc := hgc.toSchwartzMap (Complex.conjCLE.contDiff.comp (hs.comp contDiff_neg))
  have hq : f = q.toLp 2 :=
    Lp.ext (hfg.trans (q.coeFn_toLp two_ne_zero volume).symm)
  have hqc : spatialConj (spatialReflect f) = qc.toLp 2 := by
    apply Lp.ext
    filter_upwards [spatialConj_ae (spatialReflect f), spatialReflect_ae f,
      spatial_neg_preserving.quasiMeasurePreserving.ae hfg,
      qc.coeFn_toLp two_ne_zero volume] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₄]
    exact congrArg conj h₃
  change (𝓕⁻ (spatialConj (spatialReflect f)) : L²) = spatialConj (𝓕⁻ f)
  rw [hqc, hq]
  apply Lp.ext
  filter_upwards [schwartz_inverse_ae qc, schwartz_inverse_ae q, spatialConj_ae (𝓕⁻ (q.toLp 2))]
    with x h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  exact inverse_conj_reflect g x

/-- The spatial inverse L² Fourier transform of a Hermitian class is real almost
everywhere. -/
theorem ae_im_fourierInv_eq_zero {v : L²} (hv : hermitian_ae v) :
    ∀ᵐ x : Space, ((𝓕⁻ v : L²) x).im = 0 := by
  have hfix : spatialConj (spatialReflect v) = v := by
    apply Lp.ext
    filter_upwards [spatialConj_ae (spatialReflect v), spatialReflect_ae v, hv]
      with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, Complex.conj_conj]
  have he := spatialInv_conjReflect v
  rw [hfix] at he
  filter_upwards [spatialConj_ae (𝓕⁻ v)] with x hx
  rw [← he] at hx
  exact Complex.conj_eq_iff_im.mp hx.symm

private theorem memLp_unitary_dilation {c : ℝ} (hc : 0 < c) {f : Space → ℂ}
    (hf : MemLp f 2 volume) :
    let g := fun x : Space ↦ Real.sqrt (c ^ 3) • f (c • x)
    MemLp g 2 volume ∧ lpNorm g 2 volume = lpNorm f 2 volume := by
  intro g
  have hg : AEStronglyMeasurable g volume := by
    exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_smul (volume : Measure Space) hc.ne')).const_smul (Real.sqrt (c ^ 3))
  have hsq (x : Space) : ‖g x‖ ^ 2 = c ^ 3 * ‖f (c • x)‖ ^ 2 := by
    change ‖Real.sqrt (c ^ 3) • f (c • x)‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (pow_nonneg hc.le _)]
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hgi : Integrable (fun x ↦ ‖g x‖ ^ 2) volume := by
    simp_rw [hsq]
    exact (hi.comp_smul hc.ne').const_mul _
  have hgl := (memLp_two_iff_integrable_sq_norm hg).mpr hgi
  refine ⟨hgl, (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp ?_⟩
  rw [sq_lpNorm_eq hgl, sq_lpNorm_eq hf]
  simp_rw [hsq, ← smul_eq_mul]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume (fun x ↦ ‖f x‖ ^ 2) c
    (hR := hc.le), finrank_euclideanSpace_fin, smul_inv_smul₀ (pow_ne_zero _ hc.ne')]

/-- Joint angular inverse Plancherel, with a measurable physical representative.
The spatial Fourier profiles are identified almost everywhere in time and frequency.
Hermitian input gives an almost-everywhere real physical output. -/
theorem exists_joint_angular_fourier_output {μ : Measure ℝ} [SFinite μ]
    [IsFiniteMeasureOnCompacts μ] {F : ST → ℂ} (hF : MemLp F 2 (μ.prod volume)) :
    ∃ (u : ST → ℂ) (v : ℝ → L²),
      Measurable u ∧ MemLp u 2 (μ.prod volume) ∧ lpNorm u 2 (μ.prod volume) =
        lpNorm F 2 (μ.prod volume) ∧
      (∀ᵐ a ∂μ, v a =ᵐ[volume] angularFourierDilation (fun x ↦ u (a, x))) ∧
      (∀ᵐ a ∂μ, (𝓕 (v a) : L²) =ᵐ[volume] fun ξ ↦ F (a, ξ)) ∧
      (joint_hermitian_ae (μ.prod volume) F → ∀ᵐ z ∂μ.prod volume, (u z).im = 0) := by
  let f := hF.toLp F
  let q := jointInverseFourier μ f
  have hqnorm : ‖q‖ = ‖f‖ := (jointInverseFourier μ).norm_map f
  have hq := ae_jointSpatialSlice_jointInverseFourier f
  let w := (Lp.aestronglyMeasurable q).mk q
  have hw : Measurable w := (Lp.aestronglyMeasurable q).stronglyMeasurable_mk.measurable
  have hqw : q =ᵐ[μ.prod volume] w := (Lp.aestronglyMeasurable q).ae_eq_mk
  have hwl : MemLp w 2 (μ.prod volume) := (Lp.memLp q).ae_eq hqw
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let u : ST → ℂ := fun z ↦ Real.sqrt (c⁻¹ ^ 3) • w (z.1, c⁻¹ • z.2)
  have hu : Measurable u := by
    change Measurable (fun z : ST ↦ Real.sqrt (c⁻¹ ^ 3) • w (z.1, c⁻¹ • z.2))
    exact (hw.comp (measurable_fst.prodMk (measurable_snd.const_smul c⁻¹))).const_smul (Real.sqrt (c⁻¹ ^ 3))
  have hul : MemLp u 2 (μ.prod volume) ∧ lpNorm u 2 (μ.prod volume) =
      lpNorm w 2 (μ.prod volume) := by
    have hs := (ae_spatial_memLp hwl).mono fun a ha ↦ memLp_unitary_dilation (inv_pos.mpr hc) ha
    exact sq_integral_eq_of_slice_norm hwl hu.aestronglyMeasurable
      (hs.mono fun _ ha ↦ ha.1) (hs.mono fun _ ha ↦ ha.2)
  have hd (a : ℝ) (x : Space) : angularFourierDilation (fun y ↦ u (a, y)) x = w (a, x) := by
    change Real.sqrt (c ^ 3) • (Real.sqrt (c⁻¹ ^ 3) • w (a, c⁻¹ • (c • x))) = _
    rw [← mul_smul c⁻¹ c x, inv_mul_cancel₀ hc.ne', one_smul, inv_pow, Real.sqrt_inv,
      smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (pow_pos hc 3)).ne', one_smul]
  refine ⟨u, jointSpatialSlice q, hu, hul.1, ?_, ?_, ?_, ?_⟩
  · rw [hul.2, ← toReal_eLpNorm, ← toReal_eLpNorm, ← eLpNorm_congr_ae hqw,
      ← Lp.norm_def, hqnorm, Lp.norm_toLp, toReal_eLpNorm]
  · filter_upwards [ae_spatial_memLp (Lp.memLp q), ae_ae_eq_curry_of_prod hqw] with a ha he
    exact ((jointSpatialSlice_ae ha).trans he).mono fun x hx ↦ hx.trans (hd a x).symm
  · filter_upwards [hq, ae_spatial_memLp (Lp.memLp f), ae_ae_eq_curry_of_prod hF.coeFn_toLp]
      with a ha hfa he
    rw [ha, FourierTransform.fourier_fourierInv_eq]
    exact (jointSpatialSlice_ae hfa).trans he
  · intro hHerm
    have hslice : ∀ᵐ a ∂μ, hermitian_ae (fun ξ ↦ F (a, ξ)) :=
      joint_hermitian_ae.ae_slice (f := Function.curry F) hHerm
    have hreal : ∀ᵐ a ∂μ, ∀ᵐ x : Space, (w (a, x)).im = 0 := by
      filter_upwards [hq, hslice, ae_spatial_memLp (Lp.memLp f), ae_spatial_memLp (Lp.memLp q),
        ae_ae_eq_curry_of_prod hqw, ae_ae_eq_curry_of_prod hF.coeFn_toLp] with a ha hs hf hqa hw' hf'
      have hHerm' : hermitian_ae (jointSpatialSlice f a) :=
        hs.congr ((jointSpatialSlice_ae hf).trans hf').symm
      have hzero := ae_im_fourierInv_eq_zero hHerm'
      rw [← ha] at hzero
      filter_upwards [hzero, (jointSpatialSlice_ae hqa).trans hw'] with x hx he
      exact (congrArg Complex.im he).symm.trans hx
    apply (ae_prod_iff_ae_ae ((Complex.continuous_im.measurable.comp hu)
      (measurableSet_singleton 0))).mpr
    filter_upwards [hreal] with a ha
    exact ((quasiMeasurePreserving_smul (volume : Measure Space) (inv_ne_zero hc.ne')).ae ha).mono
      fun x hx ↦ by
        change (u (a, x)).im = 0
        simp only [u, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hx, mul_zero, zero_mul, add_zero]


/-- Construct the physical output and the spatial negative-order source
representatives from the two joint Fourier profiles. The angular Fourier
pairing then gives the physical weak equation for every compact smooth test
and adjoint image for which the Fourier pairing identity holds. -/
theorem exists_joint_angular_physical_weak_eq {a₀ : ℝ} {U F : ST → ℂ}
    (hU : MemLp U 2 (sourceTailMeasure a₀))
    (hF : MemLp (sourceHnegOneProfile F) 2 (sourceTailMeasure a₀)) :
    ∃ (u : ST → ℂ) (v G : ℝ → L²),
      Measurable u ∧ MemLp u 2 (sourceTailMeasure a₀) ∧
      lpNorm u 2 (sourceTailMeasure a₀) = lpNorm U 2 (sourceTailMeasure a₀) ∧
      (∀ᵐ a ∂volume.restrict (Ioi a₀),
        v a =ᵐ[volume] angularFourierDilation (fun x ↦ u (a, x))) ∧
      (∀ᵐ a ∂volume.restrict (Ioi a₀), (𝓕 (v a) : L²) =ᵐ[volume] fun ξ ↦ U (a, ξ)) ∧
      (∀ᵐ a ∂volume.restrict (Ioi a₀),
        G a =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (a, ξ)) ∧
      (joint_hermitian_ae (sourceTailMeasure a₀) U →
        ∀ᵐ z ∂sourceTailMeasure a₀, (u z).im = 0) ∧
      ∀ {p w : ST → ℂ} (_hp : ContDiff ℝ ∞ p) (_hpc : HasCompactSupport p)
        (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w),
        let lhs := fun z ↦ U z * conj (𝓕 (angularFourierDilation (fun x ↦ p (z.1, x))) z.2)
        let rhs := fun z ↦ F z * conj (𝓕 (angularFourierDilation (fun x ↦ w (z.1, x))) z.2)
        Integrable lhs (sourceTailMeasure a₀) → Integrable rhs (sourceTailMeasure a₀) →
        (∫ z, (lhs z).re ∂sourceTailMeasure a₀) = (∫ z, (rhs z).re ∂sourceTailMeasure a₀) →
        Integrable (fun z ↦ u z * conj (p z)) (sourceTailMeasure a₀) ∧
        Integrable (angularPhysicalHnegOneTest G hw hwc) (volume.restrict (Ioi a₀)) ∧
        (∫ z, (u z * conj (p z)).re ∂sourceTailMeasure a₀) =
          ∫ a, (angularPhysicalHnegOneTest G hw hwc a).re ∂volume.restrict (Ioi a₀) := by
  let μ := volume.restrict (Ioi a₀)
  change MemLp U 2 (μ.prod volume) at hU
  change MemLp (sourceHnegOneProfile F) 2 (μ.prod volume) at hF
  obtain ⟨u, v, hum, hu, hn, hv, hvF, hreal⟩ := exists_joint_angular_fourier_output hU
  have hG : ∀ᵐ a ∂μ, jointSpatialSlice (sourceHnegOneProfile F) a =ᵐ[volume]
      fun ξ ↦ sourceHnegOneProfile F (a, ξ) :=
    (ae_spatial_memLp hF).mono fun _ ha ↦ jointSpatialSlice_ae ha
  refine ⟨u, v, jointSpatialSlice (sourceHnegOneProfile F), hum, hu, hn, hv, hvF, hG, hreal, ?_⟩
  intro p w hp hpc hw hwc
  have hlocal (b : ℝ) : MemLp u 2 ((volume.restrict (Ioc a₀ b)).prod volume) := by
    have hsub : Ioc a₀ b ⊆ Ioi a₀ := fun _ hz ↦ hz.1
    exact hu.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  exact weightedFourier_angular_physical_weak_eq hp hpc hw hwc hlocal hv hvF hG

/-- The weighted level source coordinate decodes to a negative-order Fourier
profile in joint L². The bound only uses positivity of the delay logarithm at
the left endpoint. -/
theorem memLp_weightedLevel_sourceHnegOneProfile {A t K : ℕ → ℝ} {h δ γ C a₀ : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hh : 0 < h) (hh₁ : h < 1) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (f : Lp ℂ 2 (sourceTailMeasure a₀)) :
    let m := weightedFourierSourceReciprocal (levelDelayLog h δ)
      (weightedLevelFrequencyWeight hB t K γ h δ C⁻¹)
    MemLp (sourceHnegOneProfile (fun z ↦ m z • f z)) 2 (sourceTailMeasure a₀) := by
  intro m
  let L := levelDelayLog h δ
  let W := weightedLevelFrequencyWeight hB t K γ h δ C⁻¹
  have hLpos : 0 < L a₀ := by
    change 0 < levelDelayLog h δ a₀
    rw [levelDelayLog_eq hh]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hδ ha₀)
      (Real.log_pos ((one_lt_inv₀ hh).mpr hh₁))
  have hLmono : Monotone L := by
    intro a b hab
    simp only [L, levelDelayLog_eq hh]
    exact add_le_add (mul_le_mul_of_nonneg_left hab hδ) le_rfl
  have hmeasL : Measurable L := by
    rw [show L = (fun a ↦ δ * a + Real.log h⁻¹) from funext (levelDelayLog_eq hh δ)]
    fun_prop
  have hmeasW : AEMeasurable W (sourceTailMeasure a₀) :=
    (measurable_weightedLevelFrequencyWeight ht hB K γ h δ C⁻¹).aemeasurable
  have htime := ae_time_gt_on_late_product volume (volume : Measure Space) a₀
  have hLnonneg : ∀ᵐ z ∂sourceTailMeasure a₀, 0 ≤ L z.1 :=
    htime.mono fun z hz ↦ hLpos.le.trans (hLmono hz.le)
  have hm := aemeasurable_weightedFourierSourceReciprocal hmeasL hmeasW hLnonneg
  have hp : AEStronglyMeasurable (sourceHnegOneProfile (fun z ↦ m z • f z))
      (sourceTailMeasure a₀) :=
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp
      measurable_snd).inv.aestronglyMeasurable.smul
        (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
  refine ((Lp.memLp f).const_smul (L a₀ ^ (-(1 / 4) : ℝ))).of_le hp ?_
  filter_upwards [htime] with z hz
  have hW : 1 ≤ W z :=
    (smooth_source_weights_bounds_on_interval (K := K) (h := h) (C := C)
      ht hA hB hγ hδ (ha₀.trans hz.le) (le_refl z.1)).1.1
  have hb : 0 < japaneseBracket z.2 := japaneseBracket_pos _
  have hr := Real.rpow_nonneg (hLpos.le.trans (hLmono hz.le)) (-(1 / 4) : ℝ)
  have he : (japaneseBracket z.2)⁻¹ * m z = L z.1 ^ (-(1 / 4) : ℝ) * (W z)⁻¹ := by
    change _ * ((L z.1 ^ (-(1 / 4) : ℝ) * (W z)⁻¹) * japaneseBracket z.2) = _
    rw [mul_comm (japaneseBracket z.2)⁻¹, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
  change ‖(japaneseBracket z.2)⁻¹ • (m z • f z)‖ ≤ ‖(L a₀ ^ (-(1 / 4) : ℝ)) • f z‖
  rw [smul_smul, he, norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hr
    (inv_nonneg.mpr (zero_le_one.trans hW))), Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hr (inv_le_one_of_one_le₀ hW)).trans
    (Real.rpow_le_rpow_of_nonpos hLpos (hLmono hz.le) (by norm_num))) (norm_nonneg _)

/-- Feeding the spatially dilated real test to the level-coordinate Fourier
transform gives the angular Fourier profile of the physical test. -/
theorem weightedLevelTestFourier_eq_angular_of_dilation (w : ST → ℝ) (z : ST) :
    weightedLevelTestFourier (fun y ↦
      Real.sqrt ((2 * Real.pi) ^ 3) * w (y.1, (2 * Real.pi) • y.2)) z =
      𝓕 (angularFourierDilation (fun x ↦ (w (z.1, x) : ℂ))) z.2 := by
  rw [weightedLevelTestFourier]
  apply congrArg (fun g : Space → ℂ ↦ 𝓕 g z.2)
  funext x
  simp only [angularFourierDilation, Complex.ofReal_mul, Complex.real_smul]

/-- Decode the scheduled minus coordinate of the real weighted level inverse
and realize it on the whole physical spatial extension. The Fourier profile
is the reciprocal-minus-weight multiple of the returned coordinate. The
scheduled source coordinate supplies the physical negative-order duality. -/
theorem exists_weightedLevel_joint_output {A t K : ℕ → ℝ} {h δ γ C a₀ : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hh : 0 < h) (hh₁ : h < 1) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    {S : Lp ℂ 2 (sourceTailMeasure a₀) →L[ℝ] Lp ℂ 2 (sourceTailMeasure a₀)}
    (hS : ∀ f, S (jointConjReflection (volume.restrict (Ioi a₀)) f) =
      jointConjReflection (volume.restrict (Ioi a₀)) (S f))
    (f : Lp ℂ 2 (sourceTailMeasure a₀)) :
    let U := fun z : ST ↦ (weightedLevelFrequencyWeight hB t K γ h δ C z)⁻¹ • S f z
    let F := fun z : ST ↦ weightedFourierSourceReciprocal (levelDelayLog h δ)
      (weightedLevelFrequencyWeight hB t K γ h δ C⁻¹) z • f z
    ∃ (u : ST → ℂ) (v G : ℝ → L²),
      Measurable u ∧ MemLp u 2 (sourceTailMeasure a₀) ∧
      lpNorm u 2 (sourceTailMeasure a₀) = lpNorm U 2 (sourceTailMeasure a₀) ∧
      lpNorm u 2 (sourceTailMeasure a₀) ≤ ‖S f‖ ∧
      (∀ᵐ a ∂volume.restrict (Ioi a₀),
        v a =ᵐ[volume] angularFourierDilation (fun x ↦ u (a, x))) ∧
      (∀ᵐ a ∂volume.restrict (Ioi a₀), (𝓕 (v a) : L²) =ᵐ[volume] fun ξ ↦ U (a, ξ)) ∧
      (∀ᵐ a ∂volume.restrict (Ioi a₀),
        G a =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (a, ξ)) ∧
      (joint_hermitian_ae (sourceTailMeasure a₀) f →
        ∀ᵐ z ∂sourceTailMeasure a₀, (u z).im = 0) ∧
      ∀ {p w : ST → ℂ} (_hp : ContDiff ℝ ∞ p) (_hpc : HasCompactSupport p)
        (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w),
        let lhs := fun z ↦ U z * conj (𝓕 (angularFourierDilation (fun x ↦ p (z.1, x))) z.2)
        let rhs := fun z ↦ F z * conj (𝓕 (angularFourierDilation (fun x ↦ w (z.1, x))) z.2)
        Integrable lhs (sourceTailMeasure a₀) → Integrable rhs (sourceTailMeasure a₀) →
        (∫ z, (lhs z).re ∂sourceTailMeasure a₀) = (∫ z, (rhs z).re ∂sourceTailMeasure a₀) →
        Integrable (fun z ↦ u z * conj (p z)) (sourceTailMeasure a₀) ∧
        Integrable (angularPhysicalHnegOneTest G hw hwc) (volume.restrict (Ioi a₀)) ∧
        (∫ z, (u z * conj (p z)).re ∂sourceTailMeasure a₀) =
          ∫ a, (angularPhysicalHnegOneTest G hw hwc a).re ∂volume.restrict (Ioi a₀) := by
  intro U F
  have hbound := memLp_sourceMinusWeight_decode (K := K) (h := h) (C := C)
    ht hA hB hγ hδ ha₀ (S f)
  have hU : MemLp U 2 (sourceTailMeasure a₀) := hbound.1
  have hn : lpNorm U 2 (sourceTailMeasure a₀) ≤ ‖S f‖ := hbound.2.1
  have hF : MemLp (sourceHnegOneProfile F) 2 (sourceTailMeasure a₀) :=
    memLp_weightedLevel_sourceHnegOneProfile (K := K) (C := C) hB ht hA hh hh₁ hγ hδ ha₀ f
  obtain ⟨u, v, G, hum, hul, he, hv, hvF, hG, hreal, hweak⟩ :=
    exists_joint_angular_physical_weak_eq hU hF
  refine ⟨u, v, G, hum, hul, he, he.trans_le hn, hv, hvF, hG, ?_, hweak⟩
  intro hf
  exact hreal (weightedFourier_decode_hermitian hS
    ((measurable_weightedLevelFrequencyWeight ht hB K γ h δ C).inv.aemeasurable)
    (ae_of_all _ fun z ↦ congrArg Inv.inv (weightedLevelFrequencyWeight_even hB t K γ h δ C z))
    hf).2

end NLW
