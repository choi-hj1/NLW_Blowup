module

public import NLW.Scalar.TemporalMovingCell
public import NLW.Scalar.WeightedJointOutput
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! # Local order-minus-two representatives of the temporal data -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem eLpNorm_sq_eq_lintegral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂ν := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
    eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf

private theorem ae_memLp_spatial_slice {ν : Measure ℝ} [SFinite ν] {f : ST → ℂ}
    (hf : MemLp f 2 (ν.prod volume)) :
    ∀ᵐ a ∂ν, MemLp (fun ξ ↦ f (a, ξ)) 2 volume := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,
    ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1] with a hm ha
  exact (memLp_two_iff_integrable_sq_norm hm).mpr ha

private theorem eLpNorm_norm_jointSpatialSlice {ν : Measure ℝ} [SFinite ν] {f : ST → ℂ}
    (hf : MemLp f 2 (ν.prod volume))
    (hm : AEStronglyMeasurable (fun a ↦ ‖jointSpatialSlice f a‖) ν) :
    eLpNorm (fun a ↦ ‖jointSpatialSlice f a‖) 2 ν = eLpNorm f 2 (ν.prod volume) := by
  apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
  simp only [ENNReal.rpow_two]
  rw [eLpNorm_sq_eq_lintegral hm, eLpNorm_sq_eq_lintegral hf.aestronglyMeasurable,
    lintegral_prod _ (hf.aemeasurable.eNorm.pow_const _)]
  apply lintegral_congr_ae
  filter_upwards [ae_memLp_spatial_slice hf] with a ha
  rw [Real.eNorm_of_nonneg (norm_nonneg _), ofReal_norm, Lp.eNorm_def,
    eLpNorm_congr_ae (jointSpatialSlice_ae ha), eLpNorm_sq_eq_lintegral ha.aestronglyMeasurable]

private theorem continuous_jointSpatialSlice {f : ST → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) : Continuous (jointSpatialSlice f) := by
  let K := Prod.snd '' tsupport f
  have hK : IsCompact K := hc.isCompact.image continuous_snd
  have hzero (a : ℝ) (ξ : Space) (hξ : ξ ∉ K) : f (a, ξ) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz ↦ hξ ⟨(a, ξ), hz, rfl⟩)
  have hcurry (a : ℝ) : Continuous (fun ξ ↦ f (a, ξ)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hslice (a : ℝ) : MemLp (fun ξ ↦ f (a, ξ)) 2 volume := by
    apply (hcurry a).memLp_of_hasCompactSupport
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun ξ hξ ↦ Classical.byContradiction fun h ↦ hξ (hzero a ξ h))
        hK.isClosed)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  apply continuous_iff_continuousAt.mpr
  intro a
  have hdist (b : ℝ) : dist (jointSpatialSlice f b) (jointSpatialSlice f a) ^ 2 =
      ∫ ξ, ‖f (b, ξ) - f (a, ξ)‖ ^ 2 := by
    rw [dist_eq_norm, Lp.norm_def, ← ENNReal.toReal_pow,
      eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
        ((jointSpatialSlice_ae (hslice b)).sub (jointSpatialSlice_ae (hslice a)))),
      eLpNorm_sq_eq_lintegral ((hslice b).sub (hslice a)).aestronglyMeasurable]
    change (∫⁻ ξ, ‖f (b, ξ) - f (a, ξ)‖ₑ ^ (2 : ℕ)).toReal = _
    have hm : AEStronglyMeasurable (fun ξ ↦ ‖f (b, ξ) - f (a, ξ)‖ ^ 2) volume :=
      ((hslice b).sub (hslice a)).aestronglyMeasurable.norm.pow 2
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hm]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hlim : Tendsto (fun b ↦ ∫ ξ, ‖f (b, ξ) - f (a, ξ)‖ ^ 2) (𝓝 a)
      (𝓝 (∫ ξ, ‖f (a, ξ) - f (a, ξ)‖ ^ 2)) := by
    apply tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ ↦ (2 * C) ^ 2))
    · exact Eventually.of_forall fun b ↦
        (((hcurry b).sub (hcurry a)).norm.pow 2).aestronglyMeasurable
    · refine Eventually.of_forall fun b ↦ ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hξ : ξ ∈ K
      · rw [indicator_of_mem hξ]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (by simpa only [two_mul] using add_le_add (hC (b, ξ)) (hC (a, ξ)))) 2
      · simp [indicator_of_notMem hξ, hzero b ξ hξ, hzero a ξ hξ]
    · exact (integrable_indicator_iff hK.isClosed.measurableSet).mpr
        (integrableOn_const (hK.measure_lt_top (μ := volume)).ne)
    · refine ae_of_all _ fun ξ ↦ ?_
      exact (((hf.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm.pow
        2).continuousAt
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs : Tendsto (fun b ↦ Real.sqrt (∫ ξ, ‖f (b, ξ) - f (a, ξ)‖ ^ 2)) (𝓝 a) (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simpa only [← hdist, Real.sqrt_sq dist_nonneg] using hs

private theorem aestronglyMeasurable_jointSpatialSlice {ν : Measure ℝ} [SFinite ν]
    [IsFiniteMeasureOnCompacts ν] {f : ST → ℂ} (hf : MemLp f 2 (ν.prod volume)) :
    AEStronglyMeasurable (jointSpatialSlice f) ν := by
  let v := hf.toLp f
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (μ := ν.prod (volume : Measure Space))
      (F := ℂ) (p := 2) (by norm_num) v)
  choose g hgu hgc hgs using hu
  have hgm (n : ℕ) : MemLp (g n) 2 (ν.prod volume) := (Lp.memLp (u n)).ae_eq (hgu n)
  have hgn (n : ℕ) : StronglyMeasurable (jointSpatialSlice (g n)) :=
    (continuous_jointSpatialSlice (hgs n).continuous (hgc n)).stronglyMeasurable
  have hdist (n : ℕ) : (fun a ↦ dist (jointSpatialSlice (g n) a) (jointSpatialSlice f a))
      =ᵐ[ν] fun a ↦ ‖jointSpatialSlice (g n - f) a‖ := by
    filter_upwards [ae_memLp_spatial_slice (hgm n), ae_memLp_spatial_slice hf,
      ae_memLp_spatial_slice ((hgm n).sub hf)] with a ha hb hc
    rw [dist_eq_norm]
    congr 1
    exact Lp.ext (((Lp.coeFn_sub _ _).trans
      ((jointSpatialSlice_ae ha).sub (jointSpatialSlice_ae hb))).trans
        (jointSpatialSlice_ae hc).symm)
  have hnorm (n : ℕ) : AEStronglyMeasurable (fun a ↦ ‖jointSpatialSlice (g n - f) a‖) ν := by
    have hs := ((hgm n).sub hf).aestronglyMeasurable
    have hm := (hs.norm.pow 2).integral_prod_right'
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable hm).congr
    filter_upwards [ae_memLp_spatial_slice ((hgm n).sub hf)] with a ha
    change Real.sqrt (∫ ξ, ‖(g n - f) (a, ξ)‖ ^ 2) = _
    have he := eLpNorm_sq_eq_lintegral ha.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (ha.aestronglyMeasurable.norm.pow 2)]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [← he, ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg,
      Lp.norm_def, eLpNorm_congr_ae (jointSpatialSlice_ae ha)]
  have he (n : ℕ) : eLpNorm (fun a ↦ dist (jointSpatialSlice (g n) a)
      (jointSpatialSlice f a)) 2 ν = eLpNorm (⇑(u n - v)) 2 (ν.prod volume) := by
    rw [eLpNorm_congr_ae (hdist n), eLpNorm_norm_jointSpatialSlice ((hgm n).sub hf) (hnorm n)]
    exact eLpNorm_congr_ae (((Lp.coeFn_sub _ _).trans
      ((hgu n).sub hf.coeFn_toLp)).symm)
  have ht : TendstoInMeasure ν (fun n a ↦ dist (jointSpatialSlice (g n) a)
      (jointSpatialSlice f a)) atTop (0 : ℝ → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    have hn := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u v).mp hlim
    simpa only [sub_zero, he, eLpNorm_congr_ae (Lp.coeFn_sub _ _)] using hn
  obtain ⟨n, _, hn⟩ := ht.exists_seq_tendsto_ae
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (hgn (n k)).aestronglyMeasurable)
    (hn.mono fun _ ha ↦ tendsto_iff_dist_tendsto_zero.mpr ha)

/-- Joint square integrability gives a square-integrable curve of spatial L² classes.
Almost every time slice represents the original joint profile, and the two L² norms agree. -/
theorem memLp_jointSpatialSlice {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {f : ST → ℂ} (hf : MemLp f 2 (ν.prod volume)) :
    MemLp (jointSpatialSlice f) 2 ν ∧
      (∀ᵐ a ∂ν, jointSpatialSlice f a =ᵐ[volume] fun ξ ↦ f (a, ξ)) ∧
      lpNorm (jointSpatialSlice f) 2 ν = lpNorm f 2 (ν.prod volume) := by
  have hm := aestronglyMeasurable_jointSpatialSlice hf
  have he : eLpNorm (jointSpatialSlice f) 2 ν = eLpNorm f 2 (ν.prod volume) := by
    rw [← eLpNorm_norm _ hm]
    exact eLpNorm_norm_jointSpatialSlice hf hm.norm
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (by rw [he]; exact hf.eLpNorm_lt_top), ?_, ?_⟩
  · exact (ae_memLp_spatial_slice hf).mono fun _ ha ↦ jointSpatialSlice_ae ha
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm, he]

/-- The Fourier coordinate whose spatial L² norm is the order-minus-two Sobolev norm. -/
@[expose] noncomputable def temporalHnegTwoProfile (f : ST → ℂ) (z : ST) : ℂ :=
  (japaneseBracket z.2 ^ (2 : ℕ))⁻¹ • f z

variable {A t K : ℕ → ℝ} {γ h δ s a : ℝ}

local notation "B" => (fun i ↦ A i - Real.sqrt (A i))

/-- On a finite time interval, the order-minus-two coordinate is bounded in joint L²
by the moving weighted coordinate with up to two inverse temporal factors.
The constant uses the source scale at the right endpoint. -/
theorem memLp_temporalHnegTwoProfile_of_weighted
    (hB : Tendsto B atTop atTop) (ht : ∀ i, 0 < t i) (hh : 0 < h)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {p : ℕ} (hp : p ≤ 2) {f : ST → ℂ}
    (hf : MemLp (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2
      (sourceTailMeasure a)) (b : ℝ) :
    let ν := (volume.restrict (Ioo a b)).prod (volume : Measure Space)
    MemLp (temporalHnegTwoProfile f) 2 ν ∧
      lpNorm (temporalHnegTwoProfile f) 2 ν ≤
        (1 + (sourceScheduleScale h δ b)⁻¹) ^ p *
          lpNorm (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2 (sourceTailMeasure a) := by
  intro ν
  let W := fun z : ST ↦ smoothScheduleWeight hB t K γ h δ s z.1 (japaneseBracket z.2)
  let freq := fun z : ST ↦ japaneseBracket z.2
  let M := fun z : ST ↦ sourceTemporalMultiplier h δ z.1 (freq z)
  let C := (1 + (sourceScheduleScale h δ b)⁻¹) ^ p
  let U := sourceTemporalWeightedProfile hB t K γ h δ s p f
  let c := fun z : ST ↦ ((freq z) ^ 2)⁻¹ * ((M z) ^ p * (W z)⁻¹)
  have hν : ν ≤ sourceTailMeasure a :=
    Measure.prod_mono (Measure.restrict_mono (show Ioo a b ⊆ Ioi a from fun _ hz ↦ hz.1) le_rfl) le_rfl
  have hU : MemLp U 2 ν := hf.mono_measure hν
  have hH (r : ℝ) : 0 < sourceScheduleScale h δ r := mul_pos hh (Real.exp_pos _)
  have hfreq (z : ST) : 0 < freq z := japaneseBracket_pos z.2
  have hM (z : ST) : 0 < M z := add_pos (hfreq z) (inv_pos.mpr (hH z.1))
  have hw : Measurable W ∧ ∀ z, 0 < W z :=
    measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s
  have hc : Measurable c := by
    have hmfreq : Measurable freq :=
      lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
    have hscale : Continuous (sourceScheduleScale h δ) := by
      unfold sourceScheduleScale
      fun_prop
    exact ((hmfreq.pow_const (2 : ℕ)).inv).mul
      (((hmfreq.add (hscale.measurable.comp measurable_fst).inv).pow_const p).mul hw.1.inv)
  have heq : temporalHnegTwoProfile f = fun z ↦ c z • U z := by
    funext z
    have hcancel : M z ^ p * (M z)⁻¹ ^ p = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (hM z).ne', one_pow]
    change ((freq z) ^ 2)⁻¹ • f z = c z • ((W z * (M z)⁻¹ ^ p) • f z)
    rw [smul_smul]
    dsimp only [c]
    rw [mul_assoc, mul_assoc (M z ^ p), ← mul_assoc ((W z)⁻¹) (W z),
      inv_mul_cancel₀ (hw.2 z).ne', one_mul, hcancel, mul_one]
  have hC : 0 ≤ C := pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (hH b).le)) _
  have hbound : ∀ᵐ z ∂ν, ‖temporalHnegTwoProfile f z‖ ≤ C * ‖U z‖ := by
    have htime : ∀ᵐ z ∂ν, z.1 ∈ Ioo a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Ioo)
    filter_upwards [htime] with z hz
    have hHle : sourceScheduleScale h δ b ≤ sourceScheduleScale h δ z.1 :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp_of_le (mul_le_mul_of_nonpos_left hz.2.le (neg_nonpos.mpr hδ))) hh.le
    have hInv := (inv_le_inv₀ (hH z.1) (hH b)).mpr hHle
    have hmle : M z ≤ freq z * (1 + (sourceScheduleScale h δ b)⁻¹) := by
      change freq z + (sourceScheduleScale h δ z.1)⁻¹ ≤ _
      rw [mul_add, mul_one]
      exact add_le_add_right (hInv.trans (le_mul_of_one_le_left (inv_nonneg.mpr (hH b).le)
        (one_le_japaneseBracket z.2))) _
    have hpow : M z ^ p ≤ (freq z) ^ 2 * C := by
      refine (pow_le_pow_left₀ (hM z).le hmle p).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket z.2) hp) hC
    have hwone : 1 ≤ W z :=
      (smoothScheduleWeight_mem_Icc hB ht hγ hδ (ha.trans hz.1.le)).1
    have hc₀ : 0 ≤ c z := mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (mul_nonneg (pow_nonneg (hM z).le _) (inv_nonneg.mpr (hw.2 z).le))
    have hcC : c z ≤ C := by
      calc
        c z ≤ ((freq z) ^ 2)⁻¹ * (M z ^ p * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_le_one_of_one_le₀ hwone) (pow_nonneg (hM z).le _))
            (inv_nonneg.mpr (sq_nonneg _))
        _ ≤ ((freq z) ^ 2)⁻¹ * ((freq z) ^ 2 * C) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (sq_nonneg _))
        _ = C := by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hfreq z).ne'), one_mul]
    rw [heq, norm_smul, Real.norm_of_nonneg hc₀]
    exact mul_le_mul_of_nonneg_right hcC (norm_nonneg _)
  have hm : AEStronglyMeasurable (temporalHnegTwoProfile f) ν := by
    rw [heq]
    exact hc.aestronglyMeasurable.smul hU.aestronglyMeasurable
  have hdom := hU.const_smul C
  have hle : ∀ᵐ z ∂ν, ‖temporalHnegTwoProfile f z‖ ≤ ‖(C • U) z‖ := by
    filter_upwards [hbound] with z hz
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC] using hz
  refine ⟨hdom.of_le hm hle, ?_⟩
  calc
    lpNorm (temporalHnegTwoProfile f) 2 ν ≤ lpNorm (C • U) 2 ν := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hdom.eLpNorm_ne_top (eLpNorm_mono_ae hm hle)
    _ = C * lpNorm U 2 ν := by
      rw [lpNorm_const_smul]
      change ‖C‖ * lpNorm U 2 ν = C * lpNorm U 2 ν
      rw [Real.norm_of_nonneg hC]
    _ ≤ C * lpNorm U 2 (sourceTailMeasure a) := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ hν)

/-- One strongly measurable order-minus-two representative works on the whole time tail.
Its slices have the Fourier formula almost everywhere, and its time L² bound holds on
every bounded interval from the initial endpoint, including the closed interval. -/
theorem exists_temporalHnegTwo_representative
    (hB : Tendsto B atTop atTop) (ht : ∀ i, 0 < t i) (hh : 0 < h)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {p : ℕ} (hp : p ≤ 2) {f : ST → ℂ}
    (hf : MemLp (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2
      (sourceTailMeasure a)) :
    ∃ u : ℝ → L², StronglyMeasurable u ∧
      (∀ᵐ r ∂volume.restrict (Ioi a),
        u r =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • f (r, ξ)) ∧
      ∀ b, a < b →
        MemLp u 2 (volume.restrict (Ioo a b)) ∧
        MemLp u 2 (volume.restrict (Icc a b)) ∧
        lpNorm u 2 (volume.restrict (Icc a b)) ≤
          (1 + (sourceScheduleScale h δ b)⁻¹) ^ p *
            lpNorm (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2
              (sourceTailMeasure a) := by
  let F := temporalHnegTwoProfile f
  let v := jointSpatialSlice F
  have hloc (b : ℝ) := memLp_temporalHnegTwoProfile_of_weighted hB ht hh hγ hδ ha hp hf b
  have hs (b : ℝ) := memLp_jointSpatialSlice (hloc b).1
  let J := fun n : ℕ ↦ Ioo a (a + (n : ℝ) + 1)
  have hJ : (⋃ n, J n) = Ioi a := by
    ext r
    constructor
    · intro hr
      obtain ⟨n, hn⟩ := mem_iUnion.mp hr
      exact hn.1
    · intro hr
      obtain ⟨n, hn⟩ := exists_nat_gt (r - a)
      exact mem_iUnion.mpr ⟨n, hr, by linarith⟩
  have hm : AEStronglyMeasurable v (volume.restrict (Ioi a)) := by
    rw [← hJ]
    exact AEStronglyMeasurable.iUnion fun n ↦ (hs (a + (n : ℝ) + 1)).1.aestronglyMeasurable
  let u := hm.mk v
  have he : v =ᵐ[volume.restrict (Ioi a)] u := hm.ae_eq_mk
  refine ⟨u, hm.stronglyMeasurable_mk, ?_, ?_⟩
  · have hslice : ∀ᵐ r ∂volume.restrict (Ioi a), v r =ᵐ[volume] (fun ξ ↦ F (r, ξ)) := by
      rw [← hJ, ae_restrict_iUnion_iff]
      exact fun n ↦ (hs (a + (n : ℝ) + 1)).2.1
    filter_upwards [he, hslice] with r hr hrs
    rw [← hr]
    exact hrs
  · intro b _
    have hmeas : volume.restrict (Ioo a b) ≤ volume.restrict (Ioi a) :=
      Measure.restrict_mono (show Ioo a b ⊆ Ioi a from fun _ hr ↦ hr.1) le_rfl
    have he' := ae_mono hmeas he
    have hv : MemLp u 2 (volume.restrict (Ioo a b)) := (hs b).1.ae_eq he'
    have hclosed : (volume : Measure ℝ).restrict (Icc a b) = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    refine ⟨hv, hclosed.symm ▸ hv, ?_⟩
    rw [hclosed, ← toReal_eLpNorm, ← eLpNorm_congr_ae he', toReal_eLpNorm, (hs b).2.2]
    exact (hloc b).2

/-- The three temporal profiles have simultaneous strongly measurable order-minus-two
representatives, indexed by the number of inverse temporal factors (zero, one and two). -/
theorem exists_temporalHnegTwo_data
    (hB : Tendsto B atTop atTop) (ht : ∀ i, 0 < t i) (hh : 0 < h)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (f : Fin 3 → ST → ℂ)
    (hf : ∀ j : Fin 3, MemLp (sourceTemporalWeightedProfile hB t K γ h δ s j.val (f j)) 2
      (sourceTailMeasure a)) :
    ∃ u : Fin 3 → ℝ → L², ∀ j : Fin 3,
      StronglyMeasurable (u j) ∧
      (∀ᵐ r ∂volume.restrict (Ioi a),
        u j r =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • f j (r, ξ)) ∧
      ∀ b, a < b →
        MemLp (u j) 2 (volume.restrict (Ioo a b)) ∧
        MemLp (u j) 2 (volume.restrict (Icc a b)) ∧
        lpNorm (u j) 2 (volume.restrict (Icc a b)) ≤
          (1 + (sourceScheduleScale h δ b)⁻¹) ^ j.val *
            lpNorm (sourceTemporalWeightedProfile hB t K γ h δ s j.val (f j)) 2
              (sourceTailMeasure a) := by
  choose u hu using fun j : Fin 3 ↦
    exists_temporalHnegTwo_representative hB ht hh hγ hδ ha (Nat.le_of_lt_succ j.isLt) (hf j)
  exact ⟨u, hu⟩

end NLW
