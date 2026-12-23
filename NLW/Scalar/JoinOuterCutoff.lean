module

public import NLW.Scalar.JoinedError
public import NLW.Scalar.JoinCycles
public import NLW.Scalar.HermitianField
public import NLW.Scalar.WeightedFourierPhysical

import NLW.Scalar.TerminalPotential
import NLW.Scalar.TerminalYoung
import NLW.Scalar.TerminalProduct
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.WeylBound
import Mathlib.Tactic.Positivity

/-! # The final spatial cutoff for the joining error

Multiplication in physical space acts on the Fourier comparison profile
by a fixed convolution in Mathlib's cycles convention.
-/

public section

namespace NLW

open MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Convolution

local notation "ST" => ℝ × Space
local notation "lam" => japaneseBracket

/-- The Fourier profile obtained by multiplying by a fixed spatial cutoff in
physical space. Compactly supported smooth cutoffs enter as Schwartz maps. -/
@[expose] noncomputable def joinOuterCutoff (χ : 𝓢(Space, ℂ)) (F : ST → ℂ) (p : ST) : ℂ :=
  complexConvolution (𝓕 (χ : Space → ℂ)) (fun ξ ↦ F (p.1, ξ)) p.2

/-- A fixed cutoff has a finite cubic Fourier moment with no frequency normalization. -/
theorem integrable_joinOuterCutoff_moment (χ : 𝓢(Space, ℂ)) :
    Integrable (fun ξ ↦ lam ξ ^ 3 * ‖𝓕 (χ : Space → ℂ) ξ‖) := by
  simpa only [pow_zero, one_smul, SchwartzMap.fourier_coe] using
    integrable_join_cycles_schwartz_coeff_moment χ 0 3

private theorem cutoff_weight_transfer (H : ℝ) (ξ z : Space) :
    (lam ξ)⁻¹ * d4 H (lam ξ) ≤
      (8 * lam z ^ 3) * ((lam (ξ - z))⁻¹ * d4 H (lam (ξ - z))) := by
  have hp (j : ℤ) : lam ξ ^ j ≤ (2 * lam z) ^ |j| * lam (ξ - z) ^ j := by
    simpa only [sub_add_cancel] using japaneseBracket_add_zpow_le (ξ - z) z j
  have hz : 2 * lam z ≤ 8 * lam z ^ 3 := by
    have h := pow_le_pow_right₀ (one_le_japaneseBracket z) (show 1 ≤ (3 : ℕ) by decide)
    rw [pow_one] at h
    calc
      2 * lam z ≤ 2 * lam z ^ 3 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (japaneseBracket_pos z).le _)
  have hn : lam ξ ^ (-1 : ℤ) ≤ (8 * lam z ^ 3) * lam (ξ - z) ^ (-1 : ℤ) := by
    apply (hp (-1)).trans
    rw [abs_neg, abs_one, zpow_one]
    exact mul_le_mul_of_nonneg_right hz (zpow_nonneg (japaneseBracket_pos _).le _)
  have hc : lam ξ ^ (3 : ℤ) ≤ (8 * lam z ^ 3) * lam (ξ - z) ^ (3 : ℤ) := by
    refine (hp 3).trans_eq ?_
    norm_num [zpow_ofNat, mul_pow]
  rw [inv_mul_d4_eq (japaneseBracket_pos ξ).ne',
    inv_mul_d4_eq (japaneseBracket_pos (ξ - z)).ne', mul_add]
  exact add_le_add hn ((mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ H ^ 20)).trans_eq
    (mul_left_comm _ _ _))

private theorem cutoff_weight_pos (H : ℝ) (ξ : Space) :
    0 < (lam ξ)⁻¹ * d4 H (lam ξ) := by
  rw [inv_mul_d4_eq (japaneseBracket_pos ξ).ne']
  exact add_pos_of_pos_of_nonneg (zpow_pos (japaneseBracket_pos ξ) _)
    (mul_nonneg (by positivity) (zpow_nonneg (japaneseBracket_pos ξ).le _))

/-- The entire inverse-order fourth-power spatial weight passes through
convolution at a cost of eight times the cubic coefficient moment. The
convolution is absolutely integrable at almost every output frequency. -/
theorem joinOuterCutoff_slice_bound {c v : Space → ℂ} (hc : Measurable c) (hv : Measurable v)
    (hm : Integrable (fun z ↦ lam z ^ 3 * ‖c z‖)) (H : ℝ)
    (hin : MemLp (fun ξ ↦ ((lam ξ)⁻¹ * d4 H (lam ξ)) • v ξ) 2 volume) :
    (∀ᵐ ξ : Space, Integrable (fun z ↦ c z * v (ξ - z))) ∧
    MemLp (fun ξ ↦ ((lam ξ)⁻¹ * d4 H (lam ξ)) • complexConvolution c v ξ) 2 volume ∧
    lpNorm (fun ξ ↦ ((lam ξ)⁻¹ * d4 H (lam ξ)) • complexConvolution c v ξ) 2 volume ≤
      (8 * ∫ z, lam z ^ 3 * ‖c z‖) *
        lpNorm (fun ξ ↦ ((lam ξ)⁻¹ * d4 H (lam ξ)) • v ξ) 2 volume := by
  let Q (ξ : Space) := (lam ξ)⁻¹ * d4 H (lam ξ)
  let B (z : Space) := 8 * (lam z ^ 3 * ‖c z‖)
  let K (ξ z : Space) := Q ξ • (c z * v (ξ - z))
  have hl : Measurable (lam : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hQ : Measurable Q :=
    hl.inv.mul (measurable_const.add ((hl.const_mul (H ^ 5)).pow_const (4 : ℕ)))
  have hK : Measurable (Function.uncurry K) :=
    (hQ.comp measurable_fst).smul
      ((hc.comp measurable_snd).mul (hv.comp (measurable_fst.sub measurable_snd)))
  have hB (z : Space) : 0 ≤ B z := by
    have := (japaneseBracket_pos z).le
    unfold B
    positivity
  have hdom (ξ z : Space) : ‖K ξ z‖ ≤ B z * ‖Q (ξ - z) • v (ξ - z)‖ := by
    simp only [K, B, norm_smul, norm_mul]
    rw [Real.norm_of_nonneg (show 0 ≤ Q ξ from (cutoff_weight_pos H ξ).le),
      Real.norm_of_nonneg (show 0 ≤ Q (ξ - z) from (cutoff_weight_pos H (ξ - z)).le)]
    calc
      Q ξ * (‖c z‖ * ‖v (ξ - z)‖) ≤
          (8 * lam z ^ 3 * Q (ξ - z)) * (‖c z‖ * ‖v (ξ - z)‖) :=
        mul_le_mul_of_nonneg_right (cutoff_weight_transfer H ξ z) (by positivity)
      _ = _ := by ring
  obtain ⟨hi, hp, hb⟩ := memLp_integral_of_norm_le_shift (μ := volume)
    hK.aestronglyMeasurable (hm.const_mul 8) (.of_forall hB) hin
    (.of_forall fun ξ ↦ .of_forall (hdom ξ))
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi] with ξ hξ
    have hscaled := hξ.smul (Q ξ)⁻¹
    change Integrable (fun z ↦ (Q ξ)⁻¹ • (Q ξ • (c z * v (ξ - z)))) at hscaled
    have hpos : 0 < Q ξ := cutoff_weight_pos H ξ
    simpa only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] using hscaled
  · simpa only [K, Q, complexConvolution, integral_smul] using hp
  · simpa only [K, Q, B, complexConvolution, integral_smul, integral_const_mul] using hb

/-- The last physical cutoff preserves the unprojected joining comparison
bound on the product of time measure and spatial volume. The constant depends
only on the cutoff, through its cubic Fourier moment. -/
theorem joinOuterCutoff_joinedErrorProfile_bound {μ : Measure ℝ} [SFinite μ]
    {H f : ℝ → ℝ} (hH : Measurable H) (hf : Measurable f)
    (hscale : ∀ᵐ a ∂μ, 0 < H a ∧ H a < 1)
    (χ : 𝓢(Space, ℂ)) {F : ST → ℂ} (hF : Measurable F)
    (hin : MemLp (joinedErrorProfile H f F) 2 (μ.prod volume)) :
    MemLp (joinedErrorProfile H f (joinOuterCutoff χ F)) 2 (μ.prod volume) ∧
      lpNorm (joinedErrorProfile H f (joinOuterCutoff χ F)) 2 (μ.prod volume) ≤
        (8 * ∫ ξ, lam ξ ^ 3 * ‖𝓕 (χ : Space → ℂ) ξ‖) *
          lpNorm (joinedErrorProfile H f F) 2 (μ.prod volume) := by
  let Q (p : ST) := (lam p.2)⁻¹ * d4 (H p.1) (lam p.2)
  let W (a : ℝ) := sourceTimeWeight H a * Real.exp (f a)
  let C : ℝ := 8 * ∫ ξ, lam ξ ^ 3 * ‖𝓕 (χ : Space → ℂ) ξ‖
  have hl : Measurable (fun p : ST ↦ lam p.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hQ : Measurable Q :=
    hl.inv.mul (measurable_const.add
      ((((hH.comp measurable_fst).pow_const (5 : ℕ)).mul hl).pow_const (4 : ℕ)))
  have hc : Measurable (𝓕 (χ : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).continuous.measurable
  have hout : Measurable (joinOuterCutoff χ F) :=
    measurable_complexConvolution (f := fun _ ξ ↦ 𝓕 (χ : Space → ℂ) ξ)
      (g := fun a ξ ↦ F (a, ξ)) (hc.comp measurable_snd) hF
  have hW : Measurable W :=
    (hH.inv.log.pow_const (1 / 4 : ℝ)).mul (Real.measurable_exp.comp hf)
  have hWpos : ∀ᵐ a ∂μ, 0 < W a := hscale.mono fun a ha ↦
    mul_pos (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ ha.1).2 ha.2)) _)
      (Real.exp_pos _)
  have hC : 0 ≤ C := mul_nonneg (by norm_num)
    (integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _) (norm_nonneg _))
  have hprofile (G : ST → ℂ) :
      (fun p : ST ↦ W p.1 • (Q p • G p)) = joinedErrorProfile H f G := by
    funext p
    simp only [W, Q, joinedErrorProfile, smul_smul, mul_assoc]
  have hQF : Measurable (fun p : ST ↦ Q p • F p) := hQ.smul hF
  have hQout : Measurable (fun p : ST ↦ Q p • joinOuterCutoff χ F p) := hQ.smul hout
  have hb := memLp_two_prod_smul_and_lpNorm_le_of_slice
    hQF hQout hW hW hWpos hWpos hC
    (Filter.Eventually.of_forall fun a ↦ mul_comm (W a) C |>.le)
    (by rwa [hprofile]) (Filter.Eventually.of_forall fun a ha ↦
      (joinOuterCutoff_slice_bound hc (hF.comp (measurable_const.prodMk measurable_id))
        (integrable_joinOuterCutoff_moment χ) (H a) ha).2)
  simpa only [hprofile] using hb.2

/-- The final cutoff preserves Hermitian profiles when the physical cutoff is
real. No evenness hypothesis on the cutoff is needed. -/
theorem joint_hermitian_ae.joinOuterCutoff {μ : Measure ℝ} [SFinite μ]
    (χ : 𝓢(Space, ℂ)) (hχ : ∀ x, (χ x).im = 0)
    {F : ST → ℂ} (hF : Measurable F) (h : joint_hermitian_ae (μ.prod volume) F) :
    joint_hermitian_ae (μ.prod volume) (joinOuterCutoff χ F) := by
  have hc : Measurable (𝓕 (χ : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).continuous.measurable
  have hr : hermitian_ae (𝓕 (χ : Space → ℂ)) := by
    rw [show (χ : Space → ℂ) = fun x ↦ ((χ x).re : ℂ) from
      funext fun x ↦ Complex.ext rfl (hχ x)]
    exact hermitian_ae_fourier_ofReal (fun x ↦ (χ x).re)
  exact joint_hermitian_ae.of_ae_slice
    (measurable_complexConvolution (f := fun _ ξ ↦ 𝓕 (χ : Space → ℂ) ξ)
      (g := fun a ξ ↦ F (a, ξ)) (hc.comp measurable_snd) hF)
    ((joint_hermitian_ae.ae_slice (f := fun a ξ ↦ F (a, ξ)) h).mono
      fun _ ha ↦ hr.complexConvolution ha)

private theorem temperateGrowth_cutoff_bracket :
    Function.HasTemperateGrowth (fun ξ : Space ↦ (lam ξ : ℂ)) := by
  have hr : Function.HasTemperateGrowth (fun ξ : Space ↦ lam ξ) := by
    simp only [japaneseBracket, Real.sqrt_eq_rpow]
    fun_prop
  exact Complex.hasTemperateGrowth_ofReal.comp hr

private theorem memLp_bracket_schwartz (φ : 𝓢(Space, ℂ)) :
    MemLp (fun ξ ↦ lam ξ * ‖φ ξ‖) 2 volume := by
  have hm := ((SchwartzMap.smulLeftCLM ℂ (fun ξ : Space ↦ (lam ξ : ℂ)) φ).memLp
    2 (by norm_num) volume).norm
  simpa only [SchwartzMap.smulLeftCLM_apply_apply temperateGrowth_cutoff_bracket,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (japaneseBracket_pos _).le]
    using hm

private theorem inverse_fourier_cutoff_test (χ φ : 𝓢(Space, ℂ)) (η : Space) :
    (𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ φ)) η =
      ∫ z, 𝓕 (χ : Space → ℂ) z * (𝓕⁻ φ : 𝓢(Space, ℂ)) (η + z) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    show (↑(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ φ) : Space → ℂ) =
      (fun x ↦ χ x * φ x) from
        funext (SchwartzMap.pairing_apply_apply (ContinuousLinearMap.mul ℂ ℂ) χ φ),
    fourier_schwartz_mul_eq_complexConvolution, complexConvolution]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change 𝓕 (χ : Space → ℂ) z * 𝓕 (φ : Space → ℂ) (-η - z) =
      𝓕 (χ : Space → ℂ) z * (𝓕⁻ φ : 𝓢(Space, ℂ)) (η + z)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_add_rev, sub_eq_add_neg,
      add_comm (-η) (-z)]

/-- The Fourier convolution pairs with a Schwartz test exactly as the input
pairs with the physically cut test. Both integrals are absolutely integrable
under the spatial negative-order square-integrability assumption. -/
theorem joinOuterCutoff_weak_fourier_product (χ φ : 𝓢(Space, ℂ))
    {v : Space → ℂ} (hv : Measurable v)
    (hn : MemLp (fun ξ ↦ (lam ξ)⁻¹ • v ξ) 2 volume) :
    let k := 𝓕 (χ : Space → ℂ)
    let ψ := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ φ
    Integrable (fun ξ ↦ complexConvolution k v ξ * (𝓕⁻ φ : 𝓢(Space, ℂ)) ξ) ∧
      Integrable (fun η ↦ v η * (𝓕⁻ ψ : 𝓢(Space, ℂ)) η) ∧
      (∫ ξ, complexConvolution k v ξ * (𝓕⁻ φ : 𝓢(Space, ℂ)) ξ) =
        ∫ η, v η * (𝓕⁻ ψ : 𝓢(Space, ℂ)) η := by
  intro k ψ
  let b := (𝓕⁻ φ : 𝓢(Space, ℂ))
  let K (ξ η : Space) := (k (ξ - η) * v η) * b ξ
  have hk : Measurable k := by
    unfold k
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).continuous.measurable
  have hK : Measurable (Function.uncurry K) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).mul (hv.comp measurable_snd)).mul
      (b.continuous.measurable.comp measurable_fst)
  let k₀ (z : Space) : ℂ := (‖k z‖ : ℂ)
  let v₀ (η : Space) : ℂ := (‖v η‖ : ℂ)
  have hv₀ : Measurable v₀ := Complex.continuous_ofReal.measurable.comp hv.norm
  have hck₀ : Measurable k₀ := Complex.continuous_ofReal.measurable.comp hk.norm
  have hnormk (z : Space) : ‖k₀ z‖ = ‖k z‖ := by
    exact Complex.norm_real _ |>.trans (Real.norm_of_nonneg (norm_nonneg _))
  have hnormv (z : Space) : ‖v₀ z‖ = ‖v z‖ := by
    exact Complex.norm_real _ |>.trans (Real.norm_of_nonneg (norm_nonneg _))
  have hn₀ : MemLp (fun η ↦ lam η ^ (-1 : ℤ) • v₀ η) 2 volume := by
    refine hn.mono ?_ (.of_forall fun η ↦ ?_)
    · exact ((lipschitzWith_japaneseBracket.continuous.measurable.pow_const _).smul
        hv₀).aestronglyMeasurable
    · simp only [zpow_neg_one, norm_smul, hnormv, le_refl]
  obtain ⟨hi, hconv, _⟩ := terminal_young_memLp_and_lpNorm_le
    hck₀
    (show Integrable (fun η ↦ lam η ^ 3 * ‖k₀ η‖) by
      simpa only [hnormk] using integrable_joinOuterCutoff_moment χ)
    (j := -1) (by simp) hn₀
  have hnorm (ξ : Space) :
      (∫ η, ‖K ξ η‖) =
        ‖(lam ξ)⁻¹ • complexConvolution k₀ v₀ ξ‖ * (lam ξ * ‖b ξ‖) := by
    have heq : complexConvolution k₀ v₀ ξ =
        ((∫ η, ‖k (ξ - η)‖ * ‖v η‖ : ℝ) : ℂ) := by
      rw [complexConvolution_eq, convolution_mul_swap, ← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun η ↦ (Complex.ofReal_mul _ _).symm)
    simp only [K, norm_mul, integral_mul_const, norm_smul, heq, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos ξ).le),
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    field_simp [(japaneseBracket_pos ξ).ne']
  have hinner : ∀ᵐ ξ : Space, Integrable (K ξ) := by
    filter_upwards [hi] with ξ hξ
    have hs := (volume.measurePreserving_sub_left ξ).integrable_comp_of_integrable hξ
    have hreal : Integrable (fun η ↦ ‖k (ξ - η)‖ * ‖v η‖) := by
      simpa only [Function.comp_def, sub_sub_cancel, norm_mul, hnormk, hnormv] using hs.norm
    refine (hreal.mul_const ‖b ξ‖).mono' (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact .of_forall fun η ↦ by
      simp only [K, norm_mul, le_refl]
  have hprod : Integrable (Function.uncurry K) ((volume : Measure Space).prod volume) := by
    refine (integrable_prod_iff hK.aestronglyMeasurable).2 ⟨hinner, ?_⟩
    change Integrable (fun ξ ↦ ∫ η, ‖K ξ η‖)
    simp_rw [hnorm]
    exact (by simpa only [zpow_neg_one] using hconv.norm :
      MemLp (fun ξ ↦ ‖(lam ξ)⁻¹ • complexConvolution k₀ v₀ ξ‖) 2 volume).integrable_mul
        (memLp_bracket_schwartz b)
  have hleft (ξ : Space) : (∫ η, K ξ η) = complexConvolution k v ξ * b ξ := by
    rw [complexConvolution_eq, convolution_mul_swap]
    exact integral_mul_const _ _
  have hright (η : Space) : (∫ ξ, K ξ η) = v η * (𝓕⁻ ψ : 𝓢(Space, ℂ)) η := by
    rw [inverse_fourier_cutoff_test, ← integral_const_mul]
    rw [← integral_add_right_eq_self (fun ξ ↦ K ξ η) η]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      change k (z + η - η) * v η * b (z + η) = v η * (k z * b (η + z))
      rw [add_sub_cancel_right, add_comm z η]
      ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Function.uncurry_apply_pair, hleft] using hprod.integral_prod_left
  · simpa only [Function.uncurry_apply_pair, hright] using hprod.integral_prod_right
  · simpa only [hleft, hright] using integral_integral_swap hprod

private theorem physicalHnegOneSlice_apply_bilinear {v : Space → ℂ}
    (hn : MemLp (fun ξ ↦ (lam ξ)⁻¹ • v ξ) 2 volume) (φ : 𝓢(Space, ℂ)) :
    physicalHnegOneSlice (hn.toLp _) φ = ∫ ξ, v ξ * (𝓕⁻ φ : 𝓢(Space, ℂ)) ξ := by
  rw [physicalHnegOneSlice, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hn.coeFn_toLp] with ξ hξ
  rw [SchwartzMap.smulLeftCLM_apply_apply temperateGrowth_cutoff_bracket, hξ]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
  have hne : (lam ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (japaneseBracket_pos ξ).ne'
  field_simp

/-- On negative-order spatial data, the inverse transform of the cutoff
convolution is the physical product in the sense of tempered distributions. -/
theorem physicalHnegOneSlice_joinOuterCutoff (χ : 𝓢(Space, ℂ))
    {v : Space → ℂ} (hv : Measurable v)
    (hn : MemLp (fun ξ ↦ (lam ξ)⁻¹ • v ξ) 2 volume) :
    let u := complexConvolution (𝓕 (χ : Space → ℂ)) v
    ∃ hu : MemLp (fun ξ ↦ (lam ξ)⁻¹ • u ξ) 2 volume,
      ∀ φ : 𝓢(Space, ℂ), physicalHnegOneSlice (hu.toLp _) φ =
        physicalHnegOneSlice (hn.toLp _)
          (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ φ) := by
  intro u
  have hc : Measurable (𝓕 (χ : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).continuous.measurable
  obtain ⟨_, hu, _⟩ := terminal_young_memLp_and_lpNorm_le hc (integrable_joinOuterCutoff_moment χ)
    (j := -1) (by simp) (by simpa only [zpow_neg_one] using hn)
  have hu' : MemLp (fun ξ ↦ (lam ξ)⁻¹ • u ξ) 2 volume := by
    simpa only [zpow_neg_one] using hu
  refine ⟨hu', fun φ ↦ ?_⟩
  rw [physicalHnegOneSlice_apply_bilinear, physicalHnegOneSlice_apply_bilinear]
  exact (joinOuterCutoff_weak_fourier_product χ φ hv hn).2.2

/-- On almost every time slice of the joined error, the negative-order
inverse transform of the outer convolution acts by multiplication by the
physical cutoff on arbitrary Schwartz tests. -/
theorem joinOuterCutoff_ae_physical_product {μ : Measure ℝ} [SFinite μ]
    {H f : ℝ → ℝ} (hH : Measurable H) (hf : Measurable f)
    (hscale : ∀ᵐ a ∂μ, 0 < H a ∧ H a < 1)
    (χ : 𝓢(Space, ℂ)) {F : ST → ℂ} (hF : Measurable F)
    (hin : MemLp (joinedErrorProfile H f F) 2 (μ.prod volume)) :
    ∀ᵐ a ∂μ,
      ∃ (hpre : MemLp (fun ξ ↦ (lam ξ)⁻¹ • F (a, ξ)) 2 volume)
        (hpost : MemLp (fun ξ ↦ (lam ξ)⁻¹ • joinOuterCutoff χ F (a, ξ)) 2 volume),
        ∀ φ : 𝓢(Space, ℂ), physicalHnegOneSlice (hpost.toLp _) φ =
          physicalHnegOneSlice (hpre.toLp _)
            (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ φ) := by
  let Q (p : ST) := (lam p.2)⁻¹ * d4 (H p.1) (lam p.2)
  let W (a : ℝ) := sourceTimeWeight H a * Real.exp (f a)
  have hlam : Measurable (lam : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hl : Measurable (fun p : ST ↦ lam p.2) := hlam.comp measurable_snd
  have hQ : Measurable Q :=
    hl.inv.mul (measurable_const.add
      ((((hH.comp measurable_fst).pow_const (5 : ℕ)).mul hl).pow_const (4 : ℕ)))
  have hQF : Measurable (fun p : ST ↦ Q p • F p) := hQ.smul hF
  have hW : Measurable W :=
    (hH.inv.log.pow_const (1 / 4 : ℝ)).mul (Real.measurable_exp.comp hf)
  have hWpos : ∀ᵐ a ∂μ, 0 < W a := hscale.mono fun a ha ↦
    mul_pos (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ ha.1).2 ha.2)) _)
      (Real.exp_pos _)
  have hprofile : (fun p : ST ↦ W p.1 • (Q p • F p)) = joinedErrorProfile H f F := by
    funext p
    simp only [W, Q, joinedErrorProfile, smul_smul, mul_assoc]
  have hweighted : MemLp (fun p : ST ↦ W p.1 • (Q p • F p)) 2 (μ.prod volume) := by
    rwa [hprofile]
  filter_upwards [((memLp_two_prod_smul_iff_slice hQF hW hWpos).1 hweighted).1] with a ha
  have hFa : Measurable (fun ξ ↦ F (a, ξ)) := hF.comp (measurable_const.prodMk measurable_id)
  have hpre : MemLp (fun ξ ↦ (lam ξ)⁻¹ • F (a, ξ)) 2 volume := by
    refine ha.mono (hlam.inv.smul hFa).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos ξ).le),
      Real.norm_of_nonneg (show 0 ≤ Q (a, ξ) from (cutoff_weight_pos (H a) ξ).le)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [show Q (a, ξ) = (lam ξ)⁻¹ * d4 (H a) (lam ξ) from rfl,
      inv_mul_d4_eq (japaneseBracket_pos ξ).ne', zpow_neg_one]
    exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (zpow_nonneg (japaneseBracket_pos ξ).le _))
  obtain ⟨hpost, hprod⟩ := physicalHnegOneSlice_joinOuterCutoff χ hFa hpre
  exact ⟨hpre, hpost, hprod⟩

/-- A Hermitian negative-order profile gives real distributional values on
real Schwartz tests. This also applies to the profile after a real cutoff. -/
theorem physicalHnegOneSlice_im_eq_zero_of_hermitian {v : Space → ℂ}
    (hn : MemLp (fun ξ ↦ (lam ξ)⁻¹ • v ξ) 2 volume) (hv : hermitian_ae v)
    (φ : 𝓢(Space, ℂ)) (hφ : ∀ x, (φ x).im = 0) :
    (physicalHnegOneSlice (hn.toLp _) φ).im = 0 := by
  let b := (𝓕⁻ φ : 𝓢(Space, ℂ))
  have hfourier : hermitian_ae (𝓕 (φ : Space → ℂ)) := by
    rw [show (φ : Space → ℂ) = fun x ↦ ((φ x).re : ℂ) from
      funext fun x ↦ Complex.ext rfl (hφ x)]
    exact hermitian_ae_fourier_ofReal (fun x ↦ (φ x).re)
  have hb : hermitian_ae b := by
    filter_upwards [hfourier] with ξ hξ
    change (𝓕⁻ φ : 𝓢(Space, ℂ)) (-ξ) = conj ((𝓕⁻ φ : 𝓢(Space, ℂ)) ξ)
    simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg, hξ,
      RCLike.conj_conj]
  rw [physicalHnegOneSlice_apply_bilinear]
  apply Complex.conj_eq_iff_im.mp
  rw [← integral_conj]
  calc
    (∫ ξ, conj (v ξ * b ξ)) = ∫ ξ, v (-ξ) * b (-ξ) := by
      apply integral_congr_ae
      filter_upwards [hv, hb] with ξ hξ hβ
      rw [hξ, hβ, map_mul]
    _ = _ := (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving.integral_comp
      measurableEmbedding_neg (fun ξ ↦ v ξ * b ξ)

end NLW
