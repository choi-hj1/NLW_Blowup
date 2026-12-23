module

public import NLW.Scalar.AbsoluteConvolution
public import Mathlib.Analysis.Fourier.LpSpace

import NLW.Scalar.YoungTwo
import NLW.Angular.CommutatorLimit
import NLW.Angular.DyadicFarBlock
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum

/-! # Frozen spatial multiplication on L²

The inverse Fourier integral of an integrable amplitude defines a bounded
spatial multiplier. In frequency this operator is convolution with the amplitude,
using Mathlib's Fourier normalization.
-/

public section

noncomputable section

namespace NLW

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem complexConvolution_two {q g : Space → ℂ}
    (hq : Integrable q) (hg : MemLp g 2 volume) :
    (∀ᵐ ξ : Space, Integrable (fun ζ ↦ q ζ * g (ξ - ζ))) ∧
      MemLp (complexConvolution q g) 2 volume ∧
      lpNorm (complexConvolution q g) 2 volume ≤ (∫ ζ, ‖q ζ‖) * lpNorm g 2 volume := by
  let q' := hq.aestronglyMeasurable.mk q
  let g' := hg.aestronglyMeasurable.mk g
  have hqq : q =ᵐ[volume] q' := hq.aestronglyMeasurable.ae_eq_mk
  have hgg : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  obtain ⟨hi, hmem, hnorm⟩ := young_convolution_two ((hq.congr hqq).norm)
    (hg.ae_eq hgg).norm hq.aestronglyMeasurable.stronglyMeasurable_mk.measurable.norm
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.norm (fun _ ↦ norm_nonneg _)
  have heq (ξ : Space) :
      (fun ζ ↦ ‖q ζ * g (ξ - ζ)‖) =ᵐ[volume] fun ζ ↦ ‖q' ζ‖ * ‖g' (ξ - ζ)‖ := by
    have hshift := (volume.measurePreserving_sub_left ξ).quasiMeasurePreserving.ae_eq_comp hgg
    filter_upwards [hqq, hshift] with ζ hζ hξ
    change g (ξ - ζ) = g' (ξ - ζ) at hξ
    rw [hζ, hξ, norm_mul]
  have hle (ξ : Space) : ‖complexConvolution q g ξ‖ ≤ ∫ ζ, ‖q' ζ‖ * ‖g' (ξ - ζ)‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (heq ξ))
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi] with ξ hξ
    have hs := hg.aestronglyMeasurable.comp_measurePreserving
      (volume.measurePreserving_sub_left ξ)
    exact integrable_norm_iff (hq.aestronglyMeasurable.mul hs) |>.mp (hξ.congr (heq ξ).symm)
  · rw [complexConvolution_eq]
    refine hmem.of_le (hq.aestronglyMeasurable.convolution _ hg.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun ξ ↦ (hle ξ).trans (le_abs_self _)
  · have hqnorm := integral_congr_ae (hqq.fun_comp norm)
    have hgnorm : lpNorm (fun ξ ↦ ‖g' ξ‖) 2 volume = lpNorm g 2 volume :=
      (congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) (hgg.fun_comp norm).symm)).trans
        (lpNorm_norm hg.aestronglyMeasurable 2)
    exact (lpNorm_mono_real hmem hle).trans (hnorm.trans_eq
      (congrArg₂ (· * ·) hqnorm.symm hgnorm))

/-- The convolution of an L¹ amplitude with an L² profile is absolutely integrable
in the convolution variable at almost every output frequency. -/
theorem ae_integrable_complexConvolution_two {q g : Space → ℂ}
    (hq : Integrable q) (hg : MemLp g 2 volume) :
    ∀ᵐ ξ : Space, Integrable (fun ζ ↦ q ζ * g (ξ - ζ)) :=
  (complexConvolution_two hq hg).1

/-- Convolution by an L¹ amplitude preserves L². -/
theorem memLp_complexConvolution_two {q g : Space → ℂ}
    (hq : Integrable q) (hg : MemLp g 2 volume) :
    MemLp (complexConvolution q g) 2 volume :=
  (complexConvolution_two hq hg).2.1

/-- Young's inequality bounds the L² norm of a convolution by the L¹ kernel norm
times the L² input norm. -/
theorem lpNorm_complexConvolution_two_le {q g : Space → ℂ}
    (hq : Integrable q) (hg : MemLp g 2 volume) :
    lpNorm (complexConvolution q g) 2 volume ≤ (∫ ζ, ‖q ζ‖) * lpNorm g 2 volume :=
  (complexConvolution_two hq hg).2.2

private theorem continuous_fourierInv_amplitude {q : Space → ℂ} (hq : Integrable q) :
    Continuous (𝓕⁻ q) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hq.comp_neg

private theorem norm_fourierInv_amplitude_le (q : Space → ℂ) (x : Space) :
    ‖𝓕⁻ q x‖ ≤ ∫ ζ, ‖q ζ‖ := by
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm q (-x)

/-- The spatial operator given by multiplication by the inverse Fourier integral
of an integrable amplitude. -/
def windowMultiplier (q : Space → ℂ) (hq : Integrable q) : L² →L[ℂ] L² :=
  mulCoefficientL2CLM (𝓕⁻ q) (continuous_fourierInv_amplitude hq).measurable
    (norm_fourierInv_amplitude_le q)

/-- The frozen multiplier is represented almost everywhere by its spatial product. -/
theorem coeFn_windowMultiplier (q : Space → ℂ) (hq : Integrable q) (u : L²) :
    ⇑(windowMultiplier q hq u) =ᵐ[volume] fun x ↦ 𝓕⁻ q x * u x := by
  unfold windowMultiplier
  exact coeFn_mulCoefficientL2 _ _ _ _

/-- The L¹ norm of the amplitude bounds the spatial multiplier's operator norm. -/
theorem norm_windowMultiplier_le (q : Space → ℂ) (hq : Integrable q) :
    ‖windowMultiplier q hq‖ ≤ ∫ ζ, ‖q ζ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _)
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_windowMultiplier q hq u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_fourierInv_amplitude_le q x) (norm_nonneg _)

private def windowConvolution (q : Space → ℂ) (hq : Integrable q) (g : L²) : L² :=
  (memLp_complexConvolution_two hq (Lp.memLp g)).toLp (complexConvolution q g)

private theorem coeFn_windowConvolution (q : Space → ℂ) (hq : Integrable q) (g : L²) :
    ⇑(windowConvolution q hq g) =ᵐ[volume] complexConvolution q g :=
  (memLp_complexConvolution_two hq (Lp.memLp g)).coeFn_toLp

private theorem norm_windowConvolution_le (q : Space → ℂ) (hq : Integrable q) (g : L²) :
    ‖windowConvolution q hq g‖ ≤ (∫ ζ, ‖q ζ‖) * ‖g‖ := by
  unfold windowConvolution
  rw [Lp.norm_toLp, Lp.norm_def]
  exact lpNorm_complexConvolution_two_le hq (Lp.memLp g)

private theorem continuous_windowConvolution (q : Space → ℂ) (hq : Integrable q) :
    Continuous (windowConvolution q hq) := by
  apply LipschitzWith.continuous (K := Real.toNNReal (∫ ζ, ‖q ζ‖))
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro g k
  have hsub : windowConvolution q hq (g - k) =
      windowConvolution q hq g - windowConvolution q hq k := by
    apply Lp.ext
    filter_upwards [coeFn_windowConvolution q hq (g - k), coeFn_windowConvolution q hq g,
      coeFn_windowConvolution q hq k, Lp.coeFn_sub (windowConvolution q hq g)
        (windowConvolution q hq k), ae_integrable_complexConvolution_two hq (Lp.memLp g),
      ae_integrable_complexConvolution_two hq (Lp.memLp k)] with ξ h₁ h₂ h₃ h₄ hg hk
    rw [h₁, h₄, Pi.sub_apply, h₂, h₃]
    unfold complexConvolution
    rw [← integral_sub hg hk]
    apply integral_congr_ae
    have hs := (volume.measurePreserving_sub_left ξ).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_sub g k)
    filter_upwards [hs] with ζ hz
    change (g - k) (ξ - ζ) = g (ξ - ζ) - k (ξ - ζ) at hz
    rw [hz, mul_sub]
  rw [dist_eq_norm, dist_eq_norm, ← hsub, Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact norm_windowConvolution_le q hq (g - k)

private theorem fourierInv_windowConvolution (q : Space → ℂ) (hq : Integrable q) (g : L²) :
    𝓕⁻ (windowConvolution q hq g) = windowMultiplier q hq (𝓕⁻ g) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := Space) (p := 2) (F := ℂ)
    ENNReal.ofNat_ne_top).induction_on g
    (isClosed_eq (continuous_fourierInv.comp (continuous_windowConvolution q hq))
      ((windowMultiplier q hq).continuous.comp continuous_fourierInv)) ?_
  intro f
  change 𝓕⁻ (windowConvolution q hq (f.toLp 2)) = windowMultiplier q hq (𝓕⁻ (f.toLp 2))
  have hf : Integrable (f.toLp 2 : Space → ℂ) :=
    f.integrable.congr (f.coeFn_toLp two_ne_zero volume).symm
  have hc := coeFn_windowConvolution q hq (f.toLp 2)
  have hi := (integrable_complexConvolution hq hf).congr hc.symm
  apply Lp.ext
  filter_upwards [coe_fourierInv_eq_fourierInv_integral_ae _ hi,
    coeFn_windowMultiplier q hq (𝓕⁻ (f.toLp 2)),
    coe_fourierInv_eq_fourierInv_integral_ae (f.toLp 2) hf] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  calc
    _ = 𝓕⁻ (complexConvolution q (f.toLp 2 : L²)) x :=
      (Real.fourierInv_eq_fourier_neg _ x).trans
        ((Real.fourier_congr_ae hc (-x)).trans (Real.fourierInv_eq_fourier_neg _ x).symm)
    _ = _ := fourierInv_complexConvolution hq hf x

/-- On every L² input, the Fourier transform of frozen spatial multiplication
is represented almost everywhere by convolution with the amplitude. -/
theorem coeFn_fourier_windowMultiplier (q : Space → ℂ) (hq : Integrable q) (u : L²) :
    ⇑(𝓕 (windowMultiplier q hq u) : L²) =ᵐ[volume] complexConvolution q (𝓕 u : L²) := by
  have h := congrArg (fun v : L² ↦ 𝓕 v) (fourierInv_windowConvolution q hq (𝓕 u))
  rw [fourierInv_fourier_eq, fourier_fourierInv_eq] at h
  rw [← h]
  exact coeFn_windowConvolution q hq (𝓕 u)

/-- The Fourier-side pairing of the frozen multiplier against any L² test is integrable. -/
theorem integrable_windowMultiplier_pairing (q : Space → ℂ) (hq : Integrable q) (u v : L²) :
    Integrable (fun ξ ↦ ⟪complexConvolution q (𝓕 u : L²) ξ, (𝓕 v : L²) ξ⟫_ℂ) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (𝓕 (windowMultiplier q hq u)) (𝓕 v)).congr
  filter_upwards [coeFn_fourier_windowMultiplier q hq u] with ξ hξ
  rw [hξ]

/-- Plancherel identifies the spatial frozen multiplier pairing with the integral
of the frequency convolution paired against the Fourier transform of the test. -/
theorem inner_windowMultiplier (q : Space → ℂ) (hq : Integrable q) (u v : L²) :
    ⟪windowMultiplier q hq u, v⟫_ℂ =
      ∫ ξ, ⟪complexConvolution q (𝓕 u : L²) ξ, (𝓕 v : L²) ξ⟫_ℂ := by
  rw [← Lp.inner_fourier_eq (windowMultiplier q hq u) v, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_fourier_windowMultiplier q hq u] with ξ hξ
  rw [hξ]

/-- The convolution pairing kernel is jointly integrable in output frequency and shift. -/
theorem integrable_windowMultiplier_pairing_kernel (q : Space → ℂ) (hq : Integrable q)
    (u v : L²) :
    Integrable (fun p : Space × Space ↦
      ⟪q p.2 * (𝓕 u : L²) (p.1 - p.2), (𝓕 v : L²) p.1⟫_ℂ)
      ((volume : Measure Space).prod volume) := by
  let g : L² := 𝓕 u
  let k : L² := 𝓕 v
  change Integrable (fun p : Space × Space ↦ ⟪q p.2 * g (p.1 - p.2), k p.1⟫_ℂ) _
  have hm : AEStronglyMeasurable
      (fun p : Space × Space ↦ ⟪q p.2 * g (p.1 - p.2), k p.1⟫_ℂ)
      ((volume : Measure Space).prod volume) :=
    (hq.aestronglyMeasurable.comp_snd.mul
      ((Lp.stronglyMeasurable g).measurable.comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable).inner
      (Lp.aestronglyMeasurable k).comp_fst
  have hshift (ζ : Space) : MemLp (fun ξ ↦ g (ξ - ζ)) 2 volume :=
    (Lp.memLp g).comp_measurePreserving (by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure Space) (-ζ))
  have hprod (ζ : Space) : Integrable (fun ξ ↦ ‖g (ξ - ζ)‖ * ‖k ξ‖) :=
    memLp_one_iff_integrable.mp ((hshift ζ).norm.fun_mul (Lp.memLp k).norm)
  have hnorm (ζ ξ : Space) :
      ‖⟪q ζ * g (ξ - ζ), k ξ⟫_ℂ‖ ≤ ‖q ζ‖ * (‖g (ξ - ζ)‖ * ‖k ξ‖) := by
    simpa only [norm_mul, mul_assoc] using norm_inner_le_norm (q ζ * g (ξ - ζ)) (k ξ)
  have hi (ζ : Space) : Integrable (fun ξ ↦ ⟪q ζ * g (ξ - ζ), k ξ⟫_ℂ) :=
    ((hprod ζ).const_mul ‖q ζ‖).mono'
      (((hshift ζ).aestronglyMeasurable.const_mul (q ζ)).inner (Lp.aestronglyMeasurable k))
      (Filter.Eventually.of_forall (hnorm ζ))
  refine (integrable_prod_iff' hm).2 ⟨Filter.Eventually.of_forall hi, ?_⟩
  let C : ℝ := (∫ ξ : Space, ‖g ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
    (∫ ξ : Space, ‖k ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  refine (hq.norm.mul_const C).mono' hm.norm.prod_swap.integral_prod_right' ?_
  refine Filter.Eventually.of_forall fun ζ ↦ ?_
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hg' : MemLp (fun ξ ↦ g (ξ - ζ)) (ENNReal.ofReal 2) volume := htwo.symm ▸ hshift ζ
  have hk' : MemLp (k : Space → ℂ) (ENNReal.ofReal 2) volume := htwo.symm ▸ Lp.memLp k
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hg' hk'
  rw [integral_sub_right_eq_self (fun ξ : Space ↦ ‖g ξ‖ ^ (2 : ℝ)) ζ] at hCS
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc
    _ ≤ ∫ ξ, ‖q ζ‖ * (‖g (ξ - ζ)‖ * ‖k ξ‖) :=
      integral_mono (hi ζ).norm ((hprod ζ).const_mul _) (hnorm ζ)
    _ = ‖q ζ‖ * ∫ ξ, ‖g (ξ - ζ)‖ * ‖k ξ‖ := integral_const_mul _ _
    _ ≤ ‖q ζ‖ * C := mul_le_mul_of_nonneg_left hCS (norm_nonneg _)

/-- The frozen multiplier pairing has an absolutely integrable kernel with the shift
as the outer integration variable. -/
theorem inner_windowMultiplier_eq_integral_shift (q : Space → ℂ) (hq : Integrable q)
    (u v : L²) :
    ⟪windowMultiplier q hq u, v⟫_ℂ =
      ∫ ζ, ∫ ξ, ⟪q ζ * (𝓕 u : L²) (ξ - ζ), (𝓕 v : L²) ξ⟫_ℂ := by
  rw [inner_windowMultiplier q hq u]
  refine Eq.trans (integral_congr_ae ?_)
    (integral_integral_swap (integrable_windowMultiplier_pairing_kernel q hq u v))
  filter_upwards [ae_integrable_complexConvolution_two hq (Lp.memLp (𝓕 u : L²))] with ξ hξ
  unfold complexConvolution
  simpa only [← integral_conj, inner_conj_symm] using
    congrArg (starRingEnd ℂ) (integral_inner (𝕜 := ℂ) hξ ((𝓕 v : L²) ξ)).symm

end NLW
