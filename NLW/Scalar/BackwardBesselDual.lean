module

public import NLW.Scalar.BackwardBesselMap
public import NLW.Scalar.BackwardBesselProduct

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical realization of Bessel-coordinate multiplication

For a Schwartz coefficient in frequency, the weighted convolution acts on
physical tempered distributions by multiplication by its inverse Fourier transform.
-/

public section

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform SchwartzMap Convolution

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem bessel_symbol_eq (s : ℤ) (ξ : Space) :
    (1 + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) = japaneseBracket ξ ^ s := by
  rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private theorem bessel_symbol_temperate (s : ℤ) :
    (fun ξ : Space ↦ (↑(japaneseBracket ξ ^ s) : ℂ)).HasTemperateGrowth := by
  simp only [← bessel_symbol_eq]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space ((s : ℝ) / 2))

private noncomputable def besselWeight (s : ℤ) : 𝓢(Space, ℂ) →L[ℂ] 𝓢(Space, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (↑(japaneseBracket ξ ^ s) : ℂ))

private theorem besselWeight_apply (s : ℤ) (v : 𝓢(Space, ℂ)) (ξ : Space) :
    besselWeight s v ξ = (↑(japaneseBracket ξ ^ s) : ℂ) * v ξ :=
  SchwartzMap.smulLeftCLM_apply_apply (bessel_symbol_temperate s) v ξ

private theorem besselWeight_cancel (s : ℤ) (v : 𝓢(Space, ℂ)) :
    besselWeight s (besselWeight (-s) v) = v := by
  ext ξ
  rw [besselWeight_apply, besselWeight_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← zpow_add₀ (japaneseBracket_pos ξ).ne', add_neg_cancel, zpow_zero,
    Complex.ofReal_one, one_mul]

/-- Every Schwartz Fourier coefficient has all integer-order absolute Bessel moments. -/
theorem integrable_backwardBesselMoment_schwartz (s : ℤ) (a : 𝓢(Space, ℂ)) :
    Integrable (fun ξ ↦ japaneseBracket ξ ^ s.natAbs * ‖a ξ‖) := by
  convert ((besselWeight (s.natAbs : ℤ) a).integrable (μ := (volume : Measure Space))).norm using 1
  funext ξ
  rw [besselWeight_apply, norm_mul, Complex.norm_real, zpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)]

private theorem backwardBesselReconstruct_eq (s : ℝ) (u : L²) :
    backwardBesselReconstruct s u =
      TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (u : 𝓢'(Space, ℂ))) := by
  symm
  apply (TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).2
  rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]

private theorem reconstruct_weighted_schwartz (s : ℤ) (v : 𝓢(Space, ℂ)) :
    backwardBesselReconstruct (s : ℝ) (besselWeight s v : L²) =
      ((𝓕⁻ v : 𝓢(Space, ℂ)) : 𝓢'(Space, ℂ)) := by
  rw [backwardBesselReconstruct_eq, TemperedDistribution.besselPotential,
    TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    ← Int.cast_neg, Lp.toTemperedDistribution_toLp_eq]
  simp_rw [bessel_symbol_eq]
  rw [show TemperedDistribution.smulLeftCLM ℂ
      (fun ξ : Space ↦ (↑(japaneseBracket ξ ^ (-s)) : ℂ))
      ((besselWeight s v : 𝓢(Space, ℂ)) : 𝓢'(Space, ℂ)) = (v : 𝓢'(Space, ℂ)) by
    ext φ
    simp only [TemperedDistribution.smulLeftCLM_apply_apply,
      SchwartzMap.toTemperedDistributionCLM_apply_apply]
    apply integral_congr_ae
    exact .of_forall fun ξ ↦ by
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply (bessel_symbol_temperate (-s)),
        besselWeight_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos ξ).ne',
        neg_add_cancel, zpow_zero, Complex.ofReal_one, one_mul],
    TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq]

private noncomputable def schwartzConvolution (a v : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) a v

private theorem schwartzConvolution_apply (a v : 𝓢(Space, ℂ)) (ξ : Space) :
    schwartzConvolution a v ξ = backwardCoefficientFourier volume a v ξ := by
  rw [schwartzConvolution, SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  rfl

private theorem fourierInv_schwartzConvolution_apply (a v : 𝓢(Space, ℂ)) (x : Space) :
    𝓕⁻ (schwartzConvolution a v) x = 𝓕⁻ a x * 𝓕⁻ v x := by
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe, schwartzConvolution, SchwartzMap.fourier_convolution,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']

private theorem product_weighted_schwartz (s : ℤ) (a v : 𝓢(Space, ℂ))
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun ξ ↦ japaneseBracket ξ ^ s.natAbs * ‖a ξ‖)) :
    backwardBesselProduct s a ha hm (besselWeight s v : L²) =
      (besselWeight s (schwartzConvolution a v) : L²) := by
  apply Lp.ext
  refine (coeFn_backwardBesselProduct_apply s a ha hm _).trans ?_
  have hinput : (⇑((besselWeight s v : 𝓢(Space, ℂ)) : L²)) =ᵐ[volume]
      fun ξ ↦ (↑(japaneseBracket ξ ^ s) : ℂ) * v ξ :=
    ((besselWeight s v).coeFn_toLp (p := 2) (by norm_num) volume).trans
      (.of_forall (besselWeight_apply s v))
  rw [backwardBesselProductFourier_congr s a hinput]
  filter_upwards [(besselWeight s (schwartzConvolution a v)).coeFn_toLp
    (p := 2) (by norm_num) volume] with ξ hξ
  rw [hξ, backwardBesselProductFourier_weighted, besselWeight_apply, schwartzConvolution_apply]

private theorem continuous_backwardBesselReconstruct (s : ℝ) :
    Continuous (backwardBesselReconstruct s) := by
  simp only [funext (backwardBesselReconstruct_eq s)]
  exact (TemperedDistribution.besselPotential Space ℂ (-s)).continuous.comp
    ((fourierInvCLM ℂ 𝓢'(Space, ℂ)).continuous.comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2).continuous)

/-- The coordinate convolution with a Schwartz coefficient reconstructs as
multiplication by its inverse Fourier transform. -/
theorem backwardBesselReconstruct_product (s : ℤ) (a : 𝓢(Space, ℂ))
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun ξ ↦ japaneseBracket ξ ^ s.natAbs * ‖a ξ‖)) (u : L²) :
    backwardBesselReconstruct (s : ℝ) (backwardBesselProduct s a ha hm u) =
      TemperedDistribution.smulLeftCLM ℂ (⇑(𝓕⁻ a : 𝓢(Space, ℂ)))
        (backwardBesselReconstruct (s : ℝ) u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2)
    (μ := (volume : Measure Space)) (by norm_num)
  refine hd.induction_on u (isClosed_eq
    ((continuous_backwardBesselReconstruct (s : ℝ)).comp (backwardBesselProduct s a ha hm).continuous)
    ((TemperedDistribution.smulLeftCLM ℂ (⇑(𝓕⁻ a : 𝓢(Space, ℂ)))).continuous.comp
      (continuous_backwardBesselReconstruct (s : ℝ)))) ?_
  intro φ
  change backwardBesselReconstruct (s : ℝ) (backwardBesselProduct s a ha hm (φ : L²)) =
    TemperedDistribution.smulLeftCLM ℂ (⇑(𝓕⁻ a : 𝓢(Space, ℂ)))
      (backwardBesselReconstruct (s : ℝ) (φ : L²))
  rw [← besselWeight_cancel s φ]
  rw [product_weighted_schwartz, reconstruct_weighted_schwartz, reconstruct_weighted_schwartz]
  ext test
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (𝓕⁻ a : 𝓢(Space, ℂ)).hasTemperateGrowth,
      fourierInv_schwartzConvolution_apply]
    simp only [smul_eq_mul]
    ring

/-- On Schwartz tests the reconstructed convolution is paired by multiplying the test by
the inverse Fourier coefficient. -/
theorem backwardBesselReconstruct_product_apply (s : ℤ) (a : 𝓢(Space, ℂ))
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun ξ ↦ japaneseBracket ξ ^ s.natAbs * ‖a ξ‖))
    (u : L²) (test : 𝓢(Space, ℂ)) :
    backwardBesselReconstruct (s : ℝ) (backwardBesselProduct s a ha hm u) test =
      backwardBesselReconstruct (s : ℝ) u
        (SchwartzMap.smulLeftCLM ℂ (⇑(𝓕⁻ a : 𝓢(Space, ℂ))) test) := by
  rw [backwardBesselReconstruct_product, TemperedDistribution.smulLeftCLM_apply_apply]

/-- Lowering commutes with the coefficient convolution whenever the coefficient has
the required absolute moments at both orders. -/
theorem backwardBesselLower_product (s : ℤ) (n : ℕ) (a : Space → ℂ)
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun ξ ↦ japaneseBracket ξ ^ s.natAbs * ‖a ξ‖))
    (hm' : Integrable (fun ξ ↦ japaneseBracket ξ ^ (s - (n : ℤ)).natAbs * ‖a ξ‖))
    (u : L²) :
    backwardBesselLower n (backwardBesselProduct s a ha hm u) =
      backwardBesselProduct (s - (n : ℤ)) a ha hm' (backwardBesselLower n u) := by
  apply Lp.ext
  have h := backwardBesselLower_ae n u
  filter_upwards [backwardBesselLower_ae n (backwardBesselProduct s a ha hm u),
    coeFn_backwardBesselProduct_apply s a ha hm u,
    coeFn_backwardBesselProduct_apply (s - (n : ℤ)) a ha hm' (backwardBesselLower n u)]
    with ξ hleft hprod hright
  rw [hleft, hprod, hright, backwardBesselProductFourier_congr _ _ h]
  simp only [backwardBesselProductFourier, Complex.real_smul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun η ↦ by
    dsimp only [backwardBesselProductIntegrand]
    have hratio :
        japaneseBracket ξ ^ (-(n : ℤ)) * (japaneseBracket ξ ^ s / japaneseBracket (ξ - η) ^ s) =
          (japaneseBracket ξ ^ (s - (n : ℤ)) / japaneseBracket (ξ - η) ^ (s - (n : ℤ))) *
            japaneseBracket (ξ - η) ^ (-(n : ℤ)) := by
      rw [sub_eq_add_neg s (n : ℤ), zpow_add₀ (japaneseBracket_pos ξ).ne',
        zpow_add₀ (japaneseBracket_pos (ξ - η)).ne', div_mul_eq_mul_div₀,
        mul_div_mul_right _ _ (zpow_pos (japaneseBracket_pos (ξ - η)) (-(n : ℤ))).ne']
      simp only [div_eq_mul_inv]
      ring
    calc
      _ = (↑(japaneseBracket ξ ^ (-(n : ℤ)) *
          (japaneseBracket ξ ^ s / japaneseBracket (ξ - η) ^ s)) : ℂ) *
            (a η * u (ξ - η)) := by rw [Complex.ofReal_mul]; ring
      _ = _ := by rw [hratio, Complex.ofReal_mul]; ring

/-- Lowering the Sobolev order commutes with Schwartz coefficient multiplication. -/
theorem backwardBesselLower_product_schwartz (s : ℤ) (n : ℕ) (a : 𝓢(Space, ℂ))
    (ha : AEStronglyMeasurable a volume)
    (hm : Integrable (fun ξ ↦ japaneseBracket ξ ^ s.natAbs * ‖a ξ‖))
    (hm' : Integrable (fun ξ ↦ japaneseBracket ξ ^ (s - (n : ℤ)).natAbs * ‖a ξ‖))
    (u : L²) :
    backwardBesselLower n (backwardBesselProduct s a ha hm u) =
      backwardBesselProduct (s - (n : ℤ)) a ha hm' (backwardBesselLower n u) := by
  exact backwardBesselLower_product s n a ha hm hm' u

end NLW
