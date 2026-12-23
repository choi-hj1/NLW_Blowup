module

public import NLW.Statement
public import NLW.Scalar.ShiftWeight
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum

/-! # Spatial Fourier integrability from an order-two weight

In three dimensions, Cauchy–Schwarz removes the weight `⟨ξ⟩²` at the cost of
the square root of the integral of `⟨ξ⟩⁻⁴`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace NLW

/-- The inverse fourth power of the Japanese bracket is integrable on three-dimensional space. -/
theorem integrable_japaneseBracket_neg_four :
    Integrable (fun ξ : Space ↦ japaneseBracket ξ ^ (-4 : ℤ)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Space)) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
  have hξ : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
  change (1 + ‖ξ‖ ^ 2) ^ (-(4 : ℝ) / 2) = japaneseBracket ξ ^ (-(4 : ℤ))
  rw [zpow_neg]
  change _ = (japaneseBracket ξ ^ (4 : ℕ))⁻¹
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, japaneseBracket, Real.sq_sqrt hξ]
  norm_num [Real.rpow_neg hξ, Real.rpow_natCast]

private theorem inv_japaneseBracket_sq_sq (ξ : Space) :
    ((japaneseBracket ξ ^ 2)⁻¹) ^ 2 = japaneseBracket ξ ^ (-4 : ℤ) := by
  rw [inv_pow, ← pow_mul, zpow_neg]
  change (japaneseBracket ξ ^ (2 * 2 : ℕ))⁻¹ = (japaneseBracket ξ ^ (4 : ℕ))⁻¹
  rfl

/-- The inverse square of the Japanese bracket belongs to spatial `L²`. -/
theorem memLp_inv_japaneseBracket_sq :
    MemLp (fun ξ : Space ↦ (japaneseBracket ξ ^ 2)⁻¹) 2 volume := by
  have hcont : Continuous (fun ξ : Space ↦ (japaneseBracket ξ ^ 2)⁻¹) :=
    (lipschitzWith_japaneseBracket.continuous.pow 2).inv₀
      (fun ξ ↦ pow_ne_zero _ (japaneseBracket_pos ξ).ne')
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2
    (integrable_japaneseBracket_neg_four.congr
      (Eventually.of_forall fun ξ ↦ (inv_japaneseBracket_sq_sq ξ).symm))

/-- The spatial Cauchy–Schwarz constant `(∫ ⟨ξ⟩⁻⁴ dξ)^(1/2)`. -/
noncomputable def fourierL1Constant : ℝ :=
  Real.sqrt (∫ ξ : Space, japaneseBracket ξ ^ (-4 : ℤ))

/-- The spatial Cauchy–Schwarz constant is nonnegative. -/
theorem fourierL1Constant_nonneg : 0 ≤ fourierL1Constant :=
  Real.sqrt_nonneg _

private noncomputable def invBracketSqLp : Lp ℝ 2 (volume : Measure Space) :=
  memLp_inv_japaneseBracket_sq.toLp (fun ξ ↦ (japaneseBracket ξ ^ 2)⁻¹)

private theorem norm_invBracketSqLp : ‖invBracketSqLp‖ = fourierL1Constant := by
  rw [invBracketSqLp, Lp.norm_toLp,
    MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
      memLp_inv_japaneseBracket_sq, ENNReal.toReal_ofNat, fourierL1Constant, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  have h : (∫ ξ : Space, ‖(japaneseBracket ξ ^ 2)⁻¹‖ ^ (2 : ℕ)) =
      ∫ ξ : Space, japaneseBracket ξ ^ (-4 : ℤ) := by
    apply integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_japaneseBracket_sq_sq]
  rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun ξ ↦ zpow_nonneg (japaneseBracket_pos ξ).le _) _)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplication by `⟨ξ⟩⁻²` defines a bounded real-linear map from spatial `L²` to `L¹`. -/
noncomputable def fourierL1Unweight :
    Lp E 2 (volume : Measure Space) →L[ℝ] Lp E 1 (volume : Measure Space) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).holderL volume 2 2 1) invBracketSqLp

/-- The multiplier acts by pointwise multiplication by the inverse weight almost everywhere. -/
theorem ae_fourierL1Unweight (F : Lp E 2 (volume : Measure Space)) :
    fourierL1Unweight F =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ 2)⁻¹ • F ξ := by
  unfold fourierL1Unweight
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder invBracketSqLp F).trans ?_
  filter_upwards [memLp_inv_japaneseBracket_sq.coeFn_toLp] with ξ hξ
  rw [ContinuousLinearMap.lsmul_apply]
  exact congrArg (fun c : ℝ ↦ c • F ξ) hξ

/-- Spatial Cauchy–Schwarz bounds the output norm of the inverse-weight multiplier. -/
theorem norm_fourierL1Unweight_le (F : Lp E 2 (volume : Measure Space)) :
    ‖fourierL1Unweight F‖ ≤ fourierL1Constant * ‖F‖ := by
  unfold fourierL1Unweight
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).norm_holder_apply_apply_le invBracketSqLp F).trans ?_
  rw [norm_invBracketSqLp]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := E))
      fourierL1Constant_nonneg) (norm_nonneg F)

/-- The inverse-weight multiplier has operator norm bounded by the spatial constant. -/
theorem opNorm_fourierL1Unweight_le :
    ‖(fourierL1Unweight : Lp E 2 (volume : Measure Space) →L[ℝ]
      Lp E 1 (volume : Measure Space))‖ ≤ fourierL1Constant :=
  ContinuousLinearMap.opNorm_le_bound _ fourierL1Constant_nonneg norm_fourierL1Unweight_le

/-- A Fourier profile with an order-two weighted `L²` representative is integrable,
with an explicit bound for its spatial `L¹` norm. -/
theorem integrable_fourier_of_ae_japaneseBracket_sq_weighted {φ : Space → E}
    {F : Lp E 2 (volume : Measure Space)}
    (hφ : F =ᵐ[volume] fun ξ ↦ japaneseBracket ξ ^ 2 • φ ξ) :
    Integrable φ ∧ (∫ ξ, ‖φ ξ‖) ≤ fourierL1Constant * ‖F‖ := by
  have h : fourierL1Unweight F =ᵐ[volume] φ := by
    refine (ae_fourierL1Unweight F).trans ?_
    filter_upwards [hφ] with ξ hξ
    rw [hξ, ← mul_smul, inv_mul_cancel₀ (pow_ne_zero _ (japaneseBracket_pos ξ).ne'), one_smul]
  refine ⟨(memLp_one_iff_integrable.mp (Lp.memLp (fourierL1Unweight F))).congr h, ?_⟩
  calc
    (∫ ξ, ‖φ ξ‖) = ‖fourierL1Unweight F‖ :=
      ((L1.norm_eq_integral_norm _).trans (integral_congr_ae (h.fun_comp norm))).symm
    _ ≤ fourierL1Constant * ‖F‖ := norm_fourierL1Unweight_le F

/-- Spatial Fourier `L¹` integrability and its norm estimate from a weighted function in `L²`. -/
theorem integrable_fourier_of_memLp_japaneseBracket_sq_weighted {φ : Space → E}
    (hφ : MemLp (fun ξ ↦ japaneseBracket ξ ^ 2 • φ ξ) 2 volume) :
    Integrable φ ∧ (∫ ξ, ‖φ ξ‖) ≤ fourierL1Constant * ‖hφ.toLp _‖ :=
  integrable_fourier_of_ae_japaneseBracket_sq_weighted hφ.coeFn_toLp

end NLW
