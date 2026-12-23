module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Scalar dilution of a nonnegative density

For `h = ρ + a * b`, the fraction `ρ / h` lies in `[0, 1]`, and its
complement weighted by `h` recovers `a * b`, including where `h = 0`.
-/

public section

open MeasureTheory

namespace NLW

/-- The original share of a nonnegative mixture lies in `[0, 1]`, with share zero
when the mixture vanishes. -/
theorem path_dilution_share_bounds {ρ b a : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (ha : 0 ≤ a) : 0 ≤ ρ / (ρ + a * b) ∧ ρ / (ρ + a * b) ≤ 1 := by
  have hle : ρ ≤ ρ + a * b := le_add_of_nonneg_right (mul_nonneg ha hb)
  refine ⟨div_nonneg hρ (hρ.trans hle), ?_⟩
  rcases (hρ.trans hle).eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · exact (div_le_one₀ hpos).2 hle

/-- The weighted complement of the original share equals the auxiliary contribution
pointwise, including at zero mixture density. -/
theorem path_dilution_complement_mul {ρ b a : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (ha : 0 ≤ a) : (1 - ρ / (ρ + a * b)) * (ρ + a * b) = a * b := by
  have hcancel : ρ / (ρ + a * b) * (ρ + a * b) = ρ := by
    by_cases hzero : ρ + a * b = 0
    · have hle : ρ ≤ ρ + a * b := le_add_of_nonneg_right (mul_nonneg ha hb)
      have hρzero : ρ = 0 := le_antisymm (hle.trans_eq hzero) hρ
      rw [hzero, mul_zero, hρzero]
    · exact div_mul_cancel₀ ρ hzero
  rw [sub_mul, one_mul, hcancel, add_sub_cancel_left]

/-- The normalized weighted complement is integrable and has mass `a / (1 + a)`
when the auxiliary density has mass one. The original density cancels pointwise. -/
theorem integral_path_dilution_complement {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ b : X → ℝ} {a : ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hb : ∀ x, 0 ≤ b x)
    (ha : 0 ≤ a) (hb_int : Integrable b μ) (hb_mass : (∫ x, b x ∂μ) = 1) :
    Integrable (fun x ↦ (1 - ρ x / (ρ x + a * b x)) * (ρ x + a * b x) / (1 + a)) μ ∧
      (∫ x, (1 - ρ x / (ρ x + a * b x)) * (ρ x + a * b x) / (1 + a) ∂μ) =
        a / (1 + a) := by
  have hae :
      (fun x ↦ (1 - ρ x / (ρ x + a * b x)) * (ρ x + a * b x) / (1 + a))
        =ᵐ[μ] (fun x ↦ a * b x / (1 + a)) := by
    exact Filter.Eventually.of_forall fun x ↦
      congrArg (fun t ↦ t / (1 + a)) (path_dilution_complement_mul (hρ x) (hb x) ha)
  refine ⟨((hb_int.const_mul a).div_const (1 + a)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_div, integral_const_mul, hb_mass, mul_one]

end NLW
