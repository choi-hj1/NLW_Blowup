module

public import NLW.Statement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! # The `L¹ * L² → L²` endpoint of Young's convolution inequality -/

public section

namespace NLW

open MeasureTheory
open scoped ENNReal

private theorem lintegral_mul_rpow_two_le {w q : Space → ℝ≥0∞}
    (hw : AEMeasurable w volume) (hq : AEMeasurable q volume) :
    (∫⁻ y, w y * q y) ^ (2 : ℝ) ≤ (∫⁻ y, w y) * ∫⁻ y, w y * q y ^ (2 : ℝ) := by
  have hs (y : Space) : (w y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w y := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have ht (y : Space) : w y ^ (1 / 2 : ℝ) * w y ^ (1 / 2 : ℝ) = w y := by
    rw [← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, hs]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun y ↦ w y ^ (1 / 2 : ℝ)) (g := fun y ↦ w y ^ (1 / 2 : ℝ) * q y)
    (hw.pow_const _) ((hw.pow_const _).mul hq)
  simp only [Pi.mul_apply, ← mul_assoc, ht,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hs] at h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).2 at h
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_one] at h

private theorem eLpNorm_rpow_two (u : Space → ℝ) (hu : AEStronglyMeasurable u volume) :
    eLpNorm u 2 volume ^ (2 : ℝ) = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hu,
    ENNReal.toReal_ofNat, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)]

/-- Convolution by a nonnegative integrable function preserves `L²` and has norm bounded by
the integral of the kernel. The defining integrand is integrable for almost every output
point. The square-integrable input may be signed. -/
theorem young_convolution_two {f g : Space → ℝ} (hf : Integrable f) (hg : MemLp g 2 volume)
    (hfm : Measurable f) (hgm : Measurable g) (hf₀ : ∀ y, 0 ≤ f y) :
    (∀ᵐ x ∂(volume : Measure Space), Integrable (fun y ↦ f y * g (x - y))) ∧
      MemLp (fun x ↦ ∫ y, f y * g (x - y)) 2 volume ∧
      lpNorm (fun x ↦ ∫ y, f y * g (x - y)) 2 volume ≤
        (∫ y, f y) * lpNorm g 2 volume := by
  let w : Space → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ
  let q : Space → ℝ≥0∞ := fun x ↦ ‖g x‖ₑ
  let M : ℝ≥0∞ := ∫⁻ y, w y
  let S : Space → ℝ≥0∞ := fun x ↦ ∫⁻ y, w y * q (x - y) ^ (2 : ℝ)
  let u : Space → ℝ := fun x ↦ ∫ y, f y * g (x - y)
  have hw : Measurable w := hfm.eNorm
  have hq : Measurable q := hgm.eNorm
  have hM : M < ⊤ := hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral
  have hu : AEStronglyMeasurable u volume := by
    have h : Measurable (fun p : Space × Space ↦ f p.2 * g (p.1 - p.2)) :=
      (hfm.comp measurable_snd).mul (hgm.comp (measurable_fst.sub measurable_snd))
    exact h.aestronglyMeasurable.integral_prod_right'
  have hprod : Measurable (fun p : Space × Space ↦ w p.2 * q (p.1 - p.2) ^ (2 : ℝ)) :=
    (hw.comp measurable_snd).mul ((hq.comp (measurable_fst.sub measurable_snd)).pow_const _)
  have hS : AEMeasurable S volume := hprod.aemeasurable.lintegral_prod_right'
  have htotal : (∫⁻ x, S x) = M * eLpNorm g 2 volume ^ (2 : ℝ) := by
    rw [eLpNorm_rpow_two g hg.aestronglyMeasurable]
    change (∫⁻ x, ∫⁻ y, w y * q (x - y) ^ (2 : ℝ)) = M * ∫⁻ x, q x ^ (2 : ℝ)
    have hinner (y : Space) :
        (∫⁻ x, w y * q (x - y) ^ (2 : ℝ)) = w y * ∫⁻ x, q x ^ (2 : ℝ) := by
      have hshift : AEMeasurable (fun x ↦ q (x - y) ^ (2 : ℝ)) volume :=
        ((hq.comp (measurable_id.sub measurable_const)).pow_const _).aemeasurable
      rw [lintegral_const_mul'' _ hshift,
        lintegral_sub_right_eq_self (fun x ↦ q x ^ (2 : ℝ))]
    rw [lintegral_lintegral_swap hprod.aemeasurable]
    simp_rw [hinner]
    exact lintegral_mul_const'' _ hw.aemeasurable
  have hcs (x : Space) : (∫⁻ y, w y * q (x - y)) ^ (2 : ℝ) ≤ M * S x :=
    lintegral_mul_rpow_two_le hw.aemeasurable
      (hq.comp (measurable_const.sub measurable_id)).aemeasurable
  have hbound : eLpNorm u 2 volume ≤ M * eLpNorm g 2 volume := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), eLpNorm_rpow_two u hu,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ ∫⁻ x, M * S x := by
        refine lintegral_mono fun x ↦ (?_ : ‖u x‖ₑ ^ (2 : ℝ) ≤ _)
        have hpoint : ‖u x‖ₑ ≤ ∫⁻ y, w y * q (x - y) := by
          simpa only [u, w, q, eNorm_mul] using
            (eNorm_integral_le_lintegral_eNorm (fun y ↦ f y * g (x - y)))
        exact (ENNReal.rpow_le_rpow hpoint (by norm_num)).trans (hcs x)
      _ = _ := by
        rw [lintegral_const_mul'' _ hS, htotal, ← mul_assoc, ← sq, ← ENNReal.rpow_natCast]
        rfl
  have hgfinite : eLpNorm g 2 volume ^ (2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg.eLpNorm_ne_top
  have hmass : M = ENNReal.ofReal (∫ y, f y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf (.of_forall hf₀)]
    refine lintegral_congr fun y ↦ ?_
    change ‖f y‖ₑ = ENNReal.ofReal (f y)
    rw [← ofReal_norm, Real.norm_of_nonneg (hf₀ y)]
  have hufinite : MemLp u 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
      (hbound.trans_lt (ENNReal.mul_lt_top hM hg.eLpNorm_lt_top))
  refine ⟨?_, hufinite, ?_⟩
  · have hSfinite : ∀ᵐ x ∂volume, S x < ⊤ :=
      ae_lt_top' hS ((htotal.trans_lt (ENNReal.mul_lt_top hM hgfinite)).ne)
    filter_upwards [hSfinite] with x hx
    refine ⟨(hfm.mul (hgm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    simp only [eNorm_mul]
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
      ((hcs x).trans_lt (ENNReal.mul_lt_top hM hx))
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hM.ne hg.eLpNorm_ne_top) hbound
    rwa [hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg hf₀)] at h

end NLW
