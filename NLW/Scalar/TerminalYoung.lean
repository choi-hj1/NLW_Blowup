module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.ShiftWeight
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import NLW.Scalar.WeylBound
import Mathlib.Tactic.NormNum

/-! # Slice multiplication at the terminal Sobolev orders -/

public section

namespace NLW

open MeasureTheory

/-- A measurable coefficient profile with an integrable cubic Japanese-bracket moment
acts by convolution on the Fourier profiles of both `H⁻¹` and `H³`.
The defining convolution integrand is integrable at almost every output frequency.
The same constant, eight times the cubic moment, bounds the operator at either order. -/
theorem terminal_young_memLp_and_lpNorm_le {c z : Space → ℂ}
    (hc : Measurable c)
    (hmoment : Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖c η‖))
    {j : ℤ} (hj : j ∈ ({-1, 3} : Finset ℤ))
    (hz : MemLp (fun ξ ↦ japaneseBracket ξ ^ j • z ξ) 2 volume) :
    (∀ᵐ ξ : Space, Integrable (fun η ↦ c η * z (ξ - η))) ∧
    MemLp (fun ξ ↦ japaneseBracket ξ ^ j • complexConvolution c z ξ) 2 volume ∧
    lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • complexConvolution c z ξ) 2 volume ≤
      (8 * ∫ η, japaneseBracket η ^ 3 * ‖c η‖) *
        lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • z ξ) 2 volume := by
  let A (η : Space) := ‖c η‖ * (2 * japaneseBracket η) ^ |(j : ℝ)|
  have horder : |(j : ℝ)| ≤ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num
  have hcompare (η : Space) : A η ≤ 8 * (japaneseBracket η ^ 3 * ‖c η‖) := by
    have hbase : 1 ≤ 2 * japaneseBracket η :=
      (by norm_num : (1 : ℝ) ≤ 2).trans
        (le_mul_of_one_le_right (by norm_num) (one_le_japaneseBracket η))
    calc
      A η ≤ ‖c η‖ * (2 * japaneseBracket η) ^ (3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase horder) (norm_nonneg _)
      _ = _ := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
        ring
  have hmajor := hmoment.const_mul (8 : ℝ)
  have hAm : Measurable A :=
    hc.norm.mul ((lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2).pow_const _)
  have hA : Integrable A := by
    refine hmajor.mono' hAm.aestronglyMeasurable (.of_forall fun η ↦ ?_)
    have hnonneg : 0 ≤ A η := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
      (mul_nonneg (by norm_num) (japaneseBracket_pos η).le) _)
    rw [Real.norm_of_nonneg hnonneg]
    exact hcompare η
  have hmass : (∫ η, A η) ≤ 8 * ∫ η, japaneseBracket η ^ 3 * ‖c η‖ := by
    rw [← integral_const_mul]
    exact integral_mono hA hmajor hcompare
  obtain ⟨hi, hm, hn⟩ := memLp_weylShiftIntegral (μ := volume) (q := fun η _ ↦ c η)
    (A := fun η ↦ ‖c η‖) (j : ℝ) 0 (hc.comp measurable_fst)
    (.of_forall fun η x ↦ by rw [Real.rpow_zero, mul_one])
    (by simpa only [sub_zero, abs_zero, add_zero] using hA)
    (by simpa only [Real.rpow_intCast] using hz)
  refine ⟨hi, ?_, ?_⟩
  · simpa only [sub_zero, Real.rpow_intCast, weylShiftIntegral, complexConvolution] using hm
  · apply le_trans _ (mul_le_mul_of_nonneg_right hmass lpNorm_nonneg)
    simpa only [sub_zero, abs_zero, add_zero, Real.rpow_intCast, weylShiftIntegral,
      complexConvolution, A] using hn

end NLW
