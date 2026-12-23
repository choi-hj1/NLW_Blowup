module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Local Sobolev bounds and summation over unit neighborhoods

Proposition 5.8, (5.43). When one factor is bounded pointwise by a local square integral, the
integral of the product is estimated by Tonelli's theorem. The other factor enters only through its
square integrals over unit neighborhoods. The weight is comparable at the points of a neighborhood.
This is the summation over a cover of bounded overlap without a choice of centers. No total volume
occurs.

The second result is the local Sobolev bound on a unit interval.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace NLW

section Tonelli

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]

/-- Proposition 5.8, (5.43): a factor `g` bounded by the square integral of `G` over the
neighborhoods `{y | (z, y) ∈ R}` times a factor `A` with uniformly bounded integrals over the
neighborhoods, with a weight `W` comparable on the neighborhoods. The set `S₂` contains the
neighborhoods of the points of `S₁`. -/
theorem setLIntegral_mul_le_of_local {R : Set (Z × Z)} (hR : MeasurableSet R) {S₁ S₂ : Set Z}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) {A G W g : Z → ℝ≥0∞} (hA : Measurable A)
    (hG : Measurable G) (hW : Measurable W) {C c H : ℝ≥0∞}
    (hg : ∀ᵐ z ∂μ, z ∈ S₁ → g z ≤ C * ∫⁻ y in {y | (z, y) ∈ R}, G y ∂μ)
    (hSS : ∀ᵐ z ∂μ, z ∈ S₁ → ∀ y, (z, y) ∈ R → y ∈ S₂)
    (hc : ∀ᵐ z ∂μ, z ∈ S₁ → ∀ᵐ y ∂μ, (z, y) ∈ R → W z ≤ c * W y)
    (hH : ∀ᵐ y ∂μ, y ∈ S₂ → ∫⁻ z in {z | (z, y) ∈ R}, A z ∂μ ≤ H) :
    ∫⁻ z in S₁, W z * (A z * g z) ∂μ ≤ C * c * H * ∫⁻ y in S₂, W y * G y ∂μ := by
  have hRz (z : Z) : MeasurableSet {y | (z, y) ∈ R} := measurable_prodMk_left hR
  have hRy (y : Z) : MeasurableSet {z | (z, y) ∈ R} := measurable_prodMk_right hR
  have hWG : Measurable fun y => W y * G y := hW.mul hG
  set K : Z → Z → ℝ≥0∞ := fun z y => R.indicator (fun p => A p.1 * (S₂.indicator (fun y => W y * G y) p.2))
    (z, y) with hK
  have hKm : Measurable (Function.uncurry K) :=
    ((hA.comp measurable_fst).mul ((hWG.indicator hS₂).comp measurable_snd)).indicator hR
  calc
    _ ≤ ∫⁻ z in S₁, C * c * ∫⁻ y, K z y ∂μ ∂μ := by
      refine setLIntegral_mono_ae' hS₁ ?_
      filter_upwards [hg, hSS, hc] with z h₁ h₂ h₃ hz
      calc
        _ ≤ W z * (A z * (C * ∫⁻ y in {y | (z, y) ∈ R}, G y ∂μ)) :=
          mul_le_mul_right (mul_le_mul_right (h₁ hz) _) _
        _ = C * (A z * ∫⁻ y in {y | (z, y) ∈ R}, W z * G y ∂μ) := by
          rw [lintegral_const_mul _ hG]
          ring
        _ ≤ C * (A z * ∫⁻ y in {y | (z, y) ∈ R}, c * (W y * G y) ∂μ) := by
          refine mul_le_mul_right (mul_le_mul_right (setLIntegral_mono_ae' (hRz z) ?_) _) _
          filter_upwards [h₃ hz] with y hy hyR
          rw [← mul_assoc]
          exact mul_le_mul_left (hy hyR) _
        _ = C * c * ∫⁻ y in {y | (z, y) ∈ R}, A z * (W y * G y) ∂μ := by
          rw [lintegral_const_mul _ hWG, lintegral_const_mul _ hWG]
          ring
        _ = _ := by
          rw [← lintegral_indicator (hRz z)]
          congr 1
          refine lintegral_congr fun y => ?_
          by_cases hy : (z, y) ∈ R
          · rw [indicator_of_mem (show y ∈ {y | (z, y) ∈ R} from hy), hK]
            simp only [indicator_of_mem hy, indicator_of_mem (h₂ hz y hy)]
          · rw [indicator_of_notMem (show y ∉ {y | (z, y) ∈ R} from hy), hK]
            simp only [indicator_of_notMem hy]
    _ ≤ C * c * ∫⁻ z, ∫⁻ y, K z y ∂μ ∂μ := by
      have hKi : Measurable fun z => ∫⁻ y, K z y ∂μ := hKm.lintegral_prod_right'
      rw [lintegral_const_mul _ hKi]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = C * c * ∫⁻ y, ∫⁻ z, K z y ∂μ ∂μ := by rw [lintegral_lintegral_swap hKm.aemeasurable]
    _ ≤ C * c * ∫⁻ y, S₂.indicator (fun y => H * (W y * G y)) y ∂μ := by
      refine mul_le_mul_right (lintegral_mono_ae ?_) _
      filter_upwards [hH] with y hy
      by_cases hyS : y ∈ S₂
      · rw [indicator_of_mem hyS]
        refine le_trans (le_of_eq ?_) (mul_le_mul_left (hy hyS) (W y * G y))
        rw [← lintegral_mul_const _ hA, ← lintegral_indicator (hRy y)]
        refine lintegral_congr fun z => ?_
        by_cases hz : (z, y) ∈ R
        · rw [indicator_of_mem (show z ∈ {z | (z, y) ∈ R} from hz), hK]
          simp only [indicator_of_mem hz, indicator_of_mem hyS]
        · rw [indicator_of_notMem (show z ∉ {z | (z, y) ∈ R} from hz), hK]
          simp only [indicator_of_notMem hz]
      · rw [indicator_of_notMem hyS]
        refine le_of_eq ((lintegral_congr fun z => ?_).trans lintegral_zero)
        by_cases hz : (z, y) ∈ R
        · rw [hK]
          simp only [indicator_of_mem hz, indicator_of_notMem hyS, mul_zero]
        · rw [hK]
          simp only [indicator_of_notMem hz]
    _ = _ := by
      rw [lintegral_indicator hS₂, lintegral_const_mul _ hWG]
      ring

end Tonelli

section Interval

/-- Jensen's inequality for the square on a set of measure one. -/
theorem lintegral_sq_le_of_measure_one {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (hν : ν univ ≤ 1) {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ x, f x ∂ν) ^ (2 : ℝ) ≤ ∫⁻ x, f x ^ (2 : ℝ) ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h₁ : (ν univ) ^ (1 / (2 : ℝ)) ≤ 1 := ENNReal.rpow_le_one hν (by norm_num)
  have h₂ := ENNReal.rpow_le_rpow (h.trans (mul_le_of_le_one_right' h₁))
    (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one] at h₂

/-- The local Sobolev bound on a unit interval, which contains the point but
need not be centered at it. -/
theorem enorm_sq_le_unit_interval {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a t : ℝ}
    (ht : t ∈ Icc a (a + 1)) :
    ‖g t‖ₑ ^ (2 : ℝ) ≤
      2 * ∫⁻ s in Icc a (a + 1), (‖g s‖ₑ ^ (2 : ℝ) + ‖deriv g s‖ₑ ^ (2 : ℝ)) := by
  have hd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hgm : Measurable fun s => ‖g s‖ₑ := hg.continuous.measurable.eNorm
  have hdm : Measurable fun s => ‖deriv g s‖ₑ := hd.measurable.eNorm
  have hv : (volume.restrict (Icc a (a + 1))) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
  have h₁ (s : ℝ) (hs : s ∈ Icc a (a + 1)) :
      ‖g t‖ₑ ≤ ‖g s‖ₑ + ∫⁻ r in Icc a (a + 1), ‖deriv g r‖ₑ := by
    have hi := intervalIntegral.integral_deriv_eq_sub (f := g) (a := s) (b := t)
      (fun x _ => hg.differentiable one_ne_zero x) (hd.intervalIntegrable _ _)
    have h₂ : g t = g s + ∫ r in s..t, deriv g r := by rw [hi]; ring
    rw [h₂]
    refine (eNorm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, eNorm_smul]
    have h₃ : ‖(if s ≤ t then (1 : ℝ) else -1)‖ₑ = 1 := by split_ifs <;> simp
    rw [h₃, one_mul]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set ?_)
    exact uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
  have h₂ : ‖g t‖ₑ ≤ ∫⁻ s in Icc a (a + 1), (‖g s‖ₑ + ‖deriv g s‖ₑ) := by
    calc
      _ = ∫⁻ _s in Icc a (a + 1), ‖g t‖ₑ := by rw [lintegral_const, hv, mul_one]
      _ ≤ ∫⁻ s in Icc a (a + 1), (‖g s‖ₑ + ∫⁻ r in Icc a (a + 1), ‖deriv g r‖ₑ) :=
        setLIntegral_mono' measurableSet_Icc h₁
      _ = _ := by
        rw [lintegral_add_left hgm, lintegral_add_left hgm, lintegral_const, hv, mul_one]
  refine (ENNReal.rpow_le_rpow h₂ (by norm_num)).trans
    ((lintegral_sq_le_of_measure_one hv.le (hgm.add hdm).aemeasurable).trans ?_)
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun s => ?_
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖g s‖ₑ ‖deriv g s‖ₑ
    (by norm_num : (1 : ℝ) ≤ 2)
  refine h.trans (le_of_eq ?_)
  norm_num

end Interval

end NLW
