module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # Poincaré and trace bounds on the outer interval -/

public section

open MeasureTheory Set
open scoped Interval

namespace NLW

/-- Cauchy–Schwarz against the constant function on an interval of length `b - a`. -/
theorem sq_intervalIntegral_le_length_mul_intervalIntegral_sq {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * (∫ x in a..b, g x ^ 2) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let L := b - a
  let I := ∫ x in a..b, g x
  have hL : 0 < L := sub_pos.mpr hab
  have hsq : 0 ≤ ∫ x in a..b, (L * g x - I) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun x => sq_nonneg _)
  have hexpand :
      (∫ x in a..b, (L * g x - I) ^ 2) =
        L * (L * (∫ x in a..b, g x ^ 2) - I ^ 2) := by
    calc
      _ = ∫ x in a..b, (L ^ 2 * g x ^ 2 - (2 * L * I) * g x) + I ^ 2 := by
        congr 1
        funext x
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add
          ((hg2.const_mul (L ^ 2)).sub (hg.const_mul (2 * L * I)))
          intervalIntegrable_const,
          intervalIntegral.integral_sub (hg2.const_mul (L ^ 2)) (hg.const_mul (2 * L * I)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        change L ^ 2 * (∫ x in a..b, g x ^ 2) - (2 * L * I) * I + L * I ^ 2 = _
        ring
  rw [hexpand] at hsq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsq hL)

/-- A function vanishing at the left endpoint is bounded at each point by the full interval
derivative energy times the distance from the left endpoint. -/
theorem sq_le_sub_mul_intervalIntegral_sq_of_hasDerivAt {f g : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Icc a b) (ha : f a = 0) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume a b) :
    f x ^ 2 ≤ (x - a) * (∫ t in a..b, g t ^ 2) := by
  have hab := hx.1.trans hx.2
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hx.2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hf.mono (Icc_subset_Icc le_rfl hx.2))
    (fun t ht => hd t (Ioo_subset_Ioo le_rfl hx.2 ht)) (hg.mono_set hsub)
  rw [ha, sub_zero] at hFTC
  rw [← hFTC]
  exact (sq_intervalIntegral_le_length_mul_intervalIntegral_sq hx.1
    (hg.mono_set hsub) (hg2.mono_set hsub)).trans
    (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (ae_of_all _ (fun t => sq_nonneg (g t))) hg2) (sub_nonneg.mpr hx.1))

/-- The right endpoint trace has squared bound with constant equal to the interval length. -/
theorem trace_sq_le_length_mul_intervalIntegral_sq {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ha : f a = 0) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume a b) :
    f b ^ 2 ≤ (b - a) * (∫ t in a..b, g t ^ 2) :=
  sq_le_sub_mul_intervalIntegral_sq_of_hasDerivAt ⟨hab, le_rfl⟩ ha hf hd hg hg2

/-- The squared interval Poincaré bound with zero left endpoint has constant `(b - a)^2`. -/
theorem intervalIntegral_sq_le_length_sq_mul_intervalIntegral_sq {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ha : f a = 0) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume a b) :
    (∫ t in a..b, f t ^ 2) ≤ (b - a) ^ 2 * (∫ t in a..b, g t ^ 2) := by
  have hnonneg : 0 ≤ ∫ t in a..b, g t ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab (fun t => sq_nonneg _)
  calc
    _ ≤ ∫ _ in a..b, (b - a) * (∫ t in a..b, g t ^ 2) :=
      intervalIntegral.integral_mono_on hab ((hf.pow 2).intervalIntegrable_of_Icc hab)
        intervalIntegrable_const (fun x hx =>
          (sq_le_sub_mul_intervalIntegral_sq_of_hasDerivAt hx ha hf hd hg hg2).trans
            (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) hnonneg))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, ← pow_two]

private theorem integral_le_const_mul_of_nonneg_of_le {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {f g : Y → ℝ} {C : ℝ} (hf : Measurable f) (hg : Integrable g μ)
    (h0 : ∀ y, 0 ≤ f y) (hle : ∀ y, f y ≤ C * g y) :
    (∫ y, f y ∂μ) ≤ C * (∫ y, g y ∂μ) := by
  have hgC := hg.const_mul C
  have hfi : Integrable f μ :=
    hgC.mono' hf.aestronglyMeasurable
      (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 y)] using hle y))
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono hfi hgC hle

/-- Weighted Poincaré and right trace bounds for interval sections over a transverse measure.
The weight depends only on the transverse variable. Integrability of the weighted derivative
energy implies integrability of both weighted quantities on the left. -/
theorem weighted_interval_poincare_and_trace {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {a b : ℝ} {f g : Y → ℝ → ℝ} {w : Y → ℝ}
    (hab : a ≤ b) (hw : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    (hfm : Measurable (fun p : Y × ℝ => f p.1 p.2))
    (ha : ∀ y, f y a = 0) (hf : ∀ y, ContinuousOn (f y) (Icc a b))
    (hd : ∀ y t, t ∈ Ioo a b → HasDerivAt (f y) (g y t) t)
    (hg : ∀ y, IntervalIntegrable (g y) volume a b)
    (hg2 : ∀ y, IntervalIntegrable (fun t => g y t ^ 2) volume a b)
    (henergy : Integrable (fun y => w y * (∫ t in a..b, g y t ^ 2)) μ) :
    (∫ y, w y * (∫ t in a..b, f y t ^ 2) ∂μ) ≤
      (b - a) ^ 2 * (∫ y, w y * (∫ t in a..b, g y t ^ 2) ∂μ) ∧
    (∫ y, w y * f y b ^ 2 ∂μ) ≤
      (b - a) * (∫ y, w y * (∫ t in a..b, g y t ^ 2) ∂μ) := by
  have hbulk : Measurable (fun y => ∫ t in a..b, f y t ^ 2) := by
    simp only [intervalIntegral.integral_of_le hab]
    exact ((hfm.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc a b))).measurable
  have htrace : Measurable (fun y => f y b) :=
    hfm.comp (measurable_id.prodMk measurable_const)
  constructor
  · apply integral_le_const_mul_of_nonneg_of_le (hw.mul hbulk) henergy
    · exact fun y => mul_nonneg (hw0 y)
        (intervalIntegral.integral_nonneg_of_forall hab (fun t => sq_nonneg (f y t)))
    · intro y
      rw [mul_left_comm ((b - a) ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral_sq_le_length_sq_mul_intervalIntegral_sq hab
          (ha y) (hf y) (hd y) (hg y) (hg2 y)) (hw0 y)
  · apply integral_le_const_mul_of_nonneg_of_le (hw.mul (htrace.pow_const 2)) henergy
    · exact fun y => mul_nonneg (hw0 y) (sq_nonneg (f y b))
    · intro y
      rw [mul_left_comm (b - a)]
      exact mul_le_mul_of_nonneg_left
        (trace_sq_le_length_mul_intervalIntegral_sq hab
          (ha y) (hf y) (hd y) (hg y) (hg2 y)) (hw0 y)

end NLW
