module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-dimensional Hardy inequality at the center of the ball -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- The quotient by the radius, with prescribed value `d` at the center. -/
noncomputable def hardyBallQuotient (f : ℝ → ℝ) (d : ℝ) : ℝ → ℝ :=
  Function.update (fun r => f r / r) 0 d

/-- The quotient extension takes its prescribed value at the center. -/
@[simp] theorem hardy_ball_quotient_zero (f : ℝ → ℝ) (d : ℝ) :
    hardyBallQuotient f d 0 = d := by
  rw [hardyBallQuotient, Function.update_self]

/-- At a nonzero radius, the extension is the original quotient. -/
theorem hardy_ball_quotient_of_ne {f : ℝ → ℝ} {d r : ℝ} (hr : r ≠ 0) :
    hardyBallQuotient f d r = f r / r := by
  rw [hardyBallQuotient, Function.update_of_ne hr]

/-- The quotient of a continuous function vanishing at zero extends continuously
when its value at zero is the derivative within the domain. -/
theorem continuousOn_hardy_ball_quotient {s : Set ℝ} {f : ℝ → ℝ} {d : ℝ}
    (hf : ContinuousOn f s) (h0 : f 0 = 0) (hd : HasDerivWithinAt f d s 0) :
    ContinuousOn (hardyBallQuotient f d) s := by
  intro r hr
  by_cases hz : r = 0
  · subst r
    rw [hardyBallQuotient, continuousWithinAt_update_same]
    simpa only [slope_fun_def_field, h0, sub_zero] using
      (hasDerivWithinAt_iff_tendsto_slope.mp hd)
  · rw [hardyBallQuotient, continuousWithinAt_update_of_ne hz]
    exact (hf r hr).div continuousWithinAt_id hz

private theorem hardy_ball_quotient_sq_eq {f : ℝ → ℝ} {d r : ℝ} (hr : r ≠ 0) :
    hardyBallQuotient f d r ^ 2 = f r ^ 2 / r ^ 2 := by
  rw [hardy_ball_quotient_of_ne hr, div_pow]

/-- The square of the quotient extended by the derivative at zero is interval integrable. -/
theorem intervalIntegrable_hardy_ball_quotient_sq {R : ℝ} {f : ℝ → ℝ} (hR : 0 ≤ R)
    (hf : ContDiffOn ℝ 1 f (Icc 0 R)) (h0 : f 0 = 0) :
    IntervalIntegrable (fun r => hardyBallQuotient f (derivWithin f (Icc 0 R) 0) r ^ 2)
      volume 0 R := by
  have hd := ((hf.differentiableOn one_ne_zero) 0 ⟨le_rfl, hR⟩).hasDerivWithinAt
  have hq : ContinuousOn (hardyBallQuotient f (derivWithin f (Icc 0 R) 0)) (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact continuousOn_hardy_ball_quotient hf.continuousOn h0 hd
  exact (hq.pow 2).intervalIntegrable (μ := volume)

/-- The continuous extension of the quotient makes the singular Hardy integrand
interval integrable, even when the displayed formula is evaluated using total division. -/
theorem intervalIntegrable_hardy_ball {R : ℝ} {f : ℝ → ℝ} (hR : 0 ≤ R)
    (hf : ContDiffOn ℝ 1 f (Icc 0 R)) (h0 : f 0 = 0) :
    IntervalIntegrable (fun r => f r ^ 2 / r ^ 2) volume 0 R := by
  apply (intervalIntegrable_hardy_ball_quotient_sq hR hf h0).congr
  rw [uIoc_of_le hR]
  exact fun _ hr => hardy_ball_quotient_sq_eq hr.1.ne'

/-- The Hardy inequality on the radial interval, with constant `4` and center
condition `f 0 = 0`. The derivative is taken within `Icc 0 R`. -/
theorem hardy_ball {R : ℝ} {f : ℝ → ℝ} (hR : 0 ≤ R)
    (hf : ContDiffOn ℝ 1 f (Icc 0 R)) (h0 : f 0 = 0) :
    (∫ r in 0..R, f r ^ 2 / r ^ 2) ≤ 4 * (∫ r in 0..R, derivWithin f (Icc 0 R) r ^ 2) := by
  rcases hR.eq_or_lt with he | hp
  · subst R
    simp
  let d := derivWithin f (Icc 0 R)
  let q := hardyBallQuotient f (d 0)
  have hd : ContinuousOn d (Icc 0 R) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hp) le_rfl
  have hq : ContinuousOn q (Icc 0 R) :=
    continuousOn_hardy_ball_quotient hf.continuousOn h0
      (((hf.differentiableOn one_ne_zero) 0 ⟨le_rfl, hR⟩).hasDerivWithinAt)
  let D : ℝ → ℝ := fun r => 2 * q r * d r - q r ^ 2
  have hD : ContinuousOn D (Icc 0 R) :=
    ((continuousOn_const.mul hq).mul hd).sub (hq.pow 2)
  have hDInt : IntervalIntegrable D volume 0 R := by
    rw [← uIcc_of_le hR] at hD
    exact hD.intervalIntegrable
  have hDeriv : ∀ r ∈ Ioo 0 R, HasDerivAt (fun x => f x * q x) (D r) r := by
    intro r hr
    have hn : Icc 0 R ∈ 𝓝 r :=
      mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self
    have hfr : HasDerivAt f (d r) r :=
      (((hf.differentiableOn one_ne_zero) r (mem_Icc_of_Ioo hr)).hasDerivWithinAt).hasDerivAt hn
    have hder := (hfr.mul hfr).div (hasDerivAt_id r) hr.1.ne'
    change HasDerivAt (fun x => (f x * f x) / x)
      (((d r * f r + f r * d r) * r - (f r * f r) * 1) / r ^ 2) r at hder
    have hvalue : ((d r * f r + f r * d r) * r - (f r * f r) * 1) / r ^ 2 = D r := by
      dsimp only [D, q]
      rw [hardy_ball_quotient_of_ne hr.1.ne']
      field_simp
      ring
    rw [hvalue] at hder
    apply hder.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr.1] with x hx
    change f x * hardyBallQuotient f (d 0) x = (f x * f x) / x
    rw [hardy_ball_quotient_of_ne (mem_Ioi.mp hx).ne', ← mul_div_assoc]
  have hFTC : (∫ r in 0..R, D r) = f R * q R := by
    simpa only [Pi.mul_apply, h0, zero_mul, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
        (hf.continuousOn.mul hq) hDeriv hDInt
  have hboundary : 0 ≤ f R * q R := by
    dsimp only [q]
    rw [hardy_ball_quotient_of_ne hp.ne', ← mul_div_assoc, ← pow_two]
    exact div_nonneg (sq_nonneg _) hR
  have hdInt : IntervalIntegrable (fun r => d r ^ 2) volume 0 R := by
    rw [← uIcc_of_le hR] at hd
    exact (hd.pow 2).intervalIntegrable
  -- Completing the square gives the pointwise estimate with constant four.
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hR
    (intervalIntegrable_hardy_ball hR hf h0)
    ((hdInt.const_mul 4).sub (hDInt.const_mul 2))
    (fun r hr => by
      rw [← hardy_ball_quotient_sq_eq (d := d 0) hr.1.ne']
      change q r ^ 2 ≤ 4 * d r ^ 2 - 2 * D r
      dsimp only [D]
      nlinarith only [sq_nonneg (2 * d r - q r)])
  rw [intervalIntegral.integral_sub (hdInt.const_mul 4) (hDInt.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC] at hmono
  exact hmono.trans (sub_le_self _ (mul_nonneg (by norm_num) hboundary))

private theorem intervalIntegrable_mul_of_nonneg_of_le {R M : ℝ} {w g : ℝ → ℝ}
    (hR : 0 ≤ R) (hw : AEMeasurable w (volume.restrict (Ioc 0 R)))
    (hlo : ∀ r ∈ Icc 0 R, 0 ≤ w r) (hhi : ∀ r ∈ Icc 0 R, w r ≤ M)
    (hg : IntervalIntegrable g volume 0 R) (hg0 : ∀ r ∈ Icc 0 R, 0 ≤ g r) :
    IntervalIntegrable (fun r => w r * g r) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR] at hg ⊢
  refine (hg.const_mul M).mono' (hw.mul hg.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr' := Ioc_subset_Icc_self hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hlo r hr') (hg0 r hr'))]
  exact mul_le_mul_of_nonneg_right (hhi r hr') (hg0 r hr')

/-- A weight bounded between positive constants `m` and `M` changes the
Hardy constant by the factor `M / m`. -/
theorem hardy_ball_weighted {R m M : ℝ} {f w : ℝ → ℝ} (hR : 0 ≤ R)
    (hf : ContDiffOn ℝ 1 f (Icc 0 R)) (h0 : f 0 = 0) (hm : 0 < m)
    (hw : AEMeasurable w (volume.restrict (Ioc 0 R)))
    (hlo : ∀ r ∈ Icc 0 R, m ≤ w r) (hhi : ∀ r ∈ Icc 0 R, w r ≤ M) :
    (∫ r in 0..R, w r * (f r ^ 2 / r ^ 2)) ≤
      (4 * M / m) * (∫ r in 0..R, w r * derivWithin f (Icc 0 R) r ^ 2) := by
  rcases hR.eq_or_lt with he | hp
  · subst R
    simp
  let d := derivWithin f (Icc 0 R)
  have hd : ContinuousOn d (Icc 0 R) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hp) le_rfl
  have hdInt : IntervalIntegrable (fun r => d r ^ 2) volume 0 R := by
    rw [← uIcc_of_le hR] at hd
    exact (hd.pow 2).intervalIntegrable
  have hfInt := intervalIntegrable_hardy_ball hR hf h0
  have hw0 r hr := hm.le.trans (hlo r hr)
  have hwfInt := intervalIntegrable_mul_of_nonneg_of_le hR hw hw0 hhi hfInt
    (fun r _ => div_nonneg (sq_nonneg (f r)) (sq_nonneg r))
  have hwdInt := intervalIntegrable_mul_of_nonneg_of_le hR hw hw0 hhi hdInt
    (fun r _ => sq_nonneg (d r))
  have hM : 0 ≤ M := (hw0 0 ⟨le_rfl, hR⟩).trans (hhi 0 ⟨le_rfl, hR⟩)
  have hupper := intervalIntegral.integral_mono_on hR hwfInt (hfInt.const_mul M)
    (fun r hr => mul_le_mul_of_nonneg_right (hhi r hr)
      (div_nonneg (sq_nonneg (f r)) (sq_nonneg r)))
  have hlower := intervalIntegral.integral_mono_on hR (hdInt.const_mul m) hwdInt
    (fun r hr => mul_le_mul_of_nonneg_right (hlo r hr) (sq_nonneg (d r)))
  rw [intervalIntegral.integral_const_mul] at hupper hlower
  calc
    _ ≤ M * (∫ r in 0..R, f r ^ 2 / r ^ 2) := hupper
    _ ≤ M * (4 * (∫ r in 0..R, d r ^ 2)) :=
      mul_le_mul_of_nonneg_left (hardy_ball hR hf h0) hM
    _ = (4 * M / m) * (m * (∫ r in 0..R, d r ^ 2)) := by
      field_simp

    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (div_nonneg (mul_nonneg (by norm_num) hM) hm.le)

end NLW
