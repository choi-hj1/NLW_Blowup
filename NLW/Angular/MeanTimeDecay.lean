module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar time integrals for the angular mean Duhamel estimates -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private theorem one_add_div_pos {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    0 < 1 + t / b :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ht hb.le)

/-- The affine reciprocal-power primitive on nonnegative times. -/
private theorem hasDerivAt_inv_one_add_div_pow {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (n : ℕ) :
    HasDerivAt (fun s : ℝ => -(b / (n + 1 : ℕ)) * ((1 + s / b) ^ (n + 1))⁻¹)
      (((1 + t / b) ^ (n + 2))⁻¹) t := by
  have hu := (one_add_div_pos hb ht).ne'
  have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
  have hbase := ((hasDerivAt_id' t).div_const b).const_add 1
  refine (((hbase.fun_pow (n + 1)).fun_inv (pow_ne_zero _ hu)).const_mul
    (-(b / (n + 1 : ℕ)))).congr_deriv ?_
  simp only [Nat.add_sub_cancel, pow_succ (1 + t / b) (n + 1), pow_succ (1 + t / b) n]
  field_simp [hb.ne', hn, hu, pow_ne_zero n hu]

/-- The exact integral of an inverse square on a forward interval. -/
theorem integral_inv_one_add_div_sq {a b x : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hax : a ≤ x) :
    (∫ t in a..x, ((1 + t / b) ^ 2)⁻¹) =
      b * ((1 + a / b)⁻¹ - (1 + x / b)⁻¹) := by
  have hcont : ContinuousOn (fun t : ℝ => ((1 + t / b) ^ 2)⁻¹) (Icc a x) :=
    ((continuous_const.add (continuous_id.div_const b)).pow 2).continuousOn.inv₀
      (fun _ ht => pow_ne_zero _ (one_add_div_pos hb (ha.trans ht.1)).ne')
  have hderiv : ∀ t ∈ uIcc a x,
      HasDerivAt (fun s : ℝ => -b * (1 + s / b)⁻¹) (((1 + t / b) ^ 2)⁻¹) t := by
    rw [uIcc_of_le hax]
    intro t ht
    simpa only [Nat.zero_add, Nat.cast_one, div_one, pow_one] using
      hasDerivAt_inv_one_add_div_pow hb (ha.trans ht.1) 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hax)]
  ring

private theorem abs_intervalIntegral_le_of_inv_one_add_div_sq
    {a b x C : ℝ} {g : ℝ → ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hax : a ≤ x)
    (h : ∀ t ∈ Icc a x, |g t| ≤ C * ((1 + t / b) ^ 2)⁻¹) :
    |∫ t in a..x, g t| ≤ C * b := by
  have hC : 0 ≤ C := by
    have he := (abs_nonneg (g a)).trans (h a ⟨le_rfl, hax⟩)
    exact nonneg_of_mul_nonneg_left he (inv_pos.mpr (pow_pos (one_add_div_pos hb ha) 2))
  have hcont : ContinuousOn (fun t : ℝ => C * ((1 + t / b) ^ 2)⁻¹) (Icc a x) :=
    continuousOn_const.mul
      (((continuous_const.add (continuous_id.div_const b)).pow 2).continuousOn.inv₀
        (fun _ ht => pow_ne_zero _ (one_add_div_pos hb (ha.trans ht.1)).ne'))
  have hle := intervalIntegral.norm_integral_le_of_norm_le (f := g) (μ := volume) hax
    (Filter.Eventually.of_forall fun t (ht : t ∈ Ioc a x) =>
      show ‖g t‖ ≤ C * ((1 + t / b) ^ 2)⁻¹ by
        simpa only [Real.norm_eq_abs] using h t ⟨ht.1.le, ht.2⟩)
    (hcont.intervalIntegrable_of_Icc hax)
  have hinv : (1 + a / b)⁻¹ ≤ 1 := by
    have hbase : 1 ≤ 1 + a / b := le_add_of_nonneg_right (div_nonneg ha hb.le)
    simpa only [inv_one] using inv_anti₀ zero_lt_one hbase
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inv_one_add_div_sq hb ha hax,
    ← mul_assoc] at hle
  exact hle.trans (mul_le_of_le_one_right (mul_nonneg hC hb.le)
    (sub_le_self _ (inv_nonneg.mpr (one_add_div_pos hb (ha.trans hax)).le) |>.trans hinv))

private theorem time_ratio_eq {b t x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    (b + t) / (b + x) = (1 + t / b) / (1 + x / b) := by
  field_simp [hb.ne', (add_pos_of_pos_of_nonneg hb hx).ne', (one_add_div_pos hb hx).ne']

private theorem inv_pow_mul_ratio_pow (M : ℝ) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (j : ℕ) :
    M * (u ^ (j + 2))⁻¹ * (u / v) ^ j = (M * (v ^ j)⁻¹) * (u ^ 2)⁻¹ := by
  rw [pow_add, div_pow]
  field_simp [hu, pow_ne_zero j hu, pow_ne_zero j hv]

/-- Forward Duhamel decay for forcing on time scale `b`. -/
theorem abs_intervalIntegral_le_of_scaled_time_decay
    {a b x M : ℝ} {g : ℝ → ℝ} (hb : 1 ≤ b) (ha : 0 ≤ a) (hax : a ≤ x) (j : ℕ)
    (h : ∀ t ∈ Icc a x,
      |g t| ≤ M * ((1 + t / b) ^ (j + 2))⁻¹ * ((b + t) / (b + x)) ^ j) :
    |∫ t in a..x, g t| ≤ M * b * ((1 + x / b) ^ j)⁻¹ := by
  have hb' := zero_lt_one.trans_le hb
  have hx := ha.trans hax
  calc
    |∫ t in a..x, g t| ≤ (M * ((1 + x / b) ^ j)⁻¹) * b := by
      apply abs_intervalIntegral_le_of_inv_one_add_div_sq hb' ha hax
      intro t ht
      have ht' := one_add_div_pos hb' (ha.trans ht.1)
      simpa only [time_ratio_eq hb' hx,
        inv_pow_mul_ratio_pow M ht'.ne' (one_add_div_pos hb' hx).ne' j] using h t ht
    _ = M * b * ((1 + x / b) ^ j)⁻¹ := by ring

/-- Unit-scale forcing gives forward Duhamel decay on scale `b` with no factor of `b`. -/
theorem abs_intervalIntegral_le_of_unit_time_decay
    {a b x M : ℝ} {g : ℝ → ℝ} (hb : 1 ≤ b) (ha : 0 ≤ a) (hax : a ≤ x) (j : ℕ)
    (h : ∀ t ∈ Icc a x,
      |g t| ≤ M * ((1 + t) ^ (j + 2))⁻¹ * ((b + t) / (b + x)) ^ j) :
    |∫ t in a..x, g t| ≤ M * ((1 + x / b) ^ j)⁻¹ := by
  have hb' := zero_lt_one.trans_le hb
  have hx := ha.trans hax
  have hM : 0 ≤ M := by
    have hpos : 0 < ((1 + a) ^ (j + 2))⁻¹ * ((b + a) / (b + x)) ^ j := by positivity
    exact nonneg_of_mul_nonneg_left
      (by simpa only [mul_assoc] using (abs_nonneg (g a)).trans (h a ⟨le_rfl, hax⟩)) hpos
  have hbound : ∀ t ∈ Icc a x, |g t| ≤ (M * ((1 + x / b) ^ j)⁻¹) * ((1 + t) ^ 2)⁻¹ := by
    intro t ht
    have ht' := ha.trans ht.1
    have hbase : 1 + t / b ≤ 1 + t :=
      add_le_add le_rfl ((div_le_iff₀ hb').2 (le_mul_of_one_le_right ht' hb))
    have hratio := div_le_div_of_nonneg_right hbase (one_add_div_pos hb' hx).le
    have hpow := pow_le_pow_left₀ (div_nonneg (one_add_div_pos hb' ht').le
      (one_add_div_pos hb' hx).le) hratio j
    have hu : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht'
    calc
      |g t| ≤ M * ((1 + t) ^ (j + 2))⁻¹ * ((1 + t / b) / (1 + x / b)) ^ j := by
        simpa only [time_ratio_eq hb' hx] using h t ht
      _ ≤ M * ((1 + t) ^ (j + 2))⁻¹ * ((1 + t) / (1 + x / b)) ^ j :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hM (inv_nonneg.mpr (pow_nonneg hu.le _)))
      _ = (M * ((1 + x / b) ^ j)⁻¹) * ((1 + t) ^ 2)⁻¹ :=
        inv_pow_mul_ratio_pow M hu.ne' (one_add_div_pos hb' hx).ne' j
  simpa only [mul_one] using
    abs_intervalIntegral_le_of_inv_one_add_div_sq (b := 1) zero_lt_one ha hax
      (by simpa only [div_one] using hbound)

/-- Backward tail decay for forcing on time scale `b`, with integrability and the exact
coefficient of the majorant. -/
theorem integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay
    {b x M : ℝ} {g : ℝ → ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hg : Continuous g) (j : ℕ)
    (h : ∀ t ∈ Ioi x, |g t| ≤ M * ((1 + t / b) ^ (j + 2))⁻¹) :
    IntegrableOn g (Ioi x) ∧
      |∫ t in Ioi x, g t| ≤ M * (b / (j + 1 : ℕ)) * ((1 + x / b) ^ (j + 1))⁻¹ := by
  have hderiv : ∀ t ∈ Ici x,
      HasDerivAt (fun s : ℝ => -(b / (j + 1 : ℕ)) * ((1 + s / b) ^ (j + 1))⁻¹)
        (((1 + t / b) ^ (j + 2))⁻¹) t :=
    fun _ ht => hasDerivAt_inv_one_add_div_pow hb (hx.trans ht) j
  have hnonneg : ∀ t ∈ Ioi x, 0 ≤ ((1 + t / b) ^ (j + 2))⁻¹ :=
    fun _ ht => inv_nonneg.mpr (pow_nonneg (one_add_div_pos hb (hx.trans ht.le)).le _)
  have hbase : Tendsto (fun t : ℝ => 1 + t / b) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hb)
  have hpower : Tendsto (fun t : ℝ => (1 + t / b) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero j)).comp hbase
  have hlim : Tendsto (fun t : ℝ => -(b / (j + 1 : ℕ)) * ((1 + t / b) ^ (j + 1))⁻¹)
      atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, mul_zero] using hpower.inv_tendsto_atTop.const_mul (-(b / (j + 1 : ℕ)))
  have hmajor := (integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim).const_mul M
  have hae : ∀ᵐ t ∂volume.restrict (Ioi x), ‖g t‖ ≤ M * ((1 + t / b) ^ (j + 2))⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs] using h t ht
  refine ⟨hmajor.mono' hg.aestronglyMeasurable hae, ?_⟩
  calc
    |∫ t in Ioi x, g t| ≤ ∫ t in Ioi x, M * ((1 + t / b) ^ (j + 2))⁻¹ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le hmajor hae
    _ = M * (b / (j + 1 : ℕ)) * ((1 + x / b) ^ (j + 1))⁻¹ := by
      rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim]
      ring

/-- Unit-scale backward tail decay with integrability and no time-scale factor. -/
theorem integrableOn_Ioi_and_abs_integral_le_of_unit_time_decay
    {x M : ℝ} {g : ℝ → ℝ} (hx : 0 ≤ x) (hg : Continuous g) (j : ℕ)
    (h : ∀ t ∈ Ioi x, |g t| ≤ M * ((1 + t) ^ (j + 2))⁻¹) :
    IntegrableOn g (Ioi x) ∧
      |∫ t in Ioi x, g t| ≤ (M / (j + 1 : ℕ)) * ((1 + x) ^ (j + 1))⁻¹ := by
  simpa only [div_one, mul_one_div, mul_one] using
    integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay (b := 1) zero_lt_one hx hg j
      (by simpa only [div_one] using h)

end NLW
