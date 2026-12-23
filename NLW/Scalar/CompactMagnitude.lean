module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Ring

/-! # Compactified ray magnitude

The compact coordinate of a positive magnitude `l` is `l / (1 + l)`. For an
absolutely continuous path in this coordinate, an almost-everywhere velocity bound
by a constant times the gap to one gives exponential bounds on that gap.
-/

public section

open MeasureTheory Set

namespace NLW

/-- The quotient rule gives the compact-coordinate velocity from the multiplicative
magnitude equation. -/
theorem hasDerivAt_compact_magnitude {l v e : ℝ → ℝ} {δ t : ℝ}
    (hl : HasDerivAt l (l t * v t * (δ + e t)) t) (hpos : 0 < l t) :
    HasDerivAt (fun s ↦ l s / (1 + l s)) (l t / (1 + l t) ^ 2 * v t * (δ + e t)) t := by
  have hden : 1 + l t ≠ 0 := (add_pos zero_lt_one hpos).ne'
  have hnum : l t * v t * (δ + e t) * (1 + l t) - l t * (l t * v t * (δ + e t)) =
      l t * v t * (δ + e t) := by ring
  simpa only [hnum, div_mul_eq_mul_div] using hl.fun_div (hl.const_add 1) hden

/-- A bound on the logarithmic rate gives a velocity bound proportional to the gap
from the compact coordinate to one. -/
theorem abs_compact_magnitude_velocity_le {l q C : ℝ} (hl : 0 ≤ l) (hq : |q| ≤ C) :
    |l / (1 + l) ^ 2 * q| ≤ C * (1 - l / (1 + l)) := by
  have hd : 0 < 1 + l := add_pos_of_pos_of_nonneg zero_lt_one hl
  have hcoord : l / (1 + l) ≤ 1 := (div_le_one hd).2 (le_add_of_nonneg_left zero_le_one)
  have hgap : 1 - l / (1 + l) = 1 / (1 + l) := calc
    _ = (1 + l) / (1 + l) - l / (1 + l) := by rw [div_self hd.ne']
    _ = _ := by rw [← sub_div, add_sub_cancel_right]
  have hfactor : l / (1 + l) ^ 2 ≤ 1 / (1 + l) := by
    rw [pow_two, ← div_div]
    exact div_le_div_of_nonneg_right hcoord hd.le
  rw [abs_mul, abs_of_nonneg (div_nonneg hl (sq_nonneg _)), hgap, mul_comm C]
  exact (mul_le_mul_of_nonneg_left hq (div_nonneg hl (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hfactor ((abs_nonneg q).trans hq))

private theorem mul_exp_neg_le_of_ae_hasDerivAt {g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hvel : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ d, HasDerivAt g d t ∧ -(k * g t) ≤ d) :
    g a * Real.exp (-(k * (b - a))) ≤ g b := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (k * (t - a))
  have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ k * (t - a)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hE : ContDiff ℝ 1 E := hlin.exp
  have hEg : AbsolutelyContinuousOnInterval (fun t ↦ E t * g t) a b :=
    hE.contDiffOn.absolutelyContinuousOnInterval.fun_mul hg
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv (fun s ↦ E s * g s) t := by
    filter_upwards [hvel] with t ht
    obtain ⟨d, hd, hle⟩ := ht
    have hEt : HasDerivAt E (E t * k) t := by
      simpa only [E, id_eq, mul_one] using (((hasDerivAt_id t).sub_const a).const_mul k).exp
    rw [(hEt.fun_mul hd).deriv]
    change 0 ≤ E t * k * g t + E t * d
    rw [mul_assoc, ← mul_add]
    apply mul_nonneg (Real.exp_pos _).le
    simpa only [sub_neg_eq_add, add_comm] using sub_nonneg.mpr hle
  have hint := intervalIntegral.integral_mono_ae_restrict hab
    (intervalIntegrable_const (c := (0 : ℝ))) hEg.intervalIntegrable_deriv hderiv
  rw [intervalIntegral.integral_zero, hEg.integral_deriv_eq_sub] at hint
  have hend := sub_nonneg.mp hint
  simp only [E, sub_self, mul_zero, Real.exp_zero, one_mul] at hend
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (mul_comm (g b) _ ▸ hend)

/-- Two-sided exponential control of the gap to the infinite endpoint. The derivative
inequality is required almost everywhere on the time interval. -/
theorem compact_magnitude_gap_bounds {r : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hr : AbsolutelyContinuousOnInterval r a b)
    (hvel : ∀ᵐ t ∂volume.restrict (Icc a b), |deriv r t| ≤ C * (1 - r t)) :
    (1 - r a) * Real.exp (-(C * (b - a))) ≤ 1 - r b ∧
      1 - r b ≤ (1 - r a) * Real.exp (C * (b - a)) := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) a b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have hdiff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ r t := by
    filter_upwards [ae_restrict_of_ae hr.ae_differentiableAt,
      ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact ht (Icc_subset_uIcc hmem)
  constructor
  · apply mul_exp_neg_le_of_ae_hasDerivAt (k := C) hab (hconst.fun_sub hr)
    filter_upwards [hvel, hdiff] with t hv hd
    exact ⟨-deriv r t, hd.hasDerivAt.const_sub 1, neg_le_neg (abs_le.mp hv).2⟩
  · have h := mul_exp_neg_le_of_ae_hasDerivAt (k := -C) hab (hr.fun_sub hconst) (by
      filter_upwards [hvel, hdiff] with t hv hd
      refine ⟨deriv r t, hd.hasDerivAt.sub_const 1, ?_⟩
      convert (abs_le.mp hv).1 using 1
      ring)
    rw [neg_mul, neg_neg] at h
    calc
      1 - r b = -(r b - 1) := by ring
      _ ≤ -((r a - 1) * Real.exp (C * (b - a))) := neg_le_neg h
      _ = (1 - r a) * Real.exp (C * (b - a)) := by ring

/-- An absolutely continuous compactified path in `[0, 1]` cannot cross between
finite magnitude and the infinite endpoint during a bounded time interval. -/
theorem compact_magnitude_lt_one_iff {r : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hr : AbsolutelyContinuousOnInterval r a b)
    (hrange : MapsTo r (Icc a b) (Icc 0 1))
    (hvel : ∀ᵐ t ∂volume.restrict (Icc a b), |deriv r t| ≤ C * (1 - r t)) :
    r a < 1 ↔ r b < 1 := by
  obtain ⟨hlower, hupper⟩ := compact_magnitude_gap_bounds hab hr hvel
  constructor
  · intro ha
    exact sub_pos.mp ((mul_pos (sub_pos.mpr ha) (Real.exp_pos _)).trans_le hlower)
  · intro hb
    have hpos : 0 < (1 - r a) * Real.exp (C * (b - a)) :=
      (sub_pos.mpr hb).trans_le hupper
    by_contra! h
    have heq : r a = 1 := h.antisymm' (hrange (left_mem_Icc.mpr hab)).2
    rw [heq, sub_self, zero_mul] at hpos
    exact (lt_irrefl 0) hpos

end NLW
