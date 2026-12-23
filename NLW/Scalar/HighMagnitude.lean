module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Scalar.CompactMagnitude
import NLW.Scalar.RayLog
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # High magnitude in the compact coordinate

The compact scalar equation preserves the endpoint at infinity. The inverse
coordinate on finite trajectories and the positive magnitude reconstructed
at infinity both obey the same oriented logarithmic action law.
-/

public section

open MeasureTheory Set

namespace NLW

private theorem absolutelyContinuousOnInterval_comp_Icc {f g : ℝ → ℝ} {a b A B : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc A B)) (hg : AbsolutelyContinuousOnInterval g a b)
    (hmap : MapsTo g (uIcc a b) (Icc A B)) :
    AbsolutelyContinuousOnInterval (fun x ↦ f (g x)) a b := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith (by decide) (convex_Icc A B) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval hmap hg

private theorem intervalIntegrable_of_ae_abs_le {f : ℝ → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable f volume) (hb : ∀ᵐ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hm.restrict ?_
  filter_upwards [ae_restrict_of_ae hb] with x hx
  simpa only [Real.norm_eq_abs] using hx.trans (le_abs_self C)

private theorem ae_abs_add_mul_le {e v : ℝ → ℝ} {δ E V : ℝ}
    (he : ∀ᵐ x, |e x| ≤ E) (hv : ∀ᵐ x, |v x| ≤ V) :
    ∀ᵐ x, |(δ + e x) * v x| ≤ (|δ| + E) * V := by
  filter_upwards [he, hv] with x hex hvx
  rw [abs_mul]
  exact mul_le_mul ((abs_add_le δ (e x)).trans (add_le_add_right hex _)) hvx
    (abs_nonneg _) (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans hex))

/-- The compact scalar equation propagates strict inequality from the endpoint
at infinity across every pair of times. -/
theorem compact_magnitude_eq_one_or_forall_lt_one {r f : ℝ → ℝ} {C : ℝ}
    (hr : ∀ a b, AbsolutelyContinuousOnInterval r a b)
    (hrange : ∀ x, r x ∈ Icc 0 1)
    (hf : ∀ᵐ x, |f x| ≤ C)
    (hode : ∀ᵐ x, deriv r x = r x * (1 - r x) * f x) :
    (∀ x, r x = 1) ∨ ∀ x, r x < 1 := by
  have hpair (a b : ℝ) (hab : a ≤ b) : r a < 1 ↔ r b < 1 := by
    refine compact_magnitude_lt_one_iff (C := C) hab (hr a b) (fun x _ ↦ hrange x) ?_
    filter_upwards [ae_restrict_of_ae hf, ae_restrict_of_ae hode] with x hfx hdx
    have hx := hrange x
    rw [hdx, abs_mul, abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
    calc
      r x * (1 - r x) * |f x| = (r x * |f x|) * (1 - r x) := by ring
      _ ≤ C * (1 - r x) := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg _) hx.2).trans hfx) (sub_nonneg.mpr hx.2)
  have hzero (x : ℝ) : r 0 < 1 ↔ r x < 1 := by
    rcases le_total 0 x with hx | hx
    · exact hpair 0 x hx
    · exact (hpair x 0 hx).symm
  by_cases h : r 0 < 1
  · exact Or.inr fun x ↦ (hzero x).mp h
  · exact Or.inl fun x ↦ (hrange x).2.antisymm (le_of_not_gt fun hx ↦ h ((hzero x).mpr hx))

/-- Inverting the compact coordinate preserves absolute continuity on each
interval where the coordinate stays strictly below one. -/
theorem absolutelyContinuousOnInterval_uncompact_magnitude {r : ℝ → ℝ} {s t : ℝ}
    (hr : AbsolutelyContinuousOnInterval r s t) (hfin : ∀ x ∈ uIcc s t, r x < 1) :
    AbsolutelyContinuousOnInterval (fun x ↦ r x / (1 - r x)) s t := by
  obtain ⟨y, hy, hmax⟩ := isCompact_uIcc.exists_isMaxOn
    ⟨s, left_mem_uIcc⟩ hr.continuousOn
  have hgap : 0 < 1 - r y := sub_pos.mpr (hfin y hy)
  have hmaps : MapsTo r (uIcc s t) (Iic (r y)) := isMaxOn_iff.mp hmax
  have hlip : LipschitzOnWith ⟨((1 - r y) ^ 2)⁻¹, inv_nonneg.mpr (sq_nonneg _)⟩
      (fun z : ℝ ↦ z / (1 - z)) (Iic (r y)) := by
    refine (lipschitzOnWith_iff_dist_le_mul (K := ⟨_, inv_nonneg.mpr (sq_nonneg (1 - r y))⟩)).mpr ?_
    intro x hx z hz
    have hxd : 1 - r y ≤ 1 - x := sub_le_sub_left (mem_Iic.mp hx) 1
    have hzd : 1 - r y ≤ 1 - z := sub_le_sub_left (mem_Iic.mp hz) 1
    have hxp := hgap.trans_le hxd
    have hzp := hgap.trans_le hzd
    have hdiff : x / (1 - x) - z / (1 - z) = (x - z) / ((1 - x) * (1 - z)) := by
      field_simp [hxp.ne', hzp.ne']
      ring
    have hprod : 0 < (1 - x) * (1 - z) := mul_pos hxp hzp
    have hsq : (1 - r y) ^ 2 ≤ (1 - x) * (1 - z) := by
      rw [pow_two]
      exact mul_le_mul hxd hzd hgap.le hxp.le
    rw [Real.dist_eq, Real.dist_eq]
    change |x / (1 - x) - z / (1 - z)| ≤ ((1 - r y) ^ 2)⁻¹ * |x - z|
    rw [hdiff, abs_div, abs_of_pos hprod]
    calc
      _ ≤ |x - z| / ((1 - r y) ^ 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hgap _) hsq
      _ = _ := by rw [div_eq_mul_inv, mul_comm |x - z|]
  exact hlip.comp_absolutelyContinuousOnInterval hmaps hr

/-- The inverse compact coordinate satisfies the multiplicative ray equation
at every point where the compact scalar equation holds below one. -/
theorem hasDerivAt_uncompact_magnitude {r : ℝ → ℝ} {f x : ℝ}
    (hr : HasDerivAt r (r x * (1 - r x) * f) x) (hx : r x < 1) :
    HasDerivAt (fun y ↦ r y / (1 - r y)) (f * (r x / (1 - r x))) x := by
  have hne : 1 - r x ≠ 0 := (sub_pos.mpr hx).ne'
  convert hr.fun_div (hr.const_sub 1) hne using 1
  field_simp
  ring

/-- Changing the constant part of the action adds the corresponding multiple
of the control integral, for either order of the endpoints. -/
theorem intervalIntegral_ray_action_eq_log_ratio_add {l e v : ℝ → ℝ} {c δ s t : ℝ}
    (hv : IntervalIntegrable v volume s t)
    (hq : IntervalIntegrable (fun x ↦ (δ + e x) * v x) volume s t)
    (hlog : Real.log (l t / l s) = ∫ x in s..t, (δ + e x) * v x) :
    (∫ x in s..t, (2 * c + e x) * v x) =
      Real.log (l t / l s) + (2 * c - δ) * (∫ x in s..t, v x) := by
  have hsplit (x : ℝ) : (2 * c + e x) * v x =
      (δ + e x) * v x + (2 * c - δ) * v x := by ring
  simp only [hsplit, intervalIntegral.integral_add hq (hv.const_mul (2 * c - δ)),
    intervalIntegral.integral_const_mul, hlog]

/-- Integrating the logarithmic rate reconstructs a positive locally absolutely
continuous magnitude from any positive initial magnitude at any starting time.
Its logarithmic ratio equals the rate integral between arbitrary times. -/
theorem reconstructed_magnitude_log_ratio {f : ℝ → ℝ} {a L : ℝ}
    (hL : 0 < L) (hf : ∀ s t, IntervalIntegrable f volume s t) :
    let l : ℝ → ℝ := fun x ↦ L * Real.exp (∫ y in a..x, f y)
    l a = L ∧ (∀ x, 0 < l x) ∧ (∀ s t, AbsolutelyContinuousOnInterval l s t) ∧
      ∀ s t, Real.log (l t / l s) = ∫ x in s..t, f x := by
  dsimp only
  refine ⟨by simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one],
    fun x ↦ mul_pos hL (Real.exp_pos _), ?_, ?_⟩
  · intro s t
    have hF : AbsolutelyContinuousOnInterval (fun x ↦ ∫ y in a..x, f y) s t := by
      have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ ∫ y in a..s, f y) s t :=
        (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
      refine (hconst.add ((hf s t).absolutelyContinuousOnInterval_intervalIntegral
        left_mem_uIcc)).congr ?_
      intro x _
      exact intervalIntegral.integral_add_adjacent_intervals (hf a s) (hf s x)
    obtain ⟨C, hC⟩ := hF.exists_bound
    refine (absolutelyContinuousOnInterval_comp_Icc (A := -C) (B := C)
      Real.contDiff_exp.contDiffOn hF ?_).const_mul L
    intro x hx
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hC x hx)
  · intro s t
    rw [Real.log_div (mul_pos hL (Real.exp_pos _)).ne' (mul_pos hL (Real.exp_pos _)).ne',
      Real.log_mul hL.ne' (Real.exp_pos _).ne', Real.log_mul hL.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (hf a t) (hf a s)

/-- The high-magnitude dichotomy for bounded measurable rates and controls.
At infinity the reconstruction works from arbitrary positive initial data.
In the finite branch the inverse compact coordinate has the stated lower
bound and is locally absolutely continuous. Both branches give the same
action law for all pairs of times. -/
theorem high_magnitude_dichotomy {r e v : ℝ → ℝ} {r₀ δ c E V : ℝ}
    (hr : ∀ s t, AbsolutelyContinuousOnInterval r s t)
    (hr₀ : 0 < r₀) (hrange : ∀ x, r x ∈ Icc r₀ 1)
    (he : Measurable e) (hv : Measurable v)
    (hE : ∀ᵐ x, |e x| ≤ E) (hV : ∀ᵐ x, |v x| ≤ V)
    (hode : ∀ᵐ x, deriv r x = r x * (1 - r x) * (δ + e x) * v x) :
    ((∀ x, r x = 1) ∧ ∀ a L : ℝ, 0 < L →
      let l : ℝ → ℝ := fun x ↦ L * Real.exp (∫ y in a..x, (δ + e y) * v y)
      l a = L ∧ (∀ x, 0 < l x) ∧ (∀ s t, AbsolutelyContinuousOnInterval l s t) ∧
        ∀ s t, (∫ x in s..t, (2 * c + e x) * v x) =
          Real.log (l t / l s) + (2 * c - δ) * (∫ x in s..t, v x)) ∨
    ((∀ x, r x < 1) ∧
      let l : ℝ → ℝ := fun x ↦ r x / (1 - r x)
      (∀ x, r₀ / (1 - r₀) ≤ l x) ∧ (∀ s t, AbsolutelyContinuousOnInterval l s t) ∧
        ∀ s t, (∫ x in s..t, (2 * c + e x) * v x) =
          Real.log (l t / l s) + (2 * c - δ) * (∫ x in s..t, v x)) := by
  have hqbound := ae_abs_add_mul_le (δ := δ) hE hV
  have hqint := intervalIntegrable_of_ae_abs_le
    (((measurable_const.add he).mul hv).aestronglyMeasurable (μ := volume)) hqbound
  have hvint := intervalIntegrable_of_ae_abs_le hv.aestronglyMeasurable hV
  have hode' : ∀ᵐ x, deriv r x = r x * (1 - r x) * ((δ + e x) * v x) := by
    filter_upwards [hode] with x hx
    rw [hx, mul_assoc (r x * (1 - r x))]
  rcases compact_magnitude_eq_one_or_forall_lt_one hr
    (fun x ↦ ⟨hr₀.le.trans (hrange x).1, (hrange x).2⟩) hqbound hode' with hinf | hfin
  · refine Or.inl ⟨hinf, fun a L hL ↦ ?_⟩
    obtain ⟨hinit, hpos, hac, hlog⟩ := reconstructed_magnitude_log_ratio (a := a) hL hqint
    exact ⟨hinit, hpos, hac, fun s t ↦
      intervalIntegral_ray_action_eq_log_ratio_add
        (c := c) (l := fun x ↦ L * Real.exp (∫ y in a..x, (δ + e y) * v y))
        (hvint s t) (hqint s t) (hlog s t)⟩
  · have hlac (s t : ℝ) :=
      absolutelyContinuousOnInterval_uncompact_magnitude (hr s t) (fun x _ ↦ hfin x)
    refine Or.inr ⟨hfin, ?_, hlac, fun s t ↦
      intervalIntegral_ray_action_eq_log_ratio_add
        (c := c) (l := fun x ↦ r x / (1 - r x)) (hvint s t) (hqint s t) ?_⟩
    · intro x
      calc
        r₀ / (1 - r₀) ≤ r₀ / (1 - r x) := div_le_div_of_nonneg_left hr₀.le
          (sub_pos.mpr (hfin x)) (sub_le_sub_left (hrange x).1 1)
        _ ≤ r x / (1 - r x) := div_le_div_of_nonneg_right (hrange x).1 (sub_pos.mpr (hfin x)).le
    · refine ray_log_ratio_eq_integral_of_absolutelyContinuousOnInterval (hlac s t)
        (fun x _ ↦ div_pos (hr₀.trans_le (hrange x).1) (sub_pos.mpr (hfin x))) ?_
      have hdiff : ∀ᵐ x ∂volume.restrict (uIcc s t), DifferentiableAt ℝ r x := by
        filter_upwards [ae_restrict_of_ae (hr s t).ae_differentiableAt,
          ae_restrict_mem (μ := volume) measurableSet_uIcc] with x hx hmem
        exact hx hmem
      filter_upwards [hdiff, ae_restrict_of_ae hode'] with x hdx hox
      have hd := hdx.hasDerivAt
      rw [hox] at hd
      exact hasDerivAt_uncompact_magnitude hd (hfin x)

end NLW
