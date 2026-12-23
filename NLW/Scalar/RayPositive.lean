module

public import NLW.Scalar.RayLog
public import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive weighted averages on rays

The logarithmic endpoint identity controls the weighted average along a forward ray
whose magnitude stays bounded and returns arbitrarily late above a positive threshold.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

variable {k e v : ℝ → ℝ} {c δ t : ℝ}

/-- Changing the constant part of the logarithmic rate adds a multiple of the control integral. -/
theorem ray_weighted_integral_eq_log_ratio_add
    (hv : IntervalIntegrable v volume 0 t)
    (hrate : IntervalIntegrable (fun s ↦ (δ + e s) * v s) volume 0 t)
    (hlog : Real.log (k t / k 0) = ∫ s in 0..t, (δ + e s) * v s) :
    (∫ s in 0..t, (2 * c + e s) * v s) =
      Real.log (k t / k 0) + (2 * c - δ) * (∫ s in 0..t, v s) := by
  have hsplit (s : ℝ) : (2 * c + e s) * v s =
      (δ + e s) * v s + (2 * c - δ) * v s := by ring
  simp only [hsplit, intervalIntegral.integral_add hrate (hv.const_mul (2 * c - δ)),
    intervalIntegral.integral_const_mul, hlog]

/-- The real limsup of the weighted average dominates the control liminf scaled by
`2 * c - δ`. Local interval integrability of the log-rate suffices. The bounded magnitude
supplies the eventual upper bound for the weighted averages. -/
theorem mul_liminf_control_average_le_limsup_ray_weighted_average
    {K V : ℝ} (hkpos : ∀ s ≥ 0, 0 < k s) (hkbound : ∀ s ≥ 0, k s ≤ K)
    (hknz : ¬ Tendsto k atTop (𝓝 0))
    (hvmeas : AEStronglyMeasurable v volume) (hvbound : ∀ s ≥ 0, |v s| ≤ V)
    (hrate : ∀ s ≥ 0, IntervalIntegrable (fun r ↦ (δ + e r) * v r) volume 0 s)
    (hlog : ∀ s ≥ 0, Real.log (k s / k 0) = ∫ r in 0..s, (δ + e r) * v r)
    (hcoeff : 0 < 2 * c - δ) :
    (2 * c - δ) * liminf (fun s ↦ (∫ r in 0..s, v r) / s) atTop ≤
      limsup (fun s ↦ (∫ r in 0..s, (2 * c + e r) * v r) / s) atTop := by
  let A (s : ℝ) := (∫ r in 0..s, v r) / s
  let B (s : ℝ) := (∫ r in 0..s, (2 * c + e r) * v r) / s
  change (2 * c - δ) * liminf A atTop ≤ limsup B atTop
  have hk0 := hkpos 0 le_rfl
  have hV : 0 ≤ V := (abs_nonneg (v 0)).trans (hvbound 0 le_rfl)
  have hvnorm (s : ℝ) (hs : 0 ≤ s) (r : ℝ) (hr : r ∈ uIoc 0 s) : ‖v r‖ ≤ V := by
    rw [uIoc_of_le hs] at hr
    exact hvbound r hr.1.le
  have hvint (s : ℝ) (hs : 0 ≤ s) : IntervalIntegrable v volume 0 s := by
    refine (intervalIntegrable_const (c := V)).mono_fun hvmeas.restrict ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with r hr
    simpa only [Real.norm_of_nonneg hV] using hvnorm s hs r hr
  have hA (s : ℝ) (hs : 0 < s) : |A s| ≤ V := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (hvnorm s hs.le)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs] at h
    simpa only [A, abs_div, abs_of_pos hs] using (div_le_iff₀ hs).2 h
  have hlower : atTop.IsBoundedUnder (· ≥ ·) A :=
    ⟨-V, (eventually_gt_atTop 0).mono fun s hs ↦ (abs_le.mp (hA s hs)).1⟩
  have hB (s : ℝ) (hs : 0 ≤ s) :
      B s = Real.log (k s / k 0) / s + (2 * c - δ) * A s := by
    dsimp only [A, B]
    rw [ray_weighted_integral_eq_log_ratio_add (hvint s hs) (hrate s hs) (hlog s hs),
      add_div, mul_div_assoc]
  have hpos : ∀ᶠ s : ℝ in atTop, 0 < s := eventually_gt_atTop 0
  have hconst (L : ℝ) : Tendsto (fun s : ℝ ↦ L / s) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul L
  have hupper : atTop.IsBoundedUnder (· ≤ ·) B := by
    refine ⟨1 + (2 * c - δ) * V, ?_⟩
    change ∀ᶠ s : ℝ in atTop, B s ≤ 1 + (2 * c - δ) * V
    have hlogupper := (tendsto_order.mp (hconst (Real.log (K / k 0)))).2 1 zero_lt_one
    filter_upwards [hpos, hlogupper] with s hs hslog
    have hlogs := Real.log_le_log (div_pos (hkpos s hs.le) hk0)
      (div_le_div_of_nonneg_right (hkbound s hs.le) hk0.le)
    rw [hB s hs.le]
    exact add_le_add
      ((div_le_div_of_nonneg_right hlogs hs.le).trans hslog.le)
      (mul_le_mul_of_nonneg_left (abs_le.mp (hA s hs)).2 hcoeff.le)
  have hreturn : ∃ ε > 0, ∃ᶠ s in atTop, ε ≤ k s := by
    by_contra! h
    apply hknz
    refine tendsto_order.mpr ⟨?_, h⟩
    intro a ha
    exact hpos.mono fun s hs ↦ ha.trans (hkpos s hs.le)
  obtain ⟨ε, hε, hreturn⟩ := hreturn
  refine le_of_forall_lt fun b hb ↦ ?_
  have hbdiv : b / (2 * c - δ) < liminf A atTop :=
    (div_lt_iff₀ hcoeff).2 (by rw [mul_comm]; exact hb)
  obtain ⟨a, hab, ha⟩ := exists_between hbdiv
  have havg := eventually_lt_of_lt_liminf ha hlower
  have hmargin : b < (2 * c - δ) * a := by
    simpa only [mul_comm] using (div_lt_iff₀ hcoeff).1 hab
  obtain ⟨d, hbd, hd⟩ := exists_between hmargin
  have hloglower := (tendsto_order.mp (hconst (Real.log (ε / k 0)))).1
    (d - (2 * c - δ) * a) (sub_neg.mpr hd)
  refine hbd.trans_le (le_limsup_of_frequently_le ?_ hupper)
  refine (hreturn.and_eventually (hpos.and (havg.and hloglower))).mono ?_
  rintro s ⟨hks, hst, hva, hsl⟩
  have hlogs := Real.log_le_log (div_pos hε hk0) (div_le_div_of_nonneg_right hks hk0.le)
  have hfirst := hsl.trans_le (div_le_div_of_nonneg_right hlogs hst.le)
  have hsecond := mul_lt_mul_of_pos_left hva hcoeff
  rw [hB s hst.le]
  linarith only [hfirst, hsecond]

/-- A positive control liminf forces a strictly positive weighted limsup in the positive
magnitude case of the ray argument. -/
theorem ray_weighted_average_limsup_pos_of_log_ratio
    {K V : ℝ} (hkpos : ∀ s ≥ 0, 0 < k s) (hkbound : ∀ s ≥ 0, k s ≤ K)
    (hknz : ¬ Tendsto k atTop (𝓝 0))
    (hvmeas : AEStronglyMeasurable v volume) (hvbound : ∀ s ≥ 0, |v s| ≤ V)
    (hrate : ∀ s ≥ 0, IntervalIntegrable (fun r ↦ (δ + e r) * v r) volume 0 s)
    (hlog : ∀ s ≥ 0, Real.log (k s / k 0) = ∫ r in 0..s, (δ + e r) * v r)
    (hc : 3 / 4 ≤ c) (hδ : δ < 1)
    (havg : 0 < liminf (fun s ↦ (∫ r in 0..s, v r) / s) atTop) :
    0 < limsup (fun s ↦ (∫ r in 0..s, (2 * c + e r) * v r) / s) atTop := by
  have hcoeff : 0 < 2 * c - δ := by linarith only [hc, hδ]
  exact (mul_pos hcoeff havg).trans_le
    (mul_liminf_control_average_le_limsup_ray_weighted_average
      hkpos hkbound hknz hvmeas hvbound hrate hlog hcoeff)

/-- The positive weighted limsup for locally absolutely continuous ray magnitudes
satisfying the multiplicative ray equation almost everywhere on forward intervals. -/
theorem ray_weighted_average_limsup_pos_of_absolutelyContinuousOnInterval
    {K V : ℝ} (hkpos : ∀ s ≥ 0, 0 < k s) (hkbound : ∀ s ≥ 0, k s ≤ K)
    (hknz : ¬ Tendsto k atTop (𝓝 0))
    (hvmeas : AEStronglyMeasurable v volume) (hvbound : ∀ s ≥ 0, |v s| ≤ V)
    (hkac : ∀ s ≥ 0, AbsolutelyContinuousOnInterval k 0 s)
    (hkd : ∀ s ≥ 0, ∀ᵐ r ∂volume.restrict (uIcc 0 s),
      HasDerivAt k ((δ + e r) * v r * k r) r)
    (hc : 3 / 4 ≤ c) (hδ : δ < 1)
    (havg : 0 < liminf (fun s ↦ (∫ r in 0..s, v r) / s) atTop) :
    0 < limsup (fun s ↦ (∫ r in 0..s, (2 * c + e r) * v r) / s) atTop := by
  have hkpos_interval (s : ℝ) (hs : 0 ≤ s) (r : ℝ) (hr : r ∈ uIcc 0 s) : 0 < k r := by
    rw [uIcc_of_le hs] at hr
    exact hkpos r hr.1
  refine ray_weighted_average_limsup_pos_of_log_ratio
    hkpos hkbound hknz hvmeas hvbound ?_ ?_ hc hδ havg
  · intro s hs
    have hinv : ContinuousOn (fun r ↦ (k r)⁻¹) (uIcc 0 s) :=
      (hkac s hs).continuousOn.inv₀ fun r hr ↦ (hkpos_interval s hs r hr).ne'
    refine ((hkac s hs).intervalIntegrable_deriv.mul_continuousOn hinv).congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc (hkd s hs),
      ae_restrict_mem (μ := volume) measurableSet_uIoc] with r hdr hr
    exact congrArg (fun x ↦ x * (k r)⁻¹) hdr.deriv |>.trans
      (mul_inv_cancel_right₀ (hkpos_interval s hs r (uIoc_subset_uIcc hr)).ne' _)
  · intro s hs
    exact ray_log_ratio_eq_integral_of_absolutelyContinuousOnInterval
      (hkac s hs) (hkpos_interval s hs) (hkd s hs)

end NLW
