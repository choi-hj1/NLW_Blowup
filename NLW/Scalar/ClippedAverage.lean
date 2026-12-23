module

public import NLW.Scalar.RayClipping
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
import NLW.Scalar.SmallMotion
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time averages outside the ray core

Integrate the radial small-motion inequality against the outer-range indicator.
The clipped coordinate controls the endpoint term, and Cauchy–Schwarz controls
the integral of the square root.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- Cauchy–Schwarz on a finite interval for the square root of a nonnegative
integrable function. The square root itself is interval integrable. -/
theorem intervalIntegral_sqrt_le_sqrt_length_mul {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ f t) :
    IntervalIntegrable (fun t ↦ √(f t)) volume a b ∧
      (∫ t in a..b, √(f t)) ≤ √((b - a) * ∫ t in a..b, f t) := by
  have hsub : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  have hs : IntervalIntegrable (fun t ↦ √(f t)) volume a b := by
    refine (hf.add (intervalIntegrable_const (c := (1 : ℝ)))).mono_fun'
      hf.def'.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hn] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change √(f t) ≤ f t + 1
    nlinarith only [sq_nonneg (√(f t) - 1), Real.sq_sqrt ht]
  refine ⟨hs, ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let m := (∫ t in a..b, √(f t)) / (b - a)
  have hm : m * (b - a) = ∫ t in a..b, √(f t) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
  have hsq : 0 ≤ ∫ t in a..b, f t - 2 * m * √(f t) + m ^ 2 := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    filter_upwards [hn] with t ht
    change 0 ≤ f t - 2 * m * √(f t) + m ^ 2
    nlinarith only [sq_nonneg (√(f t) - m), Real.sq_sqrt ht]
  rw [intervalIntegral.integral_add (hf.sub (hs.const_mul (2 * m)))
      (intervalIntegrable_const (c := m ^ 2)),
    intervalIntegral.integral_sub hf (hs.const_mul (2 * m)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    ← hm] at hsq
  have hbound : m ^ 2 * (b - a) ≤ ∫ t in a..b, f t := by linarith only [hsq]
  have hbound' := mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hab)
  rw [← hm]
  exact (le_abs_self _).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by convert hbound' using 1 <;> ring))

/-- The closed outer range and the strict clipping range give the same
derivative almost everywhere on the interval, including a ray that spends
positive time at the clipping level. -/
theorem ae_indicator_deriv_le_eq_lt {κ : ℝ → ℝ} {a b K : ℝ}
    (hκ : AbsolutelyContinuousOnInterval κ a b) :
    ∀ᵐ t : ℝ, t ∈ uIcc a b →
      {s | κ s ≤ K}.indicator (deriv κ) t = {s | κ s < K}.indicator (deriv κ) t := by
  filter_upwards [ae_hasDerivAt_zero_on_level hκ K] with t hzero ht
  rcases lt_trichotomy (κ t) K with hlt | heq | hgt
  · rw [indicator_of_mem (show t ∈ {s | κ s ≤ K} from hlt.le),
      indicator_of_mem (show t ∈ {s | κ s < K} from hlt)]
  · rw [indicator_of_mem (show t ∈ {s | κ s ≤ K} from heq.le),
      indicator_of_notMem (show t ∉ {s | κ s < K} from heq.not_lt),
      (hzero ht heq).1.deriv]
  · rw [indicator_of_notMem (show t ∉ {s | κ s ≤ K} from hgt.not_ge),
      indicator_of_notMem (show t ∉ {s | κ s < K} from hgt.asymm)]

/-- Integrate the lower radial small-motion inequality over the closed outer
range. The two bounds use the same clipped endpoint budget and retain the
integral of the absolute time error. Here `δ` bounds the radial phase error,
and `ε` bounds the positive part of `P`. -/
theorem clipped_outer_integral_le
    {κ J R P e : ℝ → ℝ} {a b L K ε δ : ℝ} (hab : a ≤ b)
    (hκ : AbsolutelyContinuousOnInterval κ a b) (hκm : Measurable κ)
    (ha : L ≤ κ a) (hb : L ≤ κ b)
    (hJm : Measurable J) (hRm : Measurable R) (hPm : Measurable P)
    (he : IntervalIntegrable e volume a b) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hsmall : ∀ᵐ t ∂volume.restrict (Icc a b), κ t ≤ K →
      0 ≤ J t ∧ 0 < R t ∧ P t ≤ ε ∧
        (J t / R t) / 4 - P t - (δ + e t) ≤ deriv κ t) :
    let F := {t | κ t ≤ K}.indicator (fun t ↦ J t / R t + |P t|)
    let B := 4 * (K - min L K + (2 * ε + δ) * (b - a) + ∫ t in a..b, |e t|)
    IntervalIntegrable F volume a b ∧
      IntervalIntegrable (fun t ↦ √(F t)) volume a b ∧
      (∫ t in a..b, F t) ≤ B ∧
      (∫ t in a..b, √(F t)) ≤ √((b - a) * B) := by
  dsimp only
  let S := {t | κ t ≤ K}
  let F := S.indicator (fun t ↦ J t / R t + |P t|)
  let d := S.indicator (deriv κ)
  let g := fun t ↦ 4 * ((d t + (2 * ε + δ)) + |e t|)
  have hS : MeasurableSet S := measurableSet_le hκm measurable_const
  have hFm : Measurable F := ((hJm.div hRm).add (continuous_abs.measurable.comp hPm)).indicator hS
  have hsub : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  have hdEq : ∀ᵐ t : ℝ, t ∈ uIoc a b →
      d t = {s | κ s < K}.indicator (deriv κ) t := by
    filter_upwards [ae_indicator_deriv_le_eq_lt (K := K) hκ] with t ht hmem
    exact ht (uIoc_subset_uIcc hmem)
  have hd : IntervalIntegrable d volume a b :=
    (intervalIntegrable_indicator_deriv_lt hκ K).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hdEq.mono fun _ ht hm ↦ (ht hm).symm))
  have hg : IntervalIntegrable g volume a b :=
    ((hd.add intervalIntegrable_const).add he.abs).const_mul 4
  have hpoint : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ F t ∧ F t ≤ g t := by
    filter_upwards [hsmall] with t ht
    by_cases hout : t ∈ S
    · obtain ⟨hJ, hR, hP, hrad⟩ := ht hout
      have hgap := ray_small_motion_gap_abs_le hε hP hrad
      rw [show F t = _ from indicator_of_mem hout _]
      refine ⟨add_nonneg (div_nonneg hJ hR.le) (abs_nonneg _), ?_⟩
      dsimp [g, d]
      rw [indicator_of_mem hout]
      linarith only [hgap, le_abs_self (e t)]
    · have hFzero : F t = 0 := indicator_of_notMem hout _
      rw [hFzero]
      refine ⟨le_rfl, ?_⟩
      dsimp [g, d]
      rw [indicator_of_notMem hout]
      linarith only [hε, hδ, abs_nonneg (e t)]
  have hFn := hpoint.mono fun _ ht ↦ ht.1
  have hF : IntervalIntegrable F volume a b := by
    refine hg.mono_fun' hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hpoint] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  have hm := intervalIntegral.integral_mono_ae_restrict hab hF hg
    (hpoint.mono fun _ ht ↦ ht.2)
  have hdInt : (∫ t in a..b, d t) = min (κ b) K - min (κ a) K :=
    (intervalIntegral.integral_congr_ae hdEq).trans (integral_indicator_deriv_lt_eq_min_sub hκ K)
  dsimp [g] at hm
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hd.add intervalIntegrable_const) he.abs,
    intervalIntegral.integral_add hd intervalIntegrable_const,
    hdInt, intervalIntegral.integral_const, smul_eq_mul] at hm
  have hB : (∫ t in a..b, F t) ≤
      4 * (K - min L K + (2 * ε + δ) * (b - a) + ∫ t in a..b, |e t|) := by
    have hend := (le_abs_self _).trans (abs_min_const_sub_min_const_le (K := K) ha hb)
    linarith only [hm, hend]
  obtain ⟨hs, hsbound⟩ := intervalIntegral_sqrt_le_sqrt_length_mul hab hF hFn
  exact ⟨hF, hs, hB, hsbound.trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hab)))⟩

private theorem intervalIntegrable_of_ae_abs_bounded {e : ℝ → ℝ} {M : ℝ}
    (he : AEMeasurable e volume) (hM : ∀ᵐ t, |e t| ≤ M) (a b : ℝ) :
    IntervalIntegrable e volume a b := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne he.aestronglyMeasurable
  exact ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hM)

/-- The mean absolute value of a bounded measurable error tending to zero
vanishes on each future ray. -/
theorem tendsto_intervalIntegral_abs_div_atTop_zero {e : ℝ → ℝ} {M : ℝ}
    (he : AEMeasurable e volume) (hM : ∀ᵐ t, |e t| ≤ M)
    (hzero : Tendsto e atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun T ↦ (∫ t in a..a + T, |e t|) / T) atTop (𝓝 0) := by
  have hint (b c : ℝ) : IntervalIntegrable (fun t ↦ |e t|) volume b c :=
    (intervalIntegrable_of_ae_abs_bounded he hM b c).abs
  have hnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ (∫ t in a..a + T, |e t|) / T := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact div_nonneg (intervalIntegral.integral_nonneg (le_add_of_nonneg_right hT)
      (fun t _ ↦ abs_nonneg (e t))) hT
  apply tendsto_order.2
  refine ⟨fun c hc ↦ hnonneg.mono (fun _ h ↦ hc.trans_le h), ?_⟩
  intro c hc
  have habs : Tendsto (fun t ↦ |e t|) atTop (𝓝 0) := by
    simpa only [abs_zero, Function.comp_def] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.comp hzero
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1
    (habs.eventually_lt_const (show 0 < c / 2 by linarith only [hc]))
  let b := max a b₀
  have hab : a ≤ b := le_max_left _ _
  let C := ∫ t in a..b, |e t|
  have hC : Tendsto (fun T : ℝ ↦ C / T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0)).const_mul C
  filter_upwards [eventually_ge_atTop (b - a), eventually_gt_atTop (0 : ℝ),
    hC.eventually_lt_const (show 0 < c / 2 by linarith only [hc])] with T hT hpos hCT
  have hbt : b ≤ a + T := by linarith only [hT]
  have htail : (∫ t in b..a + T, |e t|) ≤ c / 2 * T := by
    calc
      (∫ t in b..a + T, |e t|) ≤ ∫ _ in b..a + T, c / 2 :=
        intervalIntegral.integral_mono_on hbt (hint _ _) intervalIntegrable_const
          (fun t ht ↦ (hb₀ t ((le_max_right a b₀).trans ht.1)).le)
      _ = (a + T - b) * (c / 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ c / 2 * T := by
        rw [mul_comm (c / 2)]
        exact mul_le_mul_of_nonneg_right (by linarith only [hab]) (by linarith only [hc])
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b (a + T))
  change C + (∫ t in b..a + T, |e t|) = (∫ t in a..a + T, |e t|) at hsplit
  exact (div_lt_iff₀ hpos).2 (by linarith only [htail, hsplit, (div_lt_iff₀ hpos).1 hCT])

private theorem limsup_le_of_eventually_le_of_tendsto {f g : ℝ → ℝ} {c : ℝ}
    (hn : ∀ᶠ T in atTop, 0 ≤ f T) (hfg : ∀ᶠ T in atTop, f T ≤ g T)
    (hg : Tendsto g atTop (𝓝 c)) : limsup f atTop ≤ c := by
  apply le_of_not_gt
  intro hc
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  have hd' : ∀ᶠ T in atTop, f T ≤ d :=
    (hfg.and (hg.eventually_lt_const hcd)).mono fun _ h ↦ h.1.trans h.2.le
  exact hd.not_ge (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hn) hd')

/-- The upper averages of the outer gap and its square root are bounded by
`4 * (2 * ε + δ)` and its square root. The bounded time error drops out as the
averaging length tends to infinity. -/
theorem limsup_clipped_outer_average_le
    {κ J R P e : ℝ → ℝ} {a L K ε δ M : ℝ}
    (hκ : ∀ b ≥ a, AbsolutelyContinuousOnInterval κ a b) (hκm : Measurable κ)
    (hL : ∀ t ≥ a, L ≤ κ t)
    (hJm : Measurable J) (hRm : Measurable R) (hPm : Measurable P)
    (he : AEMeasurable e volume) (hM : ∀ᵐ t, |e t| ≤ M)
    (hzero : Tendsto e atTop (𝓝 0)) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hsmall : ∀ᵐ t ∂volume.restrict (Ici a), κ t ≤ K →
      0 ≤ J t ∧ 0 < R t ∧ P t ≤ ε ∧
        (J t / R t) / 4 - P t - (δ + e t) ≤ deriv κ t) :
    let F := {t | κ t ≤ K}.indicator (fun t ↦ J t / R t + |P t|)
    limsup (fun T ↦ (∫ t in a..a + T, F t) / T) atTop ≤ 4 * (2 * ε + δ) ∧
      limsup (fun T ↦ (∫ t in a..a + T, √(F t)) / T) atTop ≤ √(4 * (2 * ε + δ)) := by
  dsimp only
  let F := {t | κ t ≤ K}.indicator (fun t ↦ J t / R t + |P t|)
  let C := K - min L K
  let B := fun T : ℝ ↦ 4 * (C + (2 * ε + δ) * T + ∫ t in a..a + T, |e t|)
  let g := fun T : ℝ ↦ 4 * (C / T + (2 * ε + δ) + (∫ t in a..a + T, |e t|) / T)
  have hg : Tendsto g atTop (𝓝 (4 * (2 * ε + δ))) := by
    have hC : Tendsto (fun T : ℝ ↦ C / T) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0)).const_mul C
    simpa only [g, zero_add, add_zero] using
      ((hC.add tendsto_const_nhds).add (tendsto_intervalIntegral_abs_div_atTop_zero he hM hzero a)).const_mul 4
  have hbnd : ∀ᶠ T : ℝ in atTop,
      0 ≤ (∫ t in a..a + T, F t) / T ∧
      (∫ t in a..a + T, F t) / T ≤ g T ∧
      (∫ t in a..a + T, √(F t)) / T ≤ √(g T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have haT : a ≤ a + T := le_add_of_nonneg_right hT.le
    have hsmallT := ae_restrict_of_ae_restrict_of_subset
      (show Icc a (a + T) ⊆ Ici a from fun _ ht ↦ ht.1) hsmall
    have hn : 0 ≤ᵐ[volume.restrict (Icc a (a + T))] F := by
      filter_upwards [hsmallT] with t ht
      by_cases h : κ t ≤ K
      · rw [show F t = _ from indicator_of_mem (s := {s | κ s ≤ K}) h _]
        exact add_nonneg (div_nonneg (ht h).1 (ht h).2.1.le) (abs_nonneg _)
      · change 0 ≤ F t
        rw [show F t = 0 from indicator_of_notMem (s := {s | κ s ≤ K}) h _]
    have ⟨_, _, hgap, hsqrt⟩ := clipped_outer_integral_le haT (hκ _ haT) hκm
      (hL _ le_rfl) (hL _ haT) hJm hRm hPm
      (intervalIntegrable_of_ae_abs_bounded he hM _ _) hε hδ hsmallT
    rw [add_sub_cancel_left] at hgap hsqrt
    change (∫ t in a..a + T, F t) ≤ B T at hgap
    change (∫ t in a..a + T, √(F t)) ≤ √(T * B T) at hsqrt
    have hBg : B T / T = g T := by
      dsimp [B, g]
      rw [mul_div_assoc, add_div, add_div, mul_div_cancel_right₀ _ hT.ne']
    refine ⟨div_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict haT hn) hT.le, ?_, ?_⟩
    · rw [← hBg]
      exact div_le_div_of_nonneg_right hgap hT.le
    · calc
        (∫ t in a..a + T, √(F t)) / T ≤ √(T * B T) / T :=
          div_le_div_of_nonneg_right hsqrt hT.le
        _ = √((T * B T) / T ^ 2) := by
          rw [Real.sqrt_div' _ (sq_nonneg T), Real.sqrt_sq hT.le]
        _ = √(g T) := by
          rw [← hBg, pow_two, mul_comm T (B T), mul_div_mul_right _ _ hT.ne']
  refine ⟨limsup_le_of_eventually_le_of_tendsto (hbnd.mono fun _ h ↦ h.1)
    (hbnd.mono fun _ h ↦ h.2.1) hg, ?_⟩
  apply limsup_le_of_eventually_le_of_tendsto _
    (hbnd.mono fun _ h ↦ h.2.2) (Real.continuous_sqrt.continuousAt.tendsto.comp hg)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact div_nonneg (intervalIntegral.integral_nonneg (le_add_of_nonneg_right hT)
    (fun t _ ↦ Real.sqrt_nonneg (F t))) hT

end NLW
