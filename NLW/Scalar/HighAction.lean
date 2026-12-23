module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
import NLW.Scalar.HighEscape
import NLW.Scalar.HighMagnitude
import NLW.Scalar.ReverseEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Action growth on compactified high paths

The logarithmic comparison gives growth at infinity and on an escaping finite
ray. A bounded finite path can instead use the class (i) control average
after rescaling by its positive lower magnitude bound.
-/

public section

open Filter MeasureTheory Set

namespace NLW

private theorem intervalIntegrable_of_measurable_ae_abs_le {f : ℝ → ℝ} {B : ℝ}
    (hm : Measurable f) (hb : ∀ᵐ x, |f x| ≤ B) (s t : ℝ) :
    IntervalIntegrable f volume s t := by
  refine (intervalIntegrable_const (c := B)).mono_fun hm.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_of_ae hb] with x hx
  simpa only [Real.norm_eq_abs] using hx.trans (le_abs_self B)

private theorem ae_abs_rate_le {e v : ℝ → ℝ} {d E : ℝ} (he : ∀ᵐ t, |e t| ≤ E)
    (hv : ∀ᵐ t, |v t| ≤ 1) : ∀ᵐ t, |(d + e t) * v t| ≤ |d| + E := by
  filter_upwards [he, hv] with t het hvt
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hvt).trans
    ((abs_add_le d (e t)).trans (add_le_add_right het _))

private theorem eventually_abs_integral_average_le {f τ : ℝ → ℝ} {B : ℝ}
    (hb : ∀ᵐ x, |f x| ≤ B) (hτ : ∀ t > 0, |τ t| = t) :
    ∀ᶠ t in atTop, |(∫ x in 0..τ t, f x) / t| ≤ B := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := 0) (b := τ t) (f := f) (C := B) (hb.mono fun x hx _ ↦ by
      simpa only [Real.norm_eq_abs] using hx)
  rw [Real.norm_eq_abs, sub_zero, hτ t ht] at h
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact h

private theorem limsup_div_pos_of_eventually_affine_le {J : ℝ → ℝ} {m b : ℝ}
    (hm : 0 < m) (hgrow : ∀ᶠ t in atTop, m * t + b ≤ J t)
    (hupper : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ J t / t)) :
    0 < limsup (fun t ↦ J t / t) atTop := by
  have hthreshold := eventually_gt_atTop (-(b / (m / 2)))
  have hmhalf : 0 < m / 2 := half_pos hm
  refine hmhalf.trans_le (le_limsup_of_frequently_le ?_ hupper)
  apply Eventually.frequently
  filter_upwards [hgrow, hthreshold, eventually_gt_atTop (0 : ℝ)] with t hg ht htpos
  have hb : -b < t * (m / 2) := (div_lt_iff₀ hmhalf).mp (by simpa only [neg_div] using ht)
  apply (le_div_iff₀ htpos).2
  linarith only [hg, hb]

private theorem limsup_div_pos_of_action_increment {I : ℝ → ℝ} {m C s : ℝ}
    (hm : 0 < m)
    (hgrow : (∀ t ≥ s, m * |t - s| - C ≤ I t - I s) ∨
      (∀ t ≤ s, m * |t - s| - C ≤ I t - I s))
    (hforward : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ I t / t))
    (hbackward : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ I (-t) / t)) :
    0 < limsup (fun t ↦ I t / t) atTop ∨ 0 < limsup (fun t ↦ I (-t) / t) atTop := by
  rcases hgrow with h | h
  · refine Or.inl (limsup_div_pos_of_eventually_affine_le (b := I s - C - m * s)
      hm ?_ hforward)
    filter_upwards [eventually_ge_atTop s] with t ht
    have hinc := h t ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht), mul_sub] at hinc
    linarith only [hinc]
  · refine Or.inr (limsup_div_pos_of_eventually_affine_le (b := I s - C + m * s)
      hm ?_ hbackward)
    filter_upwards [eventually_ge_atTop (-s)] with t ht
    have hts : -t ≤ s := neg_le.mp ht
    have hinc := h (-t) hts
    rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub, sub_neg_eq_add, mul_add] at hinc
    linarith only [hinc]

private theorem limsup_div_pos_of_control_liminf {A J : ℝ → ℝ} {d L : ℝ}
    (hd : 0 < d) (havg : 0 < liminf (fun t ↦ A t / t) atTop)
    (hlower : atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ A t / t))
    (hupper : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ J t / t))
    (hlog : ∀ t, L + d * A t ≤ J t) : 0 < limsup (fun t ↦ J t / t) atTop := by
  obtain ⟨a, ha, ham⟩ := exists_between havg
  refine limsup_div_pos_of_eventually_affine_le (b := L) (mul_pos hd ha) ?_ hupper
  filter_upwards [eventually_lt_of_lt_liminf ham hlower, eventually_gt_atTop (0 : ℝ)] with t ht hp
  have h := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hp).mp ht).le hd.le
  calc
    (d * a) * t + L = L + d * (a * t) := by ring
    _ ≤ L + d * A t := add_le_add_right h L
    _ ≤ J t := hlog t

/-- A compactified complete path has positive upper action growth on at least
one end. The fixed-sign comparison is written as an estimate on the integral
of the logarithmic rate, so it applies to both the finite magnitude and the
positive magnitude reconstructed at infinity. The class (i) input concerns
only the control average of the bounded rescaling above the lower magnitude
bound `l₀`. The backward action is integrated from zero to `-t` and divided
by the positive averaging length `t`. -/
theorem high_action_limsup_pos {r e v : ℝ → ℝ} {l₀ c δ C E M : ℝ}
    (hl₀ : 0 < l₀) (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcoeff : 0 < 2 * c - δ)
    (hM : 10 / l₀ ≤ M)
    (hr : ∀ a b, AbsolutelyContinuousOnInterval r a b)
    (hrange : ∀ x, r x ∈ Icc (l₀ / (1 + l₀)) 1)
    (he : Measurable e) (hv : Measurable v)
    (hE : ∀ᵐ x, |e x| ≤ E) (hV : ∀ᵐ x, |v x| ≤ 1)
    (hode : ∀ᵐ x, deriv r x = r x * (1 - r x) * (δ + e x) * v x)
    (hsign : ∀ S : Set ℝ, IsPreconnected S → (∀ x ∈ S, (10 : ℝ) / 11 < r x) →
      (∀ᵐ x ∂volume.restrict S, v x = 1) ∨ (∀ᵐ x ∂volume.restrict S, v x = -1))
    (hcompare : ∀ a b σ : ℝ, (σ = 1 ∨ σ = -1) → σ * (b - a) = |b - a| →
      (∀ᵐ x ∂volume.restrict (uIcc a b), v x = σ) →
      (1 + δ) * |b - a| - C ≤ ∫ x in a..b, (δ + e x) * v x)
    (hclassOne : ∀ Cp : ℝ, (∀ x, (r x / (1 - r x)) / l₀ ∈ Icc 1 Cp) →
      (∀ S : Set ℝ, IsPreconnected S → (∀ x ∈ S, M < (r x / (1 - r x)) / l₀) →
        (∀ᵐ x ∂volume.restrict S, v x = 1) ∨ (∀ᵐ x ∂volume.restrict S, v x = -1)) →
      0 < liminf (fun t ↦ (∫ x in 0..t, v x) / t) atTop ∨
      0 < liminf (fun t ↦ (∫ x in 0..(-t), v x) / t) atTop) :
    0 < limsup (fun t ↦ (∫ x in 0..t, (2 * c + e x) * v x) / t) atTop ∨
    0 < limsup (fun t ↦ (∫ x in 0..(-t), (2 * c + e x) * v x) / t) atTop := by
  let I (t : ℝ) := ∫ x in 0..t, (2 * c + e x) * v x
  let A (t : ℝ) := ∫ x in 0..t, v x
  change 0 < limsup (fun t ↦ I t / t) atTop ∨ 0 < limsup (fun t ↦ I (-t) / t) atTop
  have hvint := intervalIntegrable_of_measurable_ae_abs_le hv hV
  have hint := intervalIntegrable_of_measurable_ae_abs_le
    ((measurable_const.add he).mul hv) (ae_abs_rate_le (d := δ) hE hV)
  have hposden : 0 < 1 + l₀ := add_pos zero_lt_one hl₀
  have huncompact : (l₀ / (1 + l₀)) / (1 - l₀ / (1 + l₀)) = l₀ := by
    have hgap : 1 - l₀ / (1 + l₀) = 1 / (1 + l₀) := by
      field_simp
      ring
    rw [hgap, div_div_div_cancel_right₀ hposden.ne', div_one]
  have habs (f : ℝ → ℝ) (B : ℝ) (hf : ∀ᵐ x, |f x| ≤ B) :
      (∀ᶠ t in atTop, |(∫ x in 0..t, f x) / t| ≤ B) ∧
      (∀ᶠ t in atTop, |(∫ x in 0..(-t), f x) / t| ≤ B) :=
    ⟨eventually_abs_integral_average_le hf (fun _ ht ↦ abs_of_pos ht),
      eventually_abs_integral_average_le hf (fun t ht ↦ (abs_neg t).trans (abs_of_pos ht))⟩
  have hI := habs _ _ (ae_abs_rate_le (d := 2 * c) hE hV)
  have hforward : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ I t / t) :=
    ⟨_, hI.1.mono fun _ ht ↦ (abs_le.mp ht).2⟩
  have hbackward : atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ I (-t) / t) :=
    ⟨_, hI.2.mono fun _ ht ↦ (abs_le.mp ht).2⟩
  have hlog_compare {l : ℝ → ℝ}
      (hlog : ∀ a b, Real.log (l b / l a) = ∫ x in a..b, (δ + e x) * v x)
      (a b σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hdir : σ * (b - a) = |b - a|)
      (hs : ∀ᵐ x ∂volume.restrict (uIcc a b), v x = σ) :
      (1 + δ) * |b - a| - C ≤ Real.log (l b / l a) := by
    rw [hlog]
    exact hcompare a b σ hσ hdir hs
  have hhalf : 2 * (δ / 2) = δ := by ring
  rcases high_magnitude_dichotomy (c := δ / 2) hr (div_pos hl₀ hposden)
    hrange he hv hE hV hode with ⟨hinfty, hreconstruct⟩ | ⟨hfinite, hlower, hlac, hlaw⟩
  · let l : ℝ → ℝ := fun x ↦ 1 * Real.exp (∫ y in 0..x, (δ + e y) * v y)
    obtain ⟨_, hlpos, _, hlaw⟩ := hreconstruct 0 1 zero_lt_one
    have hlog (a b : ℝ) : Real.log (l b / l a) = ∫ x in a..b, (δ + e x) * v x := by
      simpa only [l, hhalf, sub_self,
        zero_mul, add_zero] using (hlaw a b).symm
    refine limsup_div_pos_of_action_increment (C := C) (s := 0) hc ?_ hforward hbackward
    obtain hplus | hminus := hsign univ isPreconnected_univ (fun x _ ↦ by
      rw [hinfty x]
      norm_num)
    · have hs : ∀ᵐ x, v x = 1 := by rwa [Measure.restrict_univ] at hplus
      refine Or.inl fun t ht ↦ high_action_growth_of_global_sign (c := c) hlpos (Or.inl rfl) hs
        (fun t hdir ↦ hlog_compare hlog 0 t 1 (Or.inl rfl)
          (by rw [one_mul] at hdir ⊢; exact (abs_of_nonneg hdir).symm)
          (ae_restrict_of_ae hs)) hvint (hint 0) (hlog 0) t ?_
      simpa only [one_mul, sub_zero] using ht
    · have hs : ∀ᵐ x, v x = -1 := by rwa [Measure.restrict_univ] at hminus
      refine Or.inr fun t ht ↦ high_action_growth_of_global_sign (c := c) hlpos (Or.inr rfl) hs
        (fun t hdir ↦ hlog_compare hlog 0 t (-1) (Or.inr rfl)
          (by rw [neg_one_mul] at hdir ⊢; exact (abs_of_nonpos (neg_nonneg.mp hdir)).symm)
          (ae_restrict_of_ae hs)) hvint (hint 0) (hlog 0) t ?_
      simpa only [neg_one_mul, sub_zero, neg_nonneg] using ht
  · let l (x : ℝ) := r x / (1 - r x)
    have hlower' (x : ℝ) : l₀ ≤ l x := by
      simpa only [huncompact, l] using hlower x
    have hlpos (x : ℝ) : 0 < l x := hl₀.trans_le (hlower' x)
    have hlog (a b : ℝ) : Real.log (l b / l a) = ∫ x in a..b, (δ + e x) * v x := by
      simpa only [l, hhalf, sub_self,
        zero_mul, add_zero] using (hlaw a b).symm
    have hsign' (S : Set ℝ) (hS : IsPreconnected S) (hhigh : ∀ x ∈ S, 10 < l x) :=
      hsign S hS (fun x hx ↦ by
        have h := (lt_div_iff₀ (sub_pos.mpr (hfinite x))).mp (hhigh x hx)
        linarith only [h])
    by_cases hlarge : ∃ s, 10 * Real.exp C < l s
    · obtain ⟨s, hs⟩ := hlarge
      have hl : Continuous l := by
        apply continuous_iff_continuousAt.mpr
        intro x
        have hxl : x - 1 < x := sub_lt_self x zero_lt_one
        have hxr : x < x + 1 := lt_add_of_pos_right x zero_lt_one
        have hcont := (hlac (x - 1) (x + 1)).continuousOn
        rw [uIcc_of_le (hxl.trans hxr).le] at hcont
        exact hcont.continuousAt (Icc_mem_nhds hxl hxr)
      have hgrow := high_action_growth_of_large_magnitude (c := c) hl hlpos hδ hs
        hsign' (hlog_compare hlog) hvint (hint 0) (hlog 0)
      exact limsup_div_pos_of_action_increment hc
        (hgrow.imp (fun h t ht ↦ (h.1 t ht).2) (fun h t ht ↦ (h.1 t ht).2))
        hforward hbackward
    · have hbounded (x : ℝ) : l x ≤ 10 * Real.exp C :=
        le_of_not_gt fun hx ↦ hlarge ⟨x, hx⟩
      have hcontrol := hclassOne (10 * Real.exp C / l₀)
        (fun x ↦ ⟨(le_div_iff₀ hl₀).mpr (by simpa only [one_mul] using hlower' x),
          div_le_div_of_nonneg_right (hbounded x) hl₀.le⟩)
        (fun S hS hhigh ↦ hsign' S hS (fun x hx ↦
          (div_lt_div_iff_of_pos_right hl₀).mp (hM.trans_lt (hhigh x hx))))
      have hloglower (x : ℝ) :
          Real.log (l₀ / l 0) + (2 * c - δ) * A x ≤ I x := by
        change _ ≤ ∫ y in 0..x, (2 * c + e y) * v y
        rw [ray_weighted_integral_eq_log_ratio_add (hvint 0 x) (hint 0 x) (hlog 0 x)]
        exact add_le_add_left (Real.log_le_log (div_pos hl₀ (hlpos 0))
          (div_le_div_of_nonneg_right (hlower' x) (hlpos 0).le)) _
      have hA := habs v 1 hV
      rcases hcontrol with h | h
      · exact Or.inl (limsup_div_pos_of_control_liminf hcoeff h
          ⟨-1, hA.1.mono fun _ ht ↦ (abs_le.mp ht).1⟩ hforward hloglower)
      · let vrev (t : ℝ) := -v (-t)
        let Arev (t : ℝ) := ∫ x in 0..t, vrev x
        let Irev (t : ℝ) := ∫ x in 0..t, (2 * c + e (-x)) * vrev x
        have hAr (t : ℝ) : Arev t = A (-t) := by
          simpa only [Arev, vrev, A, neg_zero] using
            (intervalIntegral_signed_reverse (a := 0) (b := t) v)
        have hIr (t : ℝ) : Irev t = I (-t) := by
          simpa only [Irev, vrev, I, mul_neg, neg_zero] using
            (intervalIntegral_signed_reverse (a := 0) (b := t) (fun x ↦ (2 * c + e x) * v x))
        have hg := limsup_div_pos_of_control_liminf (A := Arev) (J := Irev) hcoeff
          (by simpa only [hAr] using h)
          (by simpa only [hAr] using
            (show atTop.IsBoundedUnder (· ≥ ·) (fun t ↦ A (-t) / t) from
              ⟨-1, hA.2.mono fun _ ht ↦ (abs_le.mp ht).1⟩))
          (by simpa only [hIr] using hbackward)
          (fun t ↦ by rw [hAr, hIr]; exact hloglower (-t))
        exact Or.inr (by simpa only [hIr] using hg)

end NLW
