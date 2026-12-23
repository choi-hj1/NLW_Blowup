module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-! # Scalar ray orientation

A uniform positive derivative in the threshold band forces an oriented infinite end.
Clipping to the band gives a monotone quantity even at upward center passages.
-/

public section

open Filter MeasureTheory Set Topology

namespace NLW

/-- Integrating an almost-everywhere derivative lower bound on a compact interval. -/
theorem ray_sub_ge_mul_sub_of_ae_deriv_ge {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t, t ∈ Icc a b → c ≤ deriv f t) :
    c * (b - a) ≤ f b - f a := by
  have hle : (fun _ : ℝ ↦ c) ≤ᵐ[volume.restrict (Icc a b)] deriv f :=
    (ae_restrict_iff' measurableSet_Icc).2 hd
  have hi := intervalIntegral.integral_mono_ae_restrict hab (intervalIntegrable_const (c := c))
    hf.intervalIntegrable_deriv hle
  rw [intervalIntegral.integral_const, hf.integral_deriv_eq_sub, smul_eq_mul, mul_comm] at hi
  exact hi

/-- The direction cosine clipped to the closed orientation band. -/
@[expose] def rayOrientationClip (n₀ x : ℝ) : ℝ :=
  max (-n₀) (min n₀ x)

private theorem clip_le {n₀ : ℝ} (h₀ : 0 ≤ n₀) (x : ℝ) : rayOrientationClip n₀ x ≤ n₀ :=
  max_le (by linarith only [h₀]) (min_le_left _ _)

private theorem clip_eq_upper {n₀ x : ℝ} (h₀ : 0 < n₀) :
    rayOrientationClip n₀ x = n₀ ↔ n₀ ≤ x := by
  have hneg : -n₀ < n₀ := by linarith only [h₀]
  constructor
  · intro h
    by_contra! hx
    exact (ne_of_lt (max_lt hneg (lt_of_le_of_lt (min_le_right _ _) hx))) h
  · intro hx
    simp only [rayOrientationClip, min_eq_left hx, max_eq_right hneg.le]

private theorem clip_eq_lower {n₀ x : ℝ} (h₀ : 0 < n₀) :
    rayOrientationClip n₀ x = -n₀ ↔ x ≤ -n₀ := by
  have hneg : -n₀ < n₀ := by linarith only [h₀]
  constructor
  · intro h
    by_contra! hx
    exact (ne_of_gt ((lt_min hneg hx).trans_le (le_max_right (-n₀) _))) h
  · intro hx
    rw [rayOrientationClip, min_eq_right (hx.trans hneg.le), max_eq_left hx]

/-- A direction cosine with nonnegative derivative in the band cannot traverse it downwards. -/
theorem ray_orientation_clip_le {n : ℝ → ℝ} {a b n₀ : ℝ} (hab : a ≤ b) (h₀ : 0 < n₀)
    (hn : AbsolutelyContinuousOnInterval n a b)
    (hd : ∀ᵐ t, t ∈ Icc a b → |n t| ≤ n₀ → 0 ≤ deriv n t) :
    rayOrientationClip n₀ (n a) ≤ rayOrientationClip n₀ (n b) := by
  let g : ℝ → ℝ := fun t ↦ rayOrientationClip n₀ (n t)
  have hclip : LipschitzWith 1 (rayOrientationClip n₀) :=
    (LipschitzWith.id.const_min n₀).const_max (-n₀)
  have hg : AbsolutelyContinuousOnInterval g a b := hclip.comp_absolutelyContinuousOnInterval hn
  have hgd : ∀ᵐ t, t ∈ Icc a b → 0 ≤ deriv g t := by
    filter_upwards [hn.ae_differentiableAt, hd] with t hdiff ht htI
    by_cases hlow : n t ≤ -n₀
    · have hmin : IsLocalMin g t := .of_forall fun s ↦ by
        change rayOrientationClip n₀ (n t) ≤ rayOrientationClip n₀ (n s)
        rw [(clip_eq_lower h₀).2 hlow]
        exact le_max_left _ _
      rw [hmin.deriv_eq_zero]
    by_cases hupp : n₀ ≤ n t
    · have hmax : IsLocalMax g t := .of_forall fun s ↦ by
        change rayOrientationClip n₀ (n s) ≤ rayOrientationClip n₀ (n t)
        rw [(clip_eq_upper h₀).2 hupp]
        exact clip_le h₀.le _
      rw [hmax.deriv_eq_zero]
    have hlt := lt_of_not_ge hupp
    have hgt := lt_of_not_ge hlow
    have hcont : ContinuousAt n t := (hdiff (by rwa [uIcc_of_le hab])).continuousAt
    have heq : g =ᶠ[𝓝 t] n := by
      filter_upwards [hcont.eventually_const_lt hgt, hcont.eventually_lt_const hlt] with s hs hs'
      exact (congrArg (max (-n₀)) (min_eq_right hs'.le)).trans (max_eq_right hs.le)
    rw [heq.deriv_eq]
    exact ht htI (abs_le.2 ⟨hgt.le, hlt.le⟩)
  have h := ray_sub_ge_mul_sub_of_ae_deriv_ge hab hg hgd
  rw [zero_mul] at h
  exact sub_nonneg.mp h

/-- If the direction cosine stays in the band throughout an interval, its increase is at
least the length of that interval times the derivative lower bound. -/
theorem ray_orientation_growth_in_band {n : ℝ → ℝ} {a b n₀ c : ℝ} (hab : a ≤ b)
    (hn : AbsolutelyContinuousOnInterval n a b) (hd : ∀ᵐ t, |n t| ≤ n₀ → c ≤ deriv n t)
    (hband : ∀ t ∈ Icc a b, |n t| ≤ n₀) :
    c * (b - a) ≤ n b - n a := by
  apply ray_sub_ge_mul_sub_of_ae_deriv_ge hab hn
  filter_upwards [hd] with t ht hmem
  exact ht (hband t hmem)

/-- A locally absolutely continuous cosine with uniform positive slope in the band is
eventually at the upper threshold or above in the future, or at the lower threshold or
below in the past. -/
theorem ray_orientation_dichotomy {n : ℝ → ℝ} {n₀ c : ℝ} (h₀ : 0 < n₀) (hc : 0 < c)
    (hn : ∀ a b, a ≤ b → AbsolutelyContinuousOnInterval n a b)
    (hd : ∀ᵐ t, |n t| ≤ n₀ → c ≤ deriv n t) :
    (∃ T, ∀ t ≥ T, n₀ ≤ n t) ∨ (∃ T, ∀ t ≤ T, n t ≤ -n₀) := by
  have hd₀ : ∀ᵐ t, |n t| ≤ n₀ → 0 ≤ deriv n t :=
    hd.mono fun _ ht hband ↦ hc.le.trans (ht hband)
  have hm : Monotone (fun t ↦ rayOrientationClip n₀ (n t)) :=
    fun a b hab ↦ ray_orientation_clip_le hab h₀ (hn a b hab)
      (hd₀.mono fun _ ht _ ↦ ht)
  by_cases hupper : ∃ t, n₀ ≤ n t
  · obtain ⟨T, hT⟩ := hupper
    refine Or.inl ⟨T, fun t ht ↦ (clip_eq_upper h₀).1 ?_⟩
    apply le_antisymm (clip_le h₀.le _)
    exact ((clip_eq_upper h₀).2 hT).ge.trans (hm ht)
  by_cases hlower : ∃ t, n t ≤ -n₀
  · obtain ⟨T, hT⟩ := hlower
    refine Or.inr ⟨T, fun t ht ↦ (clip_eq_lower h₀).1 ?_⟩
    exact le_antisymm ((hm ht).trans ((clip_eq_lower h₀).2 hT).le) (le_max_left _ _)
  exfalso
  have hband (t : ℝ) : |n t| ≤ n₀ :=
    abs_le.2 ⟨le_of_not_ge (fun h ↦ hlower ⟨t, h⟩), le_of_not_ge (fun h ↦ hupper ⟨t, h⟩)⟩
  let b := (2 * n₀ + 1) / c
  have hab : 0 ≤ b := div_nonneg (by linarith only [h₀]) hc.le
  have hg := ray_orientation_growth_in_band hab (hn 0 b hab) hd (fun t _ ↦ hband t)
  have hmul : c * (b - 0) = 2 * n₀ + 1 := by
    rw [sub_zero, mul_comm, div_mul_cancel₀ _ hc.ne']
  rw [hmul] at hg
  linarith only [hg, (abs_le.1 (hband b)).2, (abs_le.1 (hband 0)).1]

/-- Extend the clipped cosine to center times by taking its upper threshold value. -/
@[expose] noncomputable def rayOrientationExtension
    (centers : Set ℝ) (n : ℝ → ℝ) (n₀ t : ℝ) : ℝ := by
  classical
  exact if t ∈ centers then n₀ else rayOrientationClip n₀ (n t)

/-- The clipped extension is nondecreasing across a closed set of center times when
the cosine lies above the upper threshold just to the right of each center. -/
theorem ray_orientation_extension_monotone {centers : Set ℝ} {n : ℝ → ℝ} {n₀ : ℝ}
    (h₀ : 0 < n₀) (hclosed : IsClosed centers)
    (hn : ∀ a b, a ≤ b → Icc a b ⊆ centersᶜ → AbsolutelyContinuousOnInterval n a b)
    (hd : ∀ᵐ t, t ∉ centers → |n t| ≤ n₀ → 0 ≤ deriv n t)
    (hright : ∀ z ∈ centers, ∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ n t) :
    Monotone (rayOrientationExtension centers n n₀) := by
  classical
  have hle (t : ℝ) : rayOrientationExtension centers n n₀ t ≤ n₀ := by
    by_cases ht : t ∈ centers
    · simp only [rayOrientationExtension, ite_eq_left ht, le_refl]
    · simpa only [rayOrientationExtension, ite_eq_right ht] using clip_le h₀.le (n t)
  have hmono {a b : ℝ} (hab : a ≤ b) (hoff : Icc a b ⊆ centersᶜ) :
      rayOrientationClip n₀ (n a) ≤ rayOrientationClip n₀ (n b) :=
    ray_orientation_clip_le hab h₀ (hn a b hab hoff) (hd.mono fun _ ht hI ↦ ht (hoff hI))
  intro a b hab
  by_cases hb : b ∈ centers
  · simpa only [rayOrientationExtension, ite_eq_left hb] using hle a
  by_cases hnonempty : (Icc a b ∩ centers).Nonempty
  · obtain ⟨z, hz⟩ := (isCompact_Icc.inter_right hclosed).exists_isGreatest hnonempty
    have hzb : z < b := lt_of_le_of_ne hz.1.1.2 (fun heq ↦ hb (heq ▸ hz.1.2))
    obtain ⟨r, hzr, hr⟩ := hright z hz.1.2
    obtain ⟨s, hzs, hs⟩ := exists_between (lt_min hzb hzr)
    have hsb : s ≤ b := (lt_min_iff.mp hs).1.le
    have hoff : Icc s b ⊆ centersᶜ := by
      intro t ht htc
      exact (not_le_of_gt (hzs.trans_le ht.1)) (hz.2 ⟨⟨hz.1.1.1.trans
        (hzs.le.trans ht.1), ht.2⟩, htc⟩)
    have htop : n₀ ≤ rayOrientationClip n₀ (n b) :=
      ((clip_eq_upper h₀).2 (hr s ⟨hzs, (lt_min_iff.mp hs).2⟩)).ge.trans (hmono hsb hoff)
    exact (hle a).trans (by simpa only [rayOrientationExtension, ite_eq_right hb] using htop)
  · have hoff : Icc a b ⊆ centersᶜ := fun t ht htc ↦ hnonempty ⟨t, ht, htc⟩
    simpa only [rayOrientationExtension, ite_eq_right (hoff (left_mem_Icc.2 hab)), ite_eq_right hb]
      using hmono hab hoff

/-- The orientation dichotomy also holds with upward center jumps. The derivative bound
is imposed away from the centers. Each center has a left neighborhood below the lower
threshold and a right neighborhood above the upper threshold. The oriented tail is
center-free. -/
theorem ray_orientation_dichotomy_of_center_jumps
    {centers : Set ℝ} {n : ℝ → ℝ} {n₀ c : ℝ} (h₀ : 0 < n₀) (hc : 0 < c)
    (hclosed : IsClosed centers)
    (hn : ∀ a b, a ≤ b → Icc a b ⊆ centersᶜ → AbsolutelyContinuousOnInterval n a b)
    (hd : ∀ᵐ t, t ∉ centers → |n t| ≤ n₀ → c ≤ deriv n t)
    (hleft : ∀ z ∈ centers, ∃ l < z, ∀ t ∈ Ioo l z, n t ≤ -n₀)
    (hright : ∀ z ∈ centers, ∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ n t) :
    (∃ T, ∀ t ≥ T, t ∉ centers ∧ n₀ ≤ n t) ∨
      (∃ T, ∀ t ≤ T, t ∉ centers ∧ n t ≤ -n₀) := by
  classical
  by_cases hcenters : centers.Nonempty
  · obtain ⟨z, hz⟩ := hcenters
    have hm := ray_orientation_extension_monotone h₀ hclosed hn
      (hd.mono fun _ ht hnc hband ↦ hc.le.trans (ht hnc hband)) hright
    have hsep : ¬ n₀ ≤ -n₀ := by linarith only [h₀]
    have hafter : ∀ t > z, t ∉ centers := by
      intro t hzt ht
      obtain ⟨l, hlt, hl⟩ := hleft t ht
      obtain ⟨s, hs, hst⟩ := exists_between (max_lt hzt hlt)
      have hzs : z < s := (le_max_left z l).trans_lt hs
      have hls : l < s := (le_max_right z l).trans_lt hs
      have hs_off : s ∉ centers := by
        intro hs_center
        obtain ⟨r, hsr, hr⟩ := hright s hs_center
        obtain ⟨u, hsu, hu⟩ := exists_between (lt_min hst hsr)
        exact hsep ((hr u ⟨hsu, (lt_min_iff.mp hu).2⟩).trans
          (hl u ⟨hls.trans hsu, (lt_min_iff.mp hu).1⟩))
      have h := hm hzs.le
      simp only [rayOrientationExtension, ite_eq_left hz, ite_eq_right hs_off,
        (clip_eq_lower h₀).2 (hl s ⟨hls, hst⟩)] at h
      exact hsep h
    refine Or.inl ⟨z + 1, fun t ht ↦ ?_⟩
    have hzt : z < t := (lt_add_of_pos_right z zero_lt_one).trans_le ht
    have ht_off := hafter t hzt
    have h := hm hzt.le
    simp only [rayOrientationExtension, ite_eq_left hz, ite_eq_right ht_off] at h
    exact ⟨ht_off, (clip_eq_upper h₀).1 (le_antisymm (clip_le h₀.le _) h)⟩
  · have hoff (t : ℝ) : t ∉ centers := fun ht ↦ hcenters ⟨t, ht⟩
    rcases ray_orientation_dichotomy h₀ hc (fun a b hab ↦ hn a b hab (fun t _ ↦ hoff t))
        (hd.mono fun t ht ↦ ht (hoff t)) with ⟨T, hT⟩ | ⟨T, hT⟩
    · exact Or.inl ⟨T, fun t ht ↦ ⟨hoff t, hT t ht⟩⟩
    · exact Or.inr ⟨T, fun t ht ↦ ⟨hoff t, hT t ht⟩⟩

end NLW
