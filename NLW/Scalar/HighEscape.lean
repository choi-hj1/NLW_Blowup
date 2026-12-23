module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Scalar.RayPositive
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Escape above the high-magnitude cutoff

The fixed sign on a connected component above the cutoff determines the time
orientation. A first-crossing argument keeps the entire oriented ray above
the cutoff. The integrated logarithmic rate then gives the action growth.
-/

public section

open MeasureTheory Set

namespace NLW

private theorem le_of_log_ratio_lower_bound {l : ℝ → ℝ} {s t C : ℝ}
    (hpos : ∀ x, 0 < l x) (hlog : -C ≤ Real.log (l t / l s)) :
    l s / Real.exp C ≤ l t := by
  have h := (Real.log_le_log_iff (Real.exp_pos (-C)) (div_pos (hpos t) (hpos s))).mp
    (by rwa [Real.log_exp])
  rw [Real.exp_neg, le_div_iff₀ (hpos s)] at h
  simpa only [div_eq_mul_inv, mul_comm (l s)] using h

private theorem lt_on_Ici_of_first_crossing {f : ℝ → ℝ} {s cutoff lower : ℝ}
    (hf : Continuous f) (hstart : cutoff < f s) (hlower : cutoff < lower)
    (hstep : ∀ t ≥ s, (∀ x ∈ Icc s t, cutoff < f x) → lower ≤ f t) :
    ∀ t ≥ s, cutoff < f t := by
  obtain ⟨r, hcr, hr⟩ := exists_between (lt_min hstart hlower)
  intro t hst
  by_contra! ht
  let hits := Icc s t ∩ f ⁻¹' {r}
  have hcompact : IsCompact hits :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hhit : hits.Nonempty := by
    obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc' hst hf.continuousOn
      ⟨ht.trans hcr.le, (lt_min_iff.mp hr).1.le⟩
    exact ⟨x, hx, hxr⟩
  obtain ⟨b, hb, hfirst⟩ := hcompact.exists_isLeast hhit
  have hbr : f b = r := hb.2
  have habove : ∀ x ∈ Icc s b, cutoff < f x := by
    intro x hx
    by_contra! hxlow
    obtain ⟨y, hy, hyr⟩ := intermediate_value_Icc' hx.1 hf.continuousOn
      ⟨hxlow.trans hcr.le, (lt_min_iff.mp hr).1.le⟩
    have hyhit : y ∈ hits := ⟨⟨hy.1, hy.2.trans (hx.2.trans hb.1.2)⟩, hyr⟩
    have hxb : x < b := lt_of_le_of_ne hx.2
      (fun heq ↦ hcr.not_ge (hbr ▸ heq ▸ hxlow))
    exact (not_le_of_gt (hy.2.trans_lt hxb)) (hfirst hyhit)
  exact (lt_min_iff.mp hr).2.not_ge (hbr ▸ hstep b hb.1.1 habove)

/-- A magnitude above `10 * exp C` remains above ten on the entire ray
selected by its high-component sign. The log growth bound holds at every
point of that ray, including its starting point. -/
theorem high_magnitude_no_return
    {l v : ℝ → ℝ} {δ C s : ℝ}
    (hl : Continuous l) (hpos : ∀ x, 0 < l x) (hδ : 0 ≤ 1 + δ)
    (hhigh : 10 * Real.exp C < l s)
    (hsign : ∀ I : Set ℝ, IsPreconnected I → (∀ x ∈ I, 10 < l x) →
      (∀ᵐ x ∂volume.restrict I, v x = 1) ∨ (∀ᵐ x ∂volume.restrict I, v x = -1))
    (hgrowth : ∀ a b σ : ℝ, (σ = 1 ∨ σ = -1) → σ * (b - a) = |b - a| →
      (∀ᵐ x ∂volume.restrict (uIcc a b), v x = σ) →
      (1 + δ) * |b - a| - C ≤ Real.log (l b / l a)) :
    ((∀ t ≥ s, 10 < l t ∧ (1 + δ) * |t - s| - C ≤ Real.log (l t / l s)) ∧
      ∀ᵐ x ∂volume.restrict (Ici s), v x = 1) ∨
    ((∀ t ≤ s, 10 < l t ∧ (1 + δ) * |t - s| - C ≤ Real.log (l t / l s)) ∧
      ∀ᵐ x ∂volume.restrict (Iic s), v x = -1) := by
  have hsingle : ∀ᵐ x ∂volume.restrict (uIcc s s), v x = 1 := by
    rw [uIcc_self, Measure.restrict_eq_zero.mpr (measure_singleton s), ae_zero]
    exact Filter.eventually_bot
  have hC : 0 ≤ C := by
    have h := hgrowth s s 1 (Or.inl rfl) (by simp) hsingle
    simpa only [sub_self, abs_zero, mul_zero, zero_sub, Real.log_div_self, neg_nonpos] using h
  have hstart : 10 < l s := by
    calc
      10 = 10 * 1 := (mul_one _).symm
      _ ≤ 10 * Real.exp C :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hC) (by norm_num)
      _ < l s := hhigh
  have hmargin := (lt_div_iff₀ (Real.exp_pos C)).mpr hhigh
  let high := {x | 10 < l x}
  let K := connectedComponentIn high s
  have hK (I : Set ℝ) (hI : IsPreconnected I) (hsI : s ∈ I)
      (hAbove : ∀ x ∈ I, 10 < l x) : I ⊆ K :=
    hI.subset_connectedComponentIn hsI hAbove
  have hseg {t : ℝ} (hAbove : ∀ x ∈ uIcc s t, 10 < l x) : uIcc s t ⊆ K :=
    hK _ isPreconnected_uIcc left_mem_uIcc hAbove
  have hlower {t : ℝ} (h : (1 + δ) * |t - s| - C ≤ Real.log (l t / l s)) :
      l s / Real.exp C ≤ l t := by
    have hnonneg := mul_nonneg hδ (abs_nonneg (t - s))
    have hfloor : -C ≤ (1 + δ) * |t - s| - C := by linarith only [hnonneg]
    exact le_of_log_ratio_lower_bound hpos (hfloor.trans h)
  rcases hsign K isPreconnected_connectedComponentIn (fun x hx ↦
    connectedComponentIn_subset high s hx) with hplus | hminus
  · have hg {t : ℝ} (hst : s ≤ t) (hAbove : ∀ x ∈ Icc s t, 10 < l x) :=
      hgrowth s t 1 (Or.inl rfl)
        (by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hst)])
        (ae_restrict_of_ae_restrict_of_subset
          (hseg (by rwa [uIcc_of_le hst])) hplus)
    have hstay := lt_on_Ici_of_first_crossing hl hstart hmargin
      (fun t ht hAbove ↦ hlower (hg ht hAbove))
    exact Or.inl ⟨fun t ht ↦ ⟨hstay t ht, hg ht (fun x hx ↦ hstay x hx.1)⟩,
      ae_restrict_of_ae_restrict_of_subset
        (hK _ isPreconnected_Ici self_mem_Ici hstay) hplus⟩
  · have hg {t : ℝ} (hts : t ≤ s) (hAbove : ∀ x ∈ Icc t s, 10 < l x) :=
      hgrowth s t (-1) (Or.inr rfl)
        (by rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr hts)])
        (ae_restrict_of_ae_restrict_of_subset
          (hseg (by rwa [uIcc_of_ge hts])) hminus)
    have hreverse := lt_on_Ici_of_first_crossing (hl.comp continuous_neg)
      (s := -s) (by simpa only [Function.comp_apply, neg_neg] using hstart) hmargin
      (fun t ht hAbove ↦ hlower (t := -t) (hg (neg_le.mp ht) (fun x hx ↦ by
        simpa only [Function.comp_apply, neg_neg] using
          hAbove (-x) ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩)))
    have hstay (t : ℝ) (ht : t ≤ s) : 10 < l t := by
      simpa only [Function.comp_apply, neg_neg] using hreverse (-t) (neg_le_neg ht)
    exact Or.inr ⟨fun t ht ↦ ⟨hstay t ht, hg ht (fun x hx ↦ hstay x hx.2)⟩,
      ae_restrict_of_ae_restrict_of_subset
        (hK _ isPreconnected_Iic self_mem_Iic hstay) hminus⟩

/-- The logarithmic bound on a fixed-sign interval transfers to an action
increment with slope `2 * c + 1`. The action integrals are based at zero,
and the increment is taken in the direction selected by the sign. -/
theorem high_action_increment_lower_bound
    {l e v : ℝ → ℝ} {c δ C s t σ : ℝ}
    (hpos : ∀ x, 0 < l x)
    (hv : ∀ a b, IntervalIntegrable v volume a b)
    (hrate : ∀ b, IntervalIntegrable (fun x ↦ (δ + e x) * v x) volume 0 b)
    (hlog : ∀ b, Real.log (l b / l 0) = ∫ x in 0..b, (δ + e x) * v x)
    (hsign : ∀ᵐ x ∂volume.restrict (uIcc s t), v x = σ)
    (horient : σ * (t - s) = |t - s|)
    (hgrowth : (1 + δ) * |t - s| - C ≤ Real.log (l t / l s)) :
    (2 * c + 1) * |t - s| - C ≤
      (∫ x in 0..t, (2 * c + e x) * v x) - (∫ x in 0..s, (2 * c + e x) * v x) := by
  have hcontrol : (∫ x in s..t, v x) = |t - s| := by
    rw [intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset uIoc_subset_uIcc hsign),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm, horient]
  have hctrlDiff : (∫ x in 0..t, v x) - (∫ x in 0..s, v x) = |t - s| := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hv 0 s) (hv s t)
    rw [hcontrol] at hsplit
    linarith only [hsplit]
  have hlogDiff : Real.log (l t / l 0) - Real.log (l s / l 0) = Real.log (l t / l s) := by
    rw [Real.log_div (hpos t).ne' (hpos 0).ne',
      Real.log_div (hpos s).ne' (hpos 0).ne', Real.log_div (hpos t).ne' (hpos s).ne']
    ring
  rw [ray_weighted_integral_eq_log_ratio_add (hv 0 t) (hrate t) (hlog t),
    ray_weighted_integral_eq_log_ratio_add (hv 0 s) (hrate s) (hlog s)]
  calc
    _ = (1 + δ) * |t - s| - C + (2 * c - δ) * |t - s| := by ring
    _ ≤ Real.log (l t / l s) + (2 * c - δ) * |t - s| := add_le_add_left hgrowth _
    _ = _ := by rw [← hlogDiff, ← hctrlDiff]; ring

/-- From a starting magnitude above `10 * exp C`, one entire end stays
above ten with its fixed sign and has the stated affine lower bound on the
action increment. The forward branch takes `v = 1`, the backward branch
takes `v = -1`, in both cases almost everywhere. -/
theorem high_action_growth_of_large_magnitude
    {l e v : ℝ → ℝ} {c δ C s : ℝ}
    (hl : Continuous l) (hpos : ∀ x, 0 < l x) (hδ : 0 ≤ 1 + δ)
    (hhigh : 10 * Real.exp C < l s)
    (hsign : ∀ I : Set ℝ, IsPreconnected I → (∀ x ∈ I, 10 < l x) →
      (∀ᵐ x ∂volume.restrict I, v x = 1) ∨ (∀ᵐ x ∂volume.restrict I, v x = -1))
    (hgrowth : ∀ a b σ : ℝ, (σ = 1 ∨ σ = -1) → σ * (b - a) = |b - a| →
      (∀ᵐ x ∂volume.restrict (uIcc a b), v x = σ) →
      (1 + δ) * |b - a| - C ≤ Real.log (l b / l a))
    (hv : ∀ a b, IntervalIntegrable v volume a b)
    (hrate : ∀ b, IntervalIntegrable (fun x ↦ (δ + e x) * v x) volume 0 b)
    (hlog : ∀ b, Real.log (l b / l 0) = ∫ x in 0..b, (δ + e x) * v x) :
    ((∀ t ≥ s, 10 < l t ∧ (2 * c + 1) * |t - s| - C ≤
      (∫ x in 0..t, (2 * c + e x) * v x) - (∫ x in 0..s, (2 * c + e x) * v x)) ∧
      ∀ᵐ x ∂volume.restrict (Ici s), v x = 1) ∨
    ((∀ t ≤ s, 10 < l t ∧ (2 * c + 1) * |t - s| - C ≤
      (∫ x in 0..t, (2 * c + e x) * v x) - (∫ x in 0..s, (2 * c + e x) * v x)) ∧
      ∀ᵐ x ∂volume.restrict (Iic s), v x = -1) := by
  rcases high_magnitude_no_return hl hpos hδ hhigh hsign hgrowth with
    ⟨hstay, hplus⟩ | ⟨hstay, hminus⟩
  · refine Or.inl ⟨fun t ht ↦ ⟨(hstay t ht).1, ?_⟩, hplus⟩
    refine high_action_increment_lower_bound hpos hv hrate hlog
      (ae_restrict_of_ae_restrict_of_subset ?_ hplus) ?_ (hstay t ht).2
    · rw [uIcc_of_le ht]
      exact fun _ hx ↦ hx.1
    · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ht)]
  · refine Or.inr ⟨fun t ht ↦ ⟨(hstay t ht).1, ?_⟩, hminus⟩
    refine high_action_increment_lower_bound hpos hv hrate hlog
      (ae_restrict_of_ae_restrict_of_subset ?_ hminus) ?_ (hstay t ht).2
    · rw [uIcc_of_ge ht]
      exact fun _ hx ↦ hx.2
    · rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr ht)]

/-- For a globally fixed sign, the action grows on the corresponding oriented
ray from any starting time. A positive reconstructed magnitude can be used
in the log identity without a high-magnitude threshold. -/
theorem high_action_growth_of_global_sign
    {l e v : ℝ → ℝ} {c δ C s σ : ℝ}
    (hpos : ∀ x, 0 < l x)
    (hσ : σ = 1 ∨ σ = -1) (hsign : ∀ᵐ x, v x = σ)
    (hgrowth : ∀ t, 0 ≤ σ * (t - s) →
      (1 + δ) * |t - s| - C ≤ Real.log (l t / l s))
    (hv : ∀ a b, IntervalIntegrable v volume a b)
    (hrate : ∀ b, IntervalIntegrable (fun x ↦ (δ + e x) * v x) volume 0 b)
    (hlog : ∀ b, Real.log (l b / l 0) = ∫ x in 0..b, (δ + e x) * v x) :
    ∀ t, 0 ≤ σ * (t - s) →
      (2 * c + 1) * |t - s| - C ≤
        (∫ x in 0..t, (2 * c + e x) * v x) - (∫ x in 0..s, (2 * c + e x) * v x) := by
  intro t ht
  have hunit : |σ| = 1 := by
    rcases hσ with rfl | rfl <;> simp only [abs_neg, abs_one]
  have hdir : σ * (t - s) = |t - s| := by
    calc
      _ = |σ * (t - s)| := (abs_of_nonneg ht).symm
      _ = _ := by rw [abs_mul, hunit, one_mul]
  exact high_action_increment_lower_bound hpos hv hrate hlog
    (ae_restrict_of_ae hsign) hdir (hgrowth t ht)

end NLW
