module

public import NLW.Scalar.SignedAverage
import NLW.Scalar.RayClipping
import NLW.Scalar.RayOrientation
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-! # Oriented averages after escape from the low-speed region

An oriented ray eventually saturates the upper clipping of its escape coordinate.
The threshold level then has measure zero on the tail. This allows the signed
primitive inequalities to be used only where the escape coordinate is strictly
above the threshold.
-/

public section

open Filter MeasureTheory Set

namespace NLW

private theorem clip_le_of_low_deriv_nonneg {R : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hR : AbsolutelyContinuousOnInterval R a b)
    (hd : ∀ᵐ t : ℝ, t ∈ Icc a b → R t < K → 0 ≤ deriv R t) :
    min (R a) K ≤ min (R b) K := by
  apply sub_nonneg.mp
  have h := ray_sub_ge_mul_sub_of_ae_deriv_ge hab
    (absolutelyContinuousOnInterval_min_const hR K) (c := 0) ?_
  · simpa only [zero_mul] using h
  filter_upwards [ae_hasDerivAt_min_const hR K, hd] with t ht hdt hmem
  rw [(ht (by rwa [uIcc_of_le hab])).deriv]
  by_cases hlt : t ∈ {s | R s < K}
  · rw [indicator_of_mem hlt]
    exact hdt hmem hlt
  · rw [indicator_of_notMem hlt]

private theorem clip_le_of_low_deriv_nonpos {R : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hR : AbsolutelyContinuousOnInterval R a b)
    (hd : ∀ᵐ t : ℝ, t ∈ Icc a b → R t < K → deriv R t ≤ 0) :
    min (R b) K ≤ min (R a) K := by
  apply sub_nonneg.mp
  have h := ray_sub_ge_mul_sub_of_ae_deriv_ge hab
    (absolutelyContinuousOnInterval_min_const hR K).neg (c := 0) ?_
  · simpa only [zero_mul, Pi.neg_apply, neg_sub_neg] using h
  filter_upwards [ae_hasDerivAt_min_const hR K, hd] with t ht hdt hmem
  rw [deriv.neg, (ht (by rwa [uIcc_of_le hab])).deriv]
  by_cases hlt : t ∈ {s | R s < K}
  · rw [indicator_of_mem hlt]
    exact neg_nonneg.mpr (hdt hmem hlt)
  · rw [indicator_of_notMem hlt, neg_zero]

/-- A positive slope at or below the threshold forces a forward tail on which
the escape coordinate is at least the threshold everywhere and strictly above
it almost everywhere. Only a lower bound at the initial time is needed. -/
theorem future_escape_of_ae_le_deriv_on_low {R : ℝ → ℝ} {a K c L : ℝ}
    (hc : 0 < c) (hL : L ≤ R a)
    (hR : ∀ x y, a ≤ x → x ≤ y → AbsolutelyContinuousOnInterval R x y)
    (hd : ∀ᵐ t, a ≤ t → R t ≤ K → c ≤ deriv R t) :
    ∃ b ≥ a, (∀ t ≥ b, K ≤ R t) ∧ ∀ᵐ t ∂volume.restrict (Ici b), K < R t := by
  have hclip {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) : min (R x) K ≤ min (R y) K :=
    clip_le_of_low_deriv_nonneg hxy (hR x y hx hxy)
      (hd.mono fun _ ht hm hlt ↦ hc.le.trans (ht (hx.trans hm.1) hlt.le))
  let D : ℝ := (max (K - L) 0 + 1) / c
  have hD : 0 ≤ D := div_nonneg (add_nonneg (le_max_right _ _) zero_le_one) hc.le
  have htravel : K - L < c * D := by
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
    exact (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  let b := a + D
  have hab : a ≤ b := le_add_of_nonneg_right hD
  have hb : K ≤ R b := by
    by_contra! hlow
    have hg := ray_sub_ge_mul_sub_of_ae_deriv_ge hab (hR a b le_rfl hab)
      (c := c) (by
        filter_upwards [hd] with t ht hm
        have hmin := (hclip hm.1 hm.2).trans_lt ((min_le_left _ _).trans_lt hlow)
        exact ht hm.1 ((min_lt_iff.mp hmin).resolve_right (lt_irrefl K)).le)
    have hlength : b - a = D := add_sub_cancel_left a D
    rw [hlength] at hg
    linarith only [hg, htravel, hL, hlow]
  have hhigh (t : ℝ) (ht : b ≤ t) : K ≤ R t := by
    have h := hclip hab ht
    rw [min_eq_right hb] at h
    exact h.trans (min_le_left _ _)
  refine ⟨b, hab, hhigh, (ae_restrict_iff' measurableSet_Ici).2 ?_⟩
  have hz (m : ℕ) : ∀ᵐ t : ℝ, t ∈ uIcc b (b + m) → R t = K → deriv R t = 0 :=
    (ae_hasDerivAt_zero_on_level (hR b (b + m) hab
      (le_add_of_nonneg_right (Nat.cast_nonneg m))) K).mono
      fun _ ht hm heq ↦ (ht hm heq).1.deriv
  filter_upwards [ae_all_iff.2 hz, hd] with t ht hdt hbt
  have hk := hhigh t hbt
  refine lt_of_le_of_ne hk fun heq ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (t - b)
  have htm : t ≤ b + (m : ℝ) := by linarith only [hm]
  have hzero := ht m (Icc_subset_uIcc ⟨hbt, htm⟩) heq.symm
  exact hc.not_ge (hzero ▸ hdt (hab.trans hbt) heq.ge)

/-- A negative slope at or below the threshold forces escape toward the past.
The escape coordinate stays at least at the threshold on that tail, and the
threshold level has measure zero there. -/
theorem past_escape_of_ae_deriv_le_on_low {R : ℝ → ℝ} {a K c L : ℝ}
    (hc : 0 < c) (hL : L ≤ R a)
    (hR : ∀ x y, x ≤ y → y ≤ a → AbsolutelyContinuousOnInterval R x y)
    (hd : ∀ᵐ t, t ≤ a → R t ≤ K → deriv R t ≤ -c) :
    ∃ b ≤ a, (∀ t ≤ b, K ≤ R t) ∧ ∀ᵐ t ∂volume.restrict (Iic b), K < R t := by
  have hclip {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ a) : min (R y) K ≤ min (R x) K :=
    clip_le_of_low_deriv_nonpos hxy (hR x y hxy hy)
      (hd.mono fun _ ht hm hlt ↦ (ht (hm.2.trans hy) hlt.le).trans (neg_nonpos.mpr hc.le))
  let D : ℝ := (max (K - L) 0 + 1) / c
  have hD : 0 ≤ D := div_nonneg (add_nonneg (le_max_right _ _) zero_le_one) hc.le
  have htravel : K - L < c * D := by
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
    exact (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  let b := a - D
  have hba : b ≤ a := sub_le_self _ hD
  have hb : K ≤ R b := by
    by_contra! hlow
    have hg := ray_sub_ge_mul_sub_of_ae_deriv_ge hba (hR b a hba le_rfl).neg
      (c := c) (by
        filter_upwards [hd] with t ht hm
        have hmin := (hclip hm.1 hm.2).trans_lt
          ((min_le_left _ _).trans_lt hlow)
        rw [deriv.neg]
        have h := ht hm.2 ((min_lt_iff.mp hmin).resolve_right (lt_irrefl K)).le
        linarith only [h])
    have hlength : a - b = D := sub_sub_cancel a D
    rw [hlength, Pi.neg_apply, Pi.neg_apply, neg_sub_neg] at hg
    linarith only [hg, htravel, hL, hlow]
  have hhigh (t : ℝ) (ht : t ≤ b) : K ≤ R t := by
    have h := hclip ht hba
    rw [min_eq_right hb] at h
    exact h.trans (min_le_left _ _)
  refine ⟨b, hba, hhigh, (ae_restrict_iff' measurableSet_Iic).2 ?_⟩
  have hz (m : ℕ) : ∀ᵐ t : ℝ, t ∈ uIcc (b - m) b → R t = K → deriv R t = 0 :=
    (ae_hasDerivAt_zero_on_level (hR (b - m) b
      (sub_le_self _ (Nat.cast_nonneg m)) hba) K).mono
      fun _ ht hm heq ↦ (ht hm heq).1.deriv
  filter_upwards [ae_all_iff.2 hz, hd] with t ht hdt htb
  have hk := hhigh t htb
  refine lt_of_le_of_ne hk fun heq ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (b - t)
  have htm : b - (m : ℝ) ≤ t := by linarith only [hm]
  have hzero := ht m (Icc_subset_uIcc ⟨htm, htb⟩) heq.symm
  have h := hdt (htb.trans hba) heq.ge
  linarith only [hc, hzero, h]

private theorem abs_le_on_Icc_of_ae {F : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hB : ∀ᵐ t ∂volume.restrict (Icc a b), |F t| ≤ B) :
    ∀ t ∈ Icc a b, |F t| ≤ B := by
  have hcont : ContinuousOn F (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hF.continuousOn
  have heq : (fun t ↦ min (|F t|) B) =ᵐ[volume.restrict (Icc a b)] (fun t ↦ |F t|) :=
    hB.mono fun _ ht ↦ min_eq_left ht
  have hmin : ContinuousOn (fun t ↦ min (|F t|) B) (Icc a b) :=
    (LipschitzWith.id.min_const B).continuous.comp_continuousOn hcont.abs
  have hon := Measure.eqOn_Icc_of_ae_eq volume hab.ne heq hmin hcont.abs
  exact fun t ht ↦ (hon ht).symm.le.trans (min_le_right _ _)

/-- An eventual lower bound for an oriented average gives the corresponding lower
bound for the upper rate of the action obtained by multiplying the control by a
positive constant. The endpoint map may move in either direction. -/
theorem mul_le_limsup_scaled_action_rate {v s : ℝ → ℝ} {b c M p : ℝ}
    (hM : ∀ᵐ t, |v t| ≤ M) (hp : 0 < p)
    (hs : ∀ᶠ T in atTop, |s T - b| = T)
    (havg : ∀ d < c, ∀ᶠ T in atTop, d ≤ (∫ t in b..s T, v t) / T) :
    p * c ≤ limsup (fun T ↦ (∫ t in b..s T, p * v t) / T) atTop := by
  have hscale (T : ℝ) :
      (∫ t in b..s T, p * v t) / T = p * ((∫ t in b..s T, v t) / T) := by
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
  have hupper : ∀ᶠ T in atTop, (∫ t in b..s T, p * v t) / T ≤ p * M := by
    filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with T hlen hT
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := b) (b := s T) (f := v) (hM.mono fun t ht _ ↦ by simpa only [Real.norm_eq_abs] using ht)
    rw [Real.norm_eq_abs, hlen] at hbound
    rw [hscale]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hT).2 ((le_abs_self _).trans hbound)) hp.le
  apply le_limsup_of_le ⟨p * M, hupper⟩
  intro y hy
  by_contra! hlt
  have hydiv : y / p < c := (div_lt_iff₀ hp).2 (by rwa [mul_comm c p])
  obtain ⟨d, hyd, hdc⟩ := exists_between hydiv
  obtain ⟨T, hT, hTy⟩ := ((havg d hdc).and hy).exists
  rw [hscale] at hTy
  have hle := (mul_le_mul_of_nonneg_left hT hp.le).trans hTy
  exact (not_lt_of_ge hle) (by simpa only [mul_comm d p] using (div_lt_iff₀ hp).1 hyd)

/-- The center-jump dichotomy selects a center-free tail on which the signed control
has lower average at least `n₀ / 2`. A bounded escape coordinate can satisfy its
slope bound only in the oriented low-speed zone. Both primitive estimates, the
bound and the differential inequality, are required only above the escape
threshold. On the same tail every positive multiple of the control has positive
upper action rate, with both rates measured from the same finite base time. -/
theorem oriented_average_of_center_jumps
    {centers : Set ℝ} {n R Fplus Fminus v : ℝ → ℝ}
    {n₀ γ c₄ BR Bplus Bminus M b : ℝ}
    (h₀ : 0 < n₀) (hγ : 0 < γ) (hclosed : IsClosed centers)
    (hn : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval n x y)
    (hdn : ∀ᵐ t, t ∉ centers → |n t| ≤ n₀ → γ ≤ deriv n t)
    (hleft : ∀ z ∈ centers, ∃ l < z, ∀ t ∈ Ioo l z, n t ≤ -n₀)
    (hright : ∀ z ∈ centers, ∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ n t)
    (hR : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval R x y)
    (hBR : ∀ t ∉ centers, |R t| ≤ BR)
    (hdRplus : ∀ᵐ t, t ∉ centers → n₀ ≤ n t → R t ≤ c₄ → n₀ / 2 ≤ deriv R t)
    (hdRminus : ∀ᵐ t, t ∉ centers → n t ≤ -n₀ → R t ≤ c₄ → deriv R t ≤ -(n₀ / 2))
    (hFplus : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval Fplus x y)
    (hFminus : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval Fminus x y)
    (hBplus : ∀ t ∉ centers, n₀ ≤ n t → c₄ < R t → |Fplus t| ≤ Bplus)
    (hBminus : ∀ t ∉ centers, n t ≤ -n₀ → c₄ < R t → |Fminus t| ≤ Bminus)
    (hdFplus : ∀ᵐ t, t ∉ centers → n₀ ≤ n t → c₄ < R t → n₀ / 2 ≤ deriv Fplus t + v t)
    (hdFminus : ∀ᵐ t, t ∉ centers → n t ≤ -n₀ → c₄ < R t → deriv Fminus t + v t ≤ -(n₀ / 2))
    (hv : AEMeasurable v volume) (hM : ∀ᵐ t, |v t| ≤ M) :
    ((n₀ / 2 ≤ liminf (fun T ↦ (∫ t in b..b + T, v t) / T) atTop) ∧
      ∀ p > 0, 0 < limsup (fun T ↦ (∫ t in b..b + T, p * v t) / T) atTop) ∨
    ((n₀ / 2 ≤ liminf (fun T ↦ (∫ t in b..b - T, v t) / T) atTop) ∧
      ∀ p > 0, 0 < limsup (fun T ↦ (∫ t in b..b - T, p * v t) / T) atTop) := by
  have hc : 0 < n₀ / 2 := half_pos h₀
  rcases ray_orientation_dichotomy_of_center_jumps h₀ hγ hclosed hn hdn hleft hright with
    ⟨a, ha⟩ | ⟨a, ha⟩
  · have hoff {x y : ℝ} (hx : a ≤ x) : Icc x y ⊆ centersᶜ :=
      fun t ht ↦ (ha t (hx.trans ht.1)).1
    obtain ⟨z, haz, _, hz⟩ := future_escape_of_ae_le_deriv_on_low hc
      (abs_le.mp (hBR a (ha a le_rfl).1)).1
      (fun x y hx hxy ↦ hR x y hxy (hoff hx))
      (hdRplus.mono fun t ht hat ↦ ht (ha t hat).1 (ha t hat).2)
    have hdiff : ∀ᵐ t ∂volume.restrict (Ici z), n₀ / 2 ≤ deriv Fplus t + v t := by
      filter_upwards [hz, ae_restrict_of_ae hdFplus, ae_restrict_mem measurableSet_Ici]
        with t hRt ht hzt
      have h := ha t (haz.trans hzt)
      exact ht h.1 h.2 hRt
    have hbound : ∀ t ≥ z, |Fplus t| ≤ Bplus := by
      intro t hzt
      have hty := lt_add_of_pos_right t zero_lt_one
      have hzy := hzt.trans_lt hty
      apply abs_le_on_Icc_of_ae hzy (hFplus z (t + 1) hzy.le (hoff haz)) _ t ⟨hzt, hty.le⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Icc z (t + 1) ⊆ Ici z from fun _ hs ↦ hs.1) hz, ae_restrict_mem measurableSet_Icc]
        with r hr hrs
      have h := ha r (haz.trans hrs.1)
      exact hBplus r h.1 h.2 hr
    obtain ⟨hevent, hlim⟩ := future_signed_average_of_ae_le_deriv_add (b := b)
      (fun t ht ↦ hFplus z t ht (hoff haz)) hbound hv hM hdiff
    refine Or.inl ⟨hlim, fun p hp ↦ (mul_pos hp hc).trans_le ?_⟩
    exact mul_le_limsup_scaled_action_rate hM hp
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
        rw [add_sub_cancel_left, abs_of_nonneg hT]) hevent
  · have hoff {x y : ℝ} (hy : y ≤ a) : Icc x y ⊆ centersᶜ :=
      fun t ht ↦ (ha t (ht.2.trans hy)).1
    obtain ⟨z, hza, _, hz⟩ := past_escape_of_ae_deriv_le_on_low hc
      (abs_le.mp (hBR a (ha a le_rfl).1)).1
      (fun x y hxy hy ↦ hR x y hxy (hoff hy))
      (hdRminus.mono fun t ht hta ↦ ht (ha t hta).1 (ha t hta).2)
    have hdiff : ∀ᵐ t ∂volume.restrict (Iic z), deriv Fminus t + v t ≤ -(n₀ / 2) := by
      filter_upwards [hz, ae_restrict_of_ae hdFminus, ae_restrict_mem measurableSet_Iic]
        with t hRt ht htz
      have h := ha t (htz.trans hza)
      exact ht h.1 h.2 hRt
    have hbound : ∀ t ≤ z, |Fminus t| ≤ Bminus := by
      intro t htz
      have hyt := sub_lt_self t zero_lt_one
      have hyz := hyt.trans_le htz
      apply abs_le_on_Icc_of_ae hyz (hFminus (t - 1) z hyz.le (hoff hza)) _ t ⟨hyt.le, htz⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Icc (t - 1) z ⊆ Iic z from fun _ hs ↦ hs.2) hz, ae_restrict_mem measurableSet_Icc]
        with r hr hrs
      have h := ha r (hrs.2.trans hza)
      exact hBminus r h.1 h.2 hr
    obtain ⟨hevent, hlim⟩ := past_signed_average_of_ae_deriv_add_le (b := b)
      (fun t ht ↦ hFminus t z ht (hoff hza)) hbound hv hM hdiff
    refine Or.inr ⟨hlim, fun p hp ↦ (mul_pos hp hc).trans_le ?_⟩
    exact mul_le_limsup_scaled_action_rate hM hp
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hT]) hevent

end NLW
