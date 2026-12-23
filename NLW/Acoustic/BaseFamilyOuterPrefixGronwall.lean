module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A continuity argument with rate `q / s`

Section 6.2, Step 5 of the proof of Proposition 6.3. The differential inequality `E' ≤ (q / s) E +
P` holds while `E` stays below a threshold. The integral of `q / s` from the inner time is
logarithmic, so the growth is the power `(t / a) ^ q`, and small data keep `E` below the threshold.
-/

public section

namespace NLW

open Set

/-- Section 6.2: growth with rate `q / s` is a power of the ratio of times. -/
theorem le_div_rpow_mul_of_deriv_le {E E' : ℝ → ℝ} {a t q P : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hq : 0 ≤ q) (hP : 0 ≤ P) (hE : ContinuousOn E (Icc a t))
    (hd : ∀ s ∈ Ioo a t, HasDerivAt E (E' s) s)
    (hle : ∀ s ∈ Ioo a t, E' s ≤ q / s * E s + P) :
    E t ≤ (t / a) ^ q * (E a + P * (t - a)) := by
  let h (s : ℝ) := (s / a) ^ (-q) * E s - P * s
  have hpos (s : ℝ) (hs : a ≤ s) : 0 < s / a := div_pos (ha.trans_le hs) ha
  have hhc : ContinuousOn h (Icc a t) := by
    refine (ContinuousOn.mul ?_ hE).sub (continuousOn_const.mul continuousOn_id)
    exact (continuousOn_id.div_const a).rpow_const fun s hs ↦ Or.inl (hpos s hs.1).ne'
  have hhd (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt h
      ((1 / a * (-q) * (s / a) ^ (-q - 1)) * E s + (s / a) ^ (-q) * E' s - P * 1) s :=
    ((((hasDerivAt_id s).div_const a).rpow_const (Or.inl (hpos s hs.1.le).ne')).mul
      (hd s hs)).sub ((hasDerivAt_id s).const_mul P)
  have hanti : AntitoneOn h (Icc a t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a t) hhc ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hhd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hhd s hs).deriv]
      have hs₀ : 0 < s := ha.trans hs.1
      have hr := hpos s hs.1.le
      have hrp : 0 < (s / a) ^ (-q) := Real.rpow_pos_of_pos hr _
      have hr₁ : (s / a) ^ (-q) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div ha).mpr hs.1.le) (neg_nonpos.mpr hq)
      have he : 1 / a * (-q) * (s / a) ^ (-q - 1) = -(q / s) * (s / a) ^ (-q) := by
        rw [Real.rpow_sub_one hr.ne']
        field_simp
      rw [he]
      have h₁ := mul_le_mul_of_nonneg_left (hle s hs) hrp.le
      have h₂ := mul_le_mul_of_nonneg_right hr₁ hP
      linarith only [h₁, h₂]
  have hle' := hanti ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat
  have hr := hpos t hat
  have hinv : (t / a) ^ q * (t / a) ^ (-q) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  simp only [h, div_self ha.ne', Real.one_rpow, one_mul] at hle'
  have hm := mul_le_mul_of_nonneg_left
    (show (t / a) ^ (-q) * E t ≤ E a + P * (t - a) by linarith only [hle'])
    (Real.rpow_nonneg hr.le q)
  rwa [← mul_assoc, hinv, one_mul] at hm

/-- Section 6.2, the continuity argument: when the differential inequality is known only below the
threshold `θ`, data and forcing that keep the growth bound below `θ` keep `E` below `θ` on the whole
interval. -/
theorem le_div_rpow_mul_of_bootstrap {E E' : ℝ → ℝ} {a b q P θ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq : 0 ≤ q) (hP : 0 ≤ P) (hE₀ : 0 ≤ E a) (hE : ContinuousOn E (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt E (E' s) s)
    (hle : ∀ s ∈ Ioo a b, E s ≤ θ → E' s ≤ q / s * E s + P)
    (hsmall : (b / a) ^ q * (E a + P * (b - a)) < θ) :
    ∀ t ∈ Icc a b, E t ≤ (b / a) ^ q * (E a + P * (b - a)) := by
  have hbound (t : ℝ) (ht : t ∈ Icc a b) (hθ : ∀ s ∈ Ioo a t, E s ≤ θ) :
      E t ≤ (b / a) ^ q * (E a + P * (b - a)) := by
    have h := le_div_rpow_mul_of_deriv_le ha ht.1 hq hP (hE.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs ↦ hle s ⟨hs.1, hs.2.trans_le ht.2⟩ (hθ s hs))
    refine h.trans (mul_le_mul ?_ ?_ ?_ ?_)
    · exact Real.rpow_le_rpow (div_pos (ha.trans_le ht.1) ha).le
        (div_le_div_of_nonneg_right ht.2 ha.le) hq
    · have := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hP
      linarith only [this]
    · exact add_nonneg hE₀ (mul_nonneg hP (sub_nonneg.mpr ht.1))
    · exact Real.rpow_nonneg (div_pos (ha.trans_le hab) ha).le _
  have hall : ∀ t ∈ Icc a b, E t < θ := by
    by_contra hcon
    push Not at hcon
    let S := Icc a b ∩ E ⁻¹' Ici θ
    have hS : S.Nonempty := by
      obtain ⟨t, ht, htθ⟩ := hcon
      exact ⟨t, ht, htθ⟩
    have hScl : IsClosed S := hE.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSb : BddBelow S := ⟨a, fun s hs ↦ hs.1.1⟩
    have hmem := hScl.csInf_mem hS hSb
    have hlt : E (sInf S) < θ := (hbound _ hmem.1 fun s hs ↦ by
      by_contra h
      exact (not_le.mpr hs.2) (csInf_le hSb
        ⟨⟨hs.1.le, hs.2.le.trans hmem.1.2⟩, (not_le.mp h).le⟩)).trans_lt hsmall
    exact (not_le.mpr hlt) hmem.2
  exact fun t ht ↦ hbound t ht fun s hs ↦ (hall s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le

end NLW
