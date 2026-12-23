module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A continuity argument for energies at all centers

Section 6.2, Step 5 of the proof of Proposition 6.3. The differential inequality for the energy
localized at one center holds as long as the short words are small everywhere. The short words are
in turn controlled by the energies at all centers. The continuity argument therefore runs on the
supremum of the short words, with a family of energies indexed by the centers, and with no
uniformity of the energies in the center other than the bounds themselves.
-/

public section

open Set

namespace NLW

/-- Section 6.2: Gronwall's inequality with a nonnegative rate `Φ'` and a constant forcing.
-/
theorem outerExact_gronwall {E E' Φ φ : ℝ → ℝ} {a t P : ℝ} (hat : a ≤ t) (hP : 0 ≤ P)
    (hE : ContinuousOn E (Icc a t)) (hd : ∀ s ∈ Ioo a t, HasDerivAt E (E' s) s)
    (hΦ : ContinuousOn Φ (Icc a t)) (hΦd : ∀ s ∈ Ioo a t, HasDerivAt Φ (φ s) s)
    (hφ : ∀ s ∈ Ioo a t, 0 ≤ φ s) (hle : ∀ s ∈ Ioo a t, E' s ≤ φ s * E s + P) :
    E t ≤ Real.exp (Φ t - Φ a) * (E a + P * (t - a)) := by
  have hmono : MonotoneOn Φ (Icc a t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a t) hΦ ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hΦd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun s hs ↦ (hΦd s hs).deriv ▸ hφ s hs
  let h (s : ℝ) := Real.exp (-(Φ s - Φ a)) * E s - P * s
  have hhc : ContinuousOn h (Icc a t) :=
    ((Real.continuous_exp.comp_continuousOn (hΦ.sub continuousOn_const).neg).mul hE).sub
      (continuousOn_const.mul continuousOn_id)
  have hhd (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt h
      ((Real.exp (-(Φ s - Φ a)) * -φ s) * E s + Real.exp (-(Φ s - Φ a)) * E' s - P * 1) s :=
    ((((hΦd s hs).sub_const (Φ a)).neg.exp).mul (hd s hs)).sub ((hasDerivAt_id s).const_mul P)
  have hanti : AntitoneOn h (Icc a t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a t) hhc ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hhd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hhd s hs).deriv]
      have he := Real.exp_pos (-(Φ s - Φ a))
      have he₁ : Real.exp (-(Φ s - Φ a)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos, sub_nonneg]
        exact hmono ⟨le_rfl, hat⟩ (Ioo_subset_Icc_self hs) hs.1.le
      have h₁ := mul_le_mul_of_nonneg_left (hle s hs) he.le
      have h₂ := mul_le_mul_of_nonneg_right he₁ hP
      linarith only [h₁, h₂]
  have h₀ := hanti ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat
  simp only [h, sub_self, neg_zero, Real.exp_zero, one_mul] at h₀
  have hinv : Real.exp (Φ t - Φ a) * Real.exp (-(Φ t - Φ a)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_left
    (show Real.exp (-(Φ t - Φ a)) * E t ≤ E a + P * (t - a) by linarith only [h₀])
    (Real.exp_pos (Φ t - Φ a)).le
  rwa [← mul_assoc, hinv, one_mul] at hm

/-- Section 6.2, the continuity argument at all centers. The energies `E i` satisfy the differential
inequality while the size `S` of the short words is at most `κ`, and `S` is at most `S₁ < κ` at
every interior time at which all energies are at most `Q`. If the growth of the data and of the
forcing stays below `Q`, both bounds hold on the whole interval. -/
theorem outerExact_bootstrap {ι : Type*} {E E' : ι → ℝ → ℝ} {S Φ φ : ℝ → ℝ}
    {a b P Q R Gr κ S₁ : ℝ} (hP : 0 ≤ P)
    (hE : ∀ i, ContinuousOn (E i) (Icc a b))
    (hd : ∀ i, ∀ s ∈ Ioo a b, HasDerivAt (E i) (E' i s) s)
    (hΦ : ContinuousOn Φ (Icc a b)) (hΦd : ∀ s ∈ Ioo a b, HasDerivAt Φ (φ s) s)
    (hφ : ∀ s ∈ Ioo a b, 0 ≤ φ s)
    (hle : ∀ s ∈ Ioo a b, S s ≤ κ → ∀ i, E' i s ≤ φ s * E i s + P)
    (hEa : ∀ i, 0 ≤ E i a ∧ E i a ≤ R) (hGr : ∀ s ∈ Icc a b, Real.exp (Φ s - Φ a) ≤ Gr)
    (hQ : Gr * (R + P * (b - a)) ≤ Q)
    (hS : ContinuousOn S (Icc a b)) (hSa : S a < κ) (hκ : S₁ < κ)
    (hES : ∀ s ∈ Ioo a b, (∀ i, E i s ≤ Q) → S s ≤ S₁) :
    ∀ t ∈ Icc a b, S t < κ ∧ ∀ i, E i t ≤ Q := by
  have hgrow (t : ℝ) (ht : t ∈ Icc a b) (hs : ∀ s ∈ Ioo a t, S s ≤ κ) (i : ι) : E i t ≤ Q := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hsub' (s : ℝ) (h : s ∈ Ioo a t) : s ∈ Ioo a b := ⟨h.1, h.2.trans_le ht.2⟩
    have h := outerExact_gronwall ht.1 hP ((hE i).mono hsub) (fun s h ↦ hd i s (hsub' s h))
      (hΦ.mono hsub) (fun s h ↦ hΦd s (hsub' s h)) (fun s h ↦ hφ s (hsub' s h))
      (fun s h ↦ hle s (hsub' s h) (hs s h) i)
    refine h.trans (le_trans (mul_le_mul (hGr t ht) (add_le_add (hEa i).2
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hP)) ?_ ?_) hQ)
    · exact add_nonneg (hEa i).1 (mul_nonneg hP (sub_nonneg.mpr ht.1))
    · exact (Real.exp_pos _).le.trans (hGr t ht)
  have hall : ∀ t ∈ Icc a b, S t < κ := by
    by_contra hcon
    push Not at hcon
    let T := Icc a b ∩ S ⁻¹' Ici κ
    have hT : T.Nonempty := by
      obtain ⟨t, ht, h⟩ := hcon
      exact ⟨t, ht, h⟩
    have hTc : IsClosed T := hS.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hTb : BddBelow T := ⟨a, fun s hs ↦ hs.1.1⟩
    have hmem := hTc.csInf_mem hT hTb
    set q := sInf T with hq
    have hlt (s : ℝ) (hs : s ∈ Ico a q) : S s < κ := by
      by_contra h
      exact (not_le.mpr hs.2) (csInf_le hTb ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp h⟩)
    have hqa : a < q := by
      rcases hmem.1.1.lt_or_eq with h | h
      · exact h
      · exact absurd (h ▸ hmem.2 : S a ∈ Ici κ) (not_le.mpr hSa)
    have hsmall (s : ℝ) (hs : s ∈ Ioo a q) : S s ≤ S₁ :=
      hES s ⟨hs.1, hs.2.trans_le hmem.1.2⟩ (hgrow s ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩
        fun r hr ↦ (hlt r ⟨hr.1.le, hr.2.trans hs.2⟩).le)
    have hlim : S q ≤ S₁ := by
      have hc : ContinuousWithinAt S (Icc a b) q := hS q hmem.1
      have hc' : ContinuousWithinAt S (Ioo a q) q := hc.mono fun s hs ↦
        ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩
      have : (nhdsWithin q (Ioo a q)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hqa.ne]
        exact ⟨hqa.le, le_rfl⟩
      exact le_of_tendsto hc' (eventually_nhdsWithin_of_forall hsmall)
    exact (not_le.mpr (hlim.trans_lt hκ)) hmem.2
  exact fun t ht ↦ ⟨hall t ht, hgrow t ht fun s hs ↦ (hall s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le⟩

end NLW
