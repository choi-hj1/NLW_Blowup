module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Choice of the initial section of the outward continuation

The choice of the initial surface `s = s_a` for the continuation in the proof of Theorem 3(ii): on a
fixed short interval of the overlap, choose a section whose squared tangential norm is at most twice
its average, among sections of any prescribed full-measure set (for instance Lebesgue points of the
tangential data).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace NLW

/-- Theorem 3(ii): on an interval `(a, b)`, every set `S` of full measure contains a section `s` at
which a nonnegative function is at most twice its average `(∫ f) / (b - a)`. -/
theorem exists_timeLineOutward_section {a b : ℝ} (hab : a < b) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo a b))) {S : Set ℝ}
    (hS : volume (Ioo a b \ S) = 0) :
    ∃ s ∈ Ioo a b ∩ S,
      f s ≤ 2 * (∫⁻ t in Ioo a b, f t) / ENNReal.ofReal (b - a) := by
  set M := ∫⁻ t in Ioo a b, f t
  set L := ENNReal.ofReal (b - a)
  have hL0 : L ≠ 0 := by simpa [L] using hab
  have hLtop : L ≠ ∞ := ENNReal.ofReal_ne_top
  have hvol : volume (Ioo a b ∩ S) = L := by
    have h₁ : volume (Ioo a b) = L := Real.volume_Ioo
    rw [← h₁]
    refine le_antisymm (measure_mono inter_subset_left) ?_
    calc volume (Ioo a b) ≤ volume (Ioo a b ∩ S) + volume (Ioo a b \ S) :=
          measure_le_inter_add_sdiff _ _ _
      _ = volume (Ioo a b ∩ S) := by rw [hS, add_zero]
  by_contra hcon
  push Not at hcon
  set c := 2 * M / L
  have hsub : Ioo a b ∩ S ⊆ {t | c < f t} := fun t ht ↦ hcon t ht
  by_cases hM : M = 0
  · have hc : c = 0 := by simp [c, hM]
    have hzero : f =ᵐ[volume.restrict (Ioo a b)] 0 := (lintegral_eq_zero_iff' hf).mp hM
    have hnull : volume.restrict (Ioo a b) {t | c < f t} = 0 := by
      have h := ae_iff.mp (show ∀ᵐ t ∂(volume.restrict (Ioo a b)), ¬ c < f t by
        filter_upwards [hzero] with t ht
        simp [ht, hc])
      simpa using h
    have : volume (Ioo a b ∩ S) ≤ volume.restrict (Ioo a b) {t | c < f t} := by
      rw [Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono fun t ht ↦ ⟨hsub ht, ht.1⟩
    rw [hnull, hvol] at this
    exact hL0 (le_antisymm this bot_le)
  · have hmarkov := mul_meas_ge_le_lintegral₀ hf c
    have hge : L ≤ volume.restrict (Ioo a b) {t | c ≤ f t} := by
      rw [Measure.restrict_apply' measurableSet_Ioo, ← hvol]
      exact measure_mono fun t ht ↦ ⟨show c ≤ f t from (hsub ht).le, ht.1⟩
    have hMtop : M ≠ ∞ := by
      intro htop
      have : c = ∞ := by
        simp [c, htop, ENNReal.mul_top, ENNReal.top_div_of_ne_top hLtop]
      obtain ⟨t, ht⟩ : (Ioo a b ∩ S).Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, measure_empty] at hvol
        exact hL0 hvol.symm
      exact (not_top_lt (this ▸ hcon t ht))
    have h2 : c * L ≤ M := (by gcongr : c * L ≤ c * _).trans hmarkov
    have hcL : c * L = 2 * M := ENNReal.div_mul_cancel hL0 hLtop
    rw [hcL] at h2
    have h3 : M + M ≤ M + 0 := by rwa [add_zero, ← two_mul]
    exact hM (le_antisymm ((ENNReal.add_le_add_iff_left hMtop).mp h3) bot_le)

end NLW
