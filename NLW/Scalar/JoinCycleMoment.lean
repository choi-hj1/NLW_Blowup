module

public import NLW.Statement
public import NLW.Scalar.ShiftWeight
public import Mathlib.Analysis.Fourier.FourierTransform

import NLW.Scalar.TerminalMoment

/-! # Low Fourier moments of cycle coefficients

Eight bounded spatial jets and common compact support control the absolute
Mathlib Fourier moments through degree two, including fixed real normalizations.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

/-- On a common compact support, spatial derivatives through order eight
control the absolute Fourier moments of degrees zero, one and two. The bound
is linear in the jet bound and in the absolute value of the real normalization. -/
theorem exists_join_cycle_fourier_moment_le_of_tsupport_subset
    {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : Space → ℂ} {B : ℝ}, 0 ≤ B →
      ContDiff ℝ 8 c → tsupport c ⊆ K →
      (∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ B) →
      ∀ (r : ℝ) (j : ℕ), j ≤ 2 →
        Integrable (fun ξ ↦ ‖𝓕 (fun x ↦ r • c x) ξ‖ * japaneseBracket ξ ^ j) ∧
        (∫ ξ, ‖𝓕 (fun x ↦ r • c x) ξ‖ * japaneseBracket ξ ^ j) ≤ C * B * |r| := by
  obtain ⟨C, hC, hmoment⟩ := exists_cubic_fourier_moment_le_of_support_subset hK
  refine ⟨C, hC, ?_⟩
  intro c B hB hc hsc hjets r j hj
  obtain ⟨hm, hb, hi, _, _⟩ := hmoment hc hsc
    (H := 1) one_pos hB (by simpa only [one_zpow, mul_one] using hjets)
  have hcont : Continuous (𝓕 c) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  have hpos (ξ : Space) : 0 ≤ ‖𝓕 c ξ‖ * japaneseBracket ξ ^ j :=
    mul_nonneg (norm_nonneg _) (pow_nonneg (japaneseBracket_pos ξ).le _)
  have hle (ξ : Space) :
      ‖𝓕 c ξ‖ * japaneseBracket ξ ^ j ≤ japaneseBracket ξ ^ 3 * ‖𝓕 c ξ‖ := by
    rw [mul_comm ‖𝓕 c ξ‖]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_japaneseBracket ξ) (hj.trans (by decide))) (norm_nonneg _)
  have hint : Integrable (fun ξ ↦ ‖𝓕 c ξ‖ * japaneseBracket ξ ^ j) :=
    hm.mono' (hcont.norm.mul (lipschitzWith_japaneseBracket.continuous.pow j)).aestronglyMeasurable
      (.of_forall fun ξ ↦ (Real.norm_of_nonneg (hpos ξ)).trans_le (hle ξ))
  have hbound : (∫ ξ, ‖𝓕 c ξ‖ * japaneseBracket ξ ^ j) ≤ C * B :=
    (integral_mono_of_nonneg (.of_forall hpos) hm (.of_forall hle)).trans
      (by simpa only [one_zpow, mul_one] using hb)
  have hscale (ξ : Space) :
      ‖𝓕 (fun x ↦ r • c x) ξ‖ * japaneseBracket ξ ^ j =
        |r| * (‖𝓕 c ξ‖ * japaneseBracket ξ ^ j) := by
    have heq : 𝓕 (fun x ↦ r • c x) ξ = r • 𝓕 c ξ := by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_smul]
      congr 1
      funext x
      rw [Circle.smul_def, Circle.smul_def, smul_comm]
    rw [heq, norm_smul, Real.norm_eq_abs, mul_assoc]
  simp_rw [hscale]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm (C * B)]
  exact mul_le_mul_of_nonneg_left hbound (abs_nonneg r)

/-- A family of coefficients constant outside the same compact set has
uniform absolute Fourier moments through degree two after subtraction of its
exterior constants. The single constant depends only on the compact set.
The order-zero bound is imposed on the original coefficient. -/
theorem exists_join_cycle_fourier_moment_le_of_eq_const_off
    {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Space → ℂ} {b : ℂ} {B : ℝ}, 0 ≤ B →
      ContDiff ℝ 8 U → (∀ x ∉ K, U x = b) → (∀ x, ‖U x‖ ≤ B) →
      (∀ n : ℕ, 1 ≤ n → n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n U x‖ ≤ B) →
      ∀ (r : ℝ) (j : ℕ), j ≤ 2 →
        Integrable (fun ξ ↦ ‖𝓕 (fun x ↦ r • (U x - b)) ξ‖ * japaneseBracket ξ ^ j) ∧
        (∫ ξ, ‖𝓕 (fun x ↦ r • (U x - b)) ξ‖ * japaneseBracket ξ ^ j) ≤ C * B * |r| := by
  obtain ⟨C, hC, hmoment⟩ := exists_join_cycle_fourier_moment_le_of_tsupport_subset hK
  refine ⟨C * 2, mul_nonneg hC zero_le_two, ?_⟩
  intro U b B hB hU hout hzero hjets r j hj
  have hs : tsupport (fun x ↦ U x - b) ⊆ K :=
    closure_minimal (fun x hx ↦ by
      by_contra hxK
      exact hx (sub_eq_zero.mpr (hout x hxK))) hK.isClosed
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by
    by_contra! he
    exact hK.ne_univ (eq_univ_of_forall he)
  have hbzero : ‖b‖ ≤ B := hout y hy ▸ hzero y
  have hd (n : ℕ) (hn : n ≤ 8) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y ↦ U y - b) x‖ ≤ 2 * B := by
    cases n with
    | zero =>
        rw [norm_iteratedFDeriv_zero, two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hzero x) hbzero)
    | succ n =>
        rw [iteratedFDeriv_sub_const_apply (Nat.succ_pos n) b, two_mul]
        exact (hjets _ (Nat.succ_pos n) hn x).trans (le_add_of_nonneg_right hB)
  obtain ⟨hm, hb⟩ := hmoment (mul_nonneg zero_le_two hB) (hU.sub contDiff_const) hs hd r j hj
  exact ⟨hm, by simpa only [mul_assoc] using hb⟩

end NLW
