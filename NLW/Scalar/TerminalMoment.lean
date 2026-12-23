module

public import NLW.Statement
public import NLW.Scalar.ShiftWeight
public import Mathlib.Analysis.Fourier.FourierTransform

import NLW.Scalar.FourierField
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cubic Fourier moments of terminal coefficients

Eight integrable spatial derivatives give enough decay to integrate a cubic
Fourier weight in three dimensions. A common compact support converts uniform
derivative bounds into an estimate with the same dependence on the scale.
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform

private theorem integrable_iteratedFDeriv_of_compactSupport {f : Space → ℂ}
    (hf : ContDiff ℝ 8 f) (hs : HasCompactSupport f) {n : ℕ} (hn : n ≤ 8) :
    Integrable (iteratedFDeriv ℝ n f) :=
  (hf.continuous_iteratedFDeriv (by exact_mod_cast hn)).integrable_of_hasCompactSupport
    (hs.iteratedFDeriv n)

private theorem japaneseBracket_pow_eight_le (η : Space) :
    japaneseBracket η ^ 8 ≤ 16 * (1 + ‖η‖ ^ 8) := by
  rw [show japaneseBracket η ^ 8 = (japaneseBracket η ^ 2) ^ 4 by rw [← pow_mul],
    japaneseBracket, Real.sq_sqrt (by positivity)]
  rcases le_or_gt ‖η‖ 1 with h | h
  · have hsq : ‖η‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg η) h 2
    calc
      (1 + ‖η‖ ^ 2) ^ 4 ≤ (2 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ ≤ _ := by nlinarith only [pow_nonneg (norm_nonneg η) 8]
  · have hsq : 1 ≤ ‖η‖ ^ 2 := one_le_pow₀ h.le
    calc
      (1 + ‖η‖ ^ 2) ^ 4 ≤ (2 * ‖η‖ ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = 16 * ‖η‖ ^ 8 := by ring
      _ ≤ _ := by linarith

/-- The order-eight pointwise Fourier decay bound in terms of the spatial
`L¹` norms of the Fréchet derivatives of orders zero through eight. -/
theorem japaneseBracket_pow_eight_mul_norm_fourier_le {f : Space → ℂ}
    (hf : ContDiff ℝ 8 f) (hs : HasCompactSupport f) (η : Space) :
    japaneseBracket η ^ 8 * ‖𝓕 f η‖ ≤
      4112 * ∑ n ∈ Finset.range 9, ∫ x, ‖iteratedFDeriv ℝ n f x‖ := by
  let D := ∑ n ∈ Finset.range 9, ∫ x, ‖iteratedFDeriv ℝ n f x‖
  have h0 : ‖𝓕 f η‖ ≤ D :=
    (Real.norm_fourier_le_integral_norm f η).trans <| calc
      (∫ x, ‖f x‖) = ∫ x, ‖iteratedFDeriv ℝ 0 f x‖ := by
        simp only [norm_iteratedFDeriv_zero]
      _ ≤ D := Finset.single_le_sum (f := fun n ↦ ∫ x, ‖iteratedFDeriv ℝ n f x‖)
        (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (by decide : 0 ∈ Finset.range 9)
  have h8 : ‖η‖ ^ 8 * ‖𝓕 f η‖ ≤ 256 * D := by
    have hw (k n : ℕ) (hk : (k : ℕ∞) ≤ 0) (hn : (n : ℕ∞) ≤ 8) :
        Integrable (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have hk' : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
      subst k
      simpa only [pow_zero, one_mul] using
        (integrable_iteratedFDeriv_of_compactSupport hf hs (by exact_mod_cast hn)).norm
    have hb := Real.pow_mul_norm_iteratedFDeriv_fourier_le
      (K := 0) (k := 0) (n := 8) hf hw (by simp) (by norm_num) η
    simp only [pow_zero, one_mul, zero_add, Nat.cast_zero, Finset.range_one,
      Finset.singleton_product, Finset.sum_map, Function.Embedding.sectR_apply,
      norm_iteratedFDeriv_zero] at hb
    norm_num [D] at hb ⊢
    exact hb
  calc
    _ ≤ 16 * (1 + ‖η‖ ^ 8) * ‖𝓕 f η‖ :=
      mul_le_mul_of_nonneg_right (japaneseBracket_pow_eight_le η) (norm_nonneg _)
    _ = 16 * (‖𝓕 f η‖ + ‖η‖ ^ 8 * ‖𝓕 f η‖) := by ring
    _ ≤ 16 * (D + 256 * D) := mul_le_mul_of_nonneg_left (add_le_add h0 h8) (by norm_num)
    _ = 4112 * D := by ring

/-- A compactly supported `C⁸` coefficient has an integrable cubic Fourier moment.
Its integral has a universal bound by the sum of the spatial `L¹` norms through
order eight. The coefficient and its transform are integrable, with pointwise
Fourier inversion. -/
theorem exists_cubic_fourier_moment_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Space → ℂ}, ContDiff ℝ 8 f → HasCompactSupport f →
      Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖𝓕 f η‖) ∧
      (∫ η, japaneseBracket η ^ 3 * ‖𝓕 f η‖) ≤
        C * (∑ n ∈ Finset.range 9, ∫ x, ‖iteratedFDeriv ℝ n f x‖) ∧
      Integrable f ∧ Integrable (𝓕 f) ∧ 𝓕⁻ (𝓕 f) = f := by
  let w : Space → ℝ := fun η ↦ japaneseBracket η ^ (-4 : ℤ)
  have hw : Integrable w := integrable_japaneseBracket_neg_four
  have hw₀ (η : Space) : 0 ≤ w η := zpow_nonneg (japaneseBracket_pos η).le _
  refine ⟨4112 * (∫ η, w η), mul_nonneg (by norm_num) (integral_nonneg hw₀), ?_⟩
  intro f hf hs
  let D := ∑ n ∈ Finset.range 9, ∫ x, ‖iteratedFDeriv ℝ n f x‖
  have hg : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  have hF : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg
  have hle (η : Space) : japaneseBracket η ^ 3 * ‖𝓕 f η‖ ≤ (4112 * D) * w η := by
    have h7 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_japaneseBracket η) (by decide : 7 ≤ 8)) (norm_nonneg (𝓕 f η))
    have h := mul_le_mul_of_nonneg_right
      (h7.trans (japaneseBracket_pow_eight_mul_norm_fourier_le hf hs η)) (hw₀ η)
    have hw7 : japaneseBracket η ^ 7 * w η = japaneseBracket η ^ 3 := by
      change japaneseBracket η ^ (7 : ℕ) * japaneseBracket η ^ (-4 : ℤ) =
        japaneseBracket η ^ (3 : ℕ)
      rw [← zpow_natCast, ← zpow_add₀ (japaneseBracket_pos η).ne',
        show ((7 : ℕ) : ℤ) + (-4) = ((3 : ℕ) : ℤ) by decide, zpow_natCast]
    rwa [mul_right_comm (japaneseBracket η ^ (7 : ℕ)), hw7] at h
  have hm : Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖𝓕 f η‖) := by
    refine (hw.const_mul (4112 * D)).mono' ?_ (.of_forall fun η ↦ ?_)
    · exact ((lipschitzWith_japaneseBracket.continuous.pow 3).mul hF.norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos η).le _) (norm_nonneg _))]
      exact hle η
  have hbound := integral_mono_of_nonneg
    (.of_forall fun η ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos η).le 3) (norm_nonneg (𝓕 f η)))
    (hw.const_mul (4112 * D)) (.of_forall hle)
  rw [integral_const_mul] at hbound
  have hFi : Integrable (𝓕 f) := hm.mono' hF.aestronglyMeasurable
    (.of_forall fun η ↦ le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (one_le_japaneseBracket η)))
  refine ⟨hm, hbound.trans_eq ?_, hg, hFi, hf.continuous.fourierInv_fourier_eq hg hFi⟩
  ring

/-- On a fixed compact spatial support, uniform bounds of size `B * H⁻²` for
derivatives through order eight imply the same scale for the cubic Fourier moment.
The constant is independent of the coefficient and the scale. -/
theorem exists_cubic_fourier_moment_le_of_support_subset {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Space → ℂ}, ContDiff ℝ 8 f → tsupport f ⊆ K →
      ∀ {H B : ℝ}, 0 < H → 0 ≤ B →
      (∀ n ≤ 8, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B * H ^ (-2 : ℤ)) →
      Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖𝓕 f η‖) ∧
      (∫ η, japaneseBracket η ^ 3 * ‖𝓕 f η‖) ≤ C * B * H ^ (-2 : ℤ) ∧
      Integrable f ∧ Integrable (𝓕 f) ∧ 𝓕⁻ (𝓕 f) = f := by
  obtain ⟨C, hC, hmoment⟩ := exists_cubic_fourier_moment_le
  refine ⟨C * (9 * volume.real K), by positivity, ?_⟩
  intro f hf hs H B hH hB hb
  have hcs : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hs
  obtain ⟨hm, hle, hfi, hFi, hinv⟩ := hmoment hf hcs
  refine ⟨hm, hle.trans ?_, hfi, hFi, hinv⟩
  have hd (n : ℕ) (hn : n ∈ Finset.range 9) :
      (∫ x, ‖iteratedFDeriv ℝ n f x‖) ≤ volume.real K * (B * H ^ (-2 : ℤ)) := by
    have hn8 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hdK : Function.support (fun x ↦ ‖iteratedFDeriv ℝ n f x‖) ⊆ K := by
      intro x hx
      exact hs (support_iteratedFDeriv_subset (𝕜 := ℝ) n
        (show x ∈ Function.support (iteratedFDeriv ℝ n f) from
          fun he ↦ hx (by simp only [he, norm_zero])))
    have hz (x : Space) (hx : x ∉ K) : ‖iteratedFDeriv ℝ n f x‖ = 0 := by
      by_contra h
      exact hx (hdK h)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    have he := setIntegral_mono_on
      (integrable_iteratedFDeriv_of_compactSupport hf hcs hn8).norm.integrableOn
      (integrableOn_const (hK.measure_ne_top (μ := volume))) hK.measurableSet
      (fun x _ ↦ hb n hn8 x)
    simpa only [setIntegral_const, smul_eq_mul] using he
  calc
    _ ≤ C * ∑ _n ∈ Finset.range 9, volume.real K * (B * H ^ (-2 : ℤ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd) hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- For time slices with a common compact support and uniform derivative bound,
the scaled cubic moment holds almost everywhere with one constant for all slices. -/
theorem exists_ae_cubic_fourier_moment_le_of_support_subset {μ : Measure ℝ}
    {K : Set Space} (hK : IsCompact K) {B : ℝ} (hB : 0 ≤ B)
    {H : ℝ → ℝ} {f : ℝ → Space → ℂ}
    (hf : ∀ᵐ a ∂μ, ContDiff ℝ 8 (f a) ∧ tsupport (f a) ⊆ K ∧ 0 < H a ∧
      ∀ n ≤ 8, ∀ x, ‖iteratedFDeriv ℝ n (f a) x‖ ≤ B * H a ^ (-2 : ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂μ, Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖𝓕 (f a) η‖) ∧
      (∫ η, japaneseBracket η ^ 3 * ‖𝓕 (f a) η‖) ≤ C * H a ^ (-2 : ℤ) := by
  obtain ⟨C, hC, hmoment⟩ := exists_cubic_fourier_moment_le_of_support_subset hK
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  filter_upwards [hf] with a ha
  obtain ⟨hm, hle, _, _, _⟩ := hmoment ha.1 ha.2.1 ha.2.2.1 hB ha.2.2.2
  exact ⟨hm, hle⟩

end NLW
