module

public import NLW.Acoustic.SeedTrialOpLetter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The denominators of the outer operator on the trial segment

Proof of Lemma 6.2 on the outer interval. If the ratio `R^app` is at least a power of `ε`, the first
derivatives of the base are polynomially bounded, and the trial field and `α` are smaller than a
fixed power of `ε`, the three denominators of the outer operator are bounded below on the whole
segment.
-/

public section

open Finset Set

namespace NLW

open ScaledAcousticJet

local notation "Frame" => Option (Option (Fin 3))

/-- The numerical conditions for the lower bounds of the denominators. -/
structure SeedTrialOpGapData (a c : ℕ) (Λ α L κ : ℝ) (p w : Frame → ℝ) : Prop where
  four_le : 4 ≤ Λ
  alpha_nonneg : 0 ≤ α
  alpha_le : α * Λ ^ (2 * c + a + 6) ≤ 1
  L_nonneg : 0 ≤ L
  scale_le : α * L ≤ 1
  chart : α * L * κ ≤ 1 / 2
  height_pos : 0 < κ
  height_le : κ ≤ Λ
  base_le : ∀ n, |p n| ≤ Λ ^ c
  trial_le : ∀ n, |w n| * Λ ^ (a + 2) ≤ 1
  low : 1 ≤ Λ ^ a * (2 * p none)

namespace SeedTrialOpGapData

variable {a c : ℕ} {Λ α L κ : ℝ} {p w : Frame → ℝ} (h : SeedTrialOpGapData a c Λ α L κ p w)

include h

private theorem one_le : 1 ≤ Λ := (by norm_num : (1 : ℝ) ≤ 4).trans h.four_le

private theorem trial_le_one (n : Frame) : |w n| ≤ 1 := by
  have h₁ := h.trial_le n
  have h₂ := le_mul_of_one_le_right (abs_nonneg (w n)) (one_le_pow₀ (n := a + 2) h.one_le)
  exact h₂.trans h₁

private theorem first_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : Frame) :
    |(p + t • w) n| ≤ 2 * Λ ^ c := by
  change |p n + t * w n| ≤ _
  refine (abs_add_le _ _).trans ?_
  have h₁ : |t * w n| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (h.trial_le_one n)
  have h₂ : 1 ≤ Λ ^ c := one_le_pow₀ h.one_le
  linarith only [h₁, h₂, h.base_le n]

private theorem chart_ge : 1 / 2 ≤ chartDenom α L κ := by
  have := h.chart
  unfold chartDenom
  linarith only [this]

private theorem angular_mem : 0 ≤ angularCoeff α L κ ∧ angularCoeff α L κ ≤ 4 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h₁ := h.chart_ge
  have h₂ : 0 ≤ (1 - α * L) / chartDenom α L κ :=
    div_nonneg (sub_nonneg.2 h.scale_le) (by linarith only [h₁])
  have h₃ : (1 - α * L) / chartDenom α L κ ≤ 2 := by
    rw [div_le_iff₀ (by linarith only [h₁])]
    linarith only [h₁, mul_nonneg h.alpha_nonneg h.L_nonneg]
  unfold angularCoeff
  nlinarith only [h₂, h₃]

/-- The three denominators are bounded below on the segment. -/
theorem gap (H : Frame → Frame → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    SeedTrialOpInvGap a Λ α L κ (seedTrialOpInvOf (p + t • w) H) := by
  have hΛ := h.four_le
  have hΛ₀ : 0 < Λ := by linarith only [hΛ]
  have hc₀ : 0 < Λ ^ c := pow_pos hΛ₀ c
  have ha₀ : 0 < Λ ^ a := pow_pos hΛ₀ a
  have hα := h.alpha_nonneg
  set u := p + t • w with hu
  have hu' (n : Frame) : |u n| ≤ 2 * Λ ^ c := h.first_le ht n
  have hs : 0 ≤ ∑ i : Fin 3, u (some (some i)) * u (some (some i)) ∧
      ∑ i : Fin 3, u (some (some i)) * u (some (some i)) ≤ 12 * (Λ ^ c) ^ 2 := by
    refine ⟨sum_nonneg fun i _ => mul_self_nonneg _, ?_⟩
    have h₁ (i : Fin 3) : u (some (some i)) * u (some (some i)) ≤ 4 * (Λ ^ c) ^ 2 := by
      have h₂ := mul_self_le_mul_self (abs_nonneg _) (hu' (some (some i)))
      rw [abs_mul_abs_self] at h₂
      linarith only [h₂]
    rw [Fin.sum_univ_three]
    linarith only [h₁ 0, h₁ 1, h₁ 2]
  have hR : |2 * u none| ≤ 4 * Λ ^ c := by
    rw [abs_mul, abs_of_pos (two_pos (α := ℝ))]
    linarith only [hu' none]
  have hR₂ : 2 * u none * (2 * u none) ≤ 16 * (Λ ^ c) ^ 2 := by
    have h₂ := mul_self_le_mul_self (abs_nonneg _) hR
    rw [abs_mul_abs_self] at h₂
    linarith only [h₂]
  refine ⟨h.chart_ge.trans (le_abs_self _), ?_, ?_⟩
  · obtain ⟨hb₀, hb⟩ := h.angular_mem
    -- the terms with the factor `α`
    have h₁ : κ * (2 * u none * (2 * u none)) ≤ Λ * (16 * (Λ ^ c) ^ 2) :=
      mul_le_mul h.height_le hR₂ (mul_self_nonneg _) hΛ₀.le
    have h₂ : angularCoeff α L κ * (∑ i : Fin 3, u (some (some i)) * u (some (some i))) ≤
        4 * (12 * (Λ ^ c) ^ 2) := mul_le_mul hb hs.2 hs.1 (by norm_num)
    have h₃ : κ * (2 * u none * (2 * u none)) +
        angularCoeff α L κ * (∑ i : Fin 3, u (some (some i)) * u (some (some i))) ≤
          Λ ^ 4 * (Λ ^ c) ^ 2 := by
      refine (add_le_add h₁ h₂).trans ?_
      have h₄ : Λ * 16 + 48 ≤ Λ ^ 4 := by nlinarith only [hΛ, sq_nonneg (Λ ^ 2 - 16), sq_nonneg (Λ - 4)]
      have := mul_le_mul_of_nonneg_right h₄ (sq_nonneg (Λ ^ c))
      linarith only [this]
    have h₅ : Λ ^ a * (α * (κ * (2 * u none * (2 * u none)) +
        angularCoeff α L κ * (∑ i : Fin 3, u (some (some i)) * u (some (some i))))) ≤ 1 / 16 := by
      have h₆ : Λ ^ a * (α * (Λ ^ 4 * (Λ ^ c) ^ 2)) * Λ ^ 2 = α * Λ ^ (2 * c + a + 6) := by ring
      have h₇ : Λ ^ a * (α * (Λ ^ 4 * (Λ ^ c) ^ 2)) * Λ ^ 2 ≤ 1 := h₆.trans_le h.alpha_le
      have h₈ : 0 ≤ Λ ^ a * (α * (Λ ^ 4 * (Λ ^ c) ^ 2)) := by positivity
      have h₉ : 16 ≤ Λ ^ 2 := by nlinarith only [hΛ]
      have h₁₀ := mul_le_mul_of_nonneg_left h₉ h₈
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hα) ha₀.le).trans ?_
      linarith only [h₇, h₁₀]
    -- the radial derivative
    have h₁₁ : Λ ^ a * |t * w none| ≤ 1 / 16 := by
      have h₁₂ := h.trial_le none
      rw [abs_mul, abs_of_nonneg ht.1]
      have h₁₃ : t * |w none| ≤ |w none| := mul_le_of_le_one_left (abs_nonneg _) ht.2
      have h₁₄ : 16 ≤ Λ ^ 2 := by nlinarith only [hΛ]
      have h₁₅ : |w none| * Λ ^ (a + 2) = Λ ^ a * |w none| * Λ ^ 2 := by ring
      rw [h₁₅] at h₁₂
      have h₁₆ := mul_le_mul_of_nonneg_left h₁₄ (mul_nonneg ha₀.le (abs_nonneg (w none)))
      refine (mul_le_mul_of_nonneg_left h₁₃ ha₀.le).trans ?_
      linarith only [h₁₂, h₁₆]
    have h₁₇ : Λ ^ a * (2 * u none) = Λ ^ a * (2 * p none) + 2 * (Λ ^ a * (t * w none)) := by
      change Λ ^ a * (2 * (p none + t * w none)) = _
      ring
    have h₁₈ : -(1 / 16) ≤ Λ ^ a * (t * w none) := by
      have h₁₉ : |Λ ^ a * (t * w none)| ≤ 1 / 16 := by rwa [abs_mul, abs_of_pos ha₀]
      exact (abs_le.1 h₁₉).1
    have h₂₀ : 1 / 2 ≤ Λ ^ a * (seedTrialOpInvOf u H).numerator α L κ := by
      have h₂₁ : Λ ^ a * (seedTrialOpInvOf u H).numerator α L κ = 2 * (Λ ^ a * (2 * u none)) -
          Λ ^ a * (α * (κ * (2 * u none * (2 * u none)) +
            angularCoeff α L κ * (∑ i : Fin 3, u (some (some i)) * u (some (some i))))) := by
        simp only [SeedTrialOpInv.numerator, seedTrialOpInvOf]
        ring
      rw [h₂₁, h₁₇]
      linarith only [h₅, h₁₈, h.low]
    refine h₂₀.trans (mul_le_mul_of_nonneg_left (le_abs_self _) ha₀.le)
  · have h₁ : α * (2 * Λ ^ c) ≤ 1 / 2 := by
      have h₂ : α * (Λ ^ c * Λ ^ 1) ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hα) h.alpha_le
        rw [← pow_add]
        exact pow_le_pow_right₀ h.one_le (by omega)
      have h₃ := mul_le_mul_of_nonneg_left hΛ (mul_nonneg hα hc₀.le)
      rw [pow_one] at h₂
      linarith only [h₂, h₃]
    have h₄ : |α * u (some none)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hα]
      exact (mul_le_mul_of_nonneg_left (hu' _) hα).trans h₁
    refine le_trans ?_ (le_abs_self _)
    change 1 / 2 ≤ 1 + α * u (some none)
    linarith only [(abs_le.1 h₄).1]

end SeedTrialOpGapData

end NLW
