module

public import NLW.Angular.Coherent

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bounds and rescaling for the angular envelope contribution -/

public section

namespace NLW

/-- The angular mean at envelope value `η` with the coherent-triple amplitude. -/
@[expose] noncomputable def angularEnvelopeFunctional (N : ℕ) (Λ η : ℝ) : ℝ :=
  angularFunctional N Λ (angularPotential N (245760 * η / (Λ ^ 2 * (N : ℝ))))

private theorem angular_envelope_scale_pos {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ}
    (hΛ : 4 ≤ Λ) : 0 < Λ ^ 2 * (N : ℝ) := by
  have hΛpos : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  exact mul_pos (pow_pos hΛpos _) hNpos

/-- The angular mean vanishes at zero envelope, is negative at full envelope,
and has a uniform normalized upper bound throughout the transition. -/
theorem angular_envelope_bounds {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 4 ≤ Λ) :
    angularEnvelopeFunctional N Λ 0 = 0 ∧
      Λ ^ 2 * (N : ℝ) * angularEnvelopeFunctional N Λ 1 ≤ -1 ∧
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        Λ ^ 2 * (N : ℝ) * angularEnvelopeFunctional N Λ η ≤ 10 * (245760 : ℝ) ^ 2 := by
  obtain ⟨_, _, _, c₂, c₃, _, hc₂, hc₃, _, hformula, hfull⟩ :=
    angular_coherent_triples hN hΛ
  have hscale := angular_envelope_scale_pos hN hΛ
  have hvalue (η : ℝ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
      angularEnvelopeFunctional N Λ η =
        (c₂ * 245760 ^ 2 * η ^ 2 - c₃ * 245760 ^ 3 * η ^ 3) / (Λ ^ 2 * (N : ℝ)) :=
    (hformula η hη hη₁).2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hvalue 0 le_rfl zero_le_one]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
      mul_zero, sub_zero, zero_div]
  · have hfull' : angularEnvelopeFunctional N Λ 1 ≤ -(1 / (Λ ^ 2 * (N : ℝ))) := by
      simpa only [angularEnvelopeFunctional, mul_one] using hfull
    have hscaled := mul_le_mul_of_nonneg_left hfull' hscale.le
    rwa [mul_neg, mul_div_cancel₀ 1 hscale.ne'] at hscaled
  · intro η hη hη₁
    rw [hvalue η hη hη₁, mul_div_cancel₀ _ hscale.ne']
    have hc₃nonneg : 0 ≤ c₃ := (by norm_num : (0 : ℝ) ≤ 1 / 12288).trans hc₃
    have hηsq : η ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hη hη₁ 2
    calc
      _ ≤ c₂ * 245760 ^ 2 * η ^ 2 :=
        sub_le_self _ (mul_nonneg (mul_nonneg hc₃nonneg (by norm_num)) (pow_nonneg hη _))
      _ ≤ (10 * 245760 ^ 2) * η ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg _)) (sq_nonneg η)
      _ ≤ 10 * 245760 ^ 2 := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hηsq (by norm_num : (0 : ℝ) ≤ 10 * 245760 ^ 2)

/-- Dividing the normalized envelope sign by the positive scale gives the
physical envelope sign with the same margin. -/
theorem angular_envelope_physical_sign {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 4 ≤ Λ)
    {η h f a : ℝ}
    (hsign : 2 * h + Λ ^ 2 * (N : ℝ) * angularEnvelopeFunctional N Λ η + f / 2 ≤ -(3 * a / 4)) :
    2 * (h / (Λ ^ 2 * (N : ℝ))) + angularEnvelopeFunctional N Λ η +
      (f / (Λ ^ 2 * (N : ℝ))) / 2 ≤ -(3 * a / 4) / (Λ ^ 2 * (N : ℝ)) := by
  have hscale := angular_envelope_scale_pos hN hΛ
  apply (le_div_iff₀' hscale).2
  calc
    _ = 2 * ((Λ ^ 2 * (N : ℝ)) * (h / (Λ ^ 2 * (N : ℝ)))) +
        Λ ^ 2 * (N : ℝ) * angularEnvelopeFunctional N Λ η +
        ((Λ ^ 2 * (N : ℝ)) * (f / (Λ ^ 2 * (N : ℝ)))) / 2 := by ring
    _ ≤ _ := by rw [mul_div_cancel₀ h hscale.ne', mul_div_cancel₀ f hscale.ne']; exact hsign

end NLW
