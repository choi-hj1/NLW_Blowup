module

public import NLW.Radial.JoinedLinearBasicRadial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The errors in terms of the outer energy

Proposition 5.7, step 2 of the proof: the errors are negligible by `λ K = o(1)` and by integration
from the left, (5.28). Let `X` be the outer energy, `U, V, G` the norms of `F_x`, `∂_Ω F` and of a
rotation of `F`, and `Φ ≤ (4 K / ε) U` the norm of `F`. The errors of the pairing with the outer
multiplier are at most a constant times `√(λ K)` or the change of the averages by the weight, times
`X`.
-/

public section

namespace NLW.JoinedParams

section Scalar

variable {ε K l r X U V Φ : ℝ}

/-- The products of the norms in terms of the energy. Here `r = √(λ K)`. -/
private theorem products (hε₁ : ε ≤ 1) (hK : 1 ≤ K) (hl : 0 < l) (hr : 0 ≤ r)
    (hr₁ : r ≤ 1) (hrl : r ^ 2 = l * K) (hU : 0 ≤ U) (hUX : 7 / 30 * U ^ 2 + l / K / 5 * V ^ 2 ≤ X)
    (hΦ : ε * Φ ≤ 4 * K * U) :
    U ^ 2 ≤ 5 * X ∧ l * U ^ 2 ≤ 5 * r * X ∧ l * (U * V) ≤ 5 * r * X ∧ ε * l * (U * Φ) ≤ 20 * r * X ∧
      ε * l * U ^ 2 ≤ 5 * r * X := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hV : 0 ≤ l / K / 5 * V ^ 2 := by positivity
  have h₁ : U ^ 2 ≤ 5 * X := by nlinarith [sq_nonneg U]
  have hX : 0 ≤ X := by nlinarith [sq_nonneg U]
  have hr₂ : r ^ 2 ≤ r := by nlinarith
  have hlr : l ≤ r := (le_mul_of_one_le_right hl.le hK).trans (hrl.symm.le.trans hr₂)
  have h₂ : l * U ^ 2 ≤ 5 * r * X := (mul_le_mul hlr h₁ (sq_nonneg U) hr).trans_eq (by ring)
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩
  · have h₃ : (r * U - l * V) ^ 2 ≥ 0 := sq_nonneg _
    have h₄ : l ^ 2 * V ^ 2 = r ^ 2 * (l / K * V ^ 2) := by
      rw [hrl]
      field_simp
    have h₅ : l / K * V ^ 2 ≤ 5 * X := by nlinarith [sq_nonneg U]
    have h₆ : 2 * (r * (l * (U * V))) ≤ r ^ 2 * (10 * X) := by nlinarith [sq_nonneg r]
    rcases hr.eq_or_lt with h₀ | h₀
    · have h₇ := mul_pos hl hK₀
      rw [← hrl, ← h₀] at h₇
      norm_num at h₇
    · have h₇ : r * (l * (U * V)) ≤ r * (5 * r * X) := by linarith
      exact le_of_mul_le_mul_left h₇ h₀
  · have h₃ : ε * l * (U * Φ) ≤ 4 * r ^ 2 * U ^ 2 := by
      calc
        _ = l * U * (ε * Φ) := by ring
        _ ≤ l * U * (4 * K * U) := mul_le_mul_of_nonneg_left hΦ (by positivity)
        _ = 4 * (l * K) * U ^ 2 := by ring
        _ = _ := by rw [← hrl]
    refine h₃.trans ?_
    calc
      _ ≤ 4 * r * (5 * X) := by gcongr
      _ = _ := by ring
  · refine le_trans ?_ h₂
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hε₁

/-- The coefficient of the errors against the outer multiplier. -/
@[expose] noncomputable def radialBudget (D M δ r j : ℝ) : ℝ :=
  (4 + 3 * j) * (25 + 5 * D) * δ + (5 * D + 5 * (2 * M + j) * D + 5 + 20 * j) * r

/-- Proposition 5.7, step 2 of the proof: the errors of the large term against the outer multiplier
are at most the size of the coefficient times `radialBudget` times the outer energy. -/
theorem basicRadialError_le (q : JoinedParams) {D M δ p j : ℝ} (hD : 1 ≤ D) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hp : 0 ≤ p) (hj : 0 ≤ j) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hrl : r ^ 2 = q.lam * q.K) (hU : 0 ≤ U)
    (hUX : 7 / 30 * U ^ 2 + q.lam / q.K / 5 * V ^ 2 ≤ X) (hΦ : q.ε * Φ ≤ 4 * q.K * U) :
    q.basicRadialError D M δ p j U V Φ ≤ p * (radialBudget D M δ r j * X) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := products q.eps_lt_one.le q.one_le_K q.lam_pos hr hr₁ hrl hU
    hUX hΦ
  have hX : 0 ≤ X := by nlinarith [sq_nonneg U]
  have hrX : r * X ≤ X := mul_le_of_le_one_left hX hr₁
  have a₁ : U * (U + D * q.lam * V + q.ε * q.lam * Φ) ≤ (25 + 5 * D) * X := by
    have h₆ : D * (q.lam * (U * V)) ≤ D * (5 * r * X) := mul_le_mul_of_nonneg_left h₃ (by linarith)
    have h₇ : D * (r * X) ≤ D * X := mul_le_mul_of_nonneg_left hrX (by linarith)
    linarith
  have a₂ : D * (q.lam * U ^ 2) ≤ D * (5 * r * X) := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have a₃ : (2 * M + j) * D * (q.lam * (U * V)) ≤ (2 * M + j) * D * (5 * r * X) :=
    mul_le_mul_of_nonneg_left h₃ (by positivity)
  have a₄ : j * (q.ε * q.lam * (U * Φ)) ≤ j * (20 * r * X) := mul_le_mul_of_nonneg_left h₄ hj
  have a₅ : (4 + 3 * j) * δ * (U * (U + D * q.lam * V + q.ε * q.lam * Φ)) ≤
      (4 + 3 * j) * δ * ((25 + 5 * D) * X) := mul_le_mul_of_nonneg_left a₁ (by positivity)
  have e : q.basicRadialError D M δ p j U V Φ =
      p * ((4 + 3 * j) * δ * (U * (U + D * q.lam * V + q.ε * q.lam * Φ)) + D * (q.lam * U ^ 2) +
        (2 * M + j) * D * (q.lam * (U * V)) + q.ε * q.lam * U ^ 2 + j * (q.ε * q.lam * (U * Φ))) := by
    rw [basicRadialError]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hp
  rw [radialBudget]
  linarith

end Scalar

/-- The first-order norm with the factor `12 D K / ε` times the root of the energy. -/
theorem firstOrder_bounds (q : JoinedParams) {D X U V Φ G T : ℝ} (hD : 1 ≤ D) (hU : 0 ≤ U) (hT : 0 ≤ T)
    (hTX : T ^ 2 = X) (hUX : 7 / 30 * U ^ 2 + q.lam / q.K / 5 * V ^ 2 ≤ X)
    (hG : q.lam / 8 * G ^ 2 ≤ X) (hel : q.ε ≤ q.lam) (hΦ : q.ε * Φ ≤ 4 * q.K * U) :
    U + D * Φ ≤ 12 * D * (q.K / q.ε) * T ∧ D * G ≤ 12 * D * (q.K / q.ε) * T := by
  have hε := q.eps_pos
  have hK := q.one_le_K
  have hK₀ := q.K_pos
  have hl := q.lam_pos
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have ht : 1 ≤ q.K / q.ε := (one_le_div hε).2 (q.eps_lt_one.le.trans hK)
  have ht₀ : 0 ≤ q.K / q.ε := zero_le_one.trans ht
  have hV : 0 ≤ q.lam / q.K / 5 * V ^ 2 := by positivity
  have h₁ : U ≤ 23 / 10 * T := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hTX]
    nlinarith [sq_nonneg U]
  have h₂ : Φ ≤ 4 * (q.K / q.ε) * U := by
    rw [show 4 * (q.K / q.ε) * U = 4 * q.K * U / q.ε by ring, le_div_iff₀ hε, mul_comm]
    exact hΦ
  have hDt : 1 ≤ D * (q.K / q.ε) := one_le_mul_of_one_le_of_one_le hD ht
  constructor
  · calc
      U + D * Φ ≤ D * (q.K / q.ε) * U + D * (4 * (q.K / q.ε) * U) :=
        add_le_add (le_mul_of_one_le_left hU hDt) (mul_le_mul_of_nonneg_left h₂ hD₀.le)
      _ = 5 * (D * (q.K / q.ε)) * U := by ring
      _ ≤ 5 * (D * (q.K / q.ε)) * (23 / 10 * T) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hD₀.le ht₀) hT]
  · have h₃ : G ≤ 12 * (q.K / q.ε) * T := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h₄ : q.ε * G ^ 2 ≤ 8 * X := by nlinarith [mul_le_mul_of_nonneg_right hel (sq_nonneg G)]
      have h₅ : G ^ 2 ≤ 8 * X * (1 / q.ε) := by
        rw [mul_one_div, le_div_iff₀ hε]
        linarith
      have hX : 0 ≤ X := by
        rw [← hTX]
        positivity
      have h₆ : 1 / q.ε ≤ (q.K / q.ε) ^ 2 := by
        have h₇ : 1 / q.ε ≤ q.K / q.ε := div_le_div_of_nonneg_right hK hε.le
        exact h₇.trans (by nlinarith)
      calc
        G ^ 2 ≤ 8 * X * (1 / q.ε) := h₅
        _ ≤ 8 * X * (q.K / q.ε) ^ 2 := mul_le_mul_of_nonneg_left h₆ (by positivity)
        _ ≤ 144 * X * (q.K / q.ε) ^ 2 := by gcongr; norm_num
        _ = _ := by
          rw [mul_pow, mul_pow, hTX]
          ring
    calc
      D * G ≤ D * (12 * (q.K / q.ε) * T) := mul_le_mul_of_nonneg_left h₃ hD₀.le
      _ = _ := by ring

end NLW.JoinedParams
