module

public import NLW.Acoustic.VanishClosePathEstPacket

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The window of the tangency lemma for controls bounded by `V`

Lemma 7.5. The duration of the window is a multiple of `√α`, and the radial force reserve is a
multiple of `ε²`. Here `α` is any positive number with `α ≤ ε ^ 6`; this includes the values `2 / (p
- 1)` of the rounded odd exponents.

* `eventually_packet_window_of_control_forall_radius`: the five budgets of
  `packet_ray_cosine_gt_of_control`, with the radius `J` bound after `ε`.
* `eventually_packet_window_of_control`: the same budgets for a radius fixed before `ε`.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

private theorem eventually_mul_sqrt_lt_of_le_pow (C : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α ≤ ε ^ 6, C * √α < b * ε ^ 2 := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < b / (|C| + 1) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  filter_upwards [h, eventually_mem_nhdsWithin] with ε hε hpos α hα
  have hp : (0 : ℝ) < ε := hpos
  have hroot : √α ≤ ε ^ 3 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hα.trans (le_of_eq (by ring))⟩
  have hC : 0 < |C| + 1 := by positivity
  have h1 : (|C| + 1) * ε < b := by
    have := (lt_div_iff₀ hC).mp hε
    linarith only [this]
  have h2 : C * √α ≤ (|C| + 1) * ε ^ 3 :=
    mul_le_mul (by linarith only [le_abs_self C]) hroot (Real.sqrt_nonneg _) hC.le
  have h3 := mul_lt_mul_of_pos_right h1 (show 0 < ε ^ 2 by positivity)
  exact h2.trans_lt (lt_of_eq_of_lt (by ring) h3)

private theorem vanishClose_packet_window_core {B V kMax c₁ d cA Λ : ℝ}
    (hB : 0 < B) (hk : 0 < kMax) (h₁ : 0 < c₁) (hd : 0 < d) (hcA : 0 < cA) :
    let Z := 2 * (1 + B ^ 2)
    let speedMax := B ^ 2 + (1 + V) * B
    let errorBound := ((1 + V) * (B * Z + B ^ 2) + V * Z) * kMax
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ J : ℝ,
      (B ^ 3 / (2 * Λ) + (B ^ 2 + (1 + V) * B) * B / J) *
        (4 * d * B * kMax / c₁ * kMax) ≤ c₁ / 200 →
      ∀ α : ℝ, 0 < α → α ≤ ε ^ 6 →
      let angularBound := (B ^ 3 / (2 * Λ) + ((1 + V) * (B * Z + B ^ 2) + V * B) * √α +
          speedMax * B / J) * kMax / √α
      ∃ T > 0,
        2 * d ≤ c₁ / (2 * B * kMax * √α) * T ∧
        angularBound * T ≤ c₁ / 100 ∧
        (1 + V) * B ≤ c₁ / (100 * B * kMax * √α) ∧
        errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax) ∧
        80 * kMax * speedMax * (Z * kMax) * √α < cA * ε ^ 2 * c₁ ^ 2 * d := by
  intro Z speedMax errorBound
  let S := 4 * d * B * kMax / c₁
  have hS : 0 < S := by dsimp only [S]; positivity
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hlt, eventually_mem_nhdsWithin,
    eventually_mul_sqrt_lt_of_le_pow (((1 + V) * (B * Z + B ^ 2) + V * B) * (S * kMax))
      (b := c₁ / 200) (by positivity),
    eventually_mul_sqrt_lt_of_le_pow ((1 + V) * B * (100 * B * kMax)) h₁,
    eventually_mul_sqrt_lt_of_le_pow errorBound (b := cA * c₁ ^ 2 / (4 * kMax)) (by positivity),
    eventually_mul_sqrt_lt_of_le_pow (80 * kMax * speedMax * (Z * kMax))
      (b := cA * c₁ ^ 2 * d) (by positivity)] with ε hε hε₀ ha hs he hf
  intro J hangular α hα hαε angularBound
  have hx : 0 < √α := Real.sqrt_pos.2 hα
  have hep : (0 : ℝ) < ε := hε₀
  have hε₂ : ε ^ 2 ≤ 1 := pow_le_one₀ hep.le hε.le
  refine ⟨S * √α, mul_pos hS hx, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_of_eq
    dsimp only [S]
    field_simp
    ring
  · have heq : angularBound * (S * √α) =
        (B ^ 3 / (2 * Λ) + speedMax * B / J) * (S * kMax) +
          (((1 + V) * (B * Z + B ^ 2) + V * B) * (S * kMax)) * √α := by
      dsimp only [angularBound]
      field_simp
      ring
    rw [heq]
    have hb := (ha α hαε).le.trans (mul_le_of_le_one_right (by positivity : 0 ≤ c₁ / 200) hε₂)
    change (B ^ 3 / (2 * Λ) + speedMax * B / J) * (S * kMax) ≤ c₁ / 200 at hangular
    linarith only [hb, hangular]
  · apply (le_div_iff₀ (mul_pos (by positivity : 0 < 100 * B * kMax) hx)).2
    rw [← mul_assoc]
    exact (hs α hαε).le.trans (mul_le_of_le_one_right h₁.le hε₂)
  · exact (he α hαε).le.trans_eq (by ring)
  · exact (hf α hαε).trans_le (le_of_eq (by ring))

/-- The budgets of `packet_ray_cosine_gt_of_control` for all sufficiently small `ε`, uniformly for
`0 < α ≤ ε ^ 6` and for every radius `J` satisfying the angular budget. The radius is bound after
`ε`, so it may depend on `ε`, as the radius `J` of the sphere `S_J` in the paper does. -/
theorem eventually_packet_window_of_control_forall_radius {B V kMax c₁ d cA Λ : ℝ}
    (hB : 0 < B) (hk : 0 < kMax) (h₁ : 0 < c₁) (hd : 0 < d) (hcA : 0 < cA) :
    let Z := 2 * (1 + B ^ 2)
    let speedMax := B ^ 2 + (1 + V) * B
    let errorBound := ((1 + V) * (B * Z + B ^ 2) + V * Z) * kMax
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ J : ℝ, 0 < J →
      (B ^ 3 / (2 * Λ) + speedMax * B / J) * (4 * d * B * kMax / c₁ * kMax) ≤ c₁ / 200 →
      ∀ α : ℝ, 0 < α → α ≤ ε ^ 6 →
      let angularBound := (B ^ 3 / (2 * Λ) + ((1 + V) * (B * Z + B ^ 2) + V * B) * √α +
          speedMax * B / J) * kMax / √α
      ∃ T > 0,
        2 * d ≤ c₁ / (2 * B * kMax * √α) * T ∧
        angularBound * T ≤ c₁ / 100 ∧
        (1 + V) * B ≤ c₁ / (100 * B * kMax * √α) ∧
        errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax) ∧
        80 * kMax * speedMax * (Z * kMax) * √α < cA * ε ^ 2 * c₁ ^ 2 * d := by
  intro Z speedMax errorBound
  filter_upwards [vanishClose_packet_window_core (V := V) (Λ := Λ) hB hk h₁ hd hcA]
    with ε h J _ hangular
  exact h J hangular

/-- The budgets of `packet_ray_cosine_gt_of_control` for all sufficiently small `ε`, uniformly
for `0 < α ≤ ε ^ 6`, for one radius `J` fixed before `ε`. The angular budget `hangular` is
assumed for this fixed `J`, so this form does not apply to a radius depending on `ε`; use
`eventually_packet_window_of_control_forall_radius` there. -/
theorem eventually_packet_window_of_control {B V kMax c₁ d cA Λ J : ℝ}
    (hB : 0 < B) (hk : 0 < kMax) (h₁ : 0 < c₁) (hd : 0 < d) (hcA : 0 < cA)
    (hangular : (B ^ 3 / (2 * Λ) + (B ^ 2 + (1 + V) * B) * B / J) *
      (4 * d * B * kMax / c₁ * kMax) ≤ c₁ / 200) :
    let Z := 2 * (1 + B ^ 2)
    let speedMax := B ^ 2 + (1 + V) * B
    let errorBound := ((1 + V) * (B * Z + B ^ 2) + V * Z) * kMax
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 6 →
      let angularBound := (B ^ 3 / (2 * Λ) + ((1 + V) * (B * Z + B ^ 2) + V * B) * √α +
          speedMax * B / J) * kMax / √α
      ∃ T > 0,
        2 * d ≤ c₁ / (2 * B * kMax * √α) * T ∧
        angularBound * T ≤ c₁ / 100 ∧
        (1 + V) * B ≤ c₁ / (100 * B * kMax * √α) ∧
        errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax) ∧
        80 * kMax * speedMax * (Z * kMax) * √α < cA * ε ^ 2 * c₁ ^ 2 * d := by
  intro Z speedMax errorBound
  filter_upwards [vanishClose_packet_window_core (V := V) (Λ := Λ) hB hk h₁ hd hcA] with ε h
  exact h J hangular

end NLW
