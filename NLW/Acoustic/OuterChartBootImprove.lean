module

public import NLW.Acoustic.OuterChartBootHigh

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The strict improvement of the outgoing bootstrap bounds

Proposition 4.6, Steps 5 and 6 of the proof: under the bounds (4.26) on an interval, common bounds
at `j + 1` in the form of (4.32) and of the last bound in Step 5 hold there; the sharper
order-specific rates are not exported. For `R₀` large and then `ε` small they are at most one half
of the assumed ones.
-/

public section

namespace NLW

open MeasureTheory Set Multiset
open scoped Topology

namespace ChartSystem

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j : ℕ}

/-- The initial bounds (4.24) in the normalization of the energies, for all words with at most `j`
letters. -/
@[expose] def IsInitialData (S : ChartSystem) (ε C R₀ r : ℝ) (o : ℝ × ℝ) (j : ℕ) (c₀ : ℝ) : Prop :=
  (∀ l ≤ j, S.IsInitialBound ε C R₀ r o 0 l
      (√(ε ^ 2 * R₀) * (ε ^ 2 * (c₀ * layerLog R₀)))) ∧
    ∀ m l, 1 ≤ m → m + l ≤ j → S.IsInitialBound ε C R₀ r o m l (ε ^ 3 * (c₀ * layerLog R₀))

/-- Section 4.4, weakened forms of (4.32) and of the bounds for `m ≥ 1` in Step 5 of the proof of
Proposition 4.6. Under the bounds (4.26) on the interval, with the initial bounds (4.24), all words
with at most `j` letters satisfy, for `ε² R₀ < t ≤ s` and with `A` independent of `R₀` and `ε`, the
common bounds at `j + 1`: without radial derivatives `ε² A (1 + log R₀) L_s^(j + 1)`, with radial
derivatives `ε³ A (1 + log R₀)^(j + 2) L_s^((j + 1)^2)` (with `√s` as in `IsLowBound` and
`IsHighBound`). The order-specific rates are not exported. -/
theorem exists_refined_bounds (j : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∃ A ≥ (1 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ → S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) →
      S.IsInitialData ε C R₀ r o j c₀ → ∀ t ∈ Ioc (ε ^ 2 * R₀) s,
        S.IsLowBound ε C R₀ r o j (j + 1) A t ∧ S.IsHighBound ε C R₀ r o j (j + 1) A t := by
  obtain ⟨A, hA, R₁, hR₁, ε₁, hε₁, hlow⟩ := exists_low_bound j hj hc hC hCκ hc₀
  have main (l : ℕ) : l ≤ j + 1 → ∃ B ≥ (1 : ℝ), ∃ Rmin ≥ R₁, ∃ ε₂ > (0 : ℝ), ε₂ ≤ ε₁ ∧
      ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₂ → Rmin ≤ R₀ →
      S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) →
      S.IsInitialData ε C R₀ r o j c₀ →
      ∀ t ∈ Ioc (ε ^ 2 * R₀) s, S.IsHighBound ε C R₀ r o j l B t := by
    induction l with
    | zero =>
      refine fun _ ↦ ⟨1, le_rfl, R₁, le_rfl, ε₁, hε₁, le_rfl, ?_⟩
      intro ε R₀ r s S o k _ _ _ _ _ t _ y z _ _ h
      exact absurd h (Nat.not_lt_zero _)
    | succ l ih =>
      intro hl
      obtain ⟨B, hB, R₂, hR₂, ε₂, hε₂, hε₂₁, h₁⟩ := ih (by omega)
      obtain ⟨B', hB', R₃, _, ε₃, hε₃, h₂⟩ := exists_high_step j l hj hc hC hCκ hc₀ hA hB
      refine ⟨B', hB.trans hB', max R₂ R₃, le_max_of_le_left hR₂, min ε₂ ε₃, by positivity,
        (min_le_left _ _).trans hε₂₁, ?_⟩
      intro ε R₀ r s S o k hε hR hS hboot hinit t ht
      have hS' := hS.restrict ht.1 ht.2
      have hboot' : ∀ τ ∈ Ioo (ε ^ 2 * R₀) t, S.IsBootBound ε C R₀ r o j τ :=
        fun τ hτ ↦ hboot τ ⟨hτ.1, hτ.2.trans_le ht.2⟩
      have hεa := hε.trans (min_le_left _ _)
      have hRa := (le_max_left _ _).trans hR
      exact h₂ (hε.trans (min_le_right _ _)) ((le_max_right _ _).trans hR) hS' hboot'
        (fun m hm hml ↦ hinit.2 m l hm hml)
        (hlow (hεa.trans hε₂₁) (hR₂.trans hRa) hS' hboot' hinit.1) (h₁ hεa hRa hS' hboot' hinit)
  obtain ⟨B, hB, R₂, hR₂, ε₂, hε₂, hε₂₁, hhigh⟩ := main (j + 1) le_rfl
  refine ⟨max A B, le_max_of_le_left hA, R₂, hR₁.trans hR₂, ε₂, hε₂, ?_⟩
  intro ε R₀ r s S o k hε hR hS hboot hinit t ht
  have hεp := hS.pos
  have hRp : 0 < R₀ := zero_lt_one.trans_le hS.layer
  have hL := zero_le_one.trans (one_le_outgoingLog hεp hRp ht.1.le)
  have hΛ := zero_le_one.trans (one_le_layerLog hS.layer)
  constructor
  · intro y z hz hz₀ hzl
    obtain ⟨h₁, h₂⟩ := hlow (hε.trans hε₂₁) (hR₂.trans hR) hS hboot hinit.1 t ht y z hz hz₀ hzl
    have hle : ε ^ 2 * (A * layerLog R₀ * outgoingBootstrapLog ε R₀ t ^ (j + 1)) ≤
        ε ^ 2 * (max A B * layerLog R₀ * outgoingBootstrapLog ε R₀ t ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) hΛ) (pow_nonneg hL _)) (sq_nonneg ε)
    exact ⟨h₁.trans hle, fun v ↦ (h₂ v).trans (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _))⟩
  · intro y z hz hz₀ hzl
    obtain ⟨h₁, h₂, h₃⟩ := hhigh hε hR hS hboot hinit t ht y z hz hz₀ hzl
    have hB₀ := zero_le_one.trans hB
    have hle : ε ^ 3 * highSize ε R₀ B j (j + 1) t ≤
        ε ^ 3 * highSize ε R₀ (max A B) j (j + 1) t := by
      unfold highSize
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (by positivity)
    have h₀ : 0 ≤ ε ^ 3 * highSize ε R₀ B j (j + 1) t := by unfold highSize; positivity
    exact ⟨h₁.trans hle, fun v ↦ (h₂ v).trans hle, h₃.trans (pow_le_pow_left₀ h₀ hle 2)⟩

/-- One half of the bounds (4.26) at time `t`. -/
@[expose] def IsHalfBound (S : ChartSystem) (ε C R₀ r : ℝ) (o : ℝ × ℝ) (j : ℕ) (t : ℝ) : Prop :=
  ∀ y z, card z ≤ j →
    chartSize o (chartRadius C ε R₀ r t) t S.w y z ≤
        1 / 2 * chartBound ε (outgoingBootstrapCap j ε R₀ t) t (chartRadial z) ∧
      ∀ v, chartSize o (chartRadius C ε R₀ r t) t (S.p v) y z ≤
        1 / 2 * (√t * chartBound ε (outgoingBootstrapCap j ε R₀ t) t (chartRadial z))

/-- The refined bounds are at most half of the assumed ones for `R₀` large and
then `ε` small. -/
theorem exists_half_threshold (j : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ r t : ℝ} {S : ChartSystem} {o : ℝ × ℝ}, 0 < ε →
      ε ≤ ε₁ → Rmin ≤ R₀ → ε ^ 2 * R₀ ≤ t → t ≤ 3 / 2 → S.IsLowBound ε C R₀ r o j (j + 1) A t →
      S.IsHighBound ε C R₀ r o j (j + 1) A t → S.IsHalfBound ε C R₀ r o j t := by
  obtain ⟨Rmin, hRmin, ε₁, hε₁, hthr⟩ := outgoing_twoLevel_budget_threshold j (2 * A)
    (by positivity)
  refine ⟨Rmin, hRmin, ε₁ / 2, by positivity, ?_⟩
  intro ε R₀ r t S o hε hε' hR hεt ht' hlow hhigh y z hz
  have hR1 : 1 ≤ R₀ := hRmin.trans hR
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR1
  have hs₀ : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) hRp
  have htp : 0 < t := hs₀.trans_le hεt
  have hst := Real.sqrt_pos.mpr htp
  have hL := one_le_outgoingLog hε hRp hεt
  set L := outgoingBootstrapLog ε R₀ t
  set μ := outgoingBootstrapCap j ε R₀ t
  have hrem : 0 ≤ outgoingBootstrapRemainder j (2 * A) ε R₀ t := by
    have : 0 ≤ outgoingBootstrapLog ε R₀ t := zero_le_one.trans hL
    unfold outgoingBootstrapRemainder
    positivity
  have hbound {n d : ℕ} (hn : n ≤ j + 2) (hd : d ≤ 2 * (j + 3) ^ 2) :
      A * layerLog R₀ ^ n * L ^ d ≤ 1 / 2 * μ := by
    have h := hthr hR hε (by linarith only [hε', hε₁]) hεt ht' hn hd
    change 2 * A * layerLog R₀ ^ n * L ^ d + _ < μ at h
    linarith only [h, hrem]
  have hzl : chartSpatial z < j + 1 := by
    have := chartRadial_add_spatial z
    omega
  rcases Nat.eq_zero_or_pos (chartRadial z) with h | h
  · obtain ⟨h₁, h₂⟩ := hlow y z hz h hzl
    have hb := hbound (n := 1) (d := j + 1) (by omega) (by nlinarith only [Nat.zero_le j])
    rw [pow_one] at hb
    have hle := mul_le_mul_of_nonneg_left hb (sq_nonneg ε)
    have e : chartBound ε μ t (chartRadial z) = ε ^ 2 * μ := ite_eq_left h
    rw [e]
    refine ⟨h₁.trans (hle.trans_eq (by ring)), fun v ↦ (h₂ v).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hle hst.le).trans_eq (by ring)
  · obtain ⟨h₁, h₂, _⟩ := hhigh y z hz h hzl
    have hb := hbound (n := j + 1 + 1) (d := (j + 1) * (j + 1)) (by omega)
      (by nlinarith only [Nat.zero_le j])
    have e₀ : highSize ε R₀ A j (j + 1) t =
        A * layerLog R₀ ^ (j + 1 + 1) * L ^ ((j + 1) * (j + 1)) := by
      unfold highSize
      rw [pow_mul, mul_assoc]
    have hle := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ε ^ 3)
    rw [← e₀] at hle
    have e : chartBound ε μ t (chartRadial z) = ε ^ 3 * μ / √t := ite_eq_right (by omega)
    rw [e]
    constructor
    · have h₃ := (le_div_iff₀' hst).mpr (h₁.trans hle)
      exact h₃.trans_eq (by ring)
    · intro v
      refine ((h₂ v).trans hle).trans_eq ?_
      field_simp

end ChartSystem

end NLW
