module

public import NLW.Acoustic.OuterChartBootLow

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sources with radial derivatives

Proposition 4.6, Step 5 of the proof, `m ≥ 1`: the budget of the sources in terms of the velocities
with smaller spatial count, which are only integrated in time, and of quantities bounded at each
time by (4.32), by the induction and by (4.26).
-/

public section

namespace NLW

open MeasureTheory Set Multiset
open scoped Topology

namespace ChartSystem

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j l m : ℕ}

/-- The normalized allowance for the words with fewer than `l` spatial letters. -/
@[expose] noncomputable def highSize (ε R₀ B : ℝ) (j l : ℕ) (t : ℝ) : ℝ :=
  B * (layerLog R₀ ^ (l + 1) * (outgoingBootstrapLog ε R₀ t ^ (j + 1)) ^ l)

/-- The bounds with radial derivatives for words with fewer than `l` spatial
letters: the energy at time `t` and the integral up to time `t`. -/
@[expose] def IsHighBound (S : ChartSystem) (ε C R₀ r : ℝ) (o : ℝ × ℝ) (j l : ℕ) (B t : ℝ) : Prop :=
  ∀ y z, card z ≤ j → 1 ≤ chartRadial z → chartSpatial z < l →
    √t * chartSize o (chartRadius C ε R₀ r t) t S.w y z ≤ ε ^ 3 * highSize ε R₀ B j l t ∧
      (∀ v, chartSize o (chartRadius C ε R₀ r t) t (S.p v) y z ≤
        ε ^ 3 * highSize ε R₀ B j l t) ∧
      (∫ τ in (ε ^ 2 * R₀)..t, chartSize o (chartRadius C ε R₀ r τ) τ S.w y z ^ 2) ≤
        (ε ^ 3 * highSize ε R₀ B j l t) ^ 2

/-- The constant bounding `R₀^(1/8) ε L^D / √t`. -/
@[expose] noncomputable def capConstant (j : ℕ) : ℝ :=
  Real.exp (1 / 2) * 2 ^ (2 * (j + 3) ^ 2) * ((2 * (j + 3) ^ 2).factorial : ℝ)

theorem capConstant_nonneg (j : ℕ) : 0 ≤ capConstant j := by unfold capConstant; positivity

/-- The part of the budget which is only bounded after integration in time. -/
@[expose] noncomputable def velocityPart (S : ChartSystem) (o : ℝ × ℝ) (ρ t : ℝ) (j m l : ℕ)
    (Ξ : ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑ z ∈ lowerWords j m l, chartSize o ρ t S.w y z +
    Ξ * ∑ z ∈ lowerWords j (m + 1) l, chartSize o ρ t S.w y z

/-- The part of the budget which is bounded at each time. -/
@[expose] noncomputable def fixedPart (j : ℕ) (Y Ξ : ℝ) : ℝ :=
  1 + 2 * wordCount j * Y + 5 * wordCount j * (Ξ + capConstant j) + wordCount j * capConstant j

/-- The budget with radial derivatives. The size `Ξ` refers to time `t`, and
`Ξ'`, `Y` are common bounds up to the end of the interval. -/
theorem high_budget_le {c' Ξ Ξ' Y : ℝ} {y : ℝ × ℝ} (hm : 1 ≤ m) (hR : 1 ≤ R₀)
    (hεt : ε ^ 2 * R₀ ≤ t) (hY : 0 ≤ Y)
    (hr : IsRange ε c' Ξ (outgoingBootstrapCap j ε R₀ t) (chartRadius C ε R₀ r t) t j)
    (hboot : S.IsBootBound ε C R₀ r o j t) (hΞ : Ξ ≤ Ξ')
    (hlow : ∀ z, card z ≤ j → chartRadial z = 0 →
      chartSize o (chartRadius C ε R₀ r t) t S.w y z ≤ ε ^ 2 * Ξ' ∧
        ∀ v, chartSize o (chartRadius C ε R₀ r t) t (S.p v) y z ≤ √t * (ε ^ 2 * Ξ'))
    (hhigh : ∀ z, card z ≤ j → chartRadial z = m → chartSpatial z < l →
      ∀ v, chartSize o (chartRadius C ε R₀ r t) t (S.p v) y z ≤ ε ^ 3 * Y) :
    S.budget ε Ξ (outgoingBootstrapCap j ε R₀ t) o (chartRadius C ε R₀ r t) t j m l y ≤
      ε ^ 3 * fixedPart j Y Ξ' + S.velocityPart o (chartRadius C ε R₀ r t) t j m l Ξ' y +
        ε ^ 3 * (outgoingBootstrapCap j ε R₀ t ^ 2 * ε / t) := by
  set μ := outgoingBootstrapCap j ε R₀ t
  set ρ := chartRadius C ε R₀ r t
  have hε := hr.pos
  have ht := hr.time_pos
  have hst := Real.sqrt_pos.mpr ht
  have hst2 : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hr.time_le]⟩
  have hμ := hr.bound
  have hN := wordCount_nonneg j
  have hD := capConstant_nonneg j
  set D := capConstant j
  set N := wordCount j
  have hΞ' : 0 ≤ Ξ' := (zero_le_one.trans hr.one_le_size).trans hΞ
  have hcap : ε * μ / √t ≤ D := outgoingCap_div_sqrt_le j hε hR hεt
  have hcap' : ε * μ ≤ 2 * D := by
    have h₁ := (div_le_iff₀ hst).mp hcap
    have h₂ := mul_le_mul_of_nonneg_left hst2 hD
    linarith only [h₁, h₂]
  have hrad {z : Multiset ChartMixed} (hz : 1 ≤ chartRadial z) :
      chartBound ε μ t (chartRadial z) = ε ^ 3 * μ / √t := ite_eq_right (by omega)
  have hwr {z : Multiset ChartMixed} (hz : card z ≤ j) (h : 1 ≤ chartRadial z) :
      ε * chartSize o ρ t S.w y z ≤ ε ^ 3 * D := by
    have h₁ := mul_le_mul_of_nonneg_left ((hboot y z hz).1.trans_eq (hrad h)) hε.le
    have h₂ := mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ ε ^ 3)
    have e : ε * (ε ^ 3 * μ / √t) = ε ^ 3 * (ε * μ / √t) := by ring
    rw [e] at h₁
    exact h₁.trans h₂
  have hpr {z : Multiset ChartMixed} (hz : card z ≤ j) (h : 1 ≤ chartRadial z) (v : Fin 2) :
      ε * chartSize o ρ t (S.p v) y z ≤ 2 * (ε ^ 3 * D) := by
    have h₁ := mul_le_mul_of_nonneg_left (((hboot y z hz).2 v).trans_eq
      (congrArg (fun a ↦ √t * a) (hrad h))) hε.le
    have h₂ := mul_le_mul_of_nonneg_left hcap' (by positivity : 0 ≤ ε ^ 3)
    have e : ε * (√t * (ε ^ 3 * μ / √t)) = ε ^ 3 * (ε * μ) := by field_simp
    rw [e] at h₁
    linarith only [h₁, h₂]
  have h₁ : ∑ z ∈ lowerWords j m l, S.bothSize o ρ t y z ≤
      ∑ z ∈ lowerWords j m l, chartSize o ρ t S.w y z + N * (2 * (ε ^ 3 * Y)) := by
    unfold bothSize
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl (sum_filter_words_le (by positivity) fun z hz h ↦ ?_)
    refine (Finset.sum_le_sum fun v _ ↦ hhigh z hz h.1 h.2 v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h₂ : ε * ∑ z ∈ innerWords j m, S.bothSize o ρ t y z ≤ N * (5 * (ε ^ 3 * (Ξ' + D))) := by
    rw [Finset.mul_sum]
    refine sum_filter_words_le (by positivity) fun z hz _ ↦ ?_
    unfold bothSize
    rw [Fin.sum_univ_two, mul_add, mul_add]
    have hP : 0 ≤ ε ^ 3 * Ξ' := by positivity
    have hP' : 0 ≤ ε ^ 3 * D := by positivity
    rcases Nat.eq_zero_or_pos (chartRadial z) with h | h
    · obtain ⟨k₁, k₂⟩ := hlow z hz h
      have a₁ := mul_le_mul_of_nonneg_left k₁ hε.le
      have a₂ (v : Fin 2) : ε * chartSize o ρ t (S.p v) y z ≤ 2 * (ε ^ 3 * Ξ') := by
        have b₁ := mul_le_mul_of_nonneg_left (k₂ v) hε.le
        have b₂ := mul_le_mul_of_nonneg_right hst2 hP
        linarith only [b₁, b₂]
      linarith only [a₁, a₂ 0, a₂ 1, hP']
    · linarith only [hwr hz h, hpr hz h 0, hpr hz h 1, hP]
  have h₃ : Ξ * ∑ z ∈ lowerWords j (m + 1) l, chartSize o ρ t S.w y z ≤
      Ξ' * ∑ z ∈ lowerWords j (m + 1) l, chartSize o ρ t S.w y z :=
    mul_le_mul_of_nonneg_right hΞ (Finset.sum_nonneg fun _ _ ↦ chartSize_nonneg _ _ _ _ _ _)
  have h₄ : ε * ∑ z ∈ radialWords j m, chartSize o ρ t S.w y z ≤ N * (ε ^ 3 * D) := by
    rw [Finset.mul_sum]
    exact sum_filter_words_le (by positivity) fun z hz h ↦ hwr hz h.1
  have e₅ : ε ^ 3 * (μ ^ 2 * ε / t) = μ ^ 2 * ε ^ 4 / t := by ring
  rw [e₅]
  unfold budget velocityPart fixedPart
  rw [chartKnownSize, ite_eq_right (by omega : ¬m = 0)]
  linarith only [h₁, h₂, h₃, h₄]

private theorem sq_sum_words_le (F : Finset (Multiset ChartMixed)) {j : ℕ}
    (hF : F ⊆ chartWords j) (f : Multiset ChartMixed → ℝ) :
    (∑ z ∈ F, f z) ^ 2 ≤ wordCount j * ∑ z ∈ F, f z ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact Nat.cast_le.mpr (Finset.card_le_card hF)

/-- The square of the velocity part. -/
theorem sq_velocityPart_le (S : ChartSystem) (o : ℝ × ℝ) (ρ t : ℝ) (j m l : ℕ) (Ξ : ℝ)
    (y : ℝ × ℝ) : S.velocityPart o ρ t j m l Ξ y ^ 2 ≤
      2 * wordCount j * ∑ z ∈ lowerWords j m l, chartSize o ρ t S.w y z ^ 2 +
        2 * wordCount j * Ξ ^ 2 *
          ∑ z ∈ lowerWords j (m + 1) l, chartSize o ρ t S.w y z ^ 2 := by
  have h₁ := sq_sum_words_le (lowerWords j m l) (Finset.filter_subset _ _)
    fun z ↦ chartSize o ρ t S.w y z
  have h₂ := mul_le_mul_of_nonneg_left (sq_sum_words_le (lowerWords j (m + 1) l)
    (Finset.filter_subset _ _) fun z ↦ chartSize o ρ t S.w y z) (sq_nonneg Ξ)
  unfold velocityPart
  set a := ∑ z ∈ lowerWords j m l, chartSize o ρ t S.w y z
  set b := ∑ z ∈ lowerWords j (m + 1) l, chartSize o ρ t S.w y z
  nlinarith only [h₁, h₂, sq_nonneg (a - Ξ * b)]

end ChartSystem

end NLW
