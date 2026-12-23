module

public import NLW.Acoustic.OuterChartBootFrame

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The products with a derivative on the time coefficient

Section 4.4, (4.33): with only spatial derivatives on `A` the velocity has one more radial and fewer
spatial derivatives, in both placements of the supremum. With radial derivatives on `A` either a
factor `ε` is gained or both factors carry radial derivatives.
-/

public section

namespace NLW

open Set Multiset

namespace ChartSystem

variable {S : ChartSystem} {ε c Ξ μ ρ t : ℝ} {o : ℝ × ℝ} {j m l : ℕ} {s : Multiset ChartMixed}

/-- The factor in the estimate of (4.33). -/
@[expose] noncomputable def extremeConstant (c : ℝ) : ℝ :=
  c + chartMul * c * (1 + chartSpareCount)

theorem extremeConstant_nonneg (hc : 0 ≤ c) : 0 ≤ extremeConstant c := by
  have h₁ := chartMul_nonneg
  have h₂ := one_le_chartSpareCount
  unfold extremeConstant
  positivity

section Reciprocal

variable {a b : Multiset ChartMixed} (hr : IsRange ε c Ξ μ ρ t j) (hF : S.IsFrame ε c Ξ μ o ρ t j)
  (hs : card s ≤ j) (hm : chartRadial s = m) (hl : chartSpatial s = l) (hab : a + b = s)
  (y : ℝ × ℝ)
include hr hF hs hm hl hab

/-- The product with spatial derivatives on the reciprocal term. -/
private theorem reciprocal_spatial_le (ha : chartRadial a = 0) (ha₁ : 1 ≤ chartSpatial a) :
    chartNorm (chartDisk o ρ) y (fun x ↦ S.q a t x * S.w (none ::ₘ b) t x) ≤
      chartMul * c * chartSpareCount * (ε ^ 2 * S.budget ε Ξ μ o ρ t j m l y) := by
  have hε := hr.pos.le
  have hc := zero_le_one.trans hr.const
  have hΞ := zero_le_one.trans hr.one_le_size
  have ht := hr.time_pos.le
  have hj := hr.order
  have hC := chartMul_nonneg
  have h1 := one_le_chartSpareCount
  have hB := budget_nonneg hε hΞ ht S o ρ μ j m l y
  have k₁ := congrArg card hab
  have k₂ := congrArg chartRadial hab
  have k₃ := congrArg chartSpatial hab
  rw [card_add] at k₁
  rw [chartRadial_add] at k₂
  rw [chartSpatial_add] at k₃
  have k₄ := chartRadial_add_spatial a
  have k₅ := chartRadial_add_spatial b
  have hA₀ : 0 ≤ c * (ε ^ 2 * Ξ) := by positivity
  rcases le_or_gt (card a + 4) j with h | h
  · have k := (hF.field_q.mono (Nat.le_succ j)).size_mul_le (a := a) h hr.radius hA₀
      (fun y a' h₁ h₂ ↦ hF.size_q₀ y a' (h₂.trans h) (h₁.trans ha))
      (hF.field_w.cont (s := none ::ₘ b) (by rw [card_cons]; omega)) y
    have k' := extreme_le_budget (S := S) (o := o) (y := y) (ρ := ρ) (μ := μ) (j := j) (m := m) (l := l)
      (s := none ::ₘ b) hε hΞ ht (by rw [card_cons]; omega)
      ⟨by rw [chartRadial_none]; omega, by rw [chartSpatial_none]; omega⟩
    have k'' := mul_le_mul_of_nonneg_left k' (by positivity : 0 ≤ chartMul * c * ε ^ 2)
    have k₀ := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ chartMul * c * (ε ^ 2 * S.budget ε Ξ μ o ρ t j m l y))
    unfold chartSize at k''
    linarith only [k, k'', k₀]
  · have k := (hF.field_w.mono (Nat.le_succ j)).size_mul_le_spare (b := none ::ₘ b)
      (by rw [card_cons]; omega) hr.radius hA₀ (hF.field_q.cont (by omega : card a ≤ j + 1))
      (fun y ↦ hF.size_q₀ y a (by omega) ha) y
    have k' : ∑ σ ∈ chartSpare, Ξ * chartSize o ρ t S.w y (σ + none ::ₘ b) ≤
        chartSpareCount * S.budget ε Ξ μ o ρ t j m l y := by
      refine (Finset.sum_le_sum fun σ hσ ↦ ?_).trans_eq (b := ∑ _σ ∈ chartSpare,
        S.budget ε Ξ μ o ρ t j m l y) (by rw [Finset.sum_const, nsmul_eq_mul, chartSpareCount])
      obtain ⟨e₁, e₂⟩ := of_mem_chartSpare hσ
      have e₃ := chartRadial_add_spatial σ
      refine extreme_le_budget hε hΞ ht (by rw [card_add, card_cons]; omega) ⟨?_, ?_⟩
      · rw [chartRadial_add, chartRadial_none]
        omega
      · rw [chartSpatial_add, chartSpatial_none]
        omega
    rw [← Finset.mul_sum] at k'
    have k'' := mul_le_mul_of_nonneg_left k' (by positivity : 0 ≤ chartMul * c * ε ^ 2)
    linarith only [k, k'']

omit hm hl in
/-- The product with radial derivatives on the reciprocal term. -/
private theorem reciprocal_radial_le (ha : 1 ≤ chartRadial a) :
    chartNorm (chartDisk o ρ) y (fun x ↦ S.q a t x * S.w (none ::ₘ b) t x) ≤
      chartMul * c * (ε ^ 2 * S.budget ε Ξ μ o ρ t j m l y) := by
  have hε := hr.pos.le
  have hc := zero_le_one.trans hr.const
  have hΞ := zero_le_one.trans hr.one_le_size
  have ht := hr.time_pos.le
  have hj := hr.order
  have hC := chartMul_nonneg
  have k₁ := congrArg card hab
  rw [card_add] at k₁
  have k₄ := chartRadial_add_spatial a
  have hcd (i : ℕ) (hi : 1 ≤ i) : chartBound ε μ t i = ε ^ 3 * μ / √t :=
    ite_eq_right (by omega)
  have hst := Real.sqrt_pos.mpr hr.time_pos
  have hμ := hr.bound
  have k := (hF.field_q.mono (Nat.le_succ j)).size_mul_le_mul (a := a) (b := none ::ₘ b)
    (hF.field_w.mono (Nat.le_succ j)) hj (by omega) (by rw [card_cons]; omega)
    (by rw [card_cons]; omega) hr.radius (A := c * (ε ^ 3 * μ / √t)) (B := ε ^ 3 * μ / √t)
    (by positivity) (by positivity)
    (fun y a' h₁ h₂ ↦ (hF.size_q y a' h₂).trans_eq (by rw [h₁, hcd _ ha]))
    (fun y b' h₁ h₂ ↦ (hF.size_w y b' h₂).trans_eq (by
      rw [h₁, hcd _ (by rw [chartRadial_none]; omega)])) y
  refine k.trans ?_
  have k' := mul_le_mul_of_nonneg_left (quadratic_le_budget (S := S) (o := o) (y := y) (ρ := ρ)
    (μ := μ) (j := j) (m := m) (l := l) hε hΞ ht) (by positivity : 0 ≤ chartMul * c * ε ^ 2)
  have e : chartMul * (c * (ε ^ 3 * μ / √t)) * (ε ^ 3 * μ / √t) =
      chartMul * c * ε ^ 2 * (μ ^ 2 * ε ^ 4 / t) := by
    have hst2 := Real.sq_sqrt ht
    have e₁ : (ε ^ 3 * μ / √t) * (ε ^ 3 * μ / √t) = ε ^ 2 * (μ ^ 2 * ε ^ 4 / t) := by
      rw [div_mul_div_comm, ← sq (√t), hst2]
      ring
    linear_combination chartMul * c * e₁
  rw [e]
  linarith only [k']

/-- The product with derivatives on the known term of the coefficient. -/
private theorem known_time_le (ha : IsChartTimeRest a) :
    IsChartBounded o ρ y (fun x ↦ S.a a t x * S.w (none ::ₘ b) t x)
      (c * S.budget ε Ξ μ o ρ t j m l y) := by
  have hε := hr.pos.le
  have hc := zero_le_one.trans hr.const
  have hΞ := zero_le_one.trans hr.one_le_size
  have ht := hr.time_pos.le
  have k₁ := congrArg card hab
  have k₂ := congrArg chartRadial hab
  have k₃ := congrArg chartSpatial hab
  rw [card_add] at k₁
  rw [chartRadial_add] at k₂
  rw [chartSpatial_add] at k₃
  have k₄ := chartRadial_add_spatial a
  have k₅ := chartRadial_add_spatial b
  have ha₁ := IsChartTimeRest.count ha
  have ha₀ : card a ≠ 0 := fun h' ↦ ha.1 (card_eq_zero.mp h')
  have hw := hF.field_w.cont (s := none ::ₘ b) (by rw [card_cons]; omega)
  refine ⟨(hF.known_a.cont a (by omega)).mul hw, (hF.known_a.size_mul_le hc hε (by omega) hw
    y).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hn : 0 ≤ chartSize o ρ t S.w y (none ::ₘ b) := chartSize_nonneg _ _ _ _ _ _
  rcases Nat.eq_zero_or_pos (chartRadial a) with h | h
  · have := ha₁ h
    rw [h, pow_zero, one_mul]
    exact (le_mul_of_one_le_left hn hr.one_le_size).trans (extreme_le_budget hε hΞ ht
      (by rw [card_cons]; omega) ⟨by rw [chartRadial_none]; omega,
        by rw [chartSpatial_none]; omega⟩)
  · have hp : ε ^ chartRadial a ≤ ε := by
      calc
        ε ^ chartRadial a ≤ ε ^ 1 := pow_le_pow_of_le_one hε hr.le_one h
        _ = ε := pow_one ε
    exact (mul_le_mul_of_nonneg_right hp hn).trans (radial_le_budget hε hΞ ht
      (by rw [card_cons]; omega) ⟨by rw [chartRadial_none]; omega,
        by rw [chartRadial_none]; omega⟩)

end Reciprocal

/-- Section 4.4, (4.33): the products with one radial derivative of the velocity and derivatives on
the time coefficient. -/
theorem extreme_le (hr : IsRange ε c Ξ μ ρ t j) (hF : S.IsFrame ε c Ξ μ o ρ t j)
    (hs : card s ≤ j) (hm : chartRadial s = m) (hl : chartSpatial s = l) (y : ℝ × ℝ) :
    IsChartBounded o ρ y (ChartJet.part IsChartTimeRest (S.A ε) (S.w.shift none) s t)
      (2 ^ (j + 1) * (extremeConstant c * (ε ^ 2 * S.budget ε Ξ μ o ρ t j m l y))) := by
  have hε := hr.pos.le
  have hc := zero_le_one.trans hr.const
  have hΞ := zero_le_one.trans hr.one_le_size
  have ht := hr.time_pos.le
  have hC := chartMul_nonneg
  have h1 := one_le_chartSpareCount
  have hB := budget_nonneg hε hΞ ht S o ρ μ j m l y
  have hE := extremeConstant_nonneg hc
  have hX : 0 ≤ extremeConstant c * (ε ^ 2 * S.budget ε Ξ μ o ρ t j m l y) := by positivity
  have hAc (a : Multiset ChartMixed) (ha : card a ≤ j + 1) : Continuous (S.A ε a t) := by
    unfold A
    refine Continuous.add ?_ ((continuous_const.mul (hF.known_a.cont a ha)).add
      (continuous_const.mul (hF.field_q.cont ha)))
    unfold ChartJet.clock
    split_ifs <;> exact continuous_const
  obtain ⟨h₁, h₂⟩ := ChartJet.chartNorm_part_le (P := IsChartTimeRest) (isChartSet_chartDisk o ρ) y
    (u := S.A ε) (v := S.w.shift none) (s := s) (t := t) hX (fun a ha ↦ hAc a (by omega))
    (fun b hb ↦ hF.field_w.cont (s := none ::ₘ b) (by rw [card_cons]; omega)) fun a b hab ha ↦ by
      have k₁ := congrArg card hab
      rw [card_add] at k₁
      have ha₀ : card a ≠ 0 := fun h' ↦ ha.1 (card_eq_zero.mp h')
      have hq : IsChartBounded o ρ y (fun x ↦ S.q a t x * S.w (none ::ₘ b) t x)
          (chartMul * c * chartSpareCount * (ε ^ 2 * S.budget ε Ξ μ o ρ t j m l y)) := by
        refine ⟨(hF.field_q.cont (by omega)).mul (hF.field_w.cont (by rw [card_cons]; omega)), ?_⟩
        rcases Nat.eq_zero_or_pos (chartRadial a) with h | h
        · exact reciprocal_spatial_le hr hF hs hm hl hab y h (IsChartTimeRest.count ha h)
        · refine (reciprocal_radial_le (m := m) (l := l) hr hF hs hab y h).trans ?_
          have := mul_le_mul_of_nonneg_left h1
            (by positivity : 0 ≤ chartMul * c * (ε ^ 2 * S.budget ε Ξ μ o ρ t j m l y))
          linarith only [this]
      have h := (((known_time_le hr hF hs hm hl hab y ha).const_mul (ε ^ 2)).add
        (hq.const_mul (-1))).2
      have e : (fun x ↦ S.A ε a t x * S.w.shift none b t x) = fun x ↦
          ε ^ 2 * (S.a a t x * S.w (none ::ₘ b) t x) + -1 * (S.q a t x * S.w (none ::ₘ b) t x) := by
        funext x
        unfold A ChartJet.clock ChartJet.shift
        rw [ite_eq_right ha.1, ite_eq_right ha.2]
        ring
      rw [e]
      refine h.trans ?_
      rw [abs_neg, abs_one, one_mul, abs_of_nonneg (sq_nonneg ε)]
      have k₀ : 0 ≤ chartMul * c * (ε ^ 2 * S.budget ε Ξ μ o ρ t j m l y) := by positivity
      unfold extremeConstant
      linarith only [k₀]
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two (hs.trans (Nat.le_succ j))) hX)⟩

end ChartSystem

end NLW
