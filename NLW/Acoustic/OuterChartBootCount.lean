module

public import NLW.Acoustic.OuterChartBootExtreme

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivative counts in the outgoing sources

Proposition 4.6, Steps 4 and 5 of the proof: at one time the sources of (4.29), without the terms of
top order, are bounded by a constant times the budget.
-/

public section

namespace NLW

open Set Multiset

namespace ChartSystem

variable {S : ChartSystem} {ε c Ξ μ ρ t : ℝ} {o : ℝ × ℝ} {j m l : ℕ} {s : Multiset ChartMixed}

/-- The quadratic reaction term `(c₁ - c₁⁰) w₁`. -/
theorem quadratic_le (hr : IsRange ε c Ξ μ ρ t j) (hF : S.IsFrame ε c Ξ μ o ρ t j)
    (hs : card s ≤ j) (y : ℝ × ℝ) :
    IsChartBounded o ρ y (ChartJet.mul S.g (ChartJet.mul S.q S.w) s t)
      (2 ^ j * (c * (2 ^ j * (chartMul * c * (2 * S.budget ε Ξ μ o ρ t j m l y))))) := by
  have hε := hr.pos.le
  have hc := zero_le_one.trans hr.const
  have hΞ := zero_le_one.trans hr.one_le_size
  have ht := hr.time_pos
  have hC := chartMul_nonneg
  have hμ := hr.bound
  have hB := budget_nonneg hε hΞ ht.le S o ρ μ j m l y
  -- The quadratic size.
  have hquad : (ε ^ 2 * μ) * (ε ^ 2 * μ) ≤ 2 * S.budget ε Ξ μ o ρ t j m l y := by
    have h := quadratic_le_budget (S := S) (o := o) (y := y) (ρ := ρ) (μ := μ) (j := j) (m := m)
      (l := l) hε hΞ ht.le
    have h₁ : μ ^ 2 * ε ^ 4 ≤ 2 * (μ ^ 2 * ε ^ 4 / t) := by
      rw [← mul_div_assoc, le_div_iff₀ ht]
      have := mul_le_mul_of_nonneg_left hr.time_le (by positivity : 0 ≤ μ ^ 2 * ε ^ 4)
      have h₀ : 0 ≤ μ ^ 2 * ε ^ 4 := by positivity
      linarith only [this, h₀]
    linarith only [h, h₁]
  have full (u v : ChartJet) (s : Multiset ChartMixed) :
      ChartJet.mul u v s t = ChartJet.part (fun _ ↦ True) u v s t := by
    funext x
    unfold ChartJet.mul ChartJet.part
    rw [filter_true]
  have hin (b : Multiset ChartMixed) (hb : card b ≤ j) :
      IsChartBounded o ρ y (ChartJet.mul S.q S.w b t)
        (2 ^ j * (chartMul * c * (2 * S.budget ε Ξ μ o ρ t j m l y))) := by
    have hX : 0 ≤ chartMul * c * (2 * S.budget ε Ξ μ o ρ t j m l y) := by positivity
    rw [full]
    obtain ⟨h₁, h₂⟩ := ChartJet.chartNorm_part_le (P := fun _ ↦ True) (isChartSet_chartDisk o ρ) y
      (u := S.q) (v := S.w) (s := b) (t := t) hX (fun a ha ↦ hF.field_q.cont (by omega))
      (fun a ha ↦ hF.field_w.cont (by omega)) fun a b' hab _ ↦ by
        have k₁ := congrArg card hab
        rw [card_add] at k₁
        have k := (hF.field_q.mono (Nat.le_succ j)).size_mul_le_mul (a := a) (b := b')
          (hF.field_w.mono (Nat.le_succ j)) hr.order (by omega) (by omega) (by omega) hr.radius
          (A := c * (ε ^ 2 * μ)) (B := ε ^ 2 * μ) (by positivity) (by positivity)
          (fun y a' _ h₂ ↦ (hF.size_q y a' h₂).trans
            (mul_le_mul_of_nonneg_left (hr.chartBound_le _) hc))
          (fun y b' _ h₂ ↦ (hF.size_w y b' h₂).trans (hr.chartBound_le _)) y
        have k' := mul_le_mul_of_nonneg_left hquad (mul_nonneg hC hc)
        linarith only [k, k']
    exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hb) hX)⟩
  have hX : 0 ≤ c * (2 ^ j * (chartMul * c * (2 * S.budget ε Ξ μ o ρ t j m l y))) := by positivity
  rw [full]
  obtain ⟨h₁, h₂⟩ := ChartJet.chartNorm_part_le (P := fun _ ↦ True) (isChartSet_chartDisk o ρ) y
    (u := S.g) (v := ChartJet.mul S.q S.w) (s := s) (t := t) hX
    (fun a ha ↦ hF.known_g.cont a (by omega)) (fun b hb ↦ (hin b (by omega)).1) fun a b hab _ ↦ by
      have k₁ := congrArg card hab
      rw [card_add] at k₁
      obtain ⟨i₁, i₂⟩ := hin b (by omega)
      refine (hF.known_g.size_mul_le hc hε (by omega) i₁ y).trans ?_
      have hp : ε ^ chartRadial a ≤ 1 := pow_le_one₀ hε hr.le_one
      exact mul_le_mul (mul_le_of_le_one_right hc hp) i₂ (chartNorm_nonneg _ _ _) hc
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hs) hX)⟩

/-- The known source. -/
theorem known_source_le (hr : IsRange ε c Ξ μ ρ t j) (hF : S.IsFrame ε c Ξ μ o ρ t j)
    (hs : card s ≤ j) (hm : chartRadial s = m) (y : ℝ × ℝ) :
    IsChartBounded o ρ y (fun x ↦ ε ^ 2 * S.f s t x)
      (4 * c * S.budget ε Ξ μ o ρ t j m l y) := by
  have hε := hr.pos.le
  have hc := zero_le_one.trans hr.const
  have hΞ := zero_le_one.trans hr.one_le_size
  have hf := hF.known_f.cont s (by omega)
  refine ⟨continuous_const.mul hf, ?_⟩
  have h := chartNorm_const_le (isChartSet_chartDisk o ρ) y (u := fun x ↦ ε ^ 2 * S.f s t x)
    (continuous_const.mul hf) (r := c * chartKnownSize ε m) ?_ fun x hx ↦ ?_
  · have k := mul_le_mul_of_nonneg_left (known_le_budget (S := S) (o := o) (y := y) (ρ := ρ)
      (μ := μ) (j := j) (m := m) (l := l) hε hΞ hr.time_pos.le) (by positivity : 0 ≤ 4 * c)
    linarith only [h, k]
  · unfold chartKnownSize
    split_ifs <;> positivity
  · have k := hF.known_f.bound s (by omega) x hx
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    have k₁ := mul_le_mul_of_nonneg_left k (sq_nonneg ε)
    refine k₁.trans ?_
    rw [hm]
    have k₂ : ε ^ 2 * ε ^ m ≤ chartKnownSize ε m := by
      unfold chartKnownSize
      split_ifs with h₀
      · rw [h₀, pow_zero, mul_one]
      · rw [← pow_add]
        exact pow_le_pow_of_le_one hε hr.le_one (by omega)
    have := mul_le_mul_of_nonneg_left k₂ hc
    linarith only [this]

/-- The factor in the estimate of the sources. -/
@[expose] noncomputable def sourceConstant (c : ℝ) (j : ℕ) : ℝ :=
  4 * c + 2 ^ (j + 1) * extremeConstant c + 2 ^ j * (c * (2 ^ j * (chartMul * c * 2))) +
    2 ^ (j + 1) * c + 4 * (2 ^ (j + 1) * c) + 8 * (c * (2 ^ (j + 1) * c))

theorem sourceConstant_nonneg {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ sourceConstant c j := by
  have h₁ := chartMul_nonneg
  have h₂ := extremeConstant_nonneg hc
  unfold sourceConstant
  positivity

variable {η : BootLetter → Fin 2 → ℝ}

private theorem coef_le (hc : 0 ≤ c) (hη : ∀ i v, |η i v| ≤ c) (i : BootLetter) (v : Fin 2) :
    |-(η i v / 2)| ≤ c := by
  rw [abs_neg, abs_div, abs_two]
  have := hη i v
  linarith only [this, hc]

/-- The source of the first equation of (4.29) at one time. -/
theorem velocityRest_le (hr : IsRange ε c Ξ μ ρ t j) (hF : S.IsFrame ε c Ξ μ o ρ t j)
    (hη : ∀ i v, |η i v| ≤ c) (hs : card s ≤ j) (hm : chartRadial s = m)
    (hl : chartSpatial s = l) (y : ℝ × ℝ) :
    IsChartBounded o ρ y (S.velocityRest ε η s t)
      (sourceConstant c j * S.budget ε Ξ μ o ρ t j m l y) := by
  have hε := hr.pos
  have hc := zero_le_one.trans hr.const
  have hΞ := zero_le_one.trans hr.one_le_size
  have hB := budget_nonneg hε.le hΞ hr.time_pos.le S o ρ μ j m l y
  have h₁ := known_source_le (l := l) hr hF hs hm y
  have h₂ := (extreme_le hr hF hs hm hl y).const_mul (-(ε ^ 2)⁻¹)
  have h₃ := (quadratic_le (m := m) (l := l) hr hF hs y).const_mul (-1)
  have h₄ := (known_nonzero_le (S := S) hr hF.known_c hs hm hl
    (fun b hb ↦ hF.field_w.cont (by omega)) y fun b ↦ size_w_le_both).const_mul (-1)
  have h₅ := IsChartBounded.sum Finset.univ fun i _ ↦ (known_rest_le (S := S) hr (hF.known_T₁ i)
    hs hm hl (fun b hb ↦ hF.field_w.cont hb) i y fun b ↦ size_w_le_both).const_mul (-1)
  have h₆ := IsChartBounded.sum Finset.univ fun i _ ↦ IsChartBounded.sum Finset.univ fun v _ ↦
    (known_rest_le (S := S) hr hF.known_d hs hm hl (fun b hb ↦ (hF.field_p v).cont hb) i y
      fun b ↦ size_p_le_both v).const_mul (-(η i v / 2))
  refine (h₁.add (h₂.add (h₃.add (h₄.add (h₅.add h₆))))).mono ?_
  have e₂ : |-(ε ^ 2)⁻¹| = (ε ^ 2)⁻¹ := by rw [abs_neg, abs_of_pos (by positivity)]
  have e₀ : (ε ^ 2)⁻¹ * (2 ^ (j + 1) * (extremeConstant c *
      (ε ^ 2 * S.budget ε Ξ μ o ρ t j m l y))) =
        2 ^ (j + 1) * extremeConstant c * S.budget ε Ξ μ o ρ t j m l y := by
    field_simp
  rw [e₂, e₀, abs_neg, abs_one]
  have k₅ : ∑ _i : BootLetter, 1 * (2 ^ (j + 1) * (c * S.budget ε Ξ μ o ρ t j m l y)) =
      4 * (2 ^ (j + 1) * (c * S.budget ε Ξ μ o ρ t j m l y)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have k₆ : ∑ i : BootLetter, ∑ v : Fin 2, |-(η i v / 2)| *
      (2 ^ (j + 1) * (c * S.budget ε Ξ μ o ρ t j m l y)) ≤
      8 * (c * (2 ^ (j + 1) * (c * S.budget ε Ξ μ o ρ t j m l y))) := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right
      (coef_le hc hη i v) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [k₅]
  unfold sourceConstant
  linarith only [k₆]

/-- The source of the second equation of (4.29) at one time. -/
theorem gradientRest_le (hr : IsRange ε c Ξ μ ρ t j) (hF : S.IsFrame ε c Ξ μ o ρ t j)
    (hη : ∀ i v, |η i v| ≤ c) (hs : card s ≤ j) (hm : chartRadial s = m)
    (hl : chartSpatial s = l) (v : Fin 2) (y : ℝ × ℝ) :
    IsChartBounded o ρ y (S.gradientRest η v s t)
      (sourceConstant c j * S.budget ε Ξ μ o ρ t j m l y) := by
  have hc := zero_le_one.trans hr.const
  have hΞ := zero_le_one.trans hr.one_le_size
  have hB := budget_nonneg hr.pos.le hΞ hr.time_pos.le S o ρ μ j m l y
  refine (IsChartBounded.sum Finset.univ fun i _ ↦ (known_rest_cons_le (S := S) hr hF.known_d hs hm
    hl (fun b hb ↦ hF.field_w.cont hb) i y fun b ↦ size_w_le_both).const_mul
      (-(η i v / 2))).mono ?_
  have k₆ : ∑ i : BootLetter, |-(η i v / 2)| *
      (2 ^ (j + 1) * (c * S.budget ε Ξ μ o ρ t j m l y)) ≤
      4 * (c * (2 ^ (j + 1) * (c * S.budget ε Ξ μ o ρ t j m l y))) := by
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (coef_le hc hη i v) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  refine k₆.trans ?_
  have h₁ := chartMul_nonneg
  have h₂ := extremeConstant_nonneg hc
  have k₀ : 0 ≤ (4 * c + 2 ^ (j + 1) * extremeConstant c +
    2 ^ j * (c * (2 ^ j * (chartMul * c * 2))) + 2 ^ (j + 1) * c + 4 * (2 ^ (j + 1) * c) +
      4 * (c * (2 ^ (j + 1) * c))) * S.budget ε Ξ μ o ρ t j m l y := by positivity
  unfold sourceConstant
  linarith only [k₀]

end ChartSystem

end NLW
