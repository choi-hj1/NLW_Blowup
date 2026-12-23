module

public import NLW.Acoustic.OuterChartBootBudget

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products in the outgoing sources at one time

Proposition 4.6, Steps 4 and 5 of the proof: the bounds at one time which follow from (4.26), and
the estimates of the terms with a differentiated known coefficient and of the products (4.33).
-/

public section

namespace NLW

open Set Multiset

/-- A continuous function with a bound for its localized norm. -/
@[expose] def IsChartBounded (o : ℝ × ℝ) (ρ : ℝ) (y : ℝ × ℝ) (f : BootPlane → ℝ) (X : ℝ) : Prop :=
  Continuous f ∧ chartNorm (chartDisk o ρ) y f ≤ X

namespace IsChartBounded

variable {o y : ℝ × ℝ} {ρ X Y : ℝ} {f g : BootPlane → ℝ}

theorem add (hf : IsChartBounded o ρ y f X) (hg : IsChartBounded o ρ y g Y) :
    IsChartBounded o ρ y (fun x ↦ f x + g x) (X + Y) :=
  ⟨hf.1.add hg.1, (chartNorm_add_le (isChartSet_chartDisk o ρ) y hf.1 hg.1).trans
    (add_le_add hf.2 hg.2)⟩

theorem const_mul (r : ℝ) (hf : IsChartBounded o ρ y f X) :
    IsChartBounded o ρ y (fun x ↦ r * f x) (|r| * X) :=
  ⟨continuous_const.mul hf.1, (chartNorm_le_mul (isChartSet_chartDisk o ρ) y
    (continuous_const.mul hf.1) hf.1 (abs_nonneg r) fun x _ ↦ (abs_mul r (f x)).le).trans
      (mul_le_mul_of_nonneg_left hf.2 (abs_nonneg r))⟩

theorem mono (hf : IsChartBounded o ρ y f X) (h : X ≤ Y) : IsChartBounded o ρ y f Y :=
  ⟨hf.1, hf.2.trans h⟩

theorem sum {κ : Type*} (F : Finset κ) {f : κ → BootPlane → ℝ} {X : κ → ℝ}
    (hf : ∀ i ∈ F, IsChartBounded o ρ y (f i) (X i)) :
    IsChartBounded o ρ y (fun x ↦ ∑ i ∈ F, f i x) (∑ i ∈ F, X i) :=
  ⟨continuous_finsetSum _ fun i hi ↦ (hf i hi).1, (chartNorm_sum_le (isChartSet_chartDisk o ρ) y F
    fun i hi ↦ (hf i hi).1).trans (Finset.sum_le_sum fun i hi ↦ (hf i hi).2)⟩

end IsChartBounded

namespace ChartSystem

/-- The coefficient bounds and (4.26) at one time, for all centers. The size of the undifferentiated
velocity is recorded separately as `ε² Ξ`. -/
structure IsFrame (S : ChartSystem) (ε c Ξ μ : ℝ) (o : ℝ × ℝ) (ρ t : ℝ) (j : ℕ) : Prop where
  known_a : IsChartKnown c ε o ρ t (j + 1) S.a
  known_c : IsChartKnown c ε o ρ t (j + 1) S.c
  known_d : IsChartKnown c ε o ρ t (j + 1) S.d
  known_g : IsChartKnown c ε o ρ t (j + 1) S.g
  known_f : IsChartKnown c ε o ρ t (j + 1) S.f
  known_T₁ : ∀ i, IsChartKnown c ε o ρ t (j + 1) (S.T₁ i)
  field_w : IsChartField t (j + 1) S.w
  field_q : IsChartField t (j + 1) S.q
  field_p : ∀ v, IsChartField t (j + 1) (S.p v)
  size_w : ∀ y s, card s ≤ j → chartSize o ρ t S.w y s ≤ chartBound ε μ t (chartRadial s)
  size_w₀ : ∀ y s, card s ≤ j → chartRadial s = 0 → chartSize o ρ t S.w y s ≤ ε ^ 2 * Ξ
  size_q : ∀ y s, card s ≤ j → chartSize o ρ t S.q y s ≤ c * chartBound ε μ t (chartRadial s)
  size_q₀ : ∀ y s, card s ≤ j → chartRadial s = 0 → chartSize o ρ t S.q y s ≤ c * (ε ^ 2 * Ξ)

/-- The ranges of the parameters at one time. -/
structure IsRange (ε c Ξ μ ρ t : ℝ) (j : ℕ) : Prop where
  pos : 0 < ε
  le_one : ε ≤ 1
  const : 1 ≤ c
  one_le_size : 1 ≤ Ξ
  bound : 0 ≤ μ
  radius : 3 ≤ ρ
  time_pos : 0 < t
  time_le : t ≤ 3 / 2
  layer : ε ≤ √t
  order : 8 ≤ j

variable {S : ChartSystem} {ε c Ξ μ ρ t : ℝ} {o : ℝ × ℝ} {j m l : ℕ} {s : Multiset ChartMixed}
  {P : Multiset ChartMixed → Prop} [DecidablePred P]

theorem IsRange.chartBound_nonneg (hr : IsRange ε c Ξ μ ρ t j) (i : ℕ) :
    0 ≤ chartBound ε μ t i := by
  have := hr.pos
  have := hr.bound
  unfold chartBound
  split_ifs <;> positivity

theorem IsRange.chartBound_le (hr : IsRange ε c Ξ μ ρ t j) (i : ℕ) :
    chartBound ε μ t i ≤ ε ^ 2 * μ := by
  have hμ := hr.bound
  have hε := hr.pos
  have hst := Real.sqrt_pos.mpr hr.time_pos
  unfold chartBound
  split_ifs
  · exact le_rfl
  · rw [div_le_iff₀ hst]
    have := mul_le_mul_of_nonneg_left hr.layer (by positivity : 0 ≤ ε ^ 2 * μ)
    linarith only [this]

/-- Partial sums with a differentiated known coefficient. -/
theorem known_part_le {u v : ChartJet} (hr : IsRange ε c Ξ μ ρ t j)
    (hu : IsChartKnown c ε o ρ t (j + 1) u) (hs : card s ≤ j + 1)
    (hv : ∀ b, card b ≤ card s → Continuous (v b t)) (y : ℝ × ℝ) {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ a b, a + b = s → P a → ε ^ chartRadial a * chartSize o ρ t v y b ≤ X) :
    IsChartBounded o ρ y (ChartJet.part P u v s t) (2 ^ (j + 1) * (c * X)) := by
  have hc : 0 ≤ c := zero_le_one.trans hr.const
  have hcX : 0 ≤ c * X := mul_nonneg hc hX
  obtain ⟨h₁, h₂⟩ := ChartJet.chartNorm_part_le (P := P) (isChartSet_chartDisk o ρ) y (u := u)
    (v := v) (s := s) (t := t) hcX (fun a ha ↦ hu.cont a (ha.trans hs)) hv fun a b hab ha ↦ by
      have hcard := congrArg card hab
      rw [card_add] at hcard
      have k := hu.size_mul_le hc hr.pos.le (by omega : card a ≤ j + 1)
        (hv b (by omega)) y
      have k₂ := mul_le_mul_of_nonneg_left (h a b hab ha) hc
      unfold chartSize at k₂
      linarith only [k, k₂]
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hs) hcX)⟩

/-- The counts for a pair of factors. -/
private theorem counts {a b s : Multiset ChartMixed} (h : a + b = s) :
    card a + card b = card s ∧ chartRadial a + chartRadial b = chartRadial s ∧
      chartSpatial a + chartSpatial b = chartSpatial s ∧
      chartRadial a + chartSpatial a = card a ∧ chartRadial b + chartSpatial b = card b := by
  subst h
  exact ⟨(card_add _ _).symm, (chartRadial_add _ _).symm, (chartSpatial_add _ _).symm,
    chartRadial_add_spatial a, chartRadial_add_spatial b⟩

theorem IsChartRest.count {a : Multiset ChartMixed} (h : IsChartRest a) :
    chartRadial a = 0 → 2 ≤ chartSpatial a := by
  intro h₀
  have h₁ := chartRadial_add_spatial a
  have h₂ : card a ≠ 0 := fun h' ↦ h.1 (card_eq_zero.mp h')
  have h₃ : ¬chartSpatial a = 1 := fun h' ↦ h.2 (ChartJet.isSpatialLetter_iff.mpr ⟨h₀, h'⟩)
  omega

theorem IsChartTimeRest.count {a : Multiset ChartMixed} (h : IsChartTimeRest a) :
    chartRadial a = 0 → 1 ≤ chartSpatial a := by
  intro h₀
  have h₁ := chartRadial_add_spatial a
  have h₂ : card a ≠ 0 := fun h' ↦ h.1 (card_eq_zero.mp h')
  omega

private theorem pow_mul_le (hr : IsRange ε c Ξ μ ρ t j) {i : ℕ} (hi : 1 ≤ i) {X : ℝ} (hX : 0 ≤ X) :
    ε ^ i * X ≤ ε * X := by
  refine mul_le_mul_of_nonneg_right ?_ hX
  calc
    ε ^ i ≤ ε ^ 1 := pow_le_pow_of_le_one hr.pos.le hr.le_one hi
    _ = ε := pow_one ε

/-- The terms with a differentiated known coefficient and a field with the
remaining derivatives. -/
theorem known_nonzero_le {u v : ChartJet} (hr : IsRange ε c Ξ μ ρ t j)
    (hu : IsChartKnown c ε o ρ t (j + 1) u) (hs : card s ≤ j) (hm : chartRadial s = m)
    (hl : chartSpatial s = l) (hv : ∀ b, card b ≤ j → Continuous (v b t)) (y : ℝ × ℝ)
    (hb : ∀ b, chartSize o ρ t v y b ≤ S.bothSize o ρ t y b) :
    IsChartBounded o ρ y (ChartJet.part (fun a ↦ ¬a = 0) u v s t)
      (2 ^ (j + 1) * (c * S.budget ε Ξ μ o ρ t j m l y)) := by
  have hε := hr.pos.le
  have hΞ := zero_le_one.trans hr.one_le_size
  have ht := hr.time_pos.le
  refine known_part_le hr hu (by omega) (fun b h ↦ hv b (h.trans hs)) y
    (budget_nonneg hε hΞ ht S o ρ μ j m l y) fun a b hab ha ↦ ?_
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := counts hab
  have ha' : card a ≠ 0 := fun h' ↦ ha (card_eq_zero.mp h')
  rcases Nat.eq_zero_or_pos (chartRadial a) with h | h
  · rw [h, pow_zero, one_mul]
    exact (hb b).trans (lower_le_budget hε hΞ ht (by omega) ⟨by omega, by omega⟩)
  · exact (pow_mul_le hr h (chartSize_nonneg _ _ _ _ _ _)).trans
      ((mul_le_mul_of_nonneg_left (hb b) hε).trans
        (inner_le_budget hε hΞ ht (by omega) (by omega)))

/-- The terms with two or more derivatives, or with a radial derivative, on a
known coefficient, and one more spatial derivative on the field. -/
theorem known_rest_le {u v : ChartJet} (hr : IsRange ε c Ξ μ ρ t j)
    (hu : IsChartKnown c ε o ρ t (j + 1) u) (hs : card s ≤ j) (hm : chartRadial s = m)
    (hl : chartSpatial s = l) (hv : ∀ b, card b ≤ j + 1 → Continuous (v b t)) (i : BootLetter)
    (y : ℝ × ℝ) (hb : ∀ b, chartSize o ρ t v y b ≤ S.bothSize o ρ t y b) :
    IsChartBounded o ρ y (ChartJet.part IsChartRest u (v.shift (some i)) s t)
      (2 ^ (j + 1) * (c * S.budget ε Ξ μ o ρ t j m l y)) := by
  have hε := hr.pos.le
  have hΞ := zero_le_one.trans hr.one_le_size
  have ht := hr.time_pos.le
  refine known_part_le hr hu (by omega) (fun b h ↦ hv _ (by rw [card_cons]; omega)) y
    (budget_nonneg hε hΞ ht S o ρ μ j m l y) fun a b hab ha ↦ ?_
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := counts hab
  have ha' : card a ≠ 0 := fun h' ↦ ha.1 (card_eq_zero.mp h')
  have ha₂ := IsChartRest.count ha
  have hb' := hb (some i ::ₘ b)
  change ε ^ chartRadial a * chartSize o ρ t v y (some i ::ₘ b) ≤ _
  rcases Nat.eq_zero_or_pos (chartRadial a) with h | h
  · have := ha₂ h
    rw [h, pow_zero, one_mul]
    exact hb'.trans (lower_le_budget hε hΞ ht (by rw [card_cons]; omega)
      ⟨by rw [chartRadial_some]; omega, by rw [chartSpatial_some]; omega⟩)
  · exact (pow_mul_le hr h (chartSize_nonneg _ _ _ _ _ _)).trans
      ((mul_le_mul_of_nonneg_left hb' hε).trans
        (inner_le_budget hε hΞ ht (by rw [card_cons]; omega) (by rw [chartRadial_some]; omega)))

/-- The same count when the additional spatial derivative falls on the product. -/
theorem known_rest_cons_le {u v : ChartJet} (hr : IsRange ε c Ξ μ ρ t j)
    (hu : IsChartKnown c ε o ρ t (j + 1) u) (hs : card s ≤ j) (hm : chartRadial s = m)
    (hl : chartSpatial s = l) (hv : ∀ b, card b ≤ j + 1 → Continuous (v b t)) (i : BootLetter)
    (y : ℝ × ℝ) (hb : ∀ b, chartSize o ρ t v y b ≤ S.bothSize o ρ t y b) :
    IsChartBounded o ρ y (ChartJet.part IsChartRest u v (some i ::ₘ s) t)
      (2 ^ (j + 1) * (c * S.budget ε Ξ μ o ρ t j m l y)) := by
  have hε := hr.pos.le
  have hΞ := zero_le_one.trans hr.one_le_size
  have ht := hr.time_pos.le
  refine known_part_le hr hu (by rw [card_cons]; omega)
    (fun b h ↦ hv _ (by rw [card_cons] at h; omega)) y
    (budget_nonneg hε hΞ ht S o ρ μ j m l y) fun a b hab ha ↦ ?_
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := counts hab
  rw [card_cons] at k₁
  rw [chartRadial_some] at k₂
  rw [chartSpatial_some] at k₃
  have ha' : card a ≠ 0 := fun h' ↦ ha.1 (card_eq_zero.mp h')
  have ha₂ := IsChartRest.count ha
  rcases Nat.eq_zero_or_pos (chartRadial a) with h | h
  · have := ha₂ h
    rw [h, pow_zero, one_mul]
    exact (hb b).trans (lower_le_budget hε hΞ ht (by omega) ⟨by omega, by omega⟩)
  · exact (pow_mul_le hr h (chartSize_nonneg _ _ _ _ _ _)).trans
      ((mul_le_mul_of_nonneg_left (hb b) hε).trans
        (inner_le_budget hε hΞ ht (by omega) (by omega)))

end ChartSystem

end NLW
