module

public import NLW.Acoustic.OuterChartBootPart

import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products of differentiated fields at a fixed time

Section 4.4, after (4.26): in a product of differentiated fields one factor admits the spare
derivatives of the local embedding. Known coefficients are bounded with a factor `ε` for each `ε²
∂ₛ`.
-/

public section

namespace NLW

open MeasureTheory Set Multiset

/-- The localized norm of one derivative of a field at time `t`. -/
@[expose] noncomputable def chartSize (o : ℝ × ℝ) (ρ t : ℝ) (u : ChartJet) (y : ℝ × ℝ)
    (s : Multiset ChartMixed) : ℝ := chartNorm (chartDisk o ρ) y (u s t)

/-- A known coefficient of (4.20) at time `t`: every scaled radial derivative gains a factor `ε`. -/
structure IsChartKnown (c ε : ℝ) (o : ℝ × ℝ) (ρ t : ℝ) (K : ℕ) (u : ChartJet) : Prop where
  cont : ∀ s : Multiset ChartMixed, card s ≤ K → Continuous (u s t)
  bound : ∀ s : Multiset ChartMixed, card s ≤ K → ∀ x ∈ chartDisk o ρ,
    |u s t x| ≤ c * ε ^ chartRadial s

/-- The slice of a jet at time `t`. -/
@[expose] def IsChartField (t : ℝ) (K : ℕ) (u : ChartJet) : Prop :=
  IsChartSlice K fun s x ↦ u s t x

variable {o : ℝ × ℝ} {ρ t ε c : ℝ} {K : ℕ} {u v : ChartJet} {a b : Multiset ChartMixed}

theorem chartSize_nonneg (o : ℝ × ℝ) (ρ t : ℝ) (u : ChartJet) (y : ℝ × ℝ)
    (s : Multiset ChartMixed) : 0 ≤ chartSize o ρ t u y s := chartNorm_nonneg _ _ _

theorem IsChartField.cont (hu : IsChartField t K u) {s : Multiset ChartMixed} (hs : card s ≤ K) :
    Continuous (u s t) := IsChartSlice.cont hu s hs

theorem IsChartField.mono (hu : IsChartField t K u) {K' : ℕ} (h : K' ≤ K) : IsChartField t K' u :=
  ⟨fun s hs ↦ IsChartSlice.cont hu s (hs.trans h),
    fun s hs ↦ IsChartSlice.space hu s (hs.trans_le h)⟩

/-- A known coefficient acts by its supremum. -/
theorem IsChartKnown.size_mul_le (hu : IsChartKnown c ε o ρ t K u) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (ha : card a ≤ K) {g : BootPlane → ℝ} (hg : Continuous g) (y : ℝ × ℝ) :
    chartNorm (chartDisk o ρ) y (fun x ↦ u a t x * g x) ≤
      c * ε ^ chartRadial a * chartNorm (chartDisk o ρ) y g := by
  refine chartNorm_le_mul (isChartSet_chartDisk o ρ) y ((hu.cont a ha).mul hg) hg
    (mul_nonneg hc (pow_nonneg hε _)) fun x hx ↦ ?_
  change |u a t x * g x| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hu.bound a ha x hx) (abs_nonneg _)

theorem spare_add {σ : Multiset ChartMixed} (hσ : σ ∈ chartSpare) (a : Multiset ChartMixed) :
    chartRadial (σ + a) = chartRadial a ∧ card (σ + a) ≤ card a + 4 := by
  obtain ⟨h₁, h₂⟩ := of_mem_chartSpare hσ
  refine ⟨by rw [chartRadial_add, h₁, zero_add], by rw [card_add]; omega⟩

/-- The supremum on the first factor, by local embedding. -/
theorem IsChartField.size_mul_le (hu : IsChartField t K u) (ha : card a + 4 ≤ K) (hρ : 3 ≤ ρ)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ y, ∀ a' : Multiset ChartMixed, chartRadial a' = chartRadial a →
      card a' ≤ card a + 4 → chartSize o ρ t u y a' ≤ A)
    {g : BootPlane → ℝ} (hg : Continuous g) (y : ℝ × ℝ) :
    chartNorm (chartDisk o ρ) y (fun x ↦ u a t x * g x) ≤
      chartMul * A * chartNorm (chartDisk o ρ) y g :=
  IsChartSlice.chartNorm_mul_le hu ha hρ hA₀ (fun y σ hσ ↦ hA y (σ + a) (spare_add hσ a).1
    (spare_add hσ a).2) hg y

/-- The supremum on the second factor, keeping the center of its norm. -/
theorem IsChartField.size_mul_le_spare (hv : IsChartField t K v) (hb : card b + 4 ≤ K) (hρ : 3 ≤ ρ)
    {A : ℝ} (hA₀ : 0 ≤ A) {g : BootPlane → ℝ} (hg : Continuous g)
    (hA : ∀ y, chartNorm (chartDisk o ρ) y g ≤ A) (y : ℝ × ℝ) :
    chartNorm (chartDisk o ρ) y (fun x ↦ g x * v b t x) ≤
      chartMul * A * ∑ σ ∈ chartSpare, chartSize o ρ t v y (σ + b) :=
  IsChartSlice.chartNorm_mul_le_spare hv hb hρ hA₀ hg hA y

/-- A product whose total order exceeds the available one by at most one. -/
theorem IsChartField.size_mul_le_mul (hu : IsChartField t K u) (hv : IsChartField t K v)
    (hK : 8 ≤ K) (ha : card a ≤ K) (hb : card b ≤ K) (hab : card a + card b ≤ K + 1) (hρ : 3 ≤ ρ)
    {A B : ℝ} (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hA : ∀ y, ∀ a' : Multiset ChartMixed, chartRadial a' = chartRadial a → card a' ≤ K →
      chartSize o ρ t u y a' ≤ A)
    (hB : ∀ y, ∀ b' : Multiset ChartMixed, chartRadial b' = chartRadial b → card b' ≤ K →
      chartSize o ρ t v y b' ≤ B) (y : ℝ × ℝ) :
    chartNorm (chartDisk o ρ) y (fun x ↦ u a t x * v b t x) ≤ chartMul * A * B := by
  rcases le_or_gt (card a + 4) K with h | h
  · refine (hu.size_mul_le h hρ hA₀ (fun y a' h₁ h₂ ↦ hA y a' h₁ (h₂.trans h))
      (hv.cont hb) y).trans ?_
    exact mul_le_mul_of_nonneg_left (hB y b rfl hb) (mul_nonneg chartMul_nonneg hA₀)
  · have hb' : card b + 4 ≤ K := by omega
    have h' := (hv.size_mul_le hb' hρ hB₀ (fun y b' h₁ h₂ ↦ hB y b' h₁ (h₂.trans hb'))
      (hu.cont ha) y).trans (mul_le_mul_of_nonneg_left (hA y a rfl ha)
        (mul_nonneg chartMul_nonneg hB₀))
    simp only [mul_comm (v b t _)] at h'
    linarith only [h']

/-- The product of two known coefficients. -/
theorem IsChartKnown.mul {c' : ℝ} (hu : IsChartKnown c ε o ρ t K u) (hv : IsChartKnown c' ε o ρ t K v)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hε : 0 ≤ ε) :
    IsChartKnown (2 ^ K * (c * c')) ε o ρ t K (ChartJet.mul u v) := by
  have hcont (s : Multiset ChartMixed) (hs : card s ≤ K) : Continuous (ChartJet.mul u v s t) := by
    unfold ChartJet.mul
    refine (chartNorm_multiset_sum_le (S := ∅) ⟨MeasurableSet.empty, ∅, isCompact_empty, le_rfl⟩ 0
      (antidiagonal s) (f := fun p x ↦ u p.1 t x * v p.2 t x) fun p hp ↦ ?_).1
    obtain ⟨h₁, h₂, _⟩ := card_le_of_mem_antidiagonal hp
    exact (hu.cont _ (h₁.trans hs)).mul (hv.cont _ (h₂.trans hs))
  refine ⟨hcont, fun s hs x hx ↦ ?_⟩
  unfold ChartJet.mul
  refine (Multiset.abs_sum_le_sum_abs).trans ?_
  rw [Multiset.map_map]
  have h : ((antidiagonal s).map ((fun x ↦ |x|) ∘ fun p ↦ u p.1 t x * v p.2 t x)).sum ≤
      ((antidiagonal s).map fun _ ↦ c * c' * ε ^ chartRadial s).sum := by
    refine sum_map_le_sum_map _ _ fun p hp ↦ ?_
    obtain ⟨h₁, h₂, _⟩ := card_le_of_mem_antidiagonal hp
    have h₃ := mul_le_mul (hu.bound _ (h₁.trans hs) x hx) (hv.bound _ (h₂.trans hs) x hx)
      (abs_nonneg _) (mul_nonneg hc (pow_nonneg hε _))
    rw [Function.comp_apply, abs_mul]
    refine h₃.trans_eq ?_
    rw [← mem_antidiagonal.mp hp, chartRadial_add, pow_add]
    ring
  refine h.trans ?_
  rw [map_const', sum_replicate, nsmul_eq_mul, card_antidiagonal, Nat.cast_pow, Nat.cast_ofNat]
  have h₂ : (2 : ℝ) ^ card s ≤ 2 ^ K := pow_le_pow_right₀ one_le_two hs
  have h₃ : 0 ≤ c * c' * ε ^ chartRadial s := by positivity
  have h₄ := mul_le_mul_of_nonneg_right h₂ h₃
  linarith only [h₄]

/-- The norm of a differentiated product, with a bound for each splitting. -/
theorem chartNorm_mul_le {s : Multiset ChartMixed} {g : BootPlane → ℝ} (hg : Continuous g)
    (hu : ∀ a, card a ≤ card s → Continuous (u a t)) (hv : ∀ b, card b ≤ card s → Continuous (v b t))
    {X : ℝ} (y : ℝ × ℝ)
    (h : ∀ a b, a + b = s →
      chartNorm (chartDisk o ρ) y (fun x ↦ u a t x * (v b t x * g x)) ≤ X) :
    chartNorm (chartDisk o ρ) y (fun x ↦ ChartJet.mul u v s t x * g x) ≤ 2 ^ card s * X := by
  obtain ⟨_, hle⟩ := chartNorm_multiset_sum_le (isChartSet_chartDisk o ρ) y (antidiagonal s)
    (f := fun p x ↦ u p.1 t x * (v p.2 t x * g x)) fun p hp ↦ by
      obtain ⟨h₁, h₂, _⟩ := card_le_of_mem_antidiagonal hp
      exact (hu _ h₁).mul ((hv _ h₂).mul hg)
  have e : (fun x ↦ ChartJet.mul u v s t x * g x) =
      fun x ↦ ((antidiagonal s).map fun p ↦ u p.1 t x * (v p.2 t x * g x)).sum := by
    funext x
    unfold ChartJet.mul
    rw [← Multiset.sum_map_mul_right]
    simp only [mul_assoc]
  rw [e]
  refine hle.trans ((sum_map_le_sum_map _ (fun _ ↦ X) fun p hp ↦
    h _ _ (mem_antidiagonal.mp hp)).trans_eq ?_)
  rw [map_const', sum_replicate, nsmul_eq_mul, card_antidiagonal, Nat.cast_pow, Nat.cast_ofNat]

end NLW
