module

public import NLW.Acoustic.OuterChartBootField

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reciprocal in the time coefficient

Section 4.4, (4.20): the function `q = w₁ / (R^out (R^out + w₁))` in the coefficient `A` satisfies
the bounds assumed on `w₁`, with a fixed factor. The derivatives of the identity `(R^out)² q + R^out
w₁ q = w₁` are solved for the highest derivative of `q`. In each product at most one factor needs
the full order.
-/

public section

namespace NLW

open MeasureTheory Set Multiset

/-- The jet of `1 + ε u`. -/
@[expose] noncomputable def ChartJet.affine (ε : ℝ) (u : ChartJet) : ChartJet := fun s t x ↦
  (if s = 0 then 1 else 0) + ε * u s t x

variable {o : ℝ × ℝ} {ρ t ε c c₀ : ℝ} {K : ℕ} {u w q : ChartJet} {ω : ℕ → ℝ}

theorem IsChartKnown.affine (hu : IsChartKnown c ε o ρ t K u) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) : IsChartKnown (1 + c) ε o ρ t K (ChartJet.affine ε u) := by
  refine ⟨fun s hs ↦ continuous_const.add (continuous_const.mul (hu.cont s hs)), fun s hs x hx ↦ ?_⟩
  have h₁ : |ε * u s t x| ≤ c * ε ^ chartRadial s := by
    rw [abs_mul, abs_of_nonneg hε]
    exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans (hu.bound s hs x hx)
  have h₂ : |(if s = 0 then (1 : ℝ) else 0)| ≤ ε ^ chartRadial s := by
    split_ifs with h
    · rw [h]
      simp [chartRadial]
    · rw [abs_zero]
      positivity
  unfold ChartJet.affine
  exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])

/-- The weights by radial count which are used for the bootstrap bounds. -/
structure IsChartWeight (c₀ ε : ℝ) (K : ℕ) (ω : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ω i
  known : ∀ i k, i + k ≤ K → ε ^ i * ω k ≤ c₀ * ω (i + k)
  product : ∀ i k, i + k ≤ K → ω i * ω k ≤ c₀ * ω (i + k)

/-- The product of two differentiated unknown fields, one of which is known
to be bounded only at lower orders. -/
private theorem field_product_le (hw : IsChartField t K w) (hq : IsChartField t K q) (hρ : 3 ≤ ρ)
    (hK : 8 ≤ K) (hω : IsChartWeight c₀ ε K ω)
    (hwb : ∀ y s, card s ≤ K → chartSize o ρ t w y s ≤ ω (chartRadial s)) {n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hqb : ∀ y s, card s < n → chartSize o ρ t q y s ≤ R * ω (chartRadial s))
    {a b s : Multiset ChartMixed} (hs : card s ≤ K) (hsn : card s ≤ n) (hab : card a + card b ≤ card s)
    (hr : chartRadial a + chartRadial b ≤ card s) (hb : card b < n) (y : ℝ × ℝ) :
    chartNorm (chartDisk o ρ) y (fun x ↦ w a t x * q b t x) ≤
      chartMul * chartSpareCount * (R * (c₀ * ω (chartRadial a + chartRadial b))) := by
  have hC := chartMul_nonneg
  have h1 := one_le_chartSpareCount
  have hprod : ω (chartRadial a) * (R * ω (chartRadial b)) ≤
      R * (c₀ * ω (chartRadial a + chartRadial b)) := by
    have h := mul_le_mul_of_nonneg_left (hω.product _ _ (hr.trans hs)) hR
    linarith only [h]
  have h₀ : 0 ≤ ω (chartRadial a) * (R * ω (chartRadial b)) :=
    mul_nonneg (hω.nonneg _) (mul_nonneg hR (hω.nonneg _))
  rcases le_or_gt (card a + 4) K with h | h
  · have h₂ := (hw.size_mul_le h hρ (hω.nonneg (chartRadial a)) (fun y a' h₁ h₂ ↦
      h₁ ▸ hwb y a' (h₂.trans h)) (hq.cont (by omega)) y).trans
        (mul_le_mul_of_nonneg_left (hqb y b hb) (mul_nonneg hC (hω.nonneg _)))
    have h₃ := mul_le_mul_of_nonneg_left (hprod.trans (le_mul_of_one_le_left (h₀.trans hprod) h1)) hC
    linarith only [h₂, h₃]
  · have h₂ := hq.size_mul_le_spare (b := b) (by omega) hρ (hω.nonneg (chartRadial a))
      (hw.cont (by omega : card a ≤ K)) (fun y ↦ hwb y a (by omega)) y
    have h₃ : ∑ σ ∈ chartSpare, chartSize o ρ t q y (σ + b) ≤
        chartSpareCount * (R * ω (chartRadial b)) := by
      refine (Finset.sum_le_sum fun σ hσ ↦ ?_).trans_eq (b := ∑ _σ ∈ chartSpare,
        R * ω (chartRadial b)) (by rw [Finset.sum_const, nsmul_eq_mul, chartSpareCount])
      obtain ⟨e₁, e₂⟩ := spare_add hσ b
      have := hqb y (σ + b) (by omega)
      rwa [e₁] at this
    refine h₂.trans ((mul_le_mul_of_nonneg_left h₃ (mul_nonneg hC (hω.nonneg _))).trans ?_)
    have h₄ := mul_le_mul_of_nonneg_left hprod (mul_nonneg hC (zero_le_one.trans h1))
    linarith only [h₄]

/-- One step in the number of derivatives of the reciprocal. -/
private theorem reciprocal_step (hc : 0 ≤ c) (hc₀ : 1 ≤ c₀) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεc : ε * c ≤ 1 / 4) (hρ : 3 ≤ ρ) (hK : 8 ≤ K) (hu : IsChartKnown c ε o ρ t K u)
    (hw : IsChartField t K w) (hq : IsChartField t K q) (hω : IsChartWeight c₀ ε K ω)
    (hrel : ∀ s : Multiset ChartMixed, card s ≤ K → ∀ x ∈ chartDisk o ρ,
      ChartJet.mul (ChartJet.mul (ChartJet.affine ε u) (ChartJet.affine ε u)) q s t x +
        ChartJet.mul (ChartJet.mul (ChartJet.affine ε u) w) q s t x = w s t x)
    (hw₀ : ∀ x ∈ chartDisk o ρ, |w 0 t x| ≤ 1 / 4)
    (hwb : ∀ y s, card s ≤ K → chartSize o ρ t w y s ≤ ω (chartRadial s)) {n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hqb : ∀ y s, card s < n → chartSize o ρ t q y s ≤ R * ω (chartRadial s))
    (y : ℝ × ℝ) {s : Multiset ChartMixed} (hs : card s ≤ K) (hsn : card s ≤ n) :
    chartSize o ρ t q y s ≤ 4 * (1 + 2 ^ K * (2 ^ K * ((1 + c) * (1 + c)) * c₀ * R) +
      2 ^ K * (2 ^ K * ((1 + c) * c₀ * (chartMul * chartSpareCount * c₀ * R)))) *
        ω (chartRadial s) := by
  let U := ChartJet.affine ε u
  let S := chartDisk o ρ
  have hS : IsChartSet S := isChartSet_chartDisk o ρ
  have hU : IsChartKnown (1 + c) ε o ρ t K U := hu.affine hε hε1
  have h1c : 0 ≤ 1 + c := by linarith only [hc]
  have hUU : IsChartKnown (2 ^ K * ((1 + c) * (1 + c))) ε o ρ t K (ChartJet.mul U U) :=
    hU.mul hU h1c h1c hε
  have hUUc : 0 ≤ 2 ^ K * ((1 + c) * (1 + c)) := by positivity
  have hC : 0 ≤ chartMul * chartSpareCount :=
    mul_nonneg chartMul_nonneg (zero_le_one.trans one_le_chartSpareCount)
  have hωs := hω.nonneg (chartRadial s)
  have hc₀' : 0 ≤ c₀ := zero_le_one.trans hc₀
  have hqc {b : Multiset ChartMixed} (hb : card b ≤ K) := hq.cont hb
  have hpow : (2 : ℝ) ^ card s ≤ 2 ^ K := pow_le_pow_right₀ one_le_two hs
  -- The terms with the known coefficient.
  obtain ⟨c₁, h₁⟩ := ChartJet.chartNorm_part_le (P := fun a ↦ ¬a = 0) hS y
    (u := ChartJet.mul U U) (v := q) (s := s) (t := t)
    (X := 2 ^ K * ((1 + c) * (1 + c)) * c₀ * R * ω (chartRadial s)) (by positivity)
    (fun a ha ↦ hUU.cont a (ha.trans hs)) (fun b hb ↦ hqc (hb.trans hs)) fun a b hab ha ↦ by
      have hcard := congrArg card hab
      have hrad := congrArg chartRadial hab
      rw [card_add] at hcard
      rw [chartRadial_add] at hrad
      have ha' : 0 < card a := card_pos.mpr ha
      have hr := chartRadial_add_spatial s
      have k₁ := (hUU.size_mul_le hUUc hε (by omega : card a ≤ K) (hqc (by omega : card b ≤ K))
        y).trans (mul_le_mul_of_nonneg_left (hqb y b (by omega)) (by positivity))
      have k₂ := mul_le_mul_of_nonneg_left (hω.known (chartRadial a) (chartRadial b) (by omega))
        (mul_nonneg hUUc hR)
      rw [hrad] at k₂
      linarith only [k₁, k₂]
  -- The terms with the unknown velocity.
  have hVc (a : Multiset ChartMixed) (ha : card a ≤ K) : Continuous (ChartJet.mul U w a t) := by
    unfold ChartJet.mul
    refine (chartNorm_multiset_sum_le hS 0 (antidiagonal a)
      (f := fun p x ↦ U p.1 t x * w p.2 t x) fun p hp ↦ ?_).1
    obtain ⟨h₁, h₂, _⟩ := card_le_of_mem_antidiagonal hp
    exact (hU.cont _ (h₁.trans ha)).mul (hw.cont (h₂.trans ha))
  obtain ⟨c₂, h₂⟩ := ChartJet.chartNorm_part_le (P := fun a ↦ ¬a = 0) hS y
    (u := ChartJet.mul U w) (v := q) (s := s) (t := t)
    (X := 2 ^ K * ((1 + c) * c₀ * (chartMul * chartSpareCount * c₀ * R)) * ω (chartRadial s))
    (by positivity) (fun a ha ↦ hVc a (ha.trans hs)) (fun b hb ↦ hqc (hb.trans hs))
    fun a b hab ha ↦ by
      have hcard := congrArg card hab
      have hrad := congrArg chartRadial hab
      rw [card_add] at hcard
      rw [chartRadial_add] at hrad
      have ha' : 0 < card a := card_pos.mpr ha
      have hr := chartRadial_add_spatial s
      have k := chartNorm_mul_le (o := o) (ρ := ρ) (u := U) (v := w) (s := a) (t := t)
        (hqc (by omega : card b ≤ K)) (fun a' h ↦ hU.cont a' (by omega))
        (fun b' h ↦ hw.cont (by omega)) y
        (X := (1 + c) * c₀ * (chartMul * chartSpareCount * c₀ * R) * ω (chartRadial s))
        fun a₁ a₂ h₁₂ ↦ by
          have hcard' := congrArg card h₁₂
          have hrad' := congrArg chartRadial h₁₂
          rw [card_add] at hcard'
          rw [chartRadial_add] at hrad'
          have k₁ := (hU.size_mul_le (g := fun x ↦ w a₂ t x * q b t x) h1c hε
            (by omega : card a₁ ≤ K)
            ((hw.cont (by omega : card a₂ ≤ K)).mul (hqc (by omega : card b ≤ K))) y).trans
              (mul_le_mul_of_nonneg_left (field_product_le hw hq hρ hK hω hwb hR hqb hs hsn
                (by omega : card a₂ + card b ≤ card s) (by omega) (by omega) y)
                (mul_nonneg h1c (pow_nonneg hε _)))
          have k₂ := mul_le_mul_of_nonneg_left (hω.known (chartRadial a₁)
            (chartRadial a₂ + chartRadial b) (by omega))
              (by positivity : 0 ≤ (1 + c) * (chartMul * chartSpareCount * c₀ * R))
          rw [show chartRadial a₁ + (chartRadial a₂ + chartRadial b) = chartRadial s by omega] at k₂
          linarith only [k₁, k₂]
      refine k.trans ?_
      have hp : (2 : ℝ) ^ card a ≤ 2 ^ K := pow_le_pow_right₀ one_le_two (by omega)
      have k₀ : 0 ≤ (1 + c) * c₀ * (chartMul * chartSpareCount * c₀ * R) * ω (chartRadial s) := by
        positivity
      linarith only [mul_le_mul_of_nonneg_right hp k₀]
  -- Solve the identity for the derivative of `q`.
  have hpt : ∀ x ∈ S, |q s t x| ≤ 4 * |w s t x + ((-1) *
      ChartJet.part (fun a ↦ ¬a = 0) (ChartJet.mul U U) q s t x + (-1) *
        ChartJet.part (fun a ↦ ¬a = 0) (ChartJet.mul U w) q s t x)| := by
    intro x hx
    have e := hrel s hs x hx
    rw [ChartJet.mul_eq_part_add (fun a ↦ a = 0) (ChartJet.mul U U),
      ChartJet.mul_eq_part_add (fun a ↦ a = 0) (ChartJet.mul U w), ChartJet.part_zero,
      ChartJet.part_zero, ChartJet.mul_nil, ChartJet.mul_nil] at e
    have hU₀ : |U 0 t x - 1| ≤ 1 / 4 := by
      have h := hu.bound 0 (by simp) x hx
      simp only [U, ChartJet.affine, ite_true]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hε]
      have h' : |u 0 t x| ≤ c := h.trans_eq (by simp [chartRadial])
      exact (mul_le_mul_of_nonneg_left h' hε).trans hεc
    have hV : 1 / 4 ≤ U 0 t x * U 0 t x + U 0 t x * w 0 t x := by
      have k₁ := abs_le.mp hU₀
      have k₂ := abs_le.mp (hw₀ x hx)
      nlinarith only [k₁.1, k₁.2, k₂.1, k₂.2]
    have e' : (U 0 t x * U 0 t x + U 0 t x * w 0 t x) * q s t x = w s t x + ((-1) *
        ChartJet.part (fun a ↦ ¬a = 0) (ChartJet.mul U U) q s t x + (-1) *
          ChartJet.part (fun a ↦ ¬a = 0) (ChartJet.mul U w) q s t x) := by
      linarith only [e]
    rw [← e', abs_mul, abs_of_pos (show 0 < U 0 t x * U 0 t x + U 0 t x * w 0 t x by
      linarith only [hV])]
    have := mul_le_mul_of_nonneg_right hV (abs_nonneg (q s t x))
    linarith only [this]
  have hwc := hw.cont hs
  have c₁' : Continuous fun x ↦ (-1) * ChartJet.part (fun a ↦ ¬a = 0) (ChartJet.mul U U) q s t x :=
    continuous_const.mul c₁
  have c₂' : Continuous fun x ↦ (-1) * ChartJet.part (fun a ↦ ¬a = 0) (ChartJet.mul U w) q s t x :=
    continuous_const.mul c₂
  have hneg (f : BootPlane → ℝ) : chartNorm S y (fun x ↦ (-1) * f x) = chartNorm S y f := by
    simp only [chartNorm, neg_one_mul, neg_sq]
  have h₃ := (chartNorm_le_mul hS y (hqc hs) (hwc.add (c₁'.add c₂')) (by norm_num) hpt).trans
    (mul_le_mul_of_nonneg_left ((chartNorm_add_le hS y hwc (c₁'.add c₂')).trans (add_le_add_right
      (chartNorm_add_le hS y c₁' c₂') _)) (by norm_num))
  rw [hneg, hneg] at h₃
  have h₄ := hwb y s hs
  have k₁ := h₁.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  have k₂ := h₂.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  change chartNorm S y (q s t) ≤ _
  change chartNorm S y (w s t) ≤ _ at h₄
  linarith only [h₃, h₄, k₁, k₂]

/-- Section 4.4, (4.20) with (4.26): the reciprocal term of the time coefficient satisfies the
weighted bounds of the velocity difference. The factor depends only on the order and on the
constants of the known coefficient and of the weights. -/
theorem exists_reciprocal_bound (K : ℕ) (hK : 8 ≤ K) {c c₀ : ℝ} (hc : 0 ≤ c) (hc₀ : 1 ≤ c₀) :
    ∃ Q ≥ (1 : ℝ), ∀ {ε ρ t : ℝ} {o : ℝ × ℝ} {u w q : ChartJet} {ω : ℕ → ℝ}, 0 ≤ ε → ε ≤ 1 →
      ε * c ≤ 1 / 4 → 3 ≤ ρ → IsChartKnown c ε o ρ t K u → IsChartField t K w →
      IsChartField t K q → IsChartWeight c₀ ε K ω →
      (∀ s : Multiset ChartMixed, card s ≤ K → ∀ x ∈ chartDisk o ρ,
        ChartJet.mul (ChartJet.mul (ChartJet.affine ε u) (ChartJet.affine ε u)) q s t x +
          ChartJet.mul (ChartJet.mul (ChartJet.affine ε u) w) q s t x = w s t x) →
      (∀ x ∈ chartDisk o ρ, |w 0 t x| ≤ 1 / 4) →
      (∀ y s, card s ≤ K → chartSize o ρ t w y s ≤ ω (chartRadial s)) →
      ∀ y s, card s ≤ K → chartSize o ρ t q y s ≤ Q * ω (chartRadial s) := by
  let F (R : ℝ) : ℝ := 4 * (1 + 2 ^ K * (2 ^ K * ((1 + c) * (1 + c)) * c₀ * R) +
      2 ^ K * (2 ^ K * ((1 + c) * c₀ * (chartMul * chartSpareCount * c₀ * R))))
  have hC : 0 ≤ chartMul * chartSpareCount :=
    mul_nonneg chartMul_nonneg (zero_le_one.trans one_le_chartSpareCount)
  have hc₀' : 0 ≤ c₀ := zero_le_one.trans hc₀
  have hF {R : ℝ} (hR : 0 ≤ R) : 1 ≤ F R := by
    have h : 0 ≤ 2 ^ K * (2 ^ K * ((1 + c) * (1 + c)) * c₀ * R) +
      2 ^ K * (2 ^ K * ((1 + c) * c₀ * (chartMul * chartSpareCount * c₀ * R))) := by positivity
    dsimp only [F]
    linarith only [h]
  let R (n : ℕ) : ℝ := F^[n] 0
  have hR (n : ℕ) : 0 ≤ R n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      dsimp only [R]
      rw [Function.iterate_succ_apply']
      exact zero_le_one.trans (hF ih)
  refine ⟨R (K + 1), ?_, ?_⟩
  · dsimp only [R]
    rw [Function.iterate_succ_apply']
    exact hF (hR K)
  intro ε ρ t o u w q ω hε hε1 hεc hρ hu hw hq hω hrel hw₀ hwb
  have key (n : ℕ) : n ≤ K + 1 → ∀ y s, card s < n →
      chartSize o ρ t q y s ≤ R n * ω (chartRadial s) := by
    induction n with
    | zero => exact fun _ _ s hs ↦ absurd hs (Nat.not_lt_zero _)
    | succ n ih =>
      intro hn y s hs
      have h := reciprocal_step hc hc₀ hε hε1 hεc hρ hK hu hw hq hω hrel hw₀ hwb (hR n)
        (ih (by omega)) y (s := s) (by omega) (by omega)
      dsimp only [R]
      rw [Function.iterate_succ_apply']
      exact h
  exact fun y s hs ↦ key (K + 1) le_rfl y s (by omega)

end NLW
