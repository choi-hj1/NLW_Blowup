module

public import NLW.Acoustic.OuterChartBootWordHigh

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The induction without radial derivatives

Section 4.4, (4.32): under the bounds (4.26) the velocity and gradient without radial derivatives
lose only one logarithm for each spatial derivative. The quadratic products cost `R₀^(1/4) / √R₀ ≤
1`.
-/

public section

namespace NLW

open MeasureTheory Set Multiset
open scoped Topology

namespace ChartSystem

/-- The logarithm of the layer parameter. -/
@[expose] noncomputable def layerLog (R₀ : ℝ) : ℝ := 1 + Real.log R₀

theorem one_le_layerLog {R₀ : ℝ} (h : 1 ≤ R₀) : 1 ≤ layerLog R₀ :=
  le_add_of_nonneg_right (Real.log_nonneg h)

/-- The number of words with at most `j` letters. -/
@[expose] noncomputable def wordCount (j : ℕ) : ℝ := ((chartWords j).card : ℝ)

theorem wordCount_nonneg (j : ℕ) : 0 ≤ wordCount j := Nat.cast_nonneg _

/-- A sum over some of the words from a common bound. -/
theorem sum_filter_words_le {j : ℕ} {P : Multiset ChartMixed → Prop} [DecidablePred P]
    {f : Multiset ChartMixed → ℝ} {X : ℝ} (hX : 0 ≤ X) (h : ∀ z, card z ≤ j → P z → f z ≤ X) :
    ∑ z ∈ (chartWords j).filter P, f z ≤ wordCount j * X := by
  refine (Finset.sum_le_sum fun z hz ↦ h z (mem_chartWords.mp (Finset.mem_filter.mp hz).1)
    (Finset.mem_filter.mp hz).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hX

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j l : ℕ}

theorem IsBootSolution.lift_le (hS : S.IsBootSolution ε c κ C R₀ r s o k j) {c' : ℝ}
    (hε : ε ≤ 1) (hc : c ≤ c') (hc' : 1 ≤ c') (i : BootLetter) (v : Fin 2) :
    |bootLift ε k i v| ≤ c' := by
  rcases i with i | i
  · exact (hS.lift i v).trans hc
  · change |if i = v then ε else 0| ≤ c'
    split_ifs
    · rw [abs_of_pos hS.pos]
      exact hε.trans hc'
    · rw [abs_zero]
      exact zero_le_one.trans hc'

/-- The bounds of the undifferentiated radial order for words with fewer than
`l` spatial letters. -/
@[expose] def IsLowBound (S : ChartSystem) (ε C R₀ r : ℝ) (o : ℝ × ℝ) (j l : ℕ) (A t : ℝ) : Prop :=
  ∀ y z, card z ≤ j → chartRadial z = 0 → chartSpatial z < l →
    chartSize o (chartRadius C ε R₀ r t) t S.w y z ≤
        ε ^ 2 * (A * layerLog R₀ * outgoingBootstrapLog ε R₀ t ^ l) ∧
      ∀ v, chartSize o (chartRadius C ε R₀ r t) t (S.p v) y z ≤
        √t * (ε ^ 2 * (A * layerLog R₀ * outgoingBootstrapLog ε R₀ t ^ l))

/-- The budget without radial derivatives. -/
theorem low_budget_le {c' A : ℝ} {y : ℝ × ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R₀) (hεt : ε ^ 2 * R₀ ≤ t)
    (hr : IsRange ε c' (outgoingBootstrapCap j ε R₀ t) (outgoingBootstrapCap j ε R₀ t)
      (chartRadius C ε R₀ r t) t j)
    (hboot : S.IsBootBound ε C R₀ r o j t) (hlow : S.IsLowBound ε C R₀ r o j l A t) :
    S.budget ε (outgoingBootstrapCap j ε R₀ t) (outgoingBootstrapCap j ε R₀ t) o
        (chartRadius C ε R₀ r t) t j 0 l y ≤
      ε ^ 2 * (1 + 5 * wordCount j * A * layerLog R₀ * outgoingBootstrapLog ε R₀ t ^ l +
        (wordCount j + 1) * (ε * outgoingBootstrapCap j ε R₀ t ^ 2 / √t)) := by
  set μ := outgoingBootstrapCap j ε R₀ t
  set ρ := chartRadius C ε R₀ r t
  have hε := hr.pos
  have ht := hr.time_pos
  have hst := Real.sqrt_pos.mpr ht
  have hst2 : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hr.time_le]⟩
  have hμ := hr.bound
  have hL := one_le_outgoingLog hε (zero_lt_one.trans_le hR) hεt
  have hΛ := one_le_layerLog hR
  set B := A * layerLog R₀ * outgoingBootstrapLog ε R₀ t ^ l
  have hB : 0 ≤ B := by positivity
  have hN := wordCount_nonneg j
  have h₁ : ∑ z ∈ lowerWords j 0 l, S.bothSize o ρ t y z ≤ wordCount j * (5 * (ε ^ 2 * B)) := by
    refine sum_filter_words_le (by positivity) fun z hz h ↦ ?_
    obtain ⟨k₁, k₂⟩ := hlow y z hz h.1 h.2
    have k₃ : ∑ v, chartSize o ρ t (S.p v) y z ≤ 2 * (√t * (ε ^ 2 * B)) :=
      (Finset.sum_le_sum fun v _ ↦ k₂ v).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        dsimp only [B])
    have k₄ := mul_le_mul_of_nonneg_right hst2 (by positivity : 0 ≤ ε ^ 2 * B)
    unfold bothSize
    linarith only [k₁, k₃, k₄]
  have h₂ : ∑ z ∈ innerWords j 0, S.bothSize o ρ t y z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ absurd (Finset.mem_filter.mp hz).2 (Nat.not_lt_zero _)
  have h₃ : ∑ z ∈ lowerWords j (0 + 1) l, chartSize o ρ t S.w y z ≤
      wordCount j * (ε ^ 3 * μ / √t) := by
    refine sum_filter_words_le (by positivity) fun z hz h ↦ ?_
    refine (hboot y z hz).1.trans_eq ?_
    rw [h.1]
    exact ite_eq_right one_ne_zero
  have h₄ : ∑ z ∈ radialWords j 0, chartSize o ρ t S.w y z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      have := (Finset.mem_filter.mp hz).2
      omega
  have h₅ : μ ^ 2 * ε ^ 4 / t ≤ ε ^ 2 * (ε * μ ^ 2 / √t) := by
    have e : ε ^ 2 * (ε * μ ^ 2 / √t) = μ ^ 2 * ε ^ 3 * √t / t := by
      rw [← mul_div_assoc, div_eq_div_iff hst.ne' ht.ne']
      linear_combination (-(μ ^ 2 * ε ^ 3)) * Real.mul_self_sqrt ht.le
    rw [e]
    refine div_le_div_of_nonneg_right ?_ ht.le
    have := mul_le_mul_of_nonneg_left hr.layer (by positivity : 0 ≤ μ ^ 2 * ε ^ 3)
    linarith only [this]
  have h₆ := mul_le_mul_of_nonneg_left h₃ hμ
  have e₆ : μ * (wordCount j * (ε ^ 3 * μ / √t)) = ε ^ 2 * (wordCount j * (ε * μ ^ 2 / √t)) := by
    ring
  rw [e₆] at h₆
  have e₇ : ε ^ 2 * (1 + 5 * wordCount j * A * layerLog R₀ * outgoingBootstrapLog ε R₀ t ^ l +
      (wordCount j + 1) * (ε * μ ^ 2 / √t)) = ε ^ 2 + wordCount j * (5 * (ε ^ 2 * B)) +
        ε ^ 2 * (wordCount j * (ε * μ ^ 2 / √t)) + ε ^ 2 * (ε * μ ^ 2 / √t) := by
    dsimp only [B]
    ring
  rw [e₇]
  unfold budget
  rw [h₂, h₄, mul_zero, chartKnownSize, ite_eq_left rfl]
  linarith only [h₁, h₅, h₆]

/-- One step of the induction in the spatial order. -/
private theorem low_step (j l : ℕ) (hj : 8 ≤ j) (hl : l ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) {c₀ A : ℝ} (hc₀ : 0 ≤ c₀) (hA : 1 ≤ A) :
    ∃ A' ≥ A, ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ → S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) →
      S.IsInitialBound ε C R₀ r o 0 l (√(ε ^ 2 * R₀) * (ε ^ 2 * (c₀ * layerLog R₀))) →
      (∀ t ∈ Ioc (ε ^ 2 * R₀) s, S.IsLowBound ε C R₀ r o j l A t) →
      S.IsLowBound ε C R₀ r o j (l + 1) A' s := by
  obtain ⟨Q, hQ, Rmin, hRmin, ε₁, hε₁, h⟩ := exists_low_word_estimate j l hj hl hc hC hCκ
  obtain ⟨c', hcc', ε₂, hε₂, hε₂1, hframe⟩ := exists_isFrame j hj hc
  have hc'1 : 1 ≤ c' := hc.trans hcc'
  set N := wordCount j
  have hN : 0 ≤ N := wordCount_nonneg j
  set K := sourceConstant c' j
  have hK : 0 ≤ K := sourceConstant_nonneg (zero_le_one.trans hc'1) j
  set q := outgoingCapConstant j
  let A' := A + Q * (c₀ + K * (1 + 5 * N * A + (N + 1) * (4 * q ^ 2)))
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hAA' : A ≤ A' := le_add_of_nonneg_right (by positivity)
  refine ⟨A', hAA', Rmin, hRmin, min ε₁ ε₂, by positivity, ?_⟩
  intro ε R₀ r s S o k hε hR hS hboot hinit hlow y z hz hz₀ hzl
  have hεp := hS.pos
  have hR1 := hS.layer
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR1
  have hs₀ := hS.initial_pos
  have hε1 : ε ≤ 1 := (hε.trans (min_le_right _ _)).trans hε₂1
  have hL := one_le_outgoingLog hεp hRp hS.start.le
  have hΛ := one_le_layerLog hR1
  set L := outgoingBootstrapLog ε R₀ s
  set Λ := layerLog R₀
  have hpow : 1 ≤ L ^ (l + 1) := one_le_pow₀ hL
  have hΛL : 1 ≤ Λ * L ^ (l + 1) := one_le_mul_of_one_le_of_one_le hΛ hpow
  rcases Nat.lt_succ_iff_lt_or_eq.mp hzl with hlt | heq
  · -- The words covered by the previous step.
    obtain ⟨k₁, k₂⟩ := hlow s ⟨hS.start, le_rfl⟩ y z hz hz₀ hlt
    have hle : ε ^ 2 * (A * Λ * L ^ l) ≤ ε ^ 2 * (A' * Λ * L ^ (l + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hAA' (zero_le_one.trans hΛ))
        (pow_le_pow_right₀ hL (Nat.le_succ l)) (by positivity)
        (mul_nonneg (hA₀.trans hAA') (zero_le_one.trans hΛ))
    exact ⟨k₁.trans hle, fun v ↦ (k₂ v).trans (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _))⟩
  · -- The energy estimate at the new order.
    let b (t : ℝ) : ℝ := K * (ε ^ 2 * (1 + 5 * N * A * Λ * outgoingBootstrapLog ε R₀ t ^ l +
      (N + 1) * (ε * outgoingBootstrapCap j ε R₀ t ^ 2 / √t)))
    obtain ⟨i₀, j₀⟩ := integral_outgoingLog_pow_div_le 0 hεp hRp hS.start.le
    obtain ⟨i₁, j₁⟩ := integral_outgoingLog_pow_div_le l hεp hRp hS.start.le
    obtain ⟨i₂, j₂⟩ := integral_outgoingCap_sq_le j hεp hR1 hS.start.le
    have hsplit : (fun t ↦ b t / t) = fun t ↦ K * ε ^ 2 * (outgoingBootstrapLog ε R₀ t ^ 0 / t) +
        (K * ε ^ 2 * (5 * N * A * Λ) * (outgoingBootstrapLog ε R₀ t ^ l / t) +
          K * ε ^ 2 * (N + 1) * (ε * outgoingBootstrapCap j ε R₀ t ^ 2 / (t * √t))) := by
      funext t
      dsimp only [b]
      rw [show ε * outgoingBootstrapCap j ε R₀ t ^ 2 / (t * √t) =
        ε * outgoingBootstrapCap j ε R₀ t ^ 2 / √t / t by rw [div_div, mul_comm t]]
      ring
    have hbi : IntervalIntegrable (fun t ↦ b t / t) volume (ε ^ 2 * R₀) s := by
      rw [hsplit]
      exact (i₀.const_mul _).add ((i₁.const_mul _).add (i₂.const_mul _))
    have hint : (∫ t in (ε ^ 2 * R₀)..s, b t / t) ≤
        ε ^ 2 * (K * (1 + 5 * N * A + (N + 1) * (4 * q ^ 2)) * (Λ * L ^ (l + 1))) := by
      rw [hsplit, intervalIntegral.integral_add (i₀.const_mul _)
        ((i₁.const_mul _).add (i₂.const_mul _)), intervalIntegral.integral_add (i₁.const_mul _)
          (i₂.const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hL1 : L ^ (0 + 1) ≤ Λ * L ^ (l + 1) :=
        (pow_le_pow_right₀ hL (by omega)).trans (le_mul_of_one_le_left (by positivity) hΛ)
      have a₀ := mul_le_mul_of_nonneg_left (j₀.trans hL1) (by positivity : 0 ≤ K * ε ^ 2)
      have a₁ := mul_le_mul_of_nonneg_left j₁ (by positivity : 0 ≤ K * ε ^ 2 * (5 * N * A * Λ))
      have a₂ := mul_le_mul_of_nonneg_left (j₂.trans (le_mul_of_one_le_right (by positivity) hΛL))
        (by positivity : 0 ≤ K * ε ^ 2 * (N + 1))
      linarith only [a₀, a₁, a₂]
    have hsrc : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ z, chartRadial z = 0 → chartSpatial z = l →
        chartNorm (bootSlabDisk C ε R₀ r o t) y (S.velocityRest ε (bootLift ε k) z t) ≤ b t ∧
          ∀ v, chartNorm (bootSlabDisk C ε R₀ r o t) y
            (S.gradientRest (bootLift ε k) v z t) ≤ b t := by
      intro t ht z' h₁ h₂
      have hz' : card z' ≤ j := by
        have := chartRadial_add_spatial z'
        omega
      have hbt := hboot t ht
      obtain ⟨_, _, hfr⟩ := hframe (hε.trans (min_le_right _ _)) hS t ht hbt
      have hcap1 : 1 ≤ outgoingBootstrapCap j ε R₀ t :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR1 (by norm_num))
          (one_le_pow₀ (one_le_outgoingLog hεp hRp ht.1.le))
      obtain ⟨hr, hF⟩ := hfr hcap1 le_rfl fun y z hz h ↦ (hbt y z hz).1.trans_eq (by
        rw [h]; exact ite_eq_left rfl)
      have hbud := mul_le_mul_of_nonneg_left (low_budget_le (y := y) hA₀ hR1 ht.1.le hr hbt
        (hlow t ⟨ht.1, ht.2.le⟩)) hK
      have hη := hS.lift_le hε1 hcc' hc'1
      rw [bootSlabDisk_eq]
      exact ⟨(velocityRest_le hr hF hη hz' h₁ h₂ y).2.trans hbud,
        fun v ↦ (gradientRest_le hr hF hη hz' h₁ h₂ v y).2.trans hbud⟩
    obtain ⟨u₁, u₂⟩ := h (hε.trans (min_le_left _ _)) hR hS hboot (by positivity) hinit y hbi hsrc
      z hz₀ heq
    have hss₀ := Real.sqrt_pos.mpr hs₀
    rw [mul_div_cancel_left₀ _ hss₀.ne'] at u₁ u₂
    have hfin : Q * (ε ^ 2 * (c₀ * Λ) + ∫ t in (ε ^ 2 * R₀)..s, b t / t) ≤
        ε ^ 2 * (A' * Λ * L ^ (l + 1)) := by
      have a₁ : ε ^ 2 * (c₀ * Λ) ≤ ε ^ 2 * (c₀ * (Λ * L ^ (l + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (zero_le_one.trans hΛ) hpow) hc₀) (sq_nonneg ε)
      have a₂ := mul_le_mul_of_nonneg_left (add_le_add a₁ hint) hQ
      have a₃ : 0 ≤ ε ^ 2 * (A * (Λ * L ^ (l + 1))) := by positivity
      refine a₂.trans ?_
      dsimp only [A']
      linarith only [a₃]
    rw [chartSize_eq_slab]
    simp only [chartSize_eq_slab]
    exact ⟨u₁.trans hfin, fun v ↦ (u₂ v).trans
      (mul_le_mul_of_nonneg_left hfin (Real.sqrt_nonneg _))⟩

/-- Section 4.4, (4.32): for a solution on the slab (`IsBootSolution`) with the bounds (4.26) on the
open interval (`IsBootBound`) and the initial trace bounds `IsInitialBound` for all spatial orders
`l ≤ j`, at `s₀ = ε² R₀`, the fields without radial derivatives satisfy, for `s₀ < t ≤ s`, `‖∂^l w₁‖
≤ A ε² (1 + log R₀) L_s^(j + 1)` and the corresponding bound with `√s` for `p₁`, for all words with
at most `j` letters. The constant `A` does not depend on `R₀` or `ε`. -/
theorem exists_low_bound (j : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∃ A ≥ (1 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ → S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) →
      (∀ l ≤ j, S.IsInitialBound ε C R₀ r o 0 l
        (√(ε ^ 2 * R₀) * (ε ^ 2 * (c₀ * layerLog R₀)))) →
      ∀ t ∈ Ioc (ε ^ 2 * R₀) s, S.IsLowBound ε C R₀ r o j (j + 1) A t := by
  have main (l : ℕ) : l ≤ j + 1 → ∃ A ≥ (1 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ),
      ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ →
      S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) →
      (∀ l ≤ j, S.IsInitialBound ε C R₀ r o 0 l
        (√(ε ^ 2 * R₀) * (ε ^ 2 * (c₀ * layerLog R₀)))) →
      ∀ t ∈ Ioc (ε ^ 2 * R₀) s, S.IsLowBound ε C R₀ r o j l A t := by
    induction l with
    | zero =>
      exact fun _ ↦ ⟨1, le_rfl, 1, le_rfl, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ h ↦
        absurd h (Nat.not_lt_zero _)⟩
    | succ l ih =>
      intro hl
      obtain ⟨A, hA, R₁, hR₁, ε₁, hε₁, h₁⟩ := ih (by omega)
      obtain ⟨A', hA', R₂, hR₂, ε₂, hε₂, h₂⟩ := low_step j l hj (by omega) hc hC hCκ hc₀ hA
      refine ⟨A', hA.trans hA', max R₁ R₂, le_max_of_le_left hR₁, min ε₁ ε₂, by positivity, ?_⟩
      intro ε R₀ r s S o k hε hR hS hboot hinit t ht
      have hS' := hS.restrict ht.1 ht.2
      have hboot' : ∀ τ ∈ Ioo (ε ^ 2 * R₀) t, S.IsBootBound ε C R₀ r o j τ :=
        fun τ hτ ↦ hboot τ ⟨hτ.1, hτ.2.trans_le ht.2⟩
      exact h₂ (hε.trans (min_le_right _ _)) ((le_max_right _ _).trans hR) hS' hboot'
        (hinit l (by omega)) (h₁ (hε.trans (min_le_left _ _)) ((le_max_left _ _).trans hR) hS'
          hboot' hinit)
  exact main (j + 1) le_rfl

end ChartSystem

end NLW
