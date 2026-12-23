module

public import NLW.Radial.JoinedLinearOrderCompare
public import NLW.Radial.JoinedLinearOrderEstimate
public import NLW.Radial.JoinedLinearOrderSmallBound

import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The a priori estimate at all orders from the basic estimate

Proposition 5.3, (5.12), on the smooth joined fields. For a small operator with coefficients at most
`ε ^ B` in the uniformly local norms of order `m`, the basic estimate (5.40) for the regularized
joined operator gives `𝒳_j ≤ ε ^ (-c) 𝒴_j` for `j = 0` and for `10 ≤ j ≤ m`, for some exponents `B`
and `c`, all small `ε`, `|τ| ≤ 1 / 100` and a periodic large coefficient with
`JoinedLargeCoefficient m C₁`. The energy in the basic estimate is `orderEnergy 49`. The statement
is an implication: the basic estimate is a hypothesis, and it is not proved here.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Orders

/-- The bounds of the large coefficient through a lower order. -/
private theorem largeCoefficient_order {m j : ℕ} (hj : j ≤ m) {C ε S : ℝ} {M : Measure Outer}
    {P₁ : Smooth} (h : JoinedLargeCoefficient m C ε S M P₁) : JoinedLargeCoefficient j C ε S M P₁ :=
  ⟨h.support, fun a i hi => h.bound a i (by omega)⟩

/-- Smallness through a lower order. -/
private theorem small_order {m j : ℕ} (hj : j ≤ m) {q : JoinedParams} {η : ℝ} {E : JoinedSmallOperator}
    (h : E.Small q m η) : E.Small q j η where
  outer_symm := h.outer_symm
  ball_symm := h.ball_symm
  outer_periodic := h.outer_periodic
  ball_periodic := h.ball_periodic
  support := h.support
  transition := h.transition
  outer_bound := by
    have key {e : Smooth} (he : SmallLocalBound q.S m η e) : SmallLocalBound q.S j η e :=
      fun i b hb => he i b (hb.trans hj)
    exact ⟨fun k n => key (h.outer_bound.1 k n), fun k => key (h.outer_bound.2.1 k),
      key h.outer_bound.2.2⟩
  ball_bound := by
    have key {e : Ball} (he : JoinedLinearBallLocalBound m η e) : JoinedLinearBallLocalBound j η e :=
      fun c => (lintegral_mono fun z => smallJetSq_mono _ hj _ z).trans (he c)
    exact ⟨fun k n => key (h.ball_bound.1 k n), fun k => key (h.ball_bound.2.1 k),
      key h.ball_bound.2.2⟩

/-- The bounds of the small perturbation with a larger number. -/
theorem JoinedLinearOrderPerturbation.mono {q : JoinedParams} {E : JoinedSmallOperator} {τ : ℝ} {m : ℕ}
    {i : Option UnitSphere} {z : Ball × Smooth} {R R' : ℝ}
    (h : JoinedLinearOrderPerturbation q E τ m i z R) (hR : 0 ≤ R) (hR' : R ≤ R') :
    JoinedLinearOrderPerturbation q E τ m i z R' where
  outer n b hb := (h.outer n b hb).trans hR'
  outer_comm l b hb := (h.outer_comm l b hb).trans hR'
  ball := h.ball.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR hR' 2))
  ball_comm l b hb := (h.ball_comm l b hb).trans hR'

end Orders

/-- Proposition 5.3, (5.12) at one order `j ≥ 10`, on the smooth joined fields, for a small
operator. -/
private theorem exists_eventually_order {j : ℕ} (hj : 10 ≤ j) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) (c₀ : ℕ) :
    ∃ c B : ℕ, ∀ {ℓ C₀ C₁ : ℝ}, 0 < ℓ → 0 ≤ C₀ → 0 ≤ C₁ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams,
      q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
      ∀ (i₀ i : Option UnitSphere) {P₁ : Smooth}, P₁ ∈ smallPeriodic →
        JoinedLargeCoefficient j C₁ q.ε q.S (q.outerMeasure none) P₁ →
      ∀ {E : JoinedSmallOperator} {η : ℝ}, 0 ≤ η → η ≤ q.ε ^ B → E.Small q j η → ∀ {τ : ℝ}, |τ| ≤ 1 / 100 →
        JoinedLinearOrderBasic q P₁ E τ j 49 i C₀ (q.ε⁻¹ ^ c₀) → ∀ z : q.fieldSpace,
        q.fieldNorm i (q.fieldJet j i₀ z) ≤
          q.ε⁻¹ ^ c * q.sourceNorm i (q.sourceJet j i₀ (q.smoothOperator P₁ E τ 0 z)) := by
  obtain ⟨c, B, h⟩ := exists_eventually_joinedLinearOrder_estimate (m := j) (by omega) c₀ 49
  obtain ⟨k, hk⟩ := exists_joinedLinearOrder_perturbation hj hΩ₀
  refine ⟨c, B + k, fun {ℓ C₀ C₁} hℓ hC₀ hC₁ => ?_⟩
  filter_upwards [h hℓ hC₀ hC₁ hΩ₀, eventually_smallTransferRange j hℓ, eventually_joinedLinearOrderRange hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop Ω₀] with ε h ht hr hΩε
  rintro pexp hodd hp q rfl hqℓ hα hΩ i₀ i P₁ hP₁ hL E η hη hηB hE τ hτ hbasic z
  have hε := q.eps_pos
  have hW : 0 ≤ q.fieldNorm i (q.fieldJet j i₀ z) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _)
  have hpert := hk (ht pexp hodd hp q rfl hqℓ hα) (hr pexp hodd hp q rfl hqℓ hα) hΩ hΩε i₀ i hη hτ hE z
  refine h pexp hodd hp q rfl hqℓ hα hΩ i₀ i hP₁ hL hE.outer_periodic hE.ball_periodic
    (hτ.trans (by norm_num)) hbasic z (hpert.mono (mul_nonneg (mul_nonneg (pow_nonneg
      (inv_pos.2 hε).le _) hη) hW) ?_)
  refine mul_le_mul_of_nonneg_right ?_ hW
  refine (mul_le_mul_of_nonneg_left hηB (pow_nonneg (inv_pos.2 hε).le k)).trans_eq ?_
  rw [pow_add, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, mul_one]

/-- Proposition 5.3, (5.12), on the smooth joined fields, from the basic estimate. Let `m` be the
highest order, `Ω₀ ≥ 0` a bound for the torus velocity, and `c₀` the exponent in the basic estimate.
There are exponents `c` and `B`, depending only on `m, Ω₀, c₀`, such that for all `ℓ > 0` and all
`C₀, C₁ ≥ 0`, for all small `ε`, every odd exponent rounding the exponent parameter, all parameters
`q` with these data and `|Ω₁| + |Ω₂| ≤ Ω₀`, every center `i`, every periodic `P₁` with
`JoinedLargeCoefficient m C₁` in the measure without weight, every operator `E` which is small of
order `m` with the bound `ε ^ B`, and every width `|τ| ≤ 1 / 100` the following holds. If the basic
estimate `JoinedLinearOrderBasic` holds for the terms `j₀ ≤ m` with the energy `orderEnergy 49` and
the constants `C₀` and `ε ^ (-c₀)`, then `𝒳_j(z) ≤ ε ^ (-c) 𝒴_j` for `j = 0` and `10 ≤ j ≤ m` and
every smooth joined field `z`, where `𝒴_j` is the norm of the regularized operator with `j₀ = 0`
applied to `z`. -/
theorem exists_eventually_joinedLinearOrder_all (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) (c₀ : ℕ) :
    ∃ c B : ℕ, ∀ {ℓ C₀ C₁ : ℝ}, 0 < ℓ → 0 ≤ C₀ → 0 ≤ C₁ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams,
      q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
      ∀ (i₀ i : Option UnitSphere) {P₁ : Smooth}, P₁ ∈ smallPeriodic →
        JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure none) P₁ →
      ∀ {E : JoinedSmallOperator}, E.Small q m (q.ε ^ B) → ∀ {τ : ℝ}, |τ| ≤ 1 / 100 →
        JoinedLinearOrderBasic q P₁ E τ m 49 i C₀ (q.ε⁻¹ ^ c₀) →
        ∀ j ≤ m, (j = 0 ∨ 10 ≤ j) → ∀ z : q.fieldSpace, q.fieldNorm i (q.fieldJet j i₀ z) ≤
          q.ε⁻¹ ^ c * q.sourceNorm i (q.sourceJet j i₀ (q.smoothOperator P₁ E τ 0 z)) := by
  choose c B h using fun n : ℕ => exists_eventually_order (j := n + 10) (by omega) hΩ₀ c₀
  have hc {n : ℕ} (hn : n ≤ m) : c n ≤ ∑ n ∈ Finset.range (m + 1), c n :=
    Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have hB {n : ℕ} (hn : n ≤ m) : B n ≤ ∑ n ∈ Finset.range (m + 1), B n :=
    Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  refine ⟨c₀ + 49 + 6 + ∑ n ∈ Finset.range (m + 1), c n, ∑ n ∈ Finset.range (m + 1), B n,
    fun {ℓ C₀ C₁} hℓ hC₀ hC₁ => ?_⟩
  have hall := (Filter.eventually_all_finset (Finset.range (m + 1))).2 fun n _ =>
    h n hℓ hC₀ hC₁
  filter_upwards [hall, eventually_joinedLinearOrderRange hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop (max 11 C₀)] with ε hall hr hεC
  rintro pexp hodd hp q rfl hqℓ hα hΩ i₀ i P₁ hP₁ hL E hE τ hτ hbasic j hjm hj z
  have hrange := hr pexp hodd hp q rfl hqℓ hα
  have ht := hrange.one_le_inv
  have hS := q.sourceNorm_nonneg j i₀ i (q.smoothOperator P₁ E τ 0 z)
  rcases hj with rfl | hj
  · refine (joinedLinearOrder_zero hrange ((le_max_left _ _).trans hεC) ((le_max_right _ _).trans hεC)
      hbasic i₀ z).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by omega)) hS
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hn : n ≤ m := by omega
    have hεp := q.eps_pos.le
    refine (hall n (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) pexp hodd hp q rfl hqℓ hα hΩ i₀ i hP₁
      (largeCoefficient_order hjm hL) (pow_nonneg hεp _)
      (pow_le_pow_of_le_one hεp q.eps_lt_one.le (hB hn)) (small_order hjm hE) hτ
      (fun j₀ hj₀ => hbasic j₀ (hj₀.trans hjm)) z).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht ((hc hn).trans (Nat.le_add_left _ _))) hS

end NLW
