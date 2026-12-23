module

public import NLW.Acoustic.OuterChartDataSeed
public import NLW.Acoustic.OuterChartDataMatched

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward fields of the layer construction in the outgoing charts

Sections 4.2 and 4.3. `OuterChartSeedLink` records the assumed link between the traces at `κ = 1`
and the outgoing profiles of the charts: the primitive `Q^out` is that of the leading outgoing
velocity, and the value of the inward potential at `κ = 1` agrees with the leading outgoing
primitives up to a mean and `O(ε³)`. This file proves the bound for the shift and the formula for
`∂_Ω Q^out`. That the inward fields used for the matching satisfy `OuterChartEntryBounds` is proved
in `OuterChartDataSeedFields` (`OuterChartSeedLink.entry_bounds`).
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {N Λ : ℕ}

variable {lam mean heat : K → ℝ × ℝ → ℝ} {rest : K → InwardTraceParameters → ℝ}

/-- The scale `ε` of a chart. -/
@[expose] def outerChartScale (S : SeedTaperAtlas ι K) (k : K) : ℝ := S.eps (S.base k)

/-- The leading outgoing velocity as a function on the undisplaced graph. -/
@[expose] noncomputable def outerChartFlatSource (N Λ : ℕ) (l : ℝ × ℝ → ℝ) (e : ℝ)
    (z : OuterChartPoint) : ℝ := outerChartLead N Λ e (outerChartBare l) (-z.1 / e, z.2)

/-- The relations between the traces of the layer construction and the outgoing profiles with the
envelopes `lam`. For `κ < 1` the primitive `outgoing` is `∂_Ω⁻¹ q^out`. At `κ = 1` the inward
potential is `mean + ε² G̃₀^out + ε³ rest`, and it is a function on the angle torus. The Laplacian
of `mean` is `ε² heat` as in (3.26). The constant `c₀` satisfies `Q^out(s) + c₀ ≤ -2` for `0 < s <
13 / 8`, all slow positions and all angles. -/
structure OuterChartSeedLink (T : SeedTaperTraces S) (N Λ : ℕ) (lam mean heat : K → ℝ × ℝ → ℝ)
    (rest : K → InwardTraceParameters → ℝ) : Prop where
  time : S.time = 10 * N
  envelopes : OuterChartEnvelopes lam
  outgoing_eq : ∀ k, ∀ q ∈ S.dom k, q.1.1 < 0 → T.outgoing k q =
    outerPrimitive (10 * N) (outerChartScale S k)
      (outerChartFlatSource N Λ (lam k) (outerChartScale S k))
        (-(outerChartScale S k * q.1.1), (q.1.2, q.2))
  one : ∀ k, ∀ z ∈ outerChartSlab (S.disk k), T.inward k ((1, z.1), z.2) = mean k z.1 +
    outerChartScale S k ^ 2 * outerChartPrimitiveSum N Λ (lam k) (outerChartScale S k) 1 z +
      outerChartScale S k ^ 3 * rest k z
  rest_bounded : OuterChartSlabBounded S.disk rest
  rest_turn : ∀ k, ∀ z ∈ outerChartSlab (S.disk k), ∀ j,
    rest k (z + (outerChartTurn j).2) = rest k z
  inward_turn : ∀ k, ∀ q ∈ S.dom k, ∀ j, T.inward k
    ((1 + outerChartScale S k * q.1.1, q.1.2), q.2 + (outerChartTurn j).2.2) =
      T.inward k ((1 + outerChartScale S k * q.1.1, q.1.2), q.2)
  heat_trace : OuterChartHeat (outerChartScale S) S.disk mean heat
  shift_le : ∀ k, ∀ z : OuterChartPoint, z.1 ∈ Ioo (0 : ℝ) (13 / 8) →
    outerPrimitive (10 * N) (outerChartScale S k)
      (outerChartFlatSource N Λ (lam k) (outerChartScale S k)) z + T.shift ≤ -2

theorem outerChartScale_mem (S : SeedTaperAtlas ι K) (k : K) :
    0 < outerChartScale S k ∧ outerChartScale S k ≤ 1 := ⟨S.eps_pos _, S.eps_le_one _⟩

namespace OuterChartSeedLink

variable {T : SeedTaperTraces S} (h : OuterChartSeedLink T N Λ lam mean heat rest)
  (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
include h hN hΛ

omit hN hΛ in
/-- The choice of `c₀` at the traces of the layer construction. -/
theorem outgoing_shift_le (k : K) {q : Lift} (hq : q ∈ S.dom k) (hx : q.1.1 < 0)
    (hx₁ : -1 ≤ q.1.1) : T.outgoing k q + T.shift ≤ -2 := by
  have hε := outerChartScale_mem S k
  rw [h.outgoing_eq k q hq hx]
  refine h.shift_le k _ ⟨?_, ?_⟩
  · change 0 < -(outerChartScale S k * q.1.1)
    nlinarith [hε.1]
  · change -(outerChartScale S k * q.1.1) < 13 / 8
    nlinarith [hε.1, hε.2]

/-- The time derivative of the outgoing primitive is the leading outgoing velocity. -/
theorem outgoing_time (k : K) {q : Lift} (hq : q ∈ S.dom k) (hx : q.1.1 < 0) :
    seedTaperDir (seedTaperTimeDir S.time) T.outgoing k q =
      outerChartLead N Λ (outerChartScale S k) (outerChartBare (lam k))
        (q.1.1, (q.1.2, q.2)) := by
  obtain ⟨⟨x₀, y₀⟩, θ₀⟩ := q
  have hx : x₀ < 0 := hx
  let e := outerChartScale S k
  have hε : 0 < e ∧ e ≤ 1 := outerChartScale_mem S k
  let w : ℝ × ℝ := (1 / ((10 * N : ℕ) : ℝ), √2 / ((10 * N : ℕ) : ℝ))
  have hB := outerChartBare_bounds (ε := outerChartScale S) (outerChartScale_mem S) h.envelopes
  have hlo : -2 < x₀ := by
    have h₁ : S.lo k < x₀ := hq.1.1.1
    rwa [T.lo_eq] at h₁
  have hj (θ : ℝ × ℝ) : ((x₀, (y₀, θ)) : OutgoingJetPoint) ∈ outerChartJetDomain e := by
    change 1 + e * x₀ ∈ Ioo (-1 : ℝ) 1
    constructor <;> nlinarith [hε.1, hε.2]
  let M : OuterChartPoint → ℝ := fun z ↦
    outerChartLead N Λ e (outerChartBare (lam k)) (x₀, (y₀, z.2.2))
  have hM : ContDiff ℝ ∞ M := contDiff_iff_contDiffAt.mpr fun z ↦
    ContDiffAt.comp (g := outerChartLead N Λ e (outerChartBare (lam k)))
      (f := fun z : OuterChartPoint ↦ ((x₀, (y₀, z.2.2)) : OutgoingJetPoint)) z
      (OuterChartScaledBounded.contDiffAt (hB.lead_bounded (n := 0) hN hΛ) k (hj z.2.2))
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd.snd)).contDiffAt
  have hMp : OuterChartPeriodic M := by
    have hL := hB.lead_torus hN hΛ k
    refine ⟨fun t y b a ↦ ?_, fun t y a b ↦ ?_⟩
    · have h₁ := hL _ (hj (a, b)) 0
      have h₂ : ((x₀, (y₀, (a, b))) : OutgoingJetPoint) + outerChartTurn 0 =
          (x₀, (y₀, (a + 2 * Real.pi, b))) := by simp [outerChartTurn]
      rw [h₂] at h₁
      exact h₁
    · have h₁ := hL _ (hj (a, b)) 1
      have h₂ : ((x₀, (y₀, (a, b))) : OutgoingJetPoint) + outerChartTurn 1 =
          (x₀, (y₀, (a, b + 2 * Real.pi))) := by simp [outerChartTurn]
      rw [h₂] at h₁
      exact h₁
  let s₀ := -(e * x₀)
  have hJ : 0 < 10 * N := by omega
  have hout (θ : ℝ × ℝ) : T.outgoing k ((x₀, y₀), θ) =
      outerPrimitive (10 * N) e M (s₀, (y₀, θ)) := by
    rw [h.outgoing_eq k ((x₀, y₀), θ) ⟨hq.1, mem_univ _⟩ hx]
    refine outerChart_outerPrimitive_congr hε.1.ne' fun α ↦ ?_
    change outerChartLead N Λ e (outerChartBare (lam k)) (-(-(e * x₀)) / e, (y₀, α)) = _
    rw [neg_neg, mul_div_cancel_left₀ _ hε.1.ne']
  have hd := outerDir_outerPrimitive hJ hε.1.ne' hM hMp (s₀, (y₀, θ₀))
  have hm : outerMean M (s₀, (y₀, θ₀)) = 0 := hB.lead_mean hN hΛ k (hj 0) y₀
  rw [hm, sub_zero] at hd
  have h₁ : HasDerivAt (fun t : ℝ ↦ T.outgoing k ((x₀, y₀), θ₀ + t • w))
      (seedTaperDir (seedTaperTimeDir S.time) T.outgoing k ((x₀, y₀), θ₀)) 0 := by
    have h₂ := (T.outgoing_good.reg.differentiableAt hq).hasFDerivAt
    have h₃ : HasDerivAt (fun t : ℝ ↦ (((x₀, y₀), θ₀ + t • w) : Lift))
        (seedTaperTimeDir S.time) 0 := by
      have h₄ := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ₀
      rw [one_smul] at h₄
      have h₅ : seedTaperTimeDir S.time = ((0, w) : Lift) := by
        rw [h.time]
        rfl
      rw [h₅]
      exact (hasDerivAt_const (0 : ℝ) (x₀, y₀)).prodMk h₄
    exact h₂.comp_hasDerivAt_of_eq (0 : ℝ) h₃ (by rw [zero_smul, add_zero])
  have h₂ : HasDerivAt (fun t : ℝ ↦ outerPrimitive (10 * N) e M (s₀, (y₀, θ₀ + t • w)))
      (outerDir (0, w) (outerPrimitive (10 * N) e M) (s₀, (y₀, θ₀))) 0 := by
    have h₃ := ((contDiff_outerPrimitive (J := 10 * N) (ε := e) hM hMp).differentiable
      (by simp) (s₀, (y₀, θ₀))).hasFDerivAt
    have h₄ := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ₀
    rw [one_smul] at h₄
    exact h₃.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) s₀).prodMk
      ((hasDerivAt_const (0 : ℝ) y₀).prodMk h₄)) (by rw [zero_smul, add_zero])
  simp only [hout] at h₁
  exact (h₁.unique h₂).trans hd

end OuterChartSeedLink

end NLW
