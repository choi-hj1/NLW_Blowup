module

public import NLW.Acoustic.OuterChartDataSeedEntry

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The entry data of the outgoing problem from the traces of the layer

Section 4.3. The traces at `κ = 1` of the layer construction give the inward fields near the
matching radius: the wave, the difference to the leading outgoing velocity with slope `-1`, and the
potential.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {N Λ : ℕ} {lam mean heat : K → ℝ × ℝ → ℝ}
  {rest : K → InwardTraceParameters → ℝ}

/-- The inward wave minus the leading outgoing velocity, extended across `κ = 1`. -/
@[expose] noncomputable def outerChartSeedExcess (T : SeedTaperTraces S) (k : K) (q : Lift) : ℝ :=
  T.wave k q - seedTaperDir (seedTaperTimeDir S.time) T.outgoing k q

/-- The second-order remainder of the excess at `κ = 1`. -/
@[expose] noncomputable def outerChartSeedBow (T : SeedTaperTraces S) : K → Lift → ℝ :=
  seedTaperAvg 0 (seedTaperDir ((1, 0), 0)
    (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) (outerChartSeedExcess T))))

/-- The inward fields given by the traces of the layer construction. -/
@[expose] noncomputable def outerChartSeedEntry (T : SeedTaperTraces S)
    (mean : K → ℝ × ℝ → ℝ) (rest : K → InwardTraceParameters → ℝ) : OuterChartEntry K where
  inward k x := T.inward k ((1 + outerChartScale S k * x.1, x.2.1), x.2.2)
  wave k x := T.wave k (outerChartLiftPoint x)
  bow k x := outerChartSeedBow T k (outerChartLiftPoint x)
  value k z := T.value k (outerChartLiftPoint ((0, z) : OutgoingJetPoint))
  slope k z := T.slope k (outerChartLiftPoint ((0, z) : OutgoingJetPoint)) -
    T.outgoingSlope k (outerChartLiftPoint ((0, z) : OutgoingJetPoint))
  rest := rest
  mean := mean

variable (T : SeedTaperTraces S)

theorem outerChartSeedExcess_good : S.Good (outerChartSeedExcess T) :=
  T.wave_good.sub T.outgoing_good.dirT

theorem outerChartSeedBow_good : S.Good (outerChartSeedBow T) :=
  (((outerChartSeedExcess_good T).dirR.avg 0).dirR).avg 0

include T in
/-- The near points over the charts belong to the domains of the traces. -/
theorem outerChartNear_mem_dom {k : K} {x : OutgoingJetPoint}
    (hx : x ∈ outerChartNear (S.disk k)) : outerChartLiftPoint x ∈ S.dom k := by
  refine ⟨⟨?_, hx.2⟩, mem_univ _⟩
  change x.1 ∈ Ioo (S.lo k) S.hi
  rw [T.lo_eq, T.hi_eq]
  exact hx.1

include T in
theorem outerChartZero_mem_dom {k : K} {z : InwardTraceParameters}
    (hz : z ∈ outerChartSlab (S.disk k)) :
    outerChartLiftPoint ((0, z) : OutgoingJetPoint) ∈ S.dom k :=
  outerChartNear_mem_dom T ⟨⟨by norm_num, by norm_num⟩, hz⟩

/-- Taylor's formula of second order for the excess, with the values of the traces
at `κ = 1`. -/
theorem outerChartSeedExcess_eq {k : K} {q : Lift} (hq : q ∈ S.dom k) :
    outerChartSeedExcess T k q = outerChartScale S k * T.value k ((0, q.1.2), q.2) +
      q.1.1 * (-1 + outerChartScale S k * (T.slope k ((0, q.1.2), q.2) -
        T.outgoingSlope k ((0, q.1.2), q.2)) + q.1.1 * outerChartSeedBow T k q) := by
  let q₀ : Lift := ((0, q.1.2), q.2)
  have hq₀ : q₀ ∈ S.dom k := by
    refine ⟨⟨?_, hq.1.2⟩, mem_univ _⟩
    change (0 : ℝ) ∈ Ioo (S.lo k) S.hi
    rw [T.lo_eq, T.hi_eq]
    exact ⟨by norm_num, by norm_num⟩
  have hF := outerChartSeedExcess_good T
  have h₁ := hF.reg.eq_zero_add hq
  have h₂ := (hF.dirR.avg 0).reg.eq_zero_add hq
  have h₃ : seedTaperZero (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) (outerChartSeedExcess T)))
      k q = seedTaperDir ((1, 0), 0) (outerChartSeedExcess T) k q₀ := by
    change ∫ t in (0 : ℝ)..1, t ^ 0 * seedTaperDir ((1, 0), 0) (outerChartSeedExcess T) k
      ((t * 0, q.1.2), q.2) = _
    simp only [pow_zero, one_mul, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    rfl
  have h₄ : seedTaperDir ((1, 0), 0) (outerChartSeedExcess T) k q₀ =
      seedTaperDir ((1, 0), 0) T.wave k q₀ -
        seedTaperDir ((1, 0), 0) (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k q₀ :=
    DFunLike.congr_fun (fderiv_fun_sub (T.wave_good.reg.differentiableAt hq₀)
      (T.outgoing_good.dirT.reg.differentiableAt hq₀)) _
  have h₅ : seedTaperDir ((1, 0), 0) T.wave k q₀ =
      -1 + T.charge k q₀ + outerChartScale S k * T.slope k q₀ := T.slope_eq k q₀ hq₀
  have h₆ : seedTaperDir ((1, 0), 0) (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k q₀ =
      T.charge k q₀ + outerChartScale S k * T.outgoingSlope k q₀ := T.outgoingSlope_eq k q₀ hq₀
  have h₇ : seedTaperZero (outerChartSeedExcess T) k q = outerChartScale S k * T.value k q₀ :=
    T.value_eq k q₀ hq₀
  rw [h₃, h₄, h₅, h₆] at h₂
  rw [h₁, h₇, h₂]
  unfold outerChartSeedBow
  ring

namespace OuterChartSeedLink

variable {T} (h : OuterChartSeedLink T N Λ lam mean heat rest) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
include h hN hΛ

/-- The entry data satisfy the bounds which are used for the matching, uniformly
over the charts and the scales. -/
theorem entry_bounds : OuterChartEntryBounds N Λ (outerChartScale S) lam S.disk
    (outerChartSeedEntry T mean rest) := by
  have hnear {F : K → Lift → ℝ} (hF : S.Good F) (n : ℕ) : OuterChartJetBounded n
      (fun k ↦ outerChartNear (S.disk k)) (fun k ↦ outerChartNear (S.disk k))
        fun k x ↦ F k (outerChartLiftPoint x) :=
    hF.1.outerChart_bounded (lo := -2) (hi := 2) (fun k ↦ (T.lo_eq k).le) T.hi_eq.ge n
  have hzero {F : K → Lift → ℝ} (hF : S.Good F) : OuterChartSlabBounded S.disk
      fun k z ↦ F k (outerChartLiftPoint ((0, z) : OutgoingJetPoint)) :=
    hF.1.outerChart_slice (r := 0) (by rw [T.hi_eq]; norm_num) (lo' := -2)
      (fun k ↦ (T.lo_eq k).le) (by norm_num)
  have ho (k : K) := isOpen_outerChartSlab (S.disk_open k)
  refine
    { small := outerChartScale_mem S
      envelopes := h.envelopes
      isOpen := S.disk_open
      convex := S.disk_convex
      wave := hnear T.wave_good
      bow := hnear (outerChartSeedBow_good T)
      value := hzero T.value_good
      slope := hzero (T.slope_good.sub T.outgoingSlope_good)
      rest := h.rest_bounded
      inward_smooth := fun k x hx ↦ ?_
      inward_turn := fun k x hx j ↦ ?_
      wave_turn := fun k x hx j ↦
        T.wave_good.reg.outerChart_turn k (outerChartNear_mem_dom T hx) j
      rest_turn := h.rest_turn
      deriv := fun k x hx ↦ ?_
      one := fun k z hz ↦ ?_
      split := fun k x hx hx₀ ↦ ?_ }
  · have h₁ := T.inward_smooth k _ (outerChartNear_mem_dom T hx)
    have h₂ : ContDiff ℝ ∞ fun x : OutgoingJetPoint ↦
        (((1 + outerChartScale S k * x.1, x.2.1), x.2.2) : Lift) := by fun_prop
    exact (ContDiffAt.comp (g := T.inward k) x h₁ h₂.contDiffAt).contDiffWithinAt
  · have h₁ := h.inward_turn k _ (outerChartNear_mem_dom T hx) j
    have h₂ : (x + outerChartTurn j).1 = x.1 := add_zero _
    have h₃ : (x + outerChartTurn j).2.1 = x.2.1 := add_zero _
    have h₄ : (x + outerChartTurn j).2.2 = x.2.2 + (outerChartTurn j).2.2 := rfl
    change T.inward k ((1 + outerChartScale S k * (x + outerChartTurn j).1,
      (x + outerChartTurn j).2.1), (x + outerChartTurn j).2.2) = _
    rw [h₂, h₃, h₄]
    exact h₁
  · have hq := outerChartNear_mem_dom T hx
    have h₁ := ((T.inward_smooth k _ hq).differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasDerivAt (fun t : ℝ ↦ (((1 + outerChartScale S k * t, x.2.1), x.2.2) : Lift))
        (outerChartScale S k • seedTaperNull) x.1 := by
      have h₃ := ((hasDerivAt_id x.1).const_mul (outerChartScale S k)).const_add 1
      have h₄ := (h₃.prodMk (hasDerivAt_const x.1 x.2.1)).prodMk (hasDerivAt_const x.1 x.2.2)
      refine h₄.congr_deriv ?_
      refine Prod.ext (Prod.ext ?_ (smul_zero _).symm) (smul_zero _).symm
      exact rfl
    have h₅ := h₁.comp_hasDerivAt x.1 h₂
    refine h₅.congr_deriv ?_
    have h₆ := T.inward_eq k _ hq
    rw [map_smul, smul_eq_mul]
    change outerChartScale S k * fderiv ℝ (T.inward k) ((1 + S.eps (S.base k) *
      (outerChartLiftPoint x).1.1, (outerChartLiftPoint x).1.2), (outerChartLiftPoint x).2)
        seedTaperNull = outerChartScale S k / 2 * (1 + S.eps (S.base k) *
          T.wave k (outerChartLiftPoint x))
    linear_combination (outerChartScale S k / 2) * h₆
  · change T.inward k ((1 + outerChartScale S k * 0, z.1), z.2) = _
    rw [mul_zero, add_zero]
    exact h.one k z hz
  · have hq := outerChartNear_mem_dom T hx
    have h₁ := outerChartSeedExcess_eq T hq
    have h₂ := h.outgoing_time hN hΛ k hq hx₀
    unfold outerChartSeedExcess at h₁
    rw [h₂] at h₁
    exact h₁

end OuterChartSeedLink

end NLW
