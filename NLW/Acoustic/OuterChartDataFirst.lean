module

public import NLW.Acoustic.OuterChartDataEntry

import NLW.Angular.OutgoingApproximation
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The value of the first free trace

Section 4.3. Assuming `OuterChartEntryBounds`, at the reference radius `κ = 1 - ε²` the inward
potential is the outgoing potential without traces, plus the mean of the inward potential at `κ =
1`, plus `ε³` times a function with uniformly bounded derivatives. The bounds do not involve `R₀`.
-/

public section

namespace NLW

open Set Filter Function
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ} {Y : P → Set (ℝ × ℝ)}
  {E : OuterChartEntry P}

private theorem phase_turn (e : ℝ) (a : AngularIndex N) (r : ℝ) (θ : ℝ × ℝ) (k : Fin 2) :
    outgoingAngularPhase N Λ e a r (θ + (outerChartTurn k).2.2) =
      outgoingAngularPhase N Λ e a r θ +
        ((if k = 0 then (angularLabel N a).1 else (angularLabel N a).2 : ℤ) : ℝ) *
          (2 * Real.pi) := by
  unfold outgoingAngularPhase angularPhase outerChartTurn
  fin_cases k <;> simp <;> ring

/-- The sums of the leading primitives are functions on the angle torus. -/
theorem outerChartPrimitiveSum_turn (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N)
    (hΛ : 4 ≤ Λ) (i : P) (e : ℝ) {κ : ℝ} (hκ : κ ≤ 1) (z : InwardTraceParameters) (k : Fin 2) :
    outerChartPrimitiveSum N Λ (lam i) e κ (z + (outerChartTurn k).2) =
      outerChartPrimitiveSum N Λ (lam i) e κ z := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hp : Periodic (fun t ↦ outgoingAngularPrimitive N Λ (lam i) a (κ, z.1, t))
      (2 * Real.pi) := fun t ↦ by
    unfold outgoingAngularPrimitive
    dsimp only
    rw [outgoingIncidentPrimitive_eq_outerChart (outerChartAngular_pos hN hΛ a).1.ne' hκ
        (abs_outerChartAngular_slope_le hN hΛ h a i hκ _),
      outgoingIncidentPrimitive_eq_outerChart (outerChartAngular_pos hN hΛ a).1.ne' hκ
        (abs_outerChartAngular_slope_le hN hΛ h a i hκ _)]
    exact periodic_outerChartPrimitiveProfile _ _ t
  have hy : (z + (outerChartTurn k).2).1 = z.1 := add_zero _
  have hθ : (z + (outerChartTurn k).2).2 = z.2 + (outerChartTurn k).2.2 := rfl
  rw [hy, hθ, phase_turn]
  exact hp.int_mul _ _

private theorem bare_potential (l : ℝ × ℝ → ℝ) (e : ℝ) (z : InwardTraceParameters) :
    outerChartPotential N Λ e (outerChartBare l) (-e, z) = -(e ^ 2 / 2) +
      e ^ 2 * outerChartPrimitiveSum N Λ l e (1 - e ^ 2) z +
        e ^ 3 * outgoingMixedPotential N Λ l e (1 - e ^ 2) z.1 z.2 := by
  have h₀ (b : Bool) : outerChartTrace (10 * N) Λ e ((outerChartBare l).c b) (-e, z) = 0 := by
    change (outgoingTraceSeries _ _ _ _ _ fun _ ↦ (0 : ℂ)).re = 0
    simp [outgoingTraceSeries]
  have hr : 1 + e * -e = 1 - e ^ 2 := by ring
  rw [outerChartPotential_eq]
  dsimp only
  rw [h₀, h₀, hr]
  change e / 2 * -e + 0 + 0 + e ^ 2 * outerChartPrimitiveSum N Λ l e (1 - e ^ 2) z +
    e ^ 3 * outgoingMixedPotential N Λ l e (1 - e ^ 2) z.1 z.2 + _ = _
  ring

namespace OuterChartEntryBounds

variable (h : OuterChartEntryBounds N Λ ε lam Y E) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
include h hN hΛ

omit h in
private theorem mixed_ref (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (hl : OuterChartEnvelopes lam) :
    OuterChartSlabBounded Y fun i (z : InwardTraceParameters) ↦
      outgoingMixedPotential N Λ (lam i) (ε i) (1 - ε i ^ 2) z.1 z.2 := by
  intro n
  have hb := (outerChartBare_bounds hε hl).mixed_bounded (n := n) hN hΛ
  let L : InwardTraceParameters →L[ℝ] OutgoingJetPoint :=
    (0 : InwardTraceParameters →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have hs : OuterChartJetSlope n (fun _ : P ↦ (univ : Set InwardTraceParameters))
      (fun _ ↦ univ) fun i z ↦ ((-ε i, z) : OutgoingJetPoint) := by
    refine ((OuterChartJetSlope.const fun i ↦ ((-ε i, 0) : OutgoingJetPoint)).add
      (OuterChartJetSlope.linear (fun _ : P ↦ L) fun _ ↦ le_rfl) (fun _ ↦ isOpen_univ)
        fun _ ↦ subset_rfl).congr (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) fun i z _ ↦ ?_
    change (-ε i, z) = ((-ε i, (0 : InwardTraceParameters)) : OutgoingJetPoint) + (0, z)
    simp
  have hm (i : P) (z : InwardTraceParameters) :
      ((-ε i, z) : OutgoingJetPoint) ∈ outerChartJetDomain (ε i) := by
    have h₁ := hε i
    constructor <;> dsimp only <;> nlinarith
  have h₁ := (hb.comp_slope hs (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl)
    (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) (fun i z _ ↦ hm i z) fun i z _ ↦ hm i z).congr
      (f := fun i (z : InwardTraceParameters) ↦
        outgoingMixedPotential N Λ (lam i) (ε i) (1 - ε i ^ 2) z.1 z.2)
      (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) fun i z _ ↦ by
        have hr : 1 + ε i * -ε i = 1 - ε i ^ 2 := by ring
        change _ = outgoingMixedPotential N Λ (lam i) (ε i) (1 + ε i * -ε i) z.1 z.2
        rw [hr]
  exact h₁.mono_set (fun _ ↦ subset_univ _) fun _ ↦ subset_univ _

/-- At the reference radius `κ = 1 - ε²` the inward potential is the outgoing
potential without traces plus the mean at `κ = 1` plus `ε³ f`, where `f` is a
function on the angle torus with bounded derivatives of every order over the
charts. All bounds are uniform over the family. -/
theorem exists_first : ∃ f : P → InwardTraceParameters → ℝ, OuterChartSlabBounded Y f ∧
    (∀ i, ∀ z ∈ outerChartSlab (Y i), ∀ k, f i (z + (outerChartTurn k).2) = f i z) ∧
    ∀ i, ∀ z ∈ outerChartSlab (Y i), E.inward i (-ε i, z) =
      outerChartPotential N Λ (ε i) (outerChartBare (lam i)) (-ε i, z) + E.mean i z.1 +
        ε i ^ 3 * f i z := by
  obtain ⟨e, he, he₁⟩ := exists_outerChartEdge h.envelopes hN hΛ h.small
  let w : P → InwardTraceParameters → ℝ := fun i z ↦ ∫ t in (0 : ℝ)..1,
    E.wave i (((-ε i, z) : OutgoingJetPoint) + (t * ε i) • outgoingFlatRadial)
  let m : P → InwardTraceParameters → ℝ := fun i z ↦
    outgoingMixedPotential N Λ (lam i) (ε i) (1 - ε i ^ 2) z.1 z.2
  have ho := h.isOpen_slab
  have hs (i : P) : outerChartSlab (Y i) ⊆ outerChartSlab (Y i) := subset_rfl
  refine ⟨fun i z ↦ ((E.rest i z + -(1 / 2) * w i z) + e i z) + -1 * m i z, fun n ↦ ?_,
    fun i z hz k ↦ ?_, fun i z hz ↦ ?_⟩
  · exact (((h.rest n).add ((h.average_bounded n).const_mul ho hs (c := fun _ ↦ -(1 / 2))
      fun _ ↦ le_rfl) ho hs).add ((he n).mono_set (fun _ ↦ subset_univ _) fun _ ↦ subset_univ _)
        ho hs).add ((mixed_ref hN hΛ h.small h.envelopes n).const_mul ho hs (c := fun _ ↦ -1)
          fun _ ↦ le_rfl) ho hs
  · have hε := (h.small i).1.ne'
    have hκ : 1 - ε i ^ 2 ≤ 1 := by linarith [sq_nonneg (ε i)]
    have hy : (z + (outerChartTurn k).2).1 = z.1 := add_zero _
    have h₁ : w i (z + (outerChartTurn k).2) = w i z := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      have hp : (((-ε i, z + (outerChartTurn k).2) : OutgoingJetPoint) +
          (t * ε i) • outgoingFlatRadial) = (((-ε i, z) : OutgoingJetPoint) +
            (t * ε i) • outgoingFlatRadial) + outerChartTurn k := by
        have h₀ : ((-ε i, z + (outerChartTurn k).2) : OutgoingJetPoint) =
            (-ε i, z) + outerChartTurn k := Prod.ext (add_zero _).symm rfl
        rw [h₀, add_right_comm]
      rw [hp]
      refine h.wave_turn i _ ?_ k
      have hq : ((-ε i, z) : OutgoingJetPoint) + (t * ε i) • outgoingFlatRadial =
          (-ε i + t * ε i, z) := by simp [outgoingFlatRadial]
      rw [hq]
      have := h.small i
      refine ⟨⟨?_, ?_⟩, hz⟩ <;> nlinarith [ht.1, ht.2]
    have hP (κ : ℝ) (hκ : κ ≤ 1) := outerChartPrimitiveSum_turn h.envelopes hN hΛ i (ε i) hκ z k
    have h₂ : e i (z + (outerChartTurn k).2) = e i z := by
      have h₃ := he₁ i (z + (outerChartTurn k).2)
      rw [hP 1 le_rfl, hP _ hκ, he₁ i z] at h₃
      exact mul_left_cancel₀ hε (add_left_cancel h₃).symm
    have h₄ : m i (z + (outerChartTurn k).2) = m i z := by
      have hx : ((-ε i, z) : OutgoingJetPoint) ∈ outerChartJetDomain (ε i) := by
        have := h.small i
        constructor <;> dsimp only <;> nlinarith
      have h₅ := (outerChartBare_bounds h.small h.envelopes).potential_torus hN hΛ i _ hx k
      have h₀ : ((-ε i, z) : OutgoingJetPoint) + outerChartTurn k =
          (-ε i, z + (outerChartTurn k).2) := Prod.ext (add_zero _) rfl
      rw [h₀, bare_potential, bare_potential, hP _ hκ] at h₅
      exact mul_left_cancel₀ (pow_ne_zero 3 hε) (add_left_cancel h₅)
    dsimp only
    rw [h.rest_turn i z hz k, h₁, h₂, h₄]
  · rw [h.inward_ref i hz, h.one i z hz, he₁ i z, bare_potential]
    dsimp only [w, m]
    ring

end OuterChartEntryBounds

end NLW
