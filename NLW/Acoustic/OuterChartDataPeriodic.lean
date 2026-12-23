module

public import NLW.Acoustic.OuterChartDataResidual

import NLW.Angular.InwardTiltFourier
import NLW.Angular.OutgoingGraphCoefficients
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Periodicity of the outgoing profiles in the two angles

Section 4.3, (4.15): under `OuterChartInputBounds`, `N ≥ 2457600` and `Λ ≥ 4`, the outgoing
potential, its velocity and the velocity correction are functions on the angle torus, and so is the
remainder in the flat equation when the velocity does not vanish. The leading velocity has zero
torus mean.
-/

public section

namespace NLW

open Set Filter Function
open scoped BigOperators Topology ContDiff

/-- A full turn in one of the two angles. -/
@[expose] noncomputable def outerChartTurn (a : Fin 2) : OutgoingJetPoint :=
  (0, 0, if a = 0 then (2 * Real.pi, 0) else (0, 2 * Real.pi))

/-- Functions on the scaled domain which are periodic in the two angles. -/
@[expose] def OuterChartTorusOn (ε : ℝ) (G : OutgoingJetPoint → ℝ) : Prop :=
  ∀ x ∈ outerChartJetDomain ε, ∀ a, G (x + outerChartTurn a) = G x

variable {ε : ℝ} {F G : OutgoingJetPoint → ℝ}

theorem outerChartTurn_mem {x : OutgoingJetPoint} (hx : x ∈ outerChartJetDomain ε) (a : Fin 2) :
    x + outerChartTurn a ∈ outerChartJetDomain ε := by
  change 1 + ε * (x.1 + 0) ∈ Ioo (-1 : ℝ) 1
  rw [add_zero]
  exact hx

namespace OuterChartTorusOn

theorem map₂ (hF : OuterChartTorusOn ε F) (hG : OuterChartTorusOn ε G) (φ : ℝ → ℝ → ℝ) :
    OuterChartTorusOn ε fun x ↦ φ (F x) (G x) := fun x hx a ↦ by
  dsimp only
  rw [hF x hx a, hG x hx a]

theorem congr (hG : OuterChartTorusOn ε G) (h : EqOn F G (outerChartJetDomain ε)) : OuterChartTorusOn ε F :=
  fun x hx a ↦ by rw [h (outerChartTurn_mem hx a), h hx, hG x hx a]

/-- Directional derivatives of periodic functions are periodic. -/
theorem dir (hG : OuterChartTorusOn ε G) (v : OutgoingJetPoint) : OuterChartTorusOn ε (outgoingFlatD v G) := by
  intro x hx a
  have h : (fun z ↦ G (z + outerChartTurn a)) =ᶠ[𝓝 x] G := by
    filter_upwards [(isOpen_outerChartJetDomain ε).mem_nhds hx] with z hz
    exact hG z hz a
  have h₁ := fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := x) (outerChartTurn a)
  rw [h.fderiv_eq] at h₁
  exact congrArg (fun L : OutgoingJetPoint →L[ℝ] ℝ ↦ L v) h₁.symm

theorem sum {κ : Type*} (s : Finset κ) {F : κ → OutgoingJetPoint → ℝ}
    (hF : ∀ k ∈ s, OuterChartTorusOn ε (F k)) : OuterChartTorusOn ε fun x ↦ ∑ k ∈ s, F k x :=
  fun x hx a ↦ Finset.sum_congr rfl fun k hk ↦ hF k hk x hx a

theorem const (c : ℝ) : OuterChartTorusOn ε fun _ ↦ c := fun _ _ _ ↦ rfl

/-- The flat residual of a periodic potential is periodic. -/
theorem residual (hG : OuterChartTorusOn ε G) (J Λ : ℕ) (l : ℝ) :
    OuterChartTorusOn ε (outgoingFlatPotentialResidual J Λ ε 1 (fun _ ↦ l) G) := by
  have hR : OuterChartTorusOn ε fun p ↦ 2 / ε * outgoingFlatD outgoingFlatRadial G p :=
    (hG.dir outgoingFlatRadial).map₂ (const 0) fun a _ ↦ 2 / ε * a
  intro x hx a
  have h₁ : (x + outerChartTurn a).1 = x.1 := add_zero _
  unfold outgoingFlatPotentialResidual
  dsimp only
  rw [hG.dir outgoingFlatRadial x hx a, hR.dir _ x hx a, hR.dir _ x hx a, h₁]
  simp only [(hG.dir _).dir _ x hx a]

end OuterChartTorusOn

variable {N Λ : ℕ}

private theorem phase_turn (i : AngularIndex N) (r : ℝ) (θ : ℝ × ℝ) (a : Fin 2) :
    outgoingAngularPhase N Λ ε i r (θ + (outerChartTurn a).2.2) =
      outgoingAngularPhase N Λ ε i r θ +
        ((if a = 0 then (angularLabel N i).1 else (angularLabel N i).2 : ℤ) : ℝ) *
          (2 * Real.pi) := by
  unfold outgoingAngularPhase angularPhase outerChartTurn
  fin_cases a <;> simp <;> ring

/-- A function of two transported phases, periodic in each, is periodic in the
angles. -/
theorem outerChartTorusOn_chart {g : OutgoingPairPoint → ℝ}
    (h₁ : ∀ p ∈ outerChartPairDomain, Periodic (fun z ↦ g (p.1, p.2.1, z, p.2.2.2)) (2 * Real.pi))
    (h₂ : ∀ p ∈ outerChartPairDomain, Periodic (fun z ↦ g (p.1, p.2.1, p.2.2.1, z)) (2 * Real.pi))
    (i j : AngularIndex N) : OuterChartTorusOn ε fun x ↦ g (outgoingPairChart N Λ ε 1 i j x) := by
  intro x hx a
  have hr : (x + outerChartTurn a).1 = x.1 := add_zero _
  have hy : (x + outerChartTurn a).2.1 = x.2.1 := add_zero _
  have hθ : (x + outerChartTurn a).2.2 = x.2.2 + (outerChartTurn a).2.2 := rfl
  unfold outgoingPairChart
  dsimp only
  rw [hr, hy, hθ, phase_turn, phase_turn]
  exact ((h₁ (1 + ε * x.1, x.2.1, 0, _) hx).int_mul _ _).trans
    ((h₂ (1 + ε * x.1, x.2.1, _, 0) hx).int_mul _ _)

private theorem trace_turn (J : ℕ) (m : OutgoingLabel) (r : ℝ) (θ : ℝ × ℝ) (a : Fin 2) :
    outgoingTraceMode J Λ m ε r (θ + (outerChartTurn a).2.2) = outgoingTraceMode J Λ m ε r θ := by
  unfold outgoingTraceMode
  have h : (((m.val.1 : ℝ) * (θ + (outerChartTurn a).2.2).1 + (m.val.2 : ℝ) * (θ + (outerChartTurn a).2.2).2 -
      (∫ t in (1 : ℝ)..r, outgoingTraceRoot J Λ m t) / ε : ℝ) : ℂ) * Complex.I =
      (((m.val.1 : ℝ) * θ.1 + (m.val.2 : ℝ) * θ.2 -
        (∫ t in (1 : ℝ)..r, outgoingTraceRoot J Λ m t) / ε : ℝ) : ℂ) * Complex.I +
        ((if a = 0 then m.val.1 else m.val.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold outerChartTurn
    fin_cases a <;> simp <;> ring
  rw [h]
  exact Complex.exp_periodic.int_mul _ _

theorem outerChartTorusOn_trace (J : ℕ) (c : (ℝ × ℝ) → OutgoingLabel → ℂ) :
    OuterChartTorusOn ε (outerChartTrace J Λ ε c) := by
  intro x _ a
  have hr : (x + outerChartTurn a).1 = x.1 := add_zero _
  have hy : (x + outerChartTurn a).2.1 = x.2.1 := add_zero _
  have hθ : (x + outerChartTurn a).2.2 = x.2.2 + (outerChartTurn a).2.2 := rfl
  unfold outerChartTrace outgoingTraceSeries
  rw [hr, hy, hθ]
  simp only [trace_turn]

private theorem mean_phase_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Periodic f (2 * Real.pi)) (hm : (∫ u in (0 : ℝ)..2 * Real.pi, f u) = 0) (a : ℝ)
    {b : ℤ} (hb : b ≠ 0) (c : ℝ) :
    angularMean (fun θ ↦ f (a * θ.1 + c + (b : ℝ) * θ.2)) = 0 := by
  have hi (z : ℝ) : (∫ t in (0 : ℝ)..2 * Real.pi, f (z + (b : ℝ) * t)) = 0 := by
    rw [intervalIntegral.integral_comp_add_mul f (Int.cast_ne_zero.mpr hb)]
    simp only [mul_zero, add_zero, ← zsmul_eq_mul]
    rw [hp.intervalIntegral_add_zsmul_eq b z (fun _ _ ↦ hf.intervalIntegrable _ _)]
    have hh := hp.intervalIntegral_add_eq z 0
    rw [zero_add, hm] at hh
    rw [hh, zsmul_zero, smul_zero]
  simp only [angularMean, hi, intervalIntegral.integral_zero, zero_div]

namespace OuterChartInputBounds

variable {P : Type*} {ε : P → ℝ} {I : P → OuterChartInput} (h : OuterChartInputBounds ε I)
  (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
include h hN hΛ

private theorem wave_periodic (i : P) (a : AngularIndex N) {t : ℝ} (ht : t ≤ 1) (y : ℝ × ℝ) :
    Periodic (fun z ↦ outgoingIncidentWave (angularTemporal N a) (angularWaveVector N Λ a)
      (incidentAmplitude N Λ (I i).lam) (t, y, z)) (2 * Real.pi) := by
  have hn := (outerChartAngular_pos hN hΛ a).1
  intro z
  dsimp only
  rw [outgoingIncidentWave_eq_outerChart hn.ne' ht (abs_outerChartAngular_slope_le hN hΛ h.envelopes a i ht _),
    outgoingIncidentWave_eq_outerChart hn.ne' ht (abs_outerChartAngular_slope_le hN hΛ h.envelopes a i ht _)]
  exact periodic_outerChartWaveProfile _ _ z

private theorem primitive_periodic (i : P) (a : AngularIndex N) {t : ℝ} (ht : t ≤ 1) (y : ℝ × ℝ) :
    Periodic (fun z ↦ outgoingAngularPrimitive N Λ (I i).lam a (t, y, z)) (2 * Real.pi) := by
  have hn := (outerChartAngular_pos hN hΛ a).1
  intro z
  unfold outgoingAngularPrimitive
  dsimp only
  rw [outgoingIncidentPrimitive_eq_outerChart hn.ne' ht
    (abs_outerChartAngular_slope_le hN hΛ h.envelopes a i ht _), outgoingIncidentPrimitive_eq_outerChart
      hn.ne' ht (abs_outerChartAngular_slope_le hN hΛ h.envelopes a i ht _)]
  exact periodic_outerChartPrimitiveProfile _ _ z

/-- The leading velocity is periodic in the angles. -/
theorem lead_torus (i : P) : OuterChartTorusOn (ε i) (outerChartLead N Λ (ε i) (I i)) :=
  OuterChartTorusOn.sum Finset.univ fun a _ ↦ outerChartTorusOn_chart (g := outerChartSingle
    (outgoingIncidentWave (angularTemporal N a) (angularWaveVector N Λ a)
      (incidentAmplitude N Λ (I i).lam)))
    (fun p hp ↦ h.wave_periodic hN hΛ i a hp.2.le p.2.1) (fun _ _ _ ↦ rfl) a a

private theorem pair_torus (i : P) (a b : AngularIndex N) :
    OuterChartTorusOn (ε i) fun x ↦ outgoingPairProfile N Λ (I i).lam a b
      (outgoingPairChart N Λ (ε i) 1 a b x) := by
  refine outerChartTorusOn_chart (fun p hp z ↦ ?_) (fun p hp z ↦ ?_) a b
  · have h₁ := h.wave_periodic hN hΛ i a hp.2.le p.2.1 z
    have h₂ := h.primitive_periodic hN hΛ i a hp.2.le p.2.1 z
    exact congrArg₂ (fun u v ↦ _ * (u * _ + v * _)) h₁ h₂
  · have h₁ := h.wave_periodic hN hΛ i b hp.2.le p.2.1 z
    have h₂ := h.primitive_periodic hN hΛ i b hp.2.le p.2.1 z
    exact congrArg₂ (fun u v ↦ _ * (_ * v + _ * u)) h₁ h₂

/-- The outgoing potential is periodic in the angles. -/
theorem potential_torus (i : P) : OuterChartTorusOn (ε i) (outerChartPotential N Λ (ε i) (I i)) := by
  rw [outerChartPotential_eq]
  have h₀ : OuterChartTorusOn (ε i) fun x ↦ (ε i / 2 * x.1 + 0) + (I i).mean x.2.1 := fun x _ a ↦ by
    have hr : (x + outerChartTurn a).1 = x.1 := add_zero _
    have hy : (x + outerChartTurn a).2.1 = x.2.1 := add_zero _
    dsimp only
    rw [hr, hy]
  have h₁ : OuterChartTorusOn (ε i) fun x ↦ ∑ a : AngularIndex N, outgoingAngularPrimitive N Λ
      (I i).lam a (1 + ε i * x.1, x.2.1, outgoingAngularPhase N Λ (ε i) a (1 + ε i * x.1) x.2.2) :=
    OuterChartTorusOn.sum Finset.univ fun a _ ↦ outerChartTorusOn_chart
      (g := outerChartSingle (outgoingAngularPrimitive N Λ (I i).lam a))
      (fun p hp ↦ h.primitive_periodic hN hΛ i a hp.2.le p.2.1) (fun _ _ _ ↦ rfl) a a
  have h₂ : OuterChartTorusOn (ε i) fun x ↦
      outgoingMixedPotential N Λ (I i).lam (ε i) (1 + ε i * x.1) x.2.1 x.2.2 := by
    refine ((OuterChartTorusOn.sum (Finset.univ : Finset (AngularIndex N)).offDiag fun p _ ↦
      h.pair_torus hN hΛ i p.1 p.2).map₂ (OuterChartTorusOn.const 0) fun u _ ↦ u / 2).congr
        fun x _ ↦ ?_
    dsimp only
    unfold outgoingMixedPotential
    congr!
  exact ((h₀.map₂ h₁ fun u v ↦ u + ε i ^ 2 * v).map₂ h₂ fun u v ↦ u + ε i ^ 3 * v).map₂
    ((outerChartTorusOn_trace (10 * N) ((I i).c false)).map₂ (outerChartTorusOn_trace (10 * N) ((I i).c true))
      fun u v ↦ ε i ^ 3 * u + ε i ^ 4 * v) fun u v ↦ u + v

/-- The outgoing velocity is periodic in the angles. -/
theorem velocity_torus (i : P) : OuterChartTorusOn (ε i) (outerChartVelocity N Λ (ε i) (I i)) :=
  (((h.potential_torus hN hΛ i).dir outgoingFlatRadial).map₂ (OuterChartTorusOn.const 0)
    fun u _ ↦ 2 / ε i * u).congr fun _ hx ↦
      (h.velocity_eq hN hΛ i (outerChartJetDomain_subset _ hx)).symm

/-- The velocity correction is periodic in the angles. -/
theorem correction_torus (i : P) : OuterChartTorusOn (ε i) (outerChartCorrection N Λ (ε i) (I i)) := by
  have hε := (h.small i).1.ne'
  refine ((h.velocity_torus hN hΛ i).map₂ (h.lead_torus hN hΛ i)
    fun u v ↦ (u - 1 - ε i * v) / ε i ^ 2).congr fun x _ ↦ ?_
  unfold outerChartVelocity
  dsimp only
  field_simp
  ring

/-- The remainder in the flat equation is periodic in the angles if the velocity does not
vanish. -/
theorem remainder_torus (i : P) (hv : ∀ x ∈ outerChartJetDomain (ε i),
    outerChartVelocity N Λ (ε i) (I i) x ≠ 0) : OuterChartTorusOn (ε i) (outerChartRemainder N Λ (ε i) (I i)) := by
  have hε := (h.small i).1.ne'
  let I₀ : P → OuterChartInput := fun i ↦ ⟨(I i).lam, fun _ ↦ 0, (I i).source, (I i).c, univ, fun _ ↦ 0⟩
  have hz (n : ℕ) (y : ℝ × ℝ) : ‖iteratedFDeriv ℝ n (fun _ : ℝ × ℝ ↦ (0 : ℝ)) y‖ ≤ 0 := by
    rw [iteratedFDeriv_fun_zero]
    exact norm_zero.le
  have h' : OuterChartInputBounds ε I₀ :=
    { small := h.small
      envelopes := h.envelopes
      mean := fun _ ↦ contDiff_const
      isOpen_disk := fun _ ↦ isOpen_univ
      laplacian := fun j y _ ↦ by
        change (ε j ^ 2)⁻¹ * outerChartSlowLaplacian (fun _ ↦ 0) y = 0
        simp [outerChartSlowLaplacian]
      bend := fun _ ↦ contDiff_const
      bend_jets := fun m ↦ ⟨0, fun _ y ↦ hz m y⟩
      source := h.source
      traces := h.traces }
  have h₀ : OuterChartTorusOn (ε i) (outerChartRemainder N Λ (ε i) (I₀ i)) := by
    refine (((h'.potential_torus hN hΛ i).residual (10 * N) Λ (ε i ^ 2 * (I₀ i).source)).map₂
      (OuterChartTorusOn.const 0) fun u _ ↦ (ε i ^ 2)⁻¹ * u).congr fun x hx ↦ ?_
    dsimp only
    rw [h'.residual_eq hN hΛ i hx (mem_univ _) (hv x hx),
      inv_mul_cancel_left₀ (pow_ne_zero 2 hε)]
  have h₁ : OuterChartTorusOn (ε i) fun x ↦ (I i).bend x.2.1 := fun x _ a ↦ by
    have hy : (x + outerChartTurn a).2.1 = x.2.1 := add_zero _
    dsimp only
    rw [hy]
  refine (h₀.map₂ h₁ fun u v ↦ u + v / 2).congr fun x _ ↦ ?_
  have h₂ : outerChartRemainder N Λ (ε i) (I i) x =
      outerChartRemainder N Λ (ε i) (I₀ i) x - 0 / 2 + (I i).bend x.2.1 / 2 := by
    unfold outerChartRemainder outerChartVelocity outerChartLead outerChartLeadFast
      outerChartLeadSlow outerChartCorrection
    dsimp only [I₀]
    ring
  rw [h₂, zero_div, sub_zero]

/-- The leading velocity has zero torus mean at each radius and slow position. -/
theorem lead_mean (i : P) {r : ℝ} (hr : 1 + ε i * r ∈ Ioo (-1 : ℝ) 1) (y : ℝ × ℝ) :
    angularMean (fun θ ↦ outerChartLead N Λ (ε i) (I i) (r, y, θ)) = 0 := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (2457600 : ℕ)).trans hN
  have hc (a : AngularIndex N) : Continuous fun z ↦ outgoingIncidentWave (angularTemporal N a)
      (angularWaveVector N Λ a) (incidentAmplitude N Λ (I i).lam) (1 + ε i * r, y, z) := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    have hs := OuterChartPairBounded.contDiffAt (h.wave_bounded (n := 0) hN hΛ a) i
      (p := (1 + ε i * r, y, z, 0)) hr
    exact hs.continuousAt.comp (f := fun z : ℝ ↦ ((1 + ε i * r, y, z, 0) : OutgoingPairPoint))
      (by fun_prop)
  have hc' (a : AngularIndex N) : Continuous fun θ : ℝ × ℝ ↦
      outgoingAngularPhase N Λ (ε i) a (1 + ε i * r) θ := by
    unfold outgoingAngularPhase angularPhase
    fun_prop
  unfold outerChartLead qOut
  dsimp only
  rw [angularMean_sum (f := fun a θ ↦ outgoingIncidentWave (angularTemporal N a)
    (angularWaveVector N Λ a) (incidentAmplitude N Λ (I i).lam) (1 + ε i * r, y,
      outgoingAngularPhase N Λ (ε i) a (1 + ε i * r) θ)) _ fun a _ ↦ (hc a).comp (hc' a)]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have he (θ : ℝ × ℝ) : outgoingAngularPhase N Λ (ε i) a (1 + ε i * r) θ =
      ((angularLabel N a).1 : ℝ) * θ.1 + (angularOffset N a -
        (∫ t in (1 : ℝ)..1 + ε i * r, outgoingAngularRoot N Λ a t) / ε i) +
          ((angularLabel N a).2 : ℝ) * θ.2 := by
    unfold outgoingAngularPhase angularPhase
    ring
  simp_rw [he]
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hm := (interior_subset (mem_outgoingPrimitiveRegion_of_angular (y := y) (θ := 0) hN hΛR
    (h.envelopes.range i) a hr.2.le)).2 0
  exact mean_phase_eq_zero (hc a) (h.wave_periodic hN hΛ i a hr.2.le y)
    (outgoingIncidentWave_periodic_mean hm).2 _ (angular_label_snd_pos hN₁ a).ne' _

end OuterChartInputBounds

end NLW
