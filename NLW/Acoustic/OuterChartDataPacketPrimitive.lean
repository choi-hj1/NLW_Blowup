module

public import NLW.Acoustic.OuterChartDataSeedEntry
public import NLW.Angular.LayerActualMotionJets

import NLW.Angular.InwardTiltFourier
import NLW.Angular.OutgoingGraphCoefficients
import Mathlib.Algebra.Ring.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two forms of the outgoing time primitive

Section 4.1: the function `Q^out = ∂_Ω⁻¹ q^out` is defined by the Fourier series on the angle torus.
It is also the sum of the primitives of the single waves with the ratios of the frequencies as
factors. Both are primitives of the leading outgoing velocity in the time direction with zero torus
mean, and the time direction has irrational slope, so they agree for `κ < 1`.
-/

public section

namespace NLW

open Set Filter Function
open scoped BigOperators Topology ContDiff

variable {N Λ : ℕ} {l : ℝ × ℝ → ℝ}

private theorem phase_turn (e : ℝ) (a : AngularIndex N) (r : ℝ) (θ : ℝ × ℝ) (k : Fin 2) :
    outgoingAngularPhase N Λ e a r (θ + (outerChartTurn k).2.2) =
      outgoingAngularPhase N Λ e a r θ +
        ((if k = 0 then (angularLabel N a).1 else (angularLabel N a).2 : ℤ) : ℝ) *
          (2 * Real.pi) := by
  unfold outgoingAngularPhase angularPhase outerChartTurn
  fin_cases k <;> simp <;> ring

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

section Terms

variable (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hl : ContDiff ℝ ∞ l) (hr : ∀ y, l y ∈ Icc (0 : ℝ) 1)
include hN hΛ hl hr

private theorem term_props (a : AngularIndex N) {κ : ℝ} (hκ : κ ≤ 1) (y : ℝ × ℝ) :
    (Continuous fun z ↦ outgoingAngularPrimitive N Λ l a (κ, y, z)) ∧
      Periodic (fun z ↦ outgoingAngularPrimitive N Λ l a (κ, y, z)) (2 * Real.pi) ∧
        (∫ z in (0 : ℝ)..2 * Real.pi, outgoingAngularPrimitive N Λ l a (κ, y, z)) = 0 := by
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hm (z : ℝ) := mem_outgoingPrimitiveRegion_of_angular (y := y) (θ := z) hN hΛR hr a hκ
  have hA := outerChart_contDiff_incidentAmplitude (N := N) (Λ := (Λ : ℝ)) hl
  have hn := (outerChartAngular_pos hN hΛ a).1.ne'
  refine ⟨continuous_iff_continuousAt.mpr fun z ↦ ?_,
    periodic_outgoingIncidentPrimitive hn hA (hm 0),
      integral_outgoingIncidentPrimitive_eq_zero hn hA (hm 0)⟩
  have h₁ := contDiffAt_outgoingAngularPrimitive (y := y) (θ := z) hN hΛR hl hr a hκ
  exact h₁.continuousAt.comp (f := fun z : ℝ ↦ ((κ, y, z) : ℝ × (ℝ × ℝ) × ℝ)) (by fun_prop)

/-- The sum of the wave primitives as a function on the angle torus with zero mean. -/
private theorem sum_props {e x : ℝ} (hx : 1 + e * x ≤ 1) (y : ℝ × ℝ) :
    (Continuous fun θ ↦ layerActualOutgoingPrimitive N Λ l e ((x, y), θ)) ∧
      (∀ θ k, layerActualOutgoingPrimitive N Λ l e ((x, y), θ + (outerChartTurn k).2.2) =
        layerActualOutgoingPrimitive N Λ l e ((x, y), θ)) ∧
        angularMean (fun θ ↦ layerActualOutgoingPrimitive N Λ l e ((x, y), θ)) = 0 := by
  have ht (a : AngularIndex N) := term_props hN hΛ hl hr a hx y
  have hph (a : AngularIndex N) : Continuous fun θ : ℝ × ℝ ↦
      outgoingAngularPhase N Λ e a (1 + e * x) θ := by
    unfold outgoingAngularPhase angularPhase
    fun_prop
  have hc (a : AngularIndex N) : Continuous fun θ : ℝ × ℝ ↦
      (-2 * outgoingAngularRoot N Λ a (1 + e * x) / angularTemporal N a) *
        outgoingAngularPrimitive N Λ l a
          (1 + e * x, y, outgoingAngularPhase N Λ e a (1 + e * x) θ) :=
    continuous_const.mul ((ht a).1.comp (hph a))
  refine ⟨continuous_finsetSum _ fun a _ ↦ hc a, fun θ k ↦ Finset.sum_congr rfl fun a _ ↦ ?_, ?_⟩
  · dsimp only
    rw [phase_turn]
    exact congrArg (_ * ·) ((ht a).2.1.int_mul _ _)
  · unfold layerActualOutgoingPrimitive
    dsimp only
    rw [angularMean_sum (f := fun a θ ↦ (-2 * outgoingAngularRoot N Λ a (1 + e * x) /
      angularTemporal N a) * outgoingAngularPrimitive N Λ l a
        (1 + e * x, y, outgoingAngularPhase N Λ e a (1 + e * x) θ)) _ fun a _ ↦ hc a]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [angularMean_const_mul]
    have he (θ : ℝ × ℝ) : outgoingAngularPhase N Λ e a (1 + e * x) θ =
        ((angularLabel N a).1 : ℝ) * θ.1 + (angularOffset N a -
          (∫ t in (1 : ℝ)..1 + e * x, outgoingAngularRoot N Λ a t) / e) +
            ((angularLabel N a).2 : ℝ) * θ.2 := by
      unfold outgoingAngularPhase angularPhase
      ring
    simp_rw [he]
    rw [mean_phase_eq_zero (ht a).1 (ht a).2.1 (ht a).2.2 _
      (angular_label_snd_pos (by omega) a).ne' _, mul_zero]

end Terms

/-- For `κ < 1` the sum of the wave primitives is the Fourier primitive `∂_Ω⁻¹ q^out`. The envelope
is smooth with values in `[0, 1]` and has bounded derivatives. -/
theorem layerActualOutgoingPrimitive_eq_outerPrimitive (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hl : ContDiff ℝ ∞ l) (hr : ∀ y, l y ∈ Icc (0 : ℝ) 1)
    (hb : ∀ m : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ m l y‖ ≤ C) {e x : ℝ} (he : 0 < e ∧ e ≤ 1)
    (hx : -2 < x) (hx₀ : x < 0) (y θ : ℝ × ℝ) :
    layerActualOutgoingPrimitive N Λ l e ((x, y), θ) =
      outerPrimitive (10 * N) e (outerChartFlatSource N Λ l e) (-(e * x), (y, θ)) := by
  have hE : OuterChartEnvelopes fun _ : Unit ↦ l :=
    ⟨fun _ ↦ hl, fun _ ↦ hr, fun m ↦ (hb m).imp fun _ hC _ ↦ hC⟩
  have hB := outerChartBare_bounds (ε := fun _ : Unit ↦ e) (fun _ ↦ he) hE
  have hj (θ : ℝ × ℝ) : ((x, (y, θ)) : OutgoingJetPoint) ∈ outerChartJetDomain e := by
    change 1 + e * x ∈ Ioo (-1 : ℝ) 1
    constructor <;> nlinarith [he.1, he.2]
  have hx₁ : 1 + e * x ≤ 1 := (hj 0).2.le
  let M : OuterChartPoint → ℝ := fun z ↦
    outerChartLead N Λ e (outerChartBare l) (x, (y, z.2.2))
  have hM : ContDiff ℝ ∞ M := contDiff_iff_contDiffAt.mpr fun z ↦
    ContDiffAt.comp (g := outerChartLead N Λ e (outerChartBare l))
      (f := fun z : OuterChartPoint ↦ ((x, (y, z.2.2)) : OutgoingJetPoint)) z
      (OuterChartScaledBounded.contDiffAt (hB.lead_bounded (n := 0) hN hΛ) () (hj z.2.2))
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd.snd)).contDiffAt
  have hL := hB.lead_torus hN hΛ ()
  have hMp : OuterChartPeriodic M := by
    refine ⟨fun t y' b a ↦ ?_, fun t y' a b ↦ ?_⟩
    · have h₁ := hL _ (hj (a, b)) 0
      have h₂ : ((x, (y, (a, b))) : OutgoingJetPoint) + outerChartTurn 0 =
          (x, (y, (a + 2 * Real.pi, b))) := by simp [outerChartTurn]
      rw [h₂] at h₁
      exact h₁
    · have h₁ := hL _ (hj (a, b)) 1
      have h₂ : ((x, (y, (a, b))) : OutgoingJetPoint) + outerChartTurn 1 =
          (x, (y, (a, b + 2 * Real.pi))) := by simp [outerChartTurn]
      rw [h₂] at h₁
      exact h₁
  let s := -(e * x)
  have hJ : 0 < 10 * N := by omega
  let Φ : ℝ × ℝ → ℝ := fun θ ↦ outerPrimitive (10 * N) e M (s, (y, θ))
  have hΦs : ContDiff ℝ ∞ (outerPrimitive (10 * N) e M) := contDiff_outerPrimitive hM hMp
  have hΦc : Continuous Φ := hΦs.continuous.comp (by fun_prop)
  have hΦp : OuterChartPeriodic (outerPrimitive (10 * N) e M) := outerPrimitive_periodic
  have hout (θ : ℝ × ℝ) : outerPrimitive (10 * N) e (outerChartFlatSource N Λ l e)
      (s, (y, θ)) = Φ θ := by
    refine outerChart_outerPrimitive_congr he.1.ne' fun α ↦ ?_
    change outerChartLead N Λ e (outerChartBare l) (-(-(e * x)) / e, (y, α)) = _
    rw [neg_neg, mul_div_cancel_left₀ _ he.1.ne']
  obtain ⟨hc, hturn, hmean⟩ := sum_props hN hΛ hl hr hx₁ y
  let g : ℝ × ℝ → ℝ := fun θ ↦ layerActualOutgoingPrimitive N Λ l e ((x, y), θ) - Φ θ
  have hg : Continuous g := hc.sub hΦc
  have hp₁ : Periodic g (2 * Real.pi, 0) := fun θ ↦ by
    have h₁ := hturn θ 0
    have h₂ := hΦp.first s y θ.2 θ.1
    have e₁ : (outerChartTurn 0).2.2 = ((2 * Real.pi, 0) : ℝ × ℝ) := by simp [outerChartTurn]
    have e₂ : θ + ((2 * Real.pi, 0) : ℝ × ℝ) = (θ.1 + 2 * Real.pi, θ.2) :=
      Prod.ext rfl (add_zero _)
    rw [e₁] at h₁
    change _ - Φ (θ + (2 * Real.pi, 0)) = _
    rw [h₁]
    change _ - outerPrimitive (10 * N) e M (s, (y, θ + (2 * Real.pi, 0))) = _
    rw [e₂]
    exact congrArg (_ - ·) h₂
  have hp₂ : Periodic g (0, 2 * Real.pi) := fun θ ↦ by
    have h₁ := hturn θ 1
    have h₂ := hΦp.second s y θ.1 θ.2
    have e₁ : (outerChartTurn 1).2.2 = ((0, 2 * Real.pi) : ℝ × ℝ) := by simp [outerChartTurn]
    have e₂ : θ + ((0, 2 * Real.pi) : ℝ × ℝ) = (θ.1, θ.2 + 2 * Real.pi) :=
      Prod.ext (add_zero _) rfl
    rw [e₁] at h₁
    change _ - Φ (θ + (0, 2 * Real.pi)) = _
    rw [h₁]
    change _ - outerPrimitive (10 * N) e M (s, (y, θ + (0, 2 * Real.pi))) = _
    rw [e₂]
    exact congrArg (_ - ·) h₂
  have hm : outerMean M (s, (y, 0)) = 0 := hB.lead_mean hN hΛ () (hj 0) y
  have hw : angularTime N = (1 / ((10 * N : ℕ) : ℝ), √2 / ((10 * N : ℕ) : ℝ)) := by
    simp only [angularTime, Nat.cast_mul, Nat.cast_ofNat]
  have hd (θ : ℝ × ℝ) : HasDerivAt (fun t : ℝ ↦ g (θ + t • angularTime N)) 0 0 := by
    have h₁ := hasDerivAt_layerActualOutgoingPrimitive_time hN (by omega : 0 < Λ) hl hr e x hx₁
      y θ
    have h₂ := outerDir_outerPrimitive hJ he.1.ne' hM hMp (s, (y, θ))
    have h₃ : outerMean M (s, (y, θ)) = 0 := hm
    rw [h₃, sub_zero, ← hw] at h₂
    have h₄ : HasDerivAt (fun t : ℝ ↦ Φ (θ + t • angularTime N)) (M (s, (y, θ))) 0 := by
      have h₅ := (hΦs.differentiable (by simp) (s, (y, θ))).hasFDerivAt
      have h₆ := ((hasDerivAt_id (0 : ℝ)).smul_const (angularTime N)).const_add θ
      rw [one_smul] at h₆
      have h₇ := h₅.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) s).prodMk
        ((hasDerivAt_const (0 : ℝ) y).prodMk h₆)) (by rw [id, zero_smul, add_zero])
      exact h₇.congr_deriv h₂
    refine (h₁.sub h₄).congr_deriv ?_
    change qOut N Λ l e (1 + e * x) y θ - outerChartLead N Λ e (outerChartBare l) (x, (y, θ)) = 0
    exact sub_self _
  have hconst (θ : ℝ × ℝ) : g θ = g 0 :=
    outgoing_eq_const_of_time_deriv_eq_zero (by omega) hg hp₁ hp₂ hd θ
  have hΦm : angularMean Φ = 0 := outerChart_outerMean_outerPrimitive hJ hM hMp (s, (y, 0))
  have hg₀ : angularMean g = 0 := by
    change angularMean (fun θ ↦ layerActualOutgoingPrimitive N Λ l e ((x, y), θ) - Φ θ) = 0
    rw [angularMean_sub hc hΦc, hmean, hΦm, sub_zero]
  have hg₁ : g 0 = 0 := by
    have h₁ : g = fun _ ↦ g 0 := funext hconst
    rw [h₁, angularMean_const] at hg₀
    exact hg₀
  rw [hout]
  exact sub_eq_zero.mp ((hconst θ).trans hg₁)

end NLW
