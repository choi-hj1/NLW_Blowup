module

public import NLW.Acoustic.VanishCloseMeasureTransportSigned
public import NLW.Acoustic.VanishClosePositiveBasic

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import NLW.Acoustic.VanishCloseLowActualFailureNull
import NLW.Acoustic.VanishCloseLowActualNullSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The basic pair along a sequence with a metric root has no mass at small magnitudes

Section 8.11 and Section 8.8, Lemma 8.11. If the low norm tends to zero, then the limits of the
displacement have no mass at small magnitudes.

* `MeasureTransportRootData.lowActual_slow_slots_eq_zero`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer κ β₀ r δ K₀ K K' : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {h : ℕ → ℝ}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
  {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} {v : ℕ → CT → ℂ} {μ μ' : Fin 4 → Measure (Carrier outer)}

/-- The displacement along a sequence whose low norm tends to zero: its measure vanishes at slots below a level which
depends on the ellipticity of the comparison metric only. -/
theorem MeasureTransportRootData.lowActual_slow_slots_eq_zero
    (A : MeasureTransportRootData outer κ β₀ r δ B b h phase S D g v K₀ K μ) (ho : 0 < outer)
    (hbr : ∀ n, adjointBracketNorm (v n) ≤ 1) {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop) {Y : ℕ → ST → ℂ}
    (A' : MeasureTransportSlow ho B (fun n ↦ carrierScale (h (τ n)) δ) (fun n ↦ phase (τ n)) (fun n ↦ h (τ n)) K'
        (fun n ↦ rowsBracketField (v (τ n))) Y μ') {s : ℝ} (hs : s < 1)
    (hsκ : s / (1 - s) < √(min 1 κ) * (1 / (4 * Real.pi)) / 2) : μ' 0 {x | x.val.2.2.2.1 < s} = 0 := by
  have := A'.finite 0
  have hlow : Tendsto (fun n ↦ lpNorm ({x : ST | carrierScale (h (τ n)) δ x.1 * japaneseBracket x.2 <
      1 / (4 * Real.pi)}.indicator (rowsBracketField (v (τ n)))) 2 MST) atTop (𝓝 0) := by
    have hz := (A.low.comp hτ).const_mul 2
    rw [mul_zero] at hz
    exact squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ lpNorm_lowActual_bracket_low_le (A.scale_mem (τ n)).1
      (A.test (τ n))) hz
  refine lowActual_measure_slots_eq_zero (ho := ho) A.frame.pos (by positivity [Real.pi_pos]) A.frame.smooth
    A.frame.lower A'.phase_measurable A'.phase_mem A'.scale_measurable
    (fun n t ↦ (mul_pos (A.scale_mem (τ n)).1 (Real.exp_pos _)).le)
    (N := fun n t ↦ max 1 (Real.log (1 / carrierScale (h (τ n)) δ t)))
    (fun n ↦ measurable_const.max ((measurable_const.div (A'.scale_measurable n)).log))
    (fun n t ↦ zero_lt_one.trans_le (le_max_left _ _)) A'.small (fun n t ht ↦ (A'.scale n t ht.le).2)
    (fun n ↦ (A'.first n).measurable)
    (graph_join_large_bracket_escape (fun n ↦ A.test (τ n)) (fun n ↦ hbr (τ n)) (A.mass.comp hτ))
    (fun n x hx ↦ ?_) hlow (fun hq ↦ A'.limit 0 hq) hs hsκ
  by_contra ht
  refine hx ?_
  change scalarBracketFrequency x.2 • scalarSpatialFourier (v (τ n)) (x.1, x.2) = 0
  rw [graph_join_signed_fourier_zero (A.test (τ n)) (not_lt.mp ht), smul_zero]

end NLW
