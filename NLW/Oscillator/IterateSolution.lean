module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Sums of iterates for complex linear differential equations -/

public section

open Nat

namespace NLW

/-- If the successive iterates have the prescribed derivatives and factorial bounds on a bounded
open set, their sum solves the complex linear equation there with initial value `v` at `z₀`. -/
theorem iterate_tsum_solves_linear_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {K : ℝ} (hK : 0 ≤ K) {A : ℂ → E →L[ℂ] E} (hA : ∀ z ∈ U, ‖A z‖ ≤ K)
    {F : ℕ → ℂ → E} {v : E} (hF₀ : F 0 = fun _ => v)
    (hFbase : ∀ n, F (n + 1) z₀ = 0)
    (hFderiv : ∀ n z, z ∈ U → HasDerivAt (F (n + 1)) (A z (F n z)) z)
    (hFbound : ∀ n z, z ∈ U → ‖F n z‖ ≤ ‖v‖ * (K * ‖z - z₀‖) ^ n / n !) :
    (∀ z ∈ U, HasDerivAt (fun w => ∑' n, F n w) (A z (∑' n, F n z)) z) ∧
      (∑' n, F n z₀) = v := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z₀).mp hUb
  let majorant (n : ℕ) : ℝ := ‖v‖ * ((K * R) ^ n / n !)
  have hmajorant : Summable majorant := (Real.summable_pow_div_factorial (K * R)).mul_left ‖v‖
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖F n w‖ ≤ majorant n := by
    have hwR : ‖w - z₀‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hR hw
    have hpow := pow_le_pow_left₀ (mul_nonneg hK (norm_nonneg (w - z₀)))
      (mul_le_mul_of_nonneg_left hwR hK) n
    refine (hFbound n w hw).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) (norm_nonneg v)
  have hsum (w : ℂ) (hw : w ∈ U) : Summable (fun n => F n w) :=
    hmajorant.of_norm_bounded (fun n => hbound n w hw)
  have hsplit (w : ℂ) (hw : w ∈ U) : (∑' n, F n w) = v + ∑' n, F (n + 1) w := by
    rw [(hsum w hw).tsum_eq_zero_add, hF₀]
  constructor
  · intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    have hzball : z ∈ Metric.ball z r := Metric.mem_ball_self hr
    have htail : Summable (fun n => F (n + 1) z) :=
      (summable_nat_add_iff 1).2 (hsum z hz)
    have hderivBound (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball z r) :
        ‖A w (F n w)‖ ≤ K * majorant n :=
      ((A w).le_opNorm (F n w)).trans <|
        (mul_le_mul_of_nonneg_right (hA w (hball hw)) (norm_nonneg _)).trans <|
          mul_le_mul_of_nonneg_left (hbound n w (hball hw)) hK
    have htailDeriv := hasDerivAt_tsum_of_isPreconnected (hmajorant.mul_left K)
      Metric.isOpen_ball (convex_ball z r).isPreconnected
      (fun n w hw => hFderiv n w (hball hw)) hderivBound hzball htail hzball
    rw [← (A z).map_tsum (hsum z hz)] at htailDeriv
    apply ((hasDerivAt_const_add_iff v).2 htailDeriv).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hsplit w hw
  · rw [hsplit z₀ hz₀]
    simp only [hFbase, tsum_zero, add_zero]

end NLW
