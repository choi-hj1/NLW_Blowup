module

public import NLW.Statement
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NLW.Cauchy.Alternative
import NLW.Physical.LocalObstruction
import NLW.Physical.Profile

/-! # Transferring a singular local cone profile to forward Cauchy data -/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

/-- A smooth local solution with unbounded axis values at the cone endpoint
gives compactly supported data with the same initial traces on the closed cone
base. These data yield a forward solution with lifespan at most the cone height,
spatially unbounded limsup, and no longer smooth extension. -/
theorem exists_forward_blowup_of_unbounded_local_wave
    {p : ℕ} (hp : 1 ≤ p) {T : ℝ} {f : ℝ → Space → ℝ} {U : Set (ℝ × Space)}
    (hT : 0 < T) (hU : IsOpen U)
    (hcone : {y : ℝ × Space | y.1 ∈ Ico 0 T ∧ ‖y.2‖ ≤ T - y.1} ⊆ U)
    (hf : ContDiffOn ℝ ∞ (uncurry f) U)
    (hfPDE : ∀ t ∈ Ioo 0 T, ∀ x, ‖x‖ < T - t →
      deriv (fun s => deriv (f · x) s) t - Laplacian.laplacian (f t) x + f t x ^ p = 0)
    (hunbounded : ∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Ico 0 T, T - δ < t ∧ M < |f t 0|) :
    ∃ (u₀ u₁ : Space → ℝ) (S : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      EqOn u₀ (f 0) (closedBall 0 T) ∧
      EqOn u₁ (fun x => deriv (f · x) 0) (closedBall 0 T) ∧
      0 < S ∧ S ≤ T ∧ IsForwardSolution p u₀ u₁ S u ∧
      (¬ ∃ (A : ℝ) (v : ℝ → Space → ℝ),
        S < A ∧ IsForwardSolution p u₀ u₁ A v ∧
        ∀ t ∈ Ico 0 S, ∀ x, v t x = u t x) ∧
      (∀ M δ : ℝ, 0 < δ →
        ∃ t ∈ Ico 0 S, S - δ < t ∧ ∃ x, M < |u t x|) := by
  obtain ⟨u₀, u₁, hu₀, hc₀, hu₁, hc₁, hdata₀, hdata₁, hbound, _⟩ :=
    exists_compactly_supported_data_with_lifespan_le_of_local_wave
      hT hU hcone hf hfPDE hunbounded
  rcases forward_solution_or_finite_time_blowup hp (add_pos hT zero_lt_one) hu₀ hu₁ hc₀ hc₁ with
    ⟨u, hu⟩ | ⟨S, u, hS, _, hu, hno, hlimsup⟩
  · exact (not_le_of_gt (lt_add_of_pos_right T zero_lt_one) (hbound (T + 1) u hu)).elim
  · exact ⟨u₀, u₁, S, u, hu₀, hc₀, hu₁, hc₁, hdata₀, hdata₁, hS, hbound S u hu,
      hu, hno, hlimsup⟩

/-- If a smooth local wave on the cone realizes the oscillatory axis profile
with the stated error bound, its initial traces give compactly supported data
with a nonextendible forward solution and unbounded spatial supremum limsup. -/
theorem exists_forward_blowup_of_local_axis_profile
    {p : ℕ} (hp : 1 ≤ p) {T : ℝ} {f : ℝ → Space → ℝ} {U : Set (ℝ × Space)}
    (hT : 0 < T) (hU : IsOpen U)
    (hcone : {y : ℝ × Space | y.1 ∈ Ico 0 T ∧ ‖y.2‖ ≤ T - y.1} ⊆ U)
    (hf : ContDiffOn ℝ ∞ (uncurry f) U)
    (hfPDE : ∀ t ∈ Ioo 0 T, ∀ x, ‖x‖ < T - t →
      deriv (fun s => deriv (f · x) s) t - Laplacian.laplacian (f t) x + f t x ^ p = 0)
    {δ h α c τ Cs C : ℝ} {P m error s : ℝ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hα : 0 < α) (hc : 0 < c) (hτ : 0 < τ)
    (hperiod : Function.Periodic P τ) (hP : 0 < P 0)
    (hm : ∀ᶠ a in atTop, c * Real.exp a ≤ m a)
    (hC : 0 ≤ C)
    (herror : ∀ᶠ a in atTop, |error a| ≤
      C * ((h * Real.exp (-δ * a)) ^ 2 +
        (h * Real.exp (-δ * a)) ^ (-20 : ℝ) * Real.exp (-100 * δ * a)))
    (hs : ∀ᶠ a in atTop, a - Cs ≤ s a)
    (hrealized : ∀ᶠ a in atTop, f (T - Real.exp (-s a)) 0 =
      (m a / (h * Real.exp (-δ * a))) ^ α *
        (P (1 / (δ * (h * Real.exp (-δ * a)))) + error a)) :
    ∃ (u₀ u₁ : Space → ℝ) (S : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      EqOn u₀ (f 0) (closedBall 0 T) ∧
      EqOn u₁ (fun x => deriv (f · x) 0) (closedBall 0 T) ∧
      0 < S ∧ S ≤ T ∧ IsForwardSolution p u₀ u₁ S u ∧
      (¬ ∃ (A : ℝ) (v : ℝ → Space → ℝ),
        S < A ∧ IsForwardSolution p u₀ u₁ A v ∧
        ∀ t ∈ Ico 0 S, ∀ x, v t x = u t x) ∧
      (∀ M ε : ℝ, 0 < ε →
        ∃ t ∈ Ico 0 S, S - ε < t ∧ ∃ x, M < |u t x|) :=
  exists_forward_blowup_of_unbounded_local_wave hp hT hU hcone hf hfPDE
    (unbounded_axis_of_local_profile hT hδ hh hα hc hτ hperiod hP hm hC herror hs hrealized)

end NLW
