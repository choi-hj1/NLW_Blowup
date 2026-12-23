module

public import NLW.Statement
import NLW.Acoustic.FinalAssemblyStage
import NLW.Acoustic.FinalComposeMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite-time blowup for the defocusing wave equation

All sections. The orders of regularity are chosen, and the final assembly is applied to the
comparison of Section 6.3 at the undamped fixed points, which is `finalAssemblyStageStatement`. This
gives blowup for every sufficiently large odd power `p` (`exists_finite_time_blowup_of_large_odd`)
and, as a corollary, for one odd power `p > 5` (`exists_finite_time_blowup`).
-/

public section

open scoped ContDiff

namespace NLW

/-- Orders of regularity with the inequalities of `FinalAssemblyOrders`, with given lower bounds for the loss and for the
exponent of the trial ball, which may depend on the orders `m`, `mid` and `M`. -/
private theorem exists_orders : ∃ m mid M : ℕ, 32 ≤ mid ∧ mid + 7 ≤ m ∧ 57 ≤ m ∧ 10 ≤ M ∧
    ∀ c : ℕ, ∃ o : FinalAssemblyOrders, o.m = m ∧ o.mid = mid ∧ o.M = M ∧ c ≤ o.loss ∧ c + o.jets ≤ o.extra := by
  obtain ⟨x, hx⟩ : ∃ x : ℕ, dampingCoreOrder ≤ x := ⟨_, le_rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, trialPhaseBallOrder 2 ≤ y := ⟨_, le_rfl⟩
  refine ⟨4 * x + 200 + y, 4 * x + 110, y + 14, by omega, by omega, by omega, by omega, fun c ↦ ?_⟩
  exact ⟨{ m := 4 * x + 200 + y, mid := 4 * x + 110, M := y + 14, n₁ := x + 12, k := 4 * (x + 12) + 20, jets := 3, loss := c
           extra := c + 3, le_mid := by omega, mid_le := by omega, shifted_le := by omega, M_add_le := by omega
           mid_add_le := by omega, twelve_le := by omega, core_le := by omega, seed_le := le_rfl, readout_le := by omega
           three_le_jets := le_rfl }, rfl, rfl, rfl, le_rfl, le_rfl⟩

/-- **Finite-time blowup for every large odd power.** There is `p₀` such that for every odd `p ≥ p₀`
there are smooth compactly supported data and a smooth solution of the real defocusing wave equation
with the power `p` in three space dimensions on `[0, T)`, `T > 0`, which does not extend as a smooth
solution beyond `T` and whose absolute value is unbounded near `T`. The data, `T` and the solution
depend on `p`. -/
theorem exists_finite_time_blowup_of_large_odd :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → Odd p →
      ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
        ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
        ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
        0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
        (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
          T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
          ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
        (∀ M δ : ℝ, 0 < δ →
          ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  obtain ⟨m, mid, M, h₁, h₂, h₃, h₄, ho⟩ := exists_orders
  have hC : (2 : ℝ) ≤ 80 * outerPhaseExpandConst ^ 3 := by
    have h := one_le_pow₀ (n := 3) one_le_outerPhaseExpandConst
    linarith only [h]
  obtain ⟨a, c, -, h⟩ := exists_finite_time_blowup_of_stage hC h₁ h₂ h₃ h₄
  obtain ⟨o, hm, hmid, hM, hloss, hextra⟩ := ho c
  exact h o hm hmid hM hloss hextra (finalAssemblyStageStatement le_rfl o a)

/-- **Finite-time blowup.** A corollary of `exists_finite_time_blowup_of_large_odd`, with the power
`2 * p₀ + 7`. There are an odd power `p > 5`, smooth compactly supported data and a smooth solution of
the real defocusing wave equation in three space dimensions on `[0, T)`, `T > 0`, which does not extend
as a smooth solution beyond `T` and whose absolute value is unbounded near `T`. -/
theorem exists_finite_time_blowup :
  ∃ (p : ℕ) (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
    Odd p ∧ 5 < p ∧
    ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
    ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
    0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
    (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
      T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
      ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
    (∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  obtain ⟨p₀, h⟩ := exists_finite_time_blowup_of_large_odd
  have hodd : Odd (2 * p₀ + 7) := ⟨p₀ + 3, by omega⟩
  obtain ⟨u₀, u₁, T, u, h⟩ := h (2 * p₀ + 7) (by omega) hodd
  exact ⟨2 * p₀ + 7, u₀, u₁, T, u, hodd, by omega, h⟩

end NLW
