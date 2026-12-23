module

public import NLW.Acoustic.OuterChartBootSup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuation of the outgoing chart solution to `s = 3 / 2`

Proposition 4.6, continuation of the solution: at fixed parameters this module iterates an assumed
uniform local restart step: a solution satisfying the proved outgoing bounds up to `s < 3 / 2` is
assumed to be replaceable by one up to `s + δ`. Finitely many steps reach `s = 3 / 2`. The local
Cauchy theory giving the step is not proved here.
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

/-- Finitely many steps of one length reach the end of an interval. -/
theorem exists_of_steps {α : Type*} {P : ℝ → α → Prop} {s₁ T δ : ℝ} (hs : s₁ ≤ T) (hδ : 0 < δ)
    (h₀ : ∃ a, P s₁ a) (h : ∀ a, ∀ s < T, P s a → ∃ a', P (min (s + δ) T) a') : ∃ a, P T a := by
  have hsteps (n : ℕ) : ∃ a, P (min (s₁ + n * δ) T) a := by
    induction n with
    | zero => rwa [Nat.cast_zero, zero_mul, add_zero, min_eq_left hs]
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      have e : s₁ + ((n + 1 : ℕ) : ℝ) * δ = s₁ + n * δ + δ := by
        push_cast
        ring
      rw [e]
      rcases lt_or_ge (s₁ + n * δ) T with hlt | hge
      · rw [min_eq_left hlt.le] at ha
        exact h a _ hlt ha
      · rw [min_eq_right hge] at ha
        exact ⟨a, by rwa [min_eq_right (hge.trans (le_add_of_nonneg_right hδ.le))]⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((T - s₁) / δ)
  have hn' : T ≤ s₁ + n * δ := by
    have := (div_le_iff₀ hδ).mp hn
    linarith only [this]
  obtain ⟨a, ha⟩ := hsteps n
  rw [min_eq_right hn'] at ha
  exact ⟨a, ha⟩

namespace ChartSystem

variable {c κ C : ℝ}

/-- The conclusion of (4.23) at time `t`, with the bound `A ≍ t`. -/
@[expose] def IsOutControl (S : ChartSystem) (Q ε C R₀ r : ℝ) (o : ℝ × ℝ) (j : ℕ) (t : ℝ) : Prop :=
  S.IsHalfBound ε C R₀ r o j t ∧ ∀ x ∈ bootSlabDisk C ε R₀ r o t,
    |S.A ε 0 t x - t| ≤ 1 / 2 * t ∧
    (∀ z, card z + 4 ≤ j → chartRadial z = 0 →
      |S.w z t x| ≤ Q * (ε ^ 2 * outgoingBootstrapCap j ε R₀ t) ∧
      ∀ v, |S.p v z t x| ≤ Q * (ε ^ 2 * √t * outgoingBootstrapCap j ε R₀ t)) ∧
    (∀ z, card z + 4 ≤ j → 1 ≤ chartRadial z →
      |S.w z t x| ≤ Q * (ε ^ 3 * outgoingBootstrapCap j ε R₀ t / √t) ∧
      ∀ v, |S.p v z t x| ≤ Q * (ε ^ 3 * outgoingBootstrapCap j ε R₀ t)) ∧
    |(ε ^ 2)⁻¹ * S.w {none} t x| ≤ Q * R₀ ^ (-(3 / 8) : ℝ)

/-- Section 4.4, Proposition 4.6, in a class `𝒮` of chart systems. The hypotheses on `𝒮` are at
fixed `ε`: some member solves on a short interval with the initial bounds (4.24), and a member which
solves up to `s < 3 / 2` and satisfies (4.23) there can be replaced by one which solves up to `s +
δ` with the same initial bounds, where `δ > 0` may depend on all parameters, but not on `s` or on
the member. This is the local Cauchy theory of Appendix B.2 for symmetric systems, which is not
proved here. The conclusion is a solution up to `s = 3 / 2` with (4.23). -/
theorem exists_solution_three_halves (j : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ c₁ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ),
      ∀ {ε r : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} (𝒮 : Set ChartSystem), ε ≤ ε₁ →
      (∃ S ∈ 𝒮, ∃ s, S.IsBootSolution ε c κ C R₀ r s o k j ∧
        S.IsInitialPointwise ε C R₀ r o j c₀ c₁) →
      (∃ δ > (0 : ℝ), ∀ S ∈ 𝒮, ∀ s < 3 / 2, S.IsBootSolution ε c κ C R₀ r s o k j →
        S.IsInitialPointwise ε C R₀ r o j c₀ c₁ →
        (∀ t ∈ Icc (ε ^ 2 * R₀) s, S.IsOutControl Q ε C R₀ r o j t) →
        ∃ S' ∈ 𝒮, S'.IsBootSolution ε c κ C R₀ r (min (s + δ) (3 / 2)) o k j ∧
          S'.IsInitialPointwise ε C R₀ r o j c₀ c₁) →
      ∃ S ∈ 𝒮, S.IsBootSolution ε c κ C R₀ r (3 / 2) o k j ∧
        S.IsInitialPointwise ε C R₀ r o j c₀ c₁ ∧
        ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), S.IsOutControl Q ε C R₀ r o j t := by
  obtain ⟨Q, hQ, Rmin, hRmin, h⟩ := exists_out_control j hj hc hC hCκ hc₀
  refine ⟨Q, hQ, Rmin, hRmin, fun R₀ hR c₁ hc₁ ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hcontrol⟩ := h R₀ hR c₁ hc₁
  refine ⟨ε₁, hε₁, ?_⟩
  rintro ε r o k 𝒮 hε ⟨S₀, hS₀, s₁, hsol, hinit⟩ ⟨δ, hδ, hext⟩
  obtain ⟨S, hS, h₁, h₂⟩ := exists_of_steps (T := 3 / 2)
    (P := fun s S ↦ S ∈ 𝒮 ∧ S.IsBootSolution ε c κ C R₀ r s o k j ∧
      S.IsInitialPointwise ε C R₀ r o j c₀ c₁) hsol.stop hδ ⟨S₀, hS₀, hsol, hinit⟩
    fun S s hs ⟨hS, h₁, h₂⟩ ↦ hext S hS s hs h₁ h₂ fun t ht ↦ hcontrol hε h₁ h₂ t ht
  exact ⟨S, hS, h₁, h₂, fun t ht ↦ hcontrol hε h₁ h₂ t ht⟩

end ChartSystem

end NLW
