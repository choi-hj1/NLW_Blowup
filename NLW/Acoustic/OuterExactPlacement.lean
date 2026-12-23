module

public import NLW.Acoustic.OuterDampingLaterComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The positions of the graphs of the comparison

Section 4.1, (4.8), Section 6.2 and Corollary 6.4. The positions of the graphs which are used in
`DampingLaterComparisonData` are collected in one structure, and the graphs of Section 4.1 have
these positions.

The results summarized here hold under the hypotheses of `eventually_exists_outerExact_placement`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The positions of the graphs `s = t₀ ≤ ε² a < s₀ < later < start < ε² a₂` and `s = 3 / 2`, with the
heights `low < low₁ < level` between them, as in `DampingLaterComparisonData`. -/
structure OuterExactGraphPlacement (ε K low R₀ : ℝ) (height : Phys → ℝ)
    (a a₂ t₀ s₀ later start low₁ level : ℝ) : Prop where
  height_rate : ∀ x : Phys, fderiv ℝ height x (1, (0, 0), 0) < 0
  start_le : t₀ ≤ ε ^ 2 * a
  exact_le : a₂ ≤ R₀
  slab_start : s₀ ∈ Ioo (ε ^ 2 * a) (ε ^ 2 * a₂)
  height_first : ∀ (θ : Angles) (y : UnitSphere), height (t₀, θ, (y : Space)) < K
  height_exact : ∀ (θ : Angles) (y : UnitSphere), low < height (ε ^ 2 * a₂, θ, (y : Space))
  height_level : ∀ (θ : Angles) (y : UnitSphere), height (ε ^ 2 * a₂, θ, (y : Space)) ≤ low₁
  height_slab : ∀ (θ : Angles) (y : UnitSphere), low₁ < height (s₀, θ, (y : Space))
  height_slab_lt : ∀ (θ : Angles) (y : UnitSphere), height (s₀, θ, (y : Space)) < K / 2
  height_stop : ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ)
  lt_later : s₀ < later
  later_lt : later < start
  start_lt : start < ε ^ 2 * a₂
  height_start : ∀ (θ : Angles) (y : UnitSphere), low₁ < height (start, θ, (y : Space))
  height_start_le : ∀ (θ : Angles) (y : UnitSphere), height (start, θ, (y : Space)) ≤ level
  height_later : ∀ (θ : Angles) (y : UnitSphere), level < height (later, θ, (y : Space))

/-- Section 4.1, (4.8): the graphs built from the data with the constant `M` have the positions of
`OuterExactGraphPlacement` for `K = radialCut ε`, with `t₀ = ε² a`, `s₀ = ε² (a + 1)`, `later = ε²
(a + 2)`, `start = ε² (a + 4 M + 5)` and `a₂ = a + 8 M + 8`, for every `a` with `-M₁ log (1 / ε) ≤
a` and `a₂ ≤ R₀` and every `low < 1 + ε² (c₀ - a - 10 M - 9)`. This is for `M ≥ 0` and small `ε`,
when `ε B ≤ 1` and the data hold on `[sₗ - ε², sᵤ + ε²]` with `sₗ ≤ min 0 (ε² a)` and `3 / 2 ≤ sᵤ`.
-/
theorem eventually_exists_outerExact_placement {M : ℝ} (hM : 0 ≤ M) (M₁ R₀ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {B c₀ sₗ sᵤ a low : ℝ} {Q : Phys → ℝ} {H : Angles × Space → ℝ} {e : Phys → ℝ},
      ε * B ≤ 1 → sₗ ≤ 0 → 3 / 2 ≤ sᵤ → sₗ ≤ ε ^ 2 * a → -(M₁ * Real.log (1 / ε)) ≤ a →
      a + 8 * M + 8 ≤ R₀ → low < 1 + ε ^ 2 * (c₀ - a - 10 * M - 9) →
      OuterExactGraphData M B ε c₀ (sₗ - ε ^ 2) (sᵤ + ε ^ 2) Q H e →
      ∃ height : Phys → ℝ, ContDiff ℝ ∞ height ∧ AcousticPhysicalPeriodic height ∧
        (∀ t ∈ Icc sₗ sᵤ, ∀ (θ : Angles) (y : UnitSphere),
          height (t, θ, (y : Space)) = outerExactGraphHeight ε c₀ Q H e (t, θ, (y : Space))) ∧
        OuterExactGraphPlacement ε (radialCut ε) low R₀ height a (a + 8 * M + 8) (ε ^ 2 * a)
          (ε ^ 2 * (a + 1)) (ε ^ 2 * (a + 2)) (ε ^ 2 * (a + 4 * M + 5))
            (1 + ε ^ 2 * (c₀ - a - 6 * M - 7)) (1 + ε ^ 2 * (c₀ - a - 2 * M - 4)) := by
  filter_upwards [eventually_exists_dampingLaterGraph hM M₁ R₀] with ε h
  intro B c₀ sₗ sᵤ a low Q H e hB hsₗ hsᵤ hsa hlog haR hlow hdata
  obtain ⟨height, hh, hhp, hrate, heq, h₁, h₂, h₃, h₄, h₅⟩ := h hB hsₗ hsᵤ hsa hlog (by linarith only [haR, hM]) hdata
  have e₁ : a + 4 * (2 * M + 1) + 4 = a + 8 * M + 8 := by ring
  have e₂ : a + 2 * (2 * M + 1) + 3 = a + 4 * M + 5 := by ring
  have e₃ : c₀ - (a + 8 * M + 8) + (2 * M + 1) = c₀ - a - 6 * M - 7 := by ring
  have e₄ : c₀ - a - 3 - (2 * M + 1) = c₀ - a - 2 * M - 4 := by ring
  have e₅ : c₀ - (a + 8 * M + 8) - (2 * M + 1) = c₀ - a - 10 * M - 9 := by ring
  simp only [e₁, e₂, e₃, e₄, e₅] at h₃ h₄ h₅
  exact ⟨height, hh, hhp, heq,
    { height_rate := hrate
      start_le := le_rfl
      exact_le := haR
      slab_start := ⟨h₁, h₂.trans (h₃.trans h₄)⟩
      height_first := fun θ y ↦ (h₅ θ y).1
      height_exact := fun θ y ↦ (h₅ θ y).2.1 low hlow
      height_level := fun θ y ↦ (h₅ θ y).2.2.1
      height_slab := fun θ y ↦ (h₅ θ y).2.2.2.1
      height_slab_lt := fun θ y ↦ (h₅ θ y).2.2.2.2.1
      height_stop := fun θ y ↦ (h₅ θ y).2.2.2.2.2.2.2.2
      lt_later := h₂
      later_lt := h₃
      start_lt := h₄
      height_start := fun θ y ↦ (h₅ θ y).2.2.2.2.2.1
      height_start_le := fun θ y ↦ (h₅ θ y).2.2.2.2.2.2.1
      height_later := fun θ y ↦ (h₅ θ y).2.2.2.2.2.2.2.1 }⟩

end NLW
