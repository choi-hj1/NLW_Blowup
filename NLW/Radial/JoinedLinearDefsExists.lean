module

public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.JoinedLinearDefs
import NLW.Radial.Center
import NLW.Radial.JoinedHighOrderActualFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Existence of the parameters of the joined linear equation

Section 2.1, (2.5). For fixed `ℓ > 0`, all small `ε` and every odd exponent rounding the prescribed
one, the parameters `ε, ℓ, α = 2 / (p - 1)` with any regular radial slope satisfy the conditions of
`JoinedParams`, for every velocity of the torus and every angular weight exponent.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The conditions of `JoinedParams` hold for all small `ε` and every rounded odd exponent. -/
theorem eventually_joinedParams_conditions {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ε ∈ Ioo (0 : ℝ) 1 ∧ 0 < 2 / ((p : ℝ) - 1) ∧ 2 / ((p : ℝ) - 1) < 1 / 2 ∧
        2 / ((p : ℝ) - 1) * (ε ^ 2 * ℓ) * (3 * radialCut ε) < 1 := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, eventually_joinedActual_rounding hℓ,
    (tendsto_sq_mul_radialCut_zero ℓ).eventually_lt_const (by norm_num : (0 : ℝ) < 2 / 3)]
    with ε hε hround hcap p hp hpr
  obtain ⟨hα, hα₂, -⟩ := hround p hp hpr
  refine ⟨hε, hα, hα₂, ?_⟩
  have hK : 0 ≤ ε ^ 2 * ℓ * radialCut ε :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hε.1.le _)
  calc
    _ = 2 / ((p : ℝ) - 1) * (3 * (ε ^ 2 * ℓ * radialCut ε)) := by ring
    _ ≤ 1 / 2 * (3 * (ε ^ 2 * ℓ * radialCut ε)) :=
      mul_le_mul_of_nonneg_right hα₂.le (by positivity)
    _ < 1 := by linarith

/-- For fixed `ℓ > 0`, all small `ε` and every rounded odd exponent, the regular radial slope
exists, and with every such slope, velocity and weight exponent the parameters exist. -/
theorem eventually_exists_joinedParams {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      (∃ v, IsActualRadialSlope (2 / ((p : ℝ) - 1)) v) ∧
      ∀ v, IsActualRadialSlope (2 / ((p : ℝ) - 1)) v → ∀ (Ω : ℝ × ℝ) (N₀ : ℕ),
        ∃ q : JoinedParams, q.ε = ε ∧ q.ℓ = ℓ ∧ q.α = 2 / ((p : ℝ) - 1) ∧ q.v = v ∧ q.Ω = Ω ∧
          q.N₀ = N₀ := by
  filter_upwards [eventually_joinedParams_conditions hℓ] with ε hε p hp hpr
  obtain ⟨hε, hα, hα₂, hcap⟩ := hε p hp hpr
  refine ⟨?_, fun v hv Ω N₀ => ⟨⟨ε, ℓ, 2 / ((p : ℝ) - 1), v, Ω, N₀, hε.1, hε.2, hℓ, hα, hα₂, hv,
    hcap⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨v, hv, hodd, -, -, hfield, h⟩ := exists_regular_radial_slope hα (by linarith)
  exact ⟨v, hv, hodd, fun t ht => ⟨(hfield t ht.ne').differentiableAt, (h t ht).1, (h t ht).2.1,
    (h t ht).2.2.2.1, (h t ht).2.2.1⟩, fun t ht => (h t ht).2.2.2.2.2⟩

end NLW
