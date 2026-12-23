module

public import NLW.Radial.Principal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A radial sample independent of the approximation order -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The conditions on a value sampled at scaled radius one with `ℓ = 1`. -/
@[expose] def IsRadialSample (ε y : ℝ) : Prop :=
  ∃ (α : ℝ) (v : ℝ → ℝ),
    0 < α ∧ α < 1 / 2 ∧
    |1 / α - ε ^ 2 * Real.exp (1 / ε)| ≤ 1 / 2 ∧
    |Real.log (1 / (α * ε ^ 2)) - 1 / ε| ≤ α ∧
    ContDiff ℝ ∞ v ∧
    (∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
        ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
          2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) ∧
    (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) ∧
    1 ∈ Icc (1 : ℝ) (8 * radialCut ε) ∧
    y = 1 * radialRatio α (ε ^ 2) v (radialXi α (ε ^ 2) 1) ∧
    |y - (1 + 2 * ε ^ 2)| ≤ 195 * (ε ^ 2) ^ 2

/-- The same sample function can be used to compare all radial polynomial orders. -/
theorem exists_eventually_radial_sample :
    ∃ Y : ℝ → ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, IsRadialSample ε (Y ε) := by
  have hCut : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ radialCut ε :=
    (tendsto_atTop.mp tendsto_radialCut_atTop) 1
  have hSample : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ y : ℝ, IsRadialSample ε y := by
    filter_upwards [hCut, eventually_exists_regular_radial_principal
      (ℓ := 1) (c := 1) zero_lt_one zero_lt_one] with ε hK hprincipal
    simp only [mul_one] at hprincipal
    obtain ⟨p, _, _, _, hα, hαhalf, hround, _, _, hlog, v, _, hv, _, _, _, _, hvBounds,
      _, _, _, _, hest⟩ := hprincipal
    let α : ℝ := 2 / ((p : ℝ) - 1)
    have hκ : (1 : ℝ) ∈ Icc 1 (8 * radialCut ε) := ⟨le_rfl, by linarith only [hK]⟩
    refine ⟨1 * radialRatio α (ε ^ 2) v (radialXi α (ε ^ 2) 1),
      α, v, hα, hαhalf, hround, hlog, hv, ?_, ?_, hκ, rfl, ?_⟩
    · intro t ht
      obtain ⟨hpos, hlt, heq, hderiv, _⟩ := hvBounds t ht
      exact ⟨(hv.differentiable (by simp)).differentiableAt, hpos, hlt, hderiv, heq⟩
    · intro t ht
      exact (hvBounds t ht).2.2.2.2.2
    · have hRadius := (hest 1 hκ).2.2.2.2.1
      simpa only [one_mul, div_one, mul_one] using hRadius
  classical
  refine ⟨fun ε => if h : ∃ y, IsRadialSample ε y then Classical.choose h else 0, ?_⟩
  filter_upwards [hSample] with ε hε
  rw [dite_eq_left hε]
  exact Classical.choose_spec hε

end NLW
