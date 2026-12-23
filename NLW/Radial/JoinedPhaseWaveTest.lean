module

public import NLW.Radial.JoinedBasePairing

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summation lemmas for the wave test

Lemma 5.5, phase part. The joined wave operator contains the phase derivative `∂_Ω = Ω·∂_Θ` besides
the spatial derivatives. The spatial multiplier `S₀ = Dₓ M₀ Dₓ` (`𝒬` in the paper) acts at fixed
phase `Θ`, but its coefficients contain plane waves depending on `Θ`, so it does not preserve torus
Fourier modes.

The commutator `[M₀, ∂_Ω]` is not a multiplication operator: it differentiates the coefficients
inside the multiplier.

A phase total derivative is removed only by integration over the torus. A
bound on each phase fibre separately is false in general (see
`exists_periodic_joinedFibreWave_violation_of_radial` in
`NLW.Radial.JoinedFibreWaveTest`): half the phase derivative of the
quadratic energy remains on a fibre. Hence only general summation lemmas are
kept here.

* `abs_inner_add_le_of_hasSum_fibers`: summation over a Parseval family of
  fibres, uniform in the fibre index.
* `abs_inner_add_le_of_ae_fiber`: integration over a measure space of a
  bound valid almost everywhere, for fields in `L²(Θ; G)`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace NLW

section Fibres

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Summation of a uniform fibre bound over a Parseval family of fibres. -/
theorem abs_inner_add_le_of_hasSum_fibers {ι : Type*} (P : ι → H → G)
    (hP : ∀ x y : H, HasSum (fun k => ⟪P k x, P k y⟫_ℝ) ⟪x, y⟫_ℝ)
    (L T WU U : H) {c B : ℝ}
    (hk : ∀ k, |⟪P k L, P k T⟫_ℝ + c * ⟪P k WU, P k U⟫_ℝ| ≤ B * ‖P k U‖ ^ 2) :
    |⟪L, T⟫_ℝ + c * ⟪WU, U⟫_ℝ| ≤ B * ‖U‖ ^ 2 := by
  have hs := (hP L T).add ((hP WU U).mul_left c)
  have hn := (hP U U).mul_left B
  simp only [real_inner_self_eq_norm_sq] at hn
  rw [abs_le]
  constructor
  · have hn' := hn.neg
    exact hasSum_le (fun k => (abs_le.1 (hk k)).1) hn' hs
  · exact hasSum_le (fun k => (abs_le.1 (hk k)).2) hs hn

/-- Integration over the phase variable of a bound valid at almost every
phase. Fields are in `L²(Θ; G)`, with `G` the spatial fibre. -/
theorem abs_inner_add_le_of_ae_fiber {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    (L T WU U : Lp G 2 μ) {c B : ℝ}
    (h : ∀ᵐ θ ∂μ, |⟪L θ, T θ⟫_ℝ + c * ⟪WU θ, U θ⟫_ℝ| ≤ B * ‖U θ‖ ^ 2) :
    |⟪L, T⟫_ℝ + c * ⟪WU, U⟫_ℝ| ≤ B * ‖U‖ ^ 2 := by
  have hU : ‖U‖ ^ 2 = ∫ θ, ‖U θ‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hI : ⟪L, T⟫_ℝ + c * ⟪WU, U⟫_ℝ =
      ∫ θ, (⟪L θ, T θ⟫_ℝ + c * ⟪WU θ, U θ⟫_ℝ) ∂μ := by
    rw [integral_add (L2.integrable_inner L T) ((L2.integrable_inner WU U).const_mul c),
      integral_const_mul, L2.inner_def, L2.inner_def]
  have hint : Integrable (fun θ => B * ‖U θ‖ ^ 2) μ := by
    have := (L2.integrable_inner U U).const_mul B
    simpa only [real_inner_self_eq_norm_sq] using this
  rw [hI, hU, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hint (h.mono fun θ hθ => by
    rw [Real.norm_eq_abs]; exact hθ)

end Fibres

end NLW
