module

public import NLW.Angular.DyadicEnergy
public import NLW.Angular.DyadicOperators

import NLW.Angular.DyadicNearBlock
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-! # Near-shell commutator estimate on L² -/

public section

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem near_commutator_le_of_schwartz
    {m l : ℕ} (hnear : |(m : ℤ) - (l : ℤ)| ≤ 1) (A : Space → ℂ) (hmA : Measurable A)
    {KA Ka : ℝ} (hKA : ∀ x, ‖A x‖ ≤ KA) (a : 𝓢(Space, ℂ))
    (hKa : ∀ x, ‖a x‖ ≤ Ka) {D : ℝ≥0} (hL : LipschitzWith D a) (K : 𝓢(Space, ℂ))
    (hAK : Set.EqOn A (𝓕 (K : Space → ℂ)) (dyadicShell m ∪ dyadicShell l))
    {M : ℝ} (hM : (∫ z : Space, ‖z‖ * ‖K z‖) ≤ M) (u : L²) :
    ‖dyadicFourierProjection m
        (coefficientCommutatorL2CLM (boundedFourierMultiplierL2 A hmA hKA)
          a a.continuous.measurable hKa (dyadicFourierProjection l u))‖ ≤
      (D : ℝ) * M * ‖dyadicFourierProjection l u‖ := by
  let T := (dyadicFourierProjection m).comp
    ((coefficientCommutatorL2CLM (boundedFourierMultiplierL2 A hmA hKA)
      a a.continuous.measurable hKa).comp (dyadicFourierProjection l))
  change ‖T u‖ ≤ (D : ℝ) * M * ‖dyadicFourierProjection l u‖
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Space)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  refine hdense.induction_on u
    (isClosed_le T.continuous.norm (continuous_const.mul (dyadicFourierProjection l).continuous.norm))
    fun v ↦ ?_
  rw [SchwartzMap.toLpCLM_apply]
  have hA : MemLp A ∞ :=
    memLp_top_of_bound hmA.aestronglyMeasurable KA (Filter.Eventually.of_forall hKA)
  have hblock := norm_dyadic_near_multiplier_commutator_le A hA a v K hnear hAK hL
  dsimp only at hblock
  simp only [T, ContinuousLinearMap.comp_apply, dyadicFourierProjection]
  rw [starProjection_boundedFourierMultiplier_commutator_apply m l A a hA (a.memLp_top _)
      hmA a.continuous.measurable hKA hKa, starProjection_l2FourierBand_apply]
  exact hblock.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM D.coe_nonneg) (norm_nonneg _))

/-- A near-shell block of the commutator on L² is bounded by the coefficient's
uniform derivative bound through order one times the supplied kernel moment bound.
The kernel's Fourier transform agrees with the symbol on the input and output shells. -/
theorem norm_dyadic_near_commutator_le {m l : ℕ}
    (hnear : |(m : ℤ) - (l : ℤ)| ≤ 1) (A : Space → ℂ) (hmA : Measurable A)
    {KA : ℝ} (hKA : ∀ x, ‖A x‖ ≤ KA) (a : Space → ℂ)
    (ha : ContDiff ℝ ∞ a) (hcompact : HasCompactSupport a)
    {D : ℝ} (hD : ∀ j : ℕ, j ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ D)
    (K : 𝓢(Space, ℂ))
    (hAK : Set.EqOn A (𝓕 (K : Space → ℂ)) (dyadicShell m ∪ dyadicShell l))
    {M : ℝ} (hM : (∫ z : Space, ‖z‖ * ‖K z‖) ≤ M) (u : L²) :
    ‖dyadicFourierProjection m
        (coefficientCommutatorL2CLM (boundedFourierMultiplierL2 A hmA hKA)
          a (K := D) ha.continuous.measurable (fun x ↦ by
            simpa only [norm_iteratedFDeriv_zero] using hD 0 (Nat.zero_le 1) x)
          (dyadicFourierProjection l u))‖ ≤
      D * M * ‖dyadicFourierProjection l u‖ := by
  have hKa (x : Space) : ‖a x‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using hD 0 (Nat.zero_le 1) x
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hKa 0)
  have hL : LipschitzWith (⟨D, hD₀⟩ : ℝ≥0) a := by
    apply lipschitzWith_of_nnNorm_fderiv_le (ha.differentiable (by simp))
    intro x
    change ‖fderiv ℝ a x‖ ≤ D
    simpa only [norm_iteratedFDeriv_one] using hD 1 le_rfl x
  exact near_commutator_le_of_schwartz hnear A hmA hKA (hcompact.toSchwartzMap ha)
    hKa hL K hAK hM u

end NLW

end
