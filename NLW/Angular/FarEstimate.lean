module

public import NLW.Angular.DyadicEnergy
public import NLW.Angular.DyadicOperators

import NLW.Angular.DyadicDivision
import NLW.Angular.LaplacianBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Far-shell commutator estimate on L² -/

public section

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The fixed far-shell constant, including the Fourier normalization, the divided cutoff
kernel mass, and the dimension factor for five Laplacians. -/
noncomputable def dyadicFarEstimateConstant : ℝ :=
  2 * ((2 * Real.pi) ^ (10 : ℕ))⁻¹ * dyadicDivisionKernelMass * (3 : ℝ) ^ 5

/-- The fixed far-shell constant is nonnegative. -/
theorem dyadicFarEstimateConstant_nonneg : 0 ≤ dyadicFarEstimateConstant := by
  unfold dyadicFarEstimateConstant
  have := dyadicDivisionKernelMass_nonneg
  positivity

/-- A separated dyadic block of a bounded Fourier multiplier commutator with a Schwartz
coefficient gains ten powers of the larger shell radius. The input may be any L² vector. -/
theorem norm_dyadic_far_commutator_schwartz_le {m l : ℕ}
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l) (A : Space → ℂ) (hmA : Measurable A)
    {KA Ka D : ℝ} (hKA : ∀ x, ‖A x‖ ≤ KA) (a : 𝓢(Space, ℂ))
    (hKa : ∀ x, ‖a x‖ ≤ Ka)
    (hD : ∀ x, ‖iteratedFDeriv ℝ 10 (a : Space → ℂ) x‖ ≤ D) (u : L²) :
    ‖dyadicFourierProjection m
        (coefficientCommutatorL2CLM (boundedFourierMultiplierL2 A hmA hKA)
          a a.continuous.measurable hKa (dyadicFourierProjection l u))‖ ≤
      dyadicFarEstimateConstant * KA * D * (((2 : ℝ) ^ max m l) ^ (10 : ℕ))⁻¹ *
        ‖dyadicFourierProjection l u‖ := by
  let T := (dyadicFourierProjection m).comp
    ((coefficientCommutatorL2CLM (boundedFourierMultiplierL2 A hmA hKA)
      a a.continuous.measurable hKa).comp (dyadicFourierProjection l))
  let C := dyadicFarEstimateConstant * KA * D * (((2 : ℝ) ^ max m l) ^ (10 : ℕ))⁻¹
  change ‖T u‖ ≤ C * ‖dyadicFourierProjection l u‖
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Space)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  refine hdense.induction_on u
    (isClosed_le T.continuous.norm (continuous_const.mul (dyadicFourierProjection l).continuous.norm))
    fun v => ?_
  rw [SchwartzMap.toLpCLM_apply]
  have hA : MemLp A ∞ :=
    memLp_top_of_bound hmA.aestronglyMeasurable KA (Filter.Eventually.of_forall hKA)
  have hKA₀ : 0 ≤ KA := (norm_nonneg _).trans (hKA 0)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hnormA : ‖hA.toLp A‖ ≤ KA := by
    apply Lp.norm_le_of_ae_bound_top hKA₀
    filter_upwards [MemLp.coeFn_toLp hA] with x hx
    rw [hx]
    exact hKA x
  have hLap : ‖((schwartzNegLaplacian^[5]) a).toBoundedContinuousFunction‖ ≤
      (3 : ℝ) ^ 5 * D := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (by norm_num) hD₀)).mpr
    intro x
    exact (norm_iterate_schwartzNegLaplacian_five_le a x).trans
      (mul_le_mul_of_nonneg_left (hD x) (by norm_num))
  have hcutoff (ξ : Space) (hinner : (1 : ℝ) / 4 ≤ ‖ξ‖) (houter : ‖ξ‖ ≤ 2) :
      dyadicCutoffComplexSchwartz ξ = 1 := by
    rw [dyadicCutoffComplexSchwartz_apply, dyadicCutoff_eq_one hinner houter,
      Complex.ofReal_one]
  have hblock := norm_dyadic_far_multiplier_commutator_le A hA a v
    dyadicCutoffComplexSchwartz dyadicDivisionSchwartz hfar hcutoff
    dyadicCutoffComplexSchwartz_factor
  dsimp only at hblock
  simp only [T, ContinuousLinearMap.comp_apply, dyadicFourierProjection]
  rw [starProjection_boundedFourierMultiplier_commutator_apply m l A a hA (a.memLp_top _)
    hmA a.continuous.measurable hKA hKa, starProjection_l2FourierBand_apply]
  refine hblock.trans ?_
  have hkernel : (∫ x : Space, ‖𝓕⁻ dyadicDivisionSchwartz x‖) =
      dyadicDivisionKernelMass := by
    simpa only [one_pow, one_smul] using
      integral_norm_scaled_dyadicDivisionKernel (r := 1) one_pos
  rw [hkernel]
  have hmass : 0 ≤ dyadicDivisionKernelMass := dyadicDivisionKernelMass_nonneg
  calc
    _ ≤ 2 * KA * ((((2 * Real.pi) ^ (10 : ℕ))⁻¹ * dyadicDivisionKernelMass) *
        (((2 : ℝ) ^ max m l) ^ (10 : ℕ))⁻¹ * ((3 : ℝ) ^ 5 * D)) *
        ‖l2FourierProjection (dyadicShell l) (measurableSet_dyadicShell l) (v.toLp 2)‖ := by
      gcongr
    _ = _ := by unfold C dyadicFarEstimateConstant; ring

/-- For a smooth compactly supported coefficient, the far-shell commutator bound depends
on the symbol bound and the uniform tenth derivative bound, independently of the support. -/
theorem norm_dyadic_far_commutator_le {m l : ℕ}
    (hfar : l + 2 ≤ m ∨ m + 2 ≤ l) (A : Space → ℂ) (hmA : Measurable A)
    {KA Ka D : ℝ} (hKA : ∀ x, ‖A x‖ ≤ KA) (a : Space → ℂ)
    (ha : ContDiff ℝ ∞ a) (hcompact : HasCompactSupport a)
    (hKa : ∀ x, ‖a x‖ ≤ Ka) (hD : ∀ x, ‖iteratedFDeriv ℝ 10 a x‖ ≤ D) (u : L²) :
    ‖dyadicFourierProjection m
        (coefficientCommutatorL2CLM (boundedFourierMultiplierL2 A hmA hKA)
          a ha.continuous.measurable hKa (dyadicFourierProjection l u))‖ ≤
      dyadicFarEstimateConstant * KA * D * (((2 : ℝ) ^ max m l) ^ (10 : ℕ))⁻¹ *
        ‖dyadicFourierProjection l u‖ :=
  norm_dyadic_far_commutator_schwartz_le hfar A hmA hKA
    (hcompact.toSchwartzMap ha) hKa hD u

end NLW

end
