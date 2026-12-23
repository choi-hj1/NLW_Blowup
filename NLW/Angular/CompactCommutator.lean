module

public import NLW.Angular.DyadicLocalization
public import NLW.Angular.DyadicOperators

import NLW.Angular.DyadicInfinite
import NLW.Angular.DyadicNearKernel
import NLW.Angular.FarEstimate
import all NLW.Angular.NearEstimate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sobolev bounds for commutators with compactly supported coefficients -/

public section

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform NNReal

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The universal first-moment constant supplied by the fixed near-shell cutoffs. -/
noncomputable def dyadicNearKernelMomentConstant : ℝ :=
  Classical.choose exists_dyadic_near_kernel

/-- The fixed near-shell moment constant is nonnegative. -/
theorem dyadicNearKernelMomentConstant_nonneg : 0 ≤ dyadicNearKernelMomentConstant :=
  (Classical.choose_spec exists_dyadic_near_kernel).1

/-- The norm constant for the compact-coefficient estimate. Its factors are the
weight comparison, the summation constant, and the larger of the two fixed block constants. -/
noncomputable def compactCommutatorConstant (u d : ℤ) : ℝ :=
  (2 : ℝ) ^ (u.natAbs + (u - d + 1).natAbs) *
    ((292 / 3 : ℝ) * max dyadicNearKernelMomentConstant dyadicFarEstimateConstant)

/-- The compact-coefficient commutator constant is nonnegative. -/
theorem compactCommutatorConstant_nonneg (u d : ℤ) :
    0 ≤ compactCommutatorConstant u d := by
  unfold compactCommutatorConstant
  have h := dyadicNearKernelMomentConstant_nonneg.trans (le_max_left _ dyadicFarEstimateConstant)
  positivity

/-- A symbol of nonpositive order with a bounded order seminorm is bounded on Fourier space. -/
theorem norm_symbol_le_of_order {A : Space → ℂ} {d C : ℝ}
    (hd : d ≤ 0) (hC : 0 ≤ C)
    (hA : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (d - (j : ℝ))) (ξ : Space) :
    ‖A ξ‖ ≤ C := by
  have h₀ := hA 0 (Nat.zero_le _) ξ
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h₀
  exact h₀.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))) hd) hC).trans_eq
      (mul_one C))

/-- The weighted Fourier energy form of the compact-coefficient commutator estimate
in three dimensions. The coefficient's amplitude bound realizes multiplication on L².
The estimate depends on the symbol bounds through order three and the positive-order
coefficient bounds through order ten, with their product squared for the energy. -/
theorem fourierSobolevEnergy_compact_coefficientCommutatorL2_le
    {u d : ℤ} (hu : |u| ≤ 5) (hd : d = -2 ∨ d = 0)
    {A a : Space → ℂ} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
    (hcompact : HasCompactSupport a) {Ka C D : ℝ}
    (hKa : ∀ x, ‖a x‖ ≤ Ka) (hC : 0 ≤ C)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) - (j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D)
    (v : L²) :
    let hd₀ : (d : ℝ) ≤ 0 := by rcases hd with rfl | rfl <;> norm_num
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order hd₀ hC horder)
    fourierSobolevEnergy (u - d + 1)
        (𝓕 (coefficientCommutatorL2 M a ha.continuous.measurable hKa v) : L²) ≤
      ENNReal.ofReal ((compactCommutatorConstant u d * C * D) ^ 2) *
        fourierSobolevEnergy u (𝓕 v : L²) := by
  dsimp only
  have hd₁ : (-2 : ℝ) ≤ (d : ℝ) := by rcases hd with rfl | rfl <;> norm_num
  have hd₀ : (d : ℝ) ≤ 0 := by rcases hd with rfl | rfl <;> norm_num
  have hKA := norm_symbol_le_of_order hd₀ hC horder
  have hD₁ (x : Space) := hD 1 le_rfl (by norm_num) x
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD₁ 0)
  let K := max dyadicNearKernelMomentConstant dyadicFarEstimateConstant
  have hK : 0 ≤ K := dyadicNearKernelMomentConstant_nonneg.trans (le_max_left _ _)
  let M := boundedFourierMultiplierL2 A hA.continuous.measurable hKA
  let T := coefficientCommutatorL2CLM M a ha.continuous.measurable hKa
  rw [← coefficientCommutatorL2CLM_apply]
  change fourierSobolevEnergy (u - d + 1) (𝓕 (T v) : L²) ≤ _
  have hsum := dyadic_commutator_fourierSobolevEnergy_le T v hu hd
    (C := K * C * D) (mul_nonneg (mul_nonneg hK hC) hD₀)
    (fun m l w hnear ↦ ?_) (fun m l w hfar ↦ ?_)
  · refine hsum.trans_eq ?_
    congr 2
    unfold compactCommutatorConstant
    change _ = (((2 : ℝ) ^ (u.natAbs + (u - d + 1).natAbs) * (292 / 3 * K)) * C * D) ^ 2
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul, mul_comm (2 : ℕ), pow_mul]
    ring
  · have hclose : |(m : ℤ) - (l : ℤ)| ≤ 1 := abs_le.mpr (by omega)
    obtain ⟨kernel, hagree, hmoment⟩ := (Classical.choose_spec exists_dyadic_near_kernel).2
      hA hd₁ hd₀ hC horder hclose
    let b := hcompact.toSchwartzMap ha
    have hL : LipschitzWith (⟨D, hD₀⟩ : ℝ≥0) b := by
      change LipschitzWith (⟨D, hD₀⟩ : ℝ≥0) a
      apply lipschitzWith_of_nnNorm_fderiv_le (ha.differentiable (by simp))
      intro x
      change ‖fderiv ℝ a x‖ ≤ D
      simpa only [norm_iteratedFDeriv_one] using hD₁ x
    have hnearBlock := near_commutator_le_of_schwartz hclose A hA.continuous.measurable
      hKA b hKa hL kernel hagree hmoment w
    refine hnearBlock.trans ?_
    change D * (dyadicNearKernelMomentConstant * C * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) - 1))) *
      ‖dyadicFourierProjection l w‖ ≤ _
    calc
      _ = dyadicNearKernelMomentConstant * C * D * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) - 1)) *
          ‖dyadicFourierProjection l w‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hfarBlock := norm_dyadic_far_commutator_le hfar A hA.continuous.measurable hKA
      a ha hcompact hKa (hD 10 (by norm_num) le_rfl) w
    refine hfarBlock.trans ?_
    rw [zpow_neg, mul_comm (10 : ℤ), zpow_mul, zpow_natCast,
      show (10 : ℤ) = ((10 : ℕ) : ℤ) by rfl, zpow_natCast]
    gcongr
    exact le_max_right _ _

/-- The compact-coefficient commutator gains `1 - d` derivatives in the weighted
Fourier L² norm. The norm bound is linear separately in the symbol bound and
the positive-order coefficient derivative bound. -/
theorem weighted_fourier_eLpNorm_compact_coefficientCommutatorL2_le
    {u d : ℤ} (hu : |u| ≤ 5) (hd : d = -2 ∨ d = 0)
    {A a : Space → ℂ} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
    (hcompact : HasCompactSupport a) {Ka C D : ℝ}
    (hKa : ∀ x, ‖a x‖ ≤ Ka) (hC : 0 ≤ C)
    (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
      C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) - (j : ℝ)))
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D)
    (v : L²) :
    let hd₀ : (d : ℝ) ≤ 0 := by rcases hd with rfl | rfl <;> norm_num
    let M := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order hd₀ hC horder)
    eLpNorm (fun ξ : Space ↦ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ (u - d + 1)) •
        (𝓕 (coefficientCommutatorL2 M a ha.continuous.measurable hKa v)) ξ) 2 volume ≤
      ENNReal.ofReal (compactCommutatorConstant u d * C * D) *
        eLpNorm (fun ξ : Space ↦ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ u) • (𝓕 v) ξ) 2 volume := by
  have h := fourierSobolevEnergy_compact_coefficientCommutatorL2_le
    hu hd hA ha hcompact hKa hC horder hD v
  dsimp only at h ⊢
  rw [fourierSobolevEnergy_eq_sq_eLpNorm _ (Lp.stronglyMeasurable _).measurable,
    fourierSobolevEnergy_eq_sq_eLpNorm _ (Lp.stronglyMeasurable _).measurable] at h
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 1 le_rfl (by norm_num) 0)
  have hK := compactCommutatorConstant_nonneg u d
  rw [ENNReal.ofReal_pow (by positivity), ← mul_pow] at h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simpa only [ENNReal.rpow_two] using h

end NLW
