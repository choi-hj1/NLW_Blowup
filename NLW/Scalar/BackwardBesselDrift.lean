module

public import NLW.Scalar.BackwardBesselDeriv
public import NLW.Scalar.BackwardBesselDual

import Mathlib.Tactic.NormNum

/-! # Drift and divergence form in Bessel coordinates

A spatial coefficient is represented by a constant and the Schwartz Fourier
transform of its remaining part. Spatial differentiation loses one Sobolev order.
-/

public section

open MeasureTheory FourierTransform
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private noncomputable def reconstructionCLM (s : ℝ) : L² →L[ℂ] 𝓢'(Space, ℂ) :=
  (TemperedDistribution.besselPotential Space ℂ (-s)).comp
    ((fourierInvCLM ℂ 𝓢'(Space, ℂ)).comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2))

private theorem reconstructionCLM_apply (s : ℝ) (u : L²) :
    reconstructionCLM s u = backwardBesselReconstruct s u := by
  change TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (u : 𝓢'(Space, ℂ))) = _
  apply (TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).2
  rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]

private theorem reconstruct_add (s : ℝ) (u v : L²) :
    backwardBesselReconstruct s (u + v) =
      backwardBesselReconstruct s u + backwardBesselReconstruct s v := by
  simp only [← reconstructionCLM_apply, map_add]

private theorem reconstruct_smul (s : ℝ) (c : ℂ) (u : L²) :
    backwardBesselReconstruct s (c • u) = c • backwardBesselReconstruct s u := by
  simp only [← reconstructionCLM_apply, map_smul]

private theorem reconstruct_neg (s : ℝ) (u : L²) :
    backwardBesselReconstruct s (-u) = -backwardBesselReconstruct s u := by
  simp only [← reconstructionCLM_apply, map_neg]

private theorem reconstruct_sum {ι : Type*} (s : ℝ) (I : Finset ι) (u : ι → L²) :
    backwardBesselReconstruct s (∑ i ∈ I, u i) =
      ∑ i ∈ I, backwardBesselReconstruct s (u i) := by
  simp only [← reconstructionCLM_apply, map_sum]

/-- The physical coefficient represented by a constant and a Schwartz Fourier profile. -/
@[expose] noncomputable def backwardBesselPhysicalCoefficient (c : ℂ) (a : 𝓢(Space, ℂ)) :
    Space → ℂ :=
  fun x ↦ c + (𝓕⁻ a : 𝓢(Space, ℂ)) x

/-- Multiplication by a constant plus an inverse Fourier Schwartz profile in the
order-`s` Bessel chart. -/
@[expose] noncomputable def backwardBesselCoefficient (s : ℤ) (c : ℂ) (a : 𝓢(Space, ℂ)) :
    L² →L[ℂ] L² :=
  c • ContinuousLinearMap.id ℂ L² +
    backwardBesselProduct s a a.continuous.aestronglyMeasurable
      (integrable_backwardBesselMoment_schwartz s a)

/-- Reconstructing the coordinate coefficient operator gives distributional multiplication
by the constant plus the inverse Fourier profile. -/
theorem backwardBesselReconstruct_coefficient (s : ℤ) (c : ℂ) (a : 𝓢(Space, ℂ)) (u : L²) :
    backwardBesselReconstruct (s : ℝ) (backwardBesselCoefficient s c a u) =
      TemperedDistribution.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c a)
        (backwardBesselReconstruct (s : ℝ) u) := by
  simp only [backwardBesselCoefficient, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, reconstruct_add,
    reconstruct_smul, backwardBesselReconstruct_product]
  have hc : (fun _ : Space ↦ c).HasTemperateGrowth := Function.HasTemperateGrowth.const c
  have ha := (𝓕⁻ a : 𝓢(Space, ℂ)).hasTemperateGrowth
  change _ = TemperedDistribution.smulLeftCLM ℂ
    ((fun _ : Space ↦ c) + ⇑(𝓕⁻ a : 𝓢(Space, ℂ))) _
  rw [TemperedDistribution.smulLeftCLM_add hc ha, FunLike.coe_add, Pi.add_apply,
    TemperedDistribution.smulLeftCLM_const]

private theorem reconstruct_deriv_int (s : ℤ) (i : Fin 3) (u : L²) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselDeriv i u) =
      ∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (backwardBesselReconstruct (s : ℝ) u) := by
  simpa only [Int.cast_sub, Int.cast_one] using backwardBesselReconstruct_deriv (s : ℝ) i u

/-- The symmetric half-divergence drift from Sobolev order `s` to `s - 1`. -/
@[expose] noncomputable def backwardBesselDrift (s : ℤ)
    (c : Fin 3 → ℂ) (a : Fin 3 → 𝓢(Space, ℂ)) : L² →L[ℂ] L² :=
  (1 / 2 : ℂ) • ∑ i : Fin 3,
    ((backwardBesselCoefficient (s - 1) (c i) (a i)).comp (backwardBesselDeriv i) +
      (backwardBesselDeriv i).comp (backwardBesselCoefficient s (c i) (a i)))

/-- The reconstructed drift is one half the sum of multiplication followed by differentiation
and differentiation followed by multiplication. -/
theorem backwardBesselReconstruct_drift (s : ℤ)
    (c : Fin 3 → ℂ) (a : Fin 3 → 𝓢(Space, ℂ)) (u : L²) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselDrift s c a u) =
      (1 / 2 : ℂ) • ∑ i : Fin 3,
        (TemperedDistribution.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c i) (a i))
          (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (backwardBesselReconstruct (s : ℝ) u)) +
        ∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (TemperedDistribution.smulLeftCLM ℂ
          (backwardBesselPhysicalCoefficient (c i) (a i)) (backwardBesselReconstruct (s : ℝ) u))) := by
  simp only [backwardBesselDrift, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, reconstruct_smul,
    reconstruct_sum, reconstruct_add, backwardBesselReconstruct_coefficient, reconstruct_deriv_int]

/-- The negative divergence-form operator from Sobolev order `s` to `s - 2`. -/
@[expose] noncomputable def backwardBesselDivergence (s : ℤ)
    (c : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)) : L² →L[ℂ] L² :=
  - ∑ i : Fin 3, ∑ j : Fin 3,
    (backwardBesselDeriv i).comp
      ((backwardBesselCoefficient (s - 1) (c i j) (a i j)).comp (backwardBesselDeriv j))

/-- Reconstructing the order-two loss gives the negative distributional divergence of
the matrix coefficient times the distributional gradient. -/
theorem backwardBesselReconstruct_divergence (s : ℤ)
    (c : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (u : L²) :
    backwardBesselReconstruct ((s - 2 : ℤ) : ℝ) (backwardBesselDivergence s c a u) =
      - ∑ i : Fin 3, ∑ j : Fin 3,
        ∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (TemperedDistribution.smulLeftCLM ℂ
          (backwardBesselPhysicalCoefficient (c i j) (a i j))
          (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} (backwardBesselReconstruct (s : ℝ) u))) := by
  rw [show s - 2 = (s - 1) - 1 by omega]
  simp only [backwardBesselDivergence, FunLike.coe_neg, Pi.neg_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, reconstruct_neg,
    reconstruct_sum, reconstruct_deriv_int, backwardBesselReconstruct_coefficient]

/-- The half-divergence drift commutes with lowering the Sobolev chart by any natural number. -/
theorem backwardBesselLower_drift (s : ℤ) (n : ℕ)
    (c : Fin 3 → ℂ) (a : Fin 3 → 𝓢(Space, ℂ)) (u : L²) :
    backwardBesselLower n (backwardBesselDrift s c a u) =
      backwardBesselDrift (s - (n : ℤ)) c a (backwardBesselLower n u) := by
  apply backwardBesselReconstruct_injective (((s - (n : ℤ)) - 1 : ℤ) : ℝ)
  rw [backwardBesselReconstruct_drift,
    show ((s - (n : ℤ) - 1 : ℤ) : ℝ) = ((s - 1 : ℤ) : ℝ) - (n : ℝ) by
      push_cast; ring,
    backwardBesselReconstruct_lower, backwardBesselReconstruct_drift,
    Int.cast_sub s (n : ℤ), Int.cast_natCast, backwardBesselReconstruct_lower]

/-- The negative divergence-form operator commutes with lowering the Sobolev chart by any
natural number. -/
theorem backwardBesselLower_divergence (s : ℤ) (n : ℕ)
    (c : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (u : L²) :
    backwardBesselLower n (backwardBesselDivergence s c a u) =
      backwardBesselDivergence (s - (n : ℤ)) c a (backwardBesselLower n u) := by
  apply backwardBesselReconstruct_injective (((s - (n : ℤ)) - 2 : ℤ) : ℝ)
  rw [backwardBesselReconstruct_divergence,
    show ((s - (n : ℤ) - 2 : ℤ) : ℝ) = ((s - 2 : ℤ) : ℝ) - (n : ℝ) by
      push_cast; ring,
    backwardBesselReconstruct_lower, backwardBesselReconstruct_divergence,
    Int.cast_sub s (n : ℤ), Int.cast_natCast, backwardBesselReconstruct_lower]

end NLW
