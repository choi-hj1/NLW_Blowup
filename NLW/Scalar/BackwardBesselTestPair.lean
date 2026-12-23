module

public import NLW.Scalar.BackwardBesselEvolution

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Spatial test operators for the weak adjoint

The tempered pairing is complex bilinear. The half-divergence drift transposes
to its negative, and the matrix in a divergence-form operator transposes.
-/

public section

open MeasureTheory FourierTransform LineDeriv
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "S'" => 𝓢'(Space, ℂ)

/-- The half-divergence drift on spatial Schwartz tests. -/
@[expose] noncomputable def backwardBesselTestDrift (c : Fin 3 → ℂ) (a : Fin 3 → S) :
    S →L[ℂ] S :=
  (1 / 2 : ℂ) • ∑ i : Fin 3,
    ((SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c i) (a i))).comp
        (lineDerivOpCLM ℂ S (EuclideanSpace.basisFun (Fin 3) ℝ i)) +
      (lineDerivOpCLM ℂ S (EuclideanSpace.basisFun (Fin 3) ℝ i)).comp
        (SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c i) (a i))))

/-- Negative divergence form on spatial Schwartz tests. -/
@[expose] noncomputable def backwardBesselTestDivergence
    (c : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → S) : S →L[ℂ] S :=
  - ∑ i : Fin 3, ∑ j : Fin 3,
    (lineDerivOpCLM ℂ S (EuclideanSpace.basisFun (Fin 3) ℝ i)).comp
      ((SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c i j) (a i j))).comp
        (lineDerivOpCLM ℂ S (EuclideanSpace.basisFun (Fin 3) ℝ j)))

private noncomputable def reconstructCLM (s : ℝ) : L² →L[ℂ] S' :=
  (TemperedDistribution.besselPotential Space ℂ (-s)).comp
    ((fourierInvCLM ℂ S').comp (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2))

private theorem reconstructCLM_apply (s : ℝ) (u : L²) :
    reconstructCLM s u = backwardBesselReconstruct s u := by
  change TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (u : S')) = _
  apply (TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).2
  rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]

private theorem reconstruct_add (s : ℝ) (u v : L²) :
    backwardBesselReconstruct s (u + v) =
      backwardBesselReconstruct s u + backwardBesselReconstruct s v := by
  simp only [← reconstructCLM_apply, map_add]

private theorem reconstruct_sub (s : ℝ) (u v : L²) :
    backwardBesselReconstruct s (u - v) =
      backwardBesselReconstruct s u - backwardBesselReconstruct s v := by
  simp only [← reconstructCLM_apply, map_sub]

private theorem reconstruct_smul (s : ℝ) (c : ℂ) (u : L²) :
    backwardBesselReconstruct s (c • u) = c • backwardBesselReconstruct s u := by
  simp only [← reconstructCLM_apply, map_smul]

private theorem reconstruct_lower_one (s : ℤ) (u : L²) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselLower 1 u) =
      backwardBesselReconstruct (s : ℝ) u := by
  simpa only [Int.cast_sub, Int.cast_one, Nat.cast_one] using
    backwardBesselReconstruct_lower (s : ℝ) 1 u

/-- The half-divergence drift is skew for the bilinear tempered-distribution pairing.
The proof moves the derivatives to the test and applies to complex coefficients. -/
theorem backwardBesselReconstruct_drift_apply (s : ℤ)
    (c : Fin 3 → ℂ) (a : Fin 3 → S) (u : L²) (χ : S) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselDrift s c a u) χ =
      -(backwardBesselReconstruct (s : ℝ) u (backwardBesselTestDrift c a χ)) := by
  rw [backwardBesselReconstruct_drift]
  simp only [backwardBesselTestDrift, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, lineDerivOpCLM_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.lineDerivOp_apply_apply,
    map_neg, map_add, map_sum, map_smul, ← neg_add]
  rw [Finset.sum_neg_distrib, smul_neg]
  apply congrArg (fun z : ℂ ↦ -((1 / 2 : ℂ) • z))
  exact Finset.sum_congr rfl (fun _ _ ↦ add_comm _ _)

/-- The transpose of negative divergence form is negative divergence form with the
matrix entries interchanged. -/
theorem backwardBesselReconstruct_divergence_apply (s : ℤ)
    (c : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → S) (u : L²) (χ : S) :
    backwardBesselReconstruct ((s - 2 : ℤ) : ℝ) (backwardBesselDivergence s c a u) χ =
      backwardBesselReconstruct (s : ℝ) u
        (backwardBesselTestDivergence (fun i j ↦ c j i) (fun i j ↦ a j i) χ) := by
  rw [backwardBesselReconstruct_divergence]
  simp only [backwardBesselTestDivergence, FunLike.coe_neg,
    Pi.neg_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    lineDerivOpCLM_apply, TemperedDistribution.lineDerivOp_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, map_neg, neg_neg, map_sum]
  congr 1
  exact Finset.sum_comm

variable (s : ℤ) (b : ℝ)
variable (v : Fin 3 → BackwardBesselCoefficientFamily)
variable (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)

/-- The test operator `T - b`, the negative transpose of the shifted drift. -/
@[expose] noncomputable def backwardBesselTestDriftShift (t : ℝ) : S →L[ℂ] S :=
  backwardBesselTestDrift (fun i ↦ (v i).constant t) (fun i ↦ (v i).profile t) -
    (b : ℂ) • ContinuousLinearMap.id ℂ S

private theorem reconstruct_driftShift_apply (t : ℝ) (u : L²) (χ : S) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselDriftShift s b v t u) χ =
      -(backwardBesselReconstruct (s : ℝ) u (backwardBesselTestDriftShift b v t χ)) := by
  simp only [backwardBesselDriftShift, backwardBesselTestDriftShift, FunLike.coe_add,
    Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, reconstruct_add, reconstruct_smul, reconstruct_lower_one,
    backwardBesselReconstruct_drift_apply, map_sub, map_smul, neg_sub]
  exact add_comm _ _

/-- The test operator transposed from the first-order coefficient is `2(T - b)`. -/
@[expose] noncomputable def backwardBesselAdjointTestB (t : ℝ) : S →L[ℂ] S :=
  (2 : ℂ) • backwardBesselTestDriftShift b v t

/-- The test operator transposed from the zeroth-time coefficient is
`-T' - (T - b)^2 - Mᵗ`. -/
@[expose] noncomputable def backwardBesselAdjointTestC (t : ℝ) : S →L[ℂ] S :=
  -backwardBesselTestDrift (fun i ↦ (v i).constantDeriv t) (fun i ↦ (v i).profileDeriv t) -
    (backwardBesselTestDriftShift b v t).comp (backwardBesselTestDriftShift b v t) -
    backwardBesselTestDivergence (fun i j ↦ (g j i).constant t) (fun i j ↦ (g j i).profile t)

/-- Pairing with the order-two lowering of the first-order coefficient applies
`2(T - b)` to the test. -/
theorem backwardBesselReconstruct_weakAdjointB_apply (t : ℝ) (u : L²) (χ : S) :
    backwardBesselReconstruct ((s - 2 : ℤ) : ℝ) (backwardBesselWeakAdjointB s b v t u) χ =
      backwardBesselReconstruct (s : ℝ) u (backwardBesselAdjointTestB b v t χ) := by
  rw [show s - 2 = s - 1 - 1 by omega]
  simp only [backwardBesselWeakAdjointB, ContinuousLinearMap.comp_apply, reconstruct_lower_one,
    backwardBesselAdjointB, backwardBesselAdjointTestB, FunLike.coe_smul, Pi.smul_apply,
    reconstruct_smul, reconstruct_driftShift_apply, map_smul, smul_eq_mul]
  ring

/-- Pairing with the zeroth-time coefficient applies `-T' - (T - b)^2 - Mᵗ`
to the test. -/
theorem backwardBesselReconstruct_adjointC_apply (t : ℝ) (u : L²) (χ : S) :
    backwardBesselReconstruct ((s - 2 : ℤ) : ℝ) (backwardBesselAdjointC s b v g t u) χ =
      backwardBesselReconstruct (s : ℝ) u (backwardBesselAdjointTestC b v g t χ) := by
  simp only [backwardBesselAdjointC, backwardBesselAdjointTestC, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, reconstruct_sub, backwardBesselReconstruct_divergence_apply,
    FunLike.coe_neg, Pi.neg_apply, map_sub, map_neg]
  rw [show s - 2 = s - 1 - 1 by omega, reconstruct_lower_one,
    backwardBesselReconstruct_drift_apply, reconstruct_driftShift_apply,
    reconstruct_driftShift_apply, neg_neg]

/-- The transposed zeroth-time coefficient has the same divergence term when both
the constant and Schwartz matrices are symmetric at the chosen time. -/
theorem backwardBesselAdjointTestC_eq_of_symm (t : ℝ)
    (hc : ∀ i j, (g i j).constant t = (g j i).constant t)
    (ha : ∀ i j, (g i j).profile t = (g j i).profile t) :
    backwardBesselAdjointTestC b v g t =
      -backwardBesselTestDrift (fun i ↦ (v i).constantDeriv t) (fun i ↦ (v i).profileDeriv t) -
        (backwardBesselTestDriftShift b v t).comp (backwardBesselTestDriftShift b v t) -
        backwardBesselTestDivergence (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t) := by
  have hc' : (fun i j ↦ (g j i).constant t) = (fun i j ↦ (g i j).constant t) :=
    funext fun i ↦ funext fun j ↦ hc j i
  have ha' : (fun i j ↦ (g j i).profile t) = (fun i j ↦ (g i j).profile t) :=
    funext fun i ↦ funext fun j ↦ ha j i
  rw [backwardBesselAdjointTestC, hc', ha']

/-- Spatial test pairing for the first-order coefficient from order `-3` to order `-5`. -/
theorem backwardBesselReconstruct_negFive_weakAdjointB_apply (t : ℝ) (u : L²) (χ : S) :
    backwardBesselReconstruct (-5 : ℝ) (backwardBesselWeakAdjointB (-3) b v t u) χ =
      backwardBesselReconstruct (-3 : ℝ) u (backwardBesselAdjointTestB b v t χ) := by
  simpa only [Int.reduceSub, Int.cast_neg, Int.cast_ofNat] using
    backwardBesselReconstruct_weakAdjointB_apply (-3) b v t u χ

/-- Spatial test pairing for the zeroth-time coefficient from order `-3` to order `-5`. -/
theorem backwardBesselReconstruct_negFive_adjointC_apply (t : ℝ) (u : L²) (χ : S) :
    backwardBesselReconstruct (-5 : ℝ) (backwardBesselAdjointC (-3) b v g t u) χ =
      backwardBesselReconstruct (-3 : ℝ) u (backwardBesselAdjointTestC b v g t χ) := by
  simpa only [Int.reduceSub, Int.cast_neg, Int.cast_ofNat] using
    backwardBesselReconstruct_adjointC_apply (-3) b v g t u χ

end NLW
