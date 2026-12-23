module

public import NLW.Scalar.BackwardBesselEvolution
public import NLW.Scalar.WaveFormEnergy

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Energy equations after conjugation by the order-minus-seven Bessel potential

The displacement's original chart is order minus five and the velocity lift's
original chart is order minus six. Conjugation keeps both coordinate vectors
and changes their physical reconstructions to orders two and one.
-/

public section

open MeasureTheory FourierTransform
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

private theorem reconstruct_eq (s : ℝ) (x : L²) :
    backwardBesselReconstruct s x =
      TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (x : 𝓢'(Space, ℂ))) := by
  symm
  apply (TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).2
  rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]

/-- Changing the chart from order `s` to order `s + r` while keeping the coordinates
applies the order-minus-`r` Bessel potential to the physical distribution. -/
theorem backwardBesselReconstruct_shift (s r : ℝ) (x : L²) :
    backwardBesselReconstruct (s + r) x =
      TemperedDistribution.besselPotential Space ℂ (-r) (backwardBesselReconstruct s x) := by
  rw [reconstruct_eq (s + r), reconstruct_eq s,
    TemperedDistribution.besselPotential_besselPotential_apply, neg_add]

/-- The velocity lift uses the order-minus-six equation before its coordinates
are reinterpreted as order one. -/
@[expose] noncomputable def backwardBesselEnergyVelocityLift (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily) (Z Y : ℝ → L²) (t : ℝ) : L² :=
  Y t - backwardBesselDriftShift (-5) b β t (Z t)

/-- The displacement equation has the difference of the order-two and order-minus-five
drift operators, together with the constant shift. -/
@[expose] noncomputable def backwardBesselEnergyDisplacementRemainder (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily) (Z : ℝ → L²) (t : ℝ) : L² :=
  backwardBesselDrift 2 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) (Z t) -
    backwardBesselDrift (-5) (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) (Z t) -
    (b : ℂ) • backwardBesselLower 1 (Z t)

/-- The velocity equation has the differences of the order-one and order-minus-six
drifts and the order-two and order-minus-five stiffness operators. -/
@[expose] noncomputable def backwardBesselEnergyVelocityRemainder (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (Z Y : ℝ → L²) (t : ℝ) : L² :=
  let w := backwardBesselEnergyVelocityLift b β Z Y t
  backwardBesselDrift 1 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) w -
    backwardBesselDrift (-6) (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) w +
    (backwardBesselDivergence 2 (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t) (Z t) -
      backwardBesselDivergence (-5) (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t) (Z t)) -
    (b : ℂ) • backwardBesselLower 1 w

private theorem lower_driftShift_negFive (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily) (t : ℝ) (x : L²) :
    backwardBesselLower 1 (backwardBesselDriftShift (-5) b β t x) =
      backwardBesselDriftShift (-6) b β t (backwardBesselLower 1 x) := by
  simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, map_add, map_smul, backwardBesselLower_drift,
    Nat.cast_one, show (-5 : ℤ) - 1 = -6 by decide]

private theorem hasDerivAt_lower_shift_apply (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily) {Z : ℝ → L²} {t : ℝ} {x : L²}
    (hZ : HasDerivAt (fun u ↦ backwardBesselLower 1 (Z u)) x t) :
    HasDerivAt (fun u ↦ backwardBesselLower 1 (backwardBesselDriftShift (-5) b β u (Z u)))
      (backwardBesselLower 1
        (backwardBesselDrift (-5) (fun i ↦ (β i).constantDeriv t)
          (fun i ↦ (β i).profileDeriv t) (Z t)) +
        backwardBesselDriftShift (-6) b β t x) t := by
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ L² L² ℝ ℝ).toContinuousLinearMap
  have hQ := restrict.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_backwardBesselDriftShift (-6) b β t)
  have h := hQ.clm_apply hZ
  simpa only [Function.comp_apply, restrict, LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearMap.coe_restrictScalarsIsometry, ContinuousLinearMap.coe_restrictScalars',
    lower_driftShift_negFive, backwardBesselLower_drift,
    Nat.cast_one, show (-5 : ℤ) - 1 = -6 by decide] using h

variable (b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
variable (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)

/-- The positive-order transport lift and the order-one transport are compatible. -/
theorem backwardBesselEnergy_drift_lift (t : ℝ) (x : L²) :
    backwardBesselLower 1
        (backwardBesselDrift 2 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) x) =
      backwardBesselDrift 1 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t)
        (backwardBesselLower 1 x) := by
  simpa only [Nat.cast_one, Int.reduceSub] using backwardBesselLower_drift 2 1
    (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) x

/-- The order-minus-three weak-adjoint system yields the first-order displacement and
velocity equations in the conjugated order-one and order-zero charts.
The norm derivative of the drift cancels exactly. -/
theorem hasDerivAt_backwardBesselEnergy_system {Z Y : ℝ → L²} {t : ℝ}
    (hZ : HasDerivAt (fun u ↦ backwardBesselLower 1 (Z u))
      (backwardBesselAdjointB (-5) b β t (Z t) + Y t) t)
    (hY : HasDerivAt (fun u ↦ backwardBesselLower 1 (Y u))
      (backwardBesselAdjointC (-5) b β g t (Z t)) t) :
    HasDerivAt (fun u ↦ backwardBesselLower 1 (Z u))
      (backwardBesselEnergyVelocityLift b β Z Y t -
        backwardBesselDrift 2 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) (Z t) +
        backwardBesselEnergyDisplacementRemainder b β Z t) t ∧
    HasDerivAt (fun u ↦ backwardBesselLower 1 (backwardBesselEnergyVelocityLift b β Z Y u))
      (-backwardBesselDrift 1 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t)
          (backwardBesselEnergyVelocityLift b β Z Y t) -
        backwardBesselDivergence 2 (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t) (Z t) +
        backwardBesselEnergyVelocityRemainder b β g Z Y t) t := by
  let w := backwardBesselEnergyVelocityLift b β Z Y t
  have hZ' : HasDerivAt (fun u ↦ backwardBesselLower 1 (Z u))
      (w - backwardBesselDriftShift (-5) b β t (Z t)) t := by
    refine hZ.congr_deriv ?_
    simp only [w, backwardBesselEnergyVelocityLift, backwardBesselAdjointB, FunLike.coe_smul,
      Pi.smul_apply, neg_smul, two_smul, sub_eq_add_neg]
    abel
  have hV : HasDerivAt
      (fun u ↦ backwardBesselLower 1 (backwardBesselEnergyVelocityLift b β Z Y u))
      (-backwardBesselDriftShift (-6) b β t w -
        backwardBesselDivergence (-5) (fun i j ↦ (g i j).constant t)
          (fun i j ↦ (g i j).profile t) (Z t)) t := by
    have h := hY.sub (hasDerivAt_lower_shift_apply b β hZ')
    simp only [backwardBesselEnergyVelocityLift, map_sub]
    refine h.congr_deriv ?_
    simp only [backwardBesselAdjointC, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      show (-5 : ℤ) - 1 = -6 by decide, map_sub]
    abel
  constructor
  · refine hZ'.congr_deriv ?_
    simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      backwardBesselEnergyDisplacementRemainder, w]
    abel
  · refine hV.congr_deriv ?_
    simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      backwardBesselEnergyVelocityRemainder, w]
    abel

/-- The lifted velocity is continuous in its order-one coordinate chart. -/
theorem continuous_backwardBesselEnergyVelocityLift {Z Y : ℝ → L²}
    (hZ : Continuous Z) (hY : Continuous Y) :
    Continuous (backwardBesselEnergyVelocityLift b β Z Y) := by
  have hQ : Continuous (backwardBesselDriftShift (-5) b β) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_backwardBesselDriftShift (-5) b β t).continuousAt
  exact hY.sub (hQ.clm_apply hZ)

/-- Zero initial displacement and primitive give zero initial energy variables. -/
theorem backwardBesselEnergy_zero {Z Y : ℝ → L²} {t : ℝ} (hZ : Z t = 0) (hY : Y t = 0) :
    backwardBesselLower 1 (Z t) = 0 ∧
      backwardBesselEnergyVelocityLift b β Z Y t = 0 ∧
      backwardBesselLower 1 (backwardBesselEnergyVelocityLift b β Z Y t) = 0 := by
  simp only [backwardBesselEnergyVelocityLift, hZ, hY, map_zero, sub_zero, and_self]

/-- The weak identity at order minus three supplies the continuous fields, equations,
and zero traces needed for the conjugated wave energy. -/
theorem exists_backwardBesselEnergy_system
    {a : ℝ} {z : ℝ → L²} (hz : LocallyIntegrable z)
    (hpast : ∀ᵐ t ∂volume, t < a → z t = 0)
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv (deriv φ) t • backwardBesselLower 2 (z t)) +
        (∫ t, deriv φ t • backwardBesselWeakAdjointB (-3) b β t (z t)) =
      ∫ t, φ t • backwardBesselAdjointC (-3) b β g t (z t)) :
    ∃ (Z Y : ℝ → L²),
      Z =ᵐ[volume] (fun t ↦ backwardBesselLower 2 (z t)) ∧ Continuous Z ∧ Continuous Y ∧
      Continuous (backwardBesselEnergyVelocityLift b β Z Y) ∧
      (∀ t,
        HasDerivAt (fun u ↦ backwardBesselLower 1 (Z u))
          (backwardBesselEnergyVelocityLift b β Z Y t -
            backwardBesselDrift 2 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) (Z t) +
            backwardBesselEnergyDisplacementRemainder b β Z t) t ∧
        HasDerivAt (fun u ↦ backwardBesselLower 1 (backwardBesselEnergyVelocityLift b β Z Y u))
          (-backwardBesselDrift 1 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t)
              (backwardBesselEnergyVelocityLift b β Z Y t) -
            backwardBesselDivergence 2 (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t) (Z t) +
            backwardBesselEnergyVelocityRemainder b β g Z Y t) t) ∧
      (∀ t ≤ a, Z t = 0 ∧ Y t = 0) := by
  obtain ⟨Z, Y, hZ, hrep, hY, _, _, _, hu, hv, hzero⟩ :=
    exists_first_order_system_of_backward_bessel_weak_adjoint (-3) b β g hz hpast hsecond
  refine ⟨Z, Y, hrep, hZ, hY, continuous_backwardBesselEnergyVelocityLift b β hZ hY, ?_, ?_⟩
  · intro t
    have eq : (-3 : ℤ) - 2 = -5 := by decide
    have hZt := hu t
    have hYt := hv t
    rw [eq] at hZt hYt
    exact hasDerivAt_backwardBesselEnergy_system b β g hZt hYt
  · intro t ht
    exact ⟨(hzero t ht).1, (hzero t ht).2.1⟩

end NLW
