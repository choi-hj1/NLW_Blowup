module

public import NLW.Radial.BasicBCloseConnectBall

import all NLW.Radial.OuterAverage
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ball multipliers for all the weights of the joined norms

Section 5.1, (5.11), and Section 5.2. The weights are `ρ` with a center on the unit sphere and the
constant weight one. A center is an element of `Option UnitSphere`, and `none` is the weight one.
The file defines the two ball multipliers `t` and `a₁` for every such center. The squared chord
distance vanishes at the center together with its gradient, so at the point `y` the multipliers with
weight one are the localized multipliers with center `y`. Hence each pointwise estimate that is
uniform in the center also holds for the weight one.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Rot" => EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Section 5.1, (5.11): the weight `ρ` of a center along the clock `ξ`. The center `none` is the
weight one. -/
@[expose] noncomputable def joinedLinearBallRho (ε : ℝ) (N : ℕ) (ψ ξ : ℝ → ℝ) :
    Option UnitSphere → ℝ → UnitSphere → ℝ
  | none, _, _ => 1
  | some ystar, r, y =>
    radialWeightRho (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2) ε ψ ξ) r

/-- Section 5.2: the two ball multipliers `t` and `a₁` of a center. For the center `none` both are
taken with `ρ = 1`. -/
@[expose] noncomputable def joinedLinearBallWeights (ε ℓ α : ℝ) (v ξ : ℝ → ℝ) (rc : ℝ) (N : ℕ)
    (ψ : ℝ → ℝ) : Option UnitSphere → UnitSphere → BallWeights Rot
  | none, y =>
    ballAngularWeights
      (fun r _ => radialWeight (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) rc (fun _ => 0)
        (joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s)))) r)
      (fun r _ => ballRadialMultiplier ε
        ((radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc) 1 rc r) y
  | some ystar, y => actualBallWeights ε ℓ α v ξ rc N ψ ystar y

section Center

private theorem rotationGradient_eq_zero {f : Space → ℝ} {y : Space} (h : fderiv ℝ f y = 0) :
    outerRotationGradient 1 f y = 0 := by
  apply PiLp.ext
  intro ij
  simp [outerRotationGradient, scaledAngularWord, angularDerivative, h]

private theorem fderiv_const_mul_of_max (C : ℝ) {k : Space → ℝ} {y : Space}
    (h : ∀ z, k z ≤ k y) : fderiv ℝ (fun z => C * k z) y = 0 := by
  rcases le_total 0 C with hC | hC
  · exact IsLocalMax.fderiv_eq_zero
      (Eventually.of_forall fun z => mul_le_mul_of_nonneg_left (h z) hC)
  · exact IsLocalMin.fderiv_eq_zero
      (Eventually.of_forall fun z => mul_le_mul_of_nonpos_left (h z) hC)

private theorem inv_one_add_mul_le {a : ℝ} (ha : 0 ≤ a) (y z : Space) :
    (1 + a * ‖z - y‖ ^ 2)⁻¹ ≤ (1 + a * ‖y - y‖ ^ 2)⁻¹ := by
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, inv_one]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _)))

variable {ε : ℝ} {N : ℕ} {ψ ξ : ℝ → ℝ}

private theorem rho_eq_inv (y ystar : Space) (r : ℝ) :
    radialWeightRho (radialWeightCutoff (ε ^ (2 * N) * ‖y - ystar‖ ^ 2) ε ψ ξ) r =
      (1 + (ε ^ (2 * N) * (ψ (ξ r) * Real.exp ((2 - 2 * ε ^ 3) * ξ r))) * ‖y - ystar‖ ^ 2)⁻¹ := by
  rw [radialWeightRho, radialWeightCutoff]
  ring_nf

private theorem rho_center (y : Space) (r : ℝ) :
    radialWeightRho (radialWeightCutoff (ε ^ (2 * N) * ‖y - y‖ ^ 2) ε ψ ξ) r = 1 := by
  rw [rho_eq_inv, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, inv_one]

/-- Section 5.1, (5.11): at every point the weight of a center is a localized weight; for the weight
one the center is the point itself. -/
theorem joinedLinearBallRho_eq (i : Option UnitSphere) (r : ℝ) (y : UnitSphere) :
    joinedLinearBallRho ε N ψ ξ i r y = radialWeightRho
      (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - (i.getD y : UnitSphere)‖ ^ 2) ε ψ ξ) r := by
  cases i with
  | none => exact (rho_center (y : Space) r).symm
  | some ystar => rfl

/-- Section 5.2: at every point the multipliers of a center are localized multipliers with their
angular gradients; for the weight one the center is the point itself. -/
theorem joinedLinearBallWeights_eq {ℓ α rc : ℝ} {v : ℝ → ℝ} (hε : 0 ≤ ε) (hψ : ∀ x, 0 ≤ ψ x)
    (i : Option UnitSphere) (y : UnitSphere) :
    joinedLinearBallWeights ε ℓ α v ξ rc N ψ i y =
      actualBallWeights ε ℓ α v ξ rc N ψ (i.getD y) y := by
  cases i with
  | some ystar => rfl
  | none =>
    let P := (radialOuterCoefficients ε ℓ α v).P (radialOuterCoefficients ε ℓ α v).xc
    let γ := joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s)))
    let c := ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2
    have hw (r : ℝ) : localizedBallWeight ε rc N ψ ξ γ y r = fun z : Space =>
        (c * Real.exp (-(∫ u in r..rc, γ u))) *
          (1 + (ε ^ (2 * N) * (ψ (ξ r) * Real.exp ((2 - 2 * ε ^ 3) * ξ r))) *
            ‖z - (y : Space)‖ ^ 2)⁻¹ := by
      funext z
      rw [localizedBallWeight, radialWeight, rho_eq_inv]
      ring
    have ha (r : ℝ) : localizedBallRadialWeight ε P rc (ξ rc) N y r = fun z : Space =>
        (ε ^ 2 / (4 * P) * Real.exp (3 * (r - rc)) * ballRadialCutoff ε (r - rc)) *
          (1 + (ε ^ N * Real.exp ((1 - ε ^ 3) * ξ rc)) ^ 2 * ‖z - (y : Space)‖ ^ 2)⁻¹ := by
      funext z
      rw [localizedBallRadialWeight, ballRadialMultiplier, ballRadialEnvelope, ballInterfaceRho]
      ring
    have hw₀ (r : ℝ) : localizedBallWeight ε rc N ψ ξ γ y r y =
        radialWeight c rc (fun _ => 0) γ r := by
      rw [localizedBallWeight, radialWeight, rho_center, radialWeight, radialWeightRho, add_zero,
        inv_one]
    have ha₀ (r : ℝ) : localizedBallRadialWeight ε P rc (ξ rc) N y r y =
        ballRadialMultiplier ε P 1 rc r := by
      rw [localizedBallRadialWeight, ballInterfaceRho, sub_self, norm_zero,
        zero_pow two_ne_zero, mul_zero, add_zero, inv_one]
    have hGw (r : ℝ) : outerRotationGradient 1 (localizedBallWeight ε rc N ψ ξ γ y r) y = 0 := by
      rw [hw r]
      refine rotationGradient_eq_zero (fderiv_const_mul_of_max _ (inv_one_add_mul_le ?_ _))
      exact mul_nonneg (pow_nonneg hε _) (mul_nonneg (hψ _) (Real.exp_pos _).le)
    have hGa (r : ℝ) :
        outerRotationGradient 1 (localizedBallRadialWeight ε P rc (ξ rc) N y r) y = 0 := by
      rw [ha r]
      exact rotationGradient_eq_zero (fderiv_const_mul_of_max _ (inv_one_add_mul_le (sq_nonneg _) _))
    have hconst (C : ℝ) : outerRotationGradient 1 (fun _ : Space => C) y = 0 :=
      rotationGradient_eq_zero (by simp)
    change ballAngularWeights (fun r _ => radialWeight c rc (fun _ => 0) γ r)
      (fun r _ => ballRadialMultiplier ε P 1 rc r) y =
        ballAngularWeights (localizedBallWeight ε rc N ψ ξ γ y)
          (localizedBallRadialWeight ε P rc (ξ rc) N y) y
    unfold ballAngularWeights
    simp only [hw₀, ha₀, hGw, hGa, hconst]

/-- Section 5.1, (5.11): the weights are positive. -/
theorem joinedLinearBallRho_pos (hε : 0 ≤ ε) (hψ : ∀ x, 0 ≤ ψ x) (i : Option UnitSphere) (r : ℝ)
    (y : UnitSphere) : 0 < joinedLinearBallRho ε N ψ ξ i r y := by
  rw [joinedLinearBallRho_eq, rho_eq_inv]
  have := hψ (ξ r)
  positivity

/-- Section 5.1, (5.11): the weights are at most one. -/
theorem joinedLinearBallRho_le_one (hε : 0 ≤ ε) (hψ : ∀ x, 0 ≤ ψ x) (i : Option UnitSphere)
    (r : ℝ) (y : UnitSphere) : joinedLinearBallRho ε N ψ ξ i r y ≤ 1 := by
  rw [joinedLinearBallRho_eq, rho_eq_inv]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg hε _)
    (mul_nonneg (hψ _) (Real.exp_pos _).le)) (sq_nonneg _)))

/-- Section 5.1, (5.11): the weights are continuous in the radius and the point. -/
theorem continuous_joinedLinearBallRho (hε : 0 ≤ ε) (hψ : Continuous ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hξ : Continuous ξ) (i : Option UnitSphere) :
    Continuous (fun z : ℝ × OuterTorus × UnitSphere => joinedLinearBallRho ε N ψ ξ i z.1 z.2.2) := by
  cases i with
  | none => exact continuous_const
  | some ystar =>
    simp only [joinedLinearBallRho, rho_eq_inv]
    have harg : Continuous fun z : ℝ × OuterTorus × UnitSphere => ξ z.1 := hξ.comp continuous_fst
    have hchord : Continuous fun z : ℝ × OuterTorus × UnitSphere =>
        ‖(z.2.2 : Space) - ystar‖ ^ 2 :=
      ((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const).norm.pow 2
    refine (continuous_const.add ((continuous_const.mul ((hψ.comp harg).mul
      (Real.continuous_exp.comp (continuous_const.mul harg)))).mul hchord)).inv₀ fun z => ?_
    exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg (pow_nonneg hε (2 * N))
      (mul_nonneg (hψ₀ (ξ z.1)) (Real.exp_pos ((2 - 2 * ε ^ 3) * ξ z.1)).le))
        (sq_nonneg ‖(z.2.2 : Space) - ystar‖))).ne'

end Center

end NLW
