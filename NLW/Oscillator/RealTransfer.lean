module

public import NLW.Oscillator.RegularBasis

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Real coefficients of a perturbed oscillator

The regular cosine and sine give inverse changes between phase data and
coefficients at every frequency. In these coordinates the perturbing potential
alone contributes to the first-order generator.
-/

public section

namespace NLW

/-- The determinant of the regular free basis in position and velocity coordinates is one. -/
theorem regular_free_basis_det (u t : ℝ) :
    regularCos u t ^ 2 + u ^ 2 * regularSin u t ^ 2 = 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [regularCos, regularSin_eq_sin_div hu, ← mul_pow, ← mul_div_assoc,
      mul_comm u (Real.sin (u * t)), mul_div_cancel_right₀ _ hu]
    exact Real.cos_sq_add_sin_sq _

/-- The position and velocity of the free basis at time `t` with coefficients `(a, b)`. -/
@[expose] noncomputable def realTransferPhase (u t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * regularCos u t + p.2 * regularSin u t,
    p.1 * (-(u ^ 2) * regularSin u t) + p.2 * regularCos u t)

/-- The regular free coefficients of the position and velocity pair at time `t`. -/
@[expose] noncomputable def realTransferCoords (u t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (regularCos u t * p.1 - regularSin u t * p.2,
    u ^ 2 * regularSin u t * p.1 + regularCos u t * p.2)

/-- Reading the coefficients of reconstructed phase data recovers the original coefficients. -/
@[simp] theorem real_transfer_coords_phase (u t : ℝ) (p : ℝ × ℝ) :
    realTransferCoords u t (realTransferPhase u t p) = p := by
  have h := regular_free_basis_det u t
  apply Prod.ext
  · dsimp only [realTransferCoords, realTransferPhase]
    linear_combination p.1 * h
  · dsimp only [realTransferCoords, realTransferPhase]
    linear_combination p.2 * h

/-- The coefficients reconstruct the given position and velocity. -/
@[simp] theorem real_transfer_phase_coords (u t : ℝ) (p : ℝ × ℝ) :
    realTransferPhase u t (realTransferCoords u t p) = p := by
  have h := regular_free_basis_det u t
  apply Prod.ext
  · dsimp only [realTransferCoords, realTransferPhase]
    linear_combination p.1 * h
  · dsimp only [realTransferCoords, realTransferPhase]
    linear_combination p.2 * h

/-- The real coefficient generator for the instantaneous potential value `w`.
It takes the reconstructed position and multiplies it by `(w * S, -w * C)`. -/
@[expose] noncomputable def realTransferGenerator (u t w : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let position := regularCos u t • ContinuousLinearMap.fst ℝ ℝ ℝ +
    regularSin u t • ContinuousLinearMap.snd ℝ ℝ ℝ
  ((w * regularSin u t) • position).prod ((-w * regularCos u t) • position)

/-- The generator acts through the position reconstructed from the regular free coefficients. -/
theorem real_transfer_generator_apply (u t w : ℝ) (p : ℝ × ℝ) :
    realTransferGenerator u t w p =
      (w * regularSin u t * (realTransferPhase u t p).1,
        -w * regularCos u t * (realTransferPhase u t p).1) := by
  simp only [realTransferGenerator, realTransferPhase, ContinuousLinearMap.prod_apply,
    smul_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [mul_comm (regularCos u t) p.1, mul_comm (regularSin u t) p.2]

/-- The generator matrix has rows `w * (S * C, S²)` and `w * (-C², -C * S)`. -/
theorem real_transfer_generator_apply_eq (u t w : ℝ) (p : ℝ × ℝ) :
    realTransferGenerator u t w p =
      (w * (regularSin u t * regularCos u t * p.1 + regularSin u t ^ 2 * p.2),
        w * (-(regularCos u t ^ 2) * p.1 - regularCos u t * regularSin u t * p.2)) := by
  rw [real_transfer_generator_apply]
  apply Prod.ext <;> dsimp only [realTransferPhase] <;> ring

variable {u t w : ℝ} {X V : ℝ → ℝ}

/-- The first free coefficient has derivative `w * S * X` along the perturbed oscillator. -/
theorem hasDerivAt_realTransferCoords_fst
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (-((u ^ 2 + w) * X t)) t) :
    HasDerivAt (fun s => (realTransferCoords u s (X s, V s)).1)
      (w * regularSin u t * X t) t := by
  have hC := hasDerivAt_regularCos_time u t
  have hS := hasDerivAt_regularSin_time u t
  refine ((hC.mul hX).sub (hS.mul hV)).congr_deriv ?_
  ring

/-- The second free coefficient has derivative `-w * C * X` along the perturbed oscillator. -/
theorem hasDerivAt_realTransferCoords_snd
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (-((u ^ 2 + w) * X t)) t) :
    HasDerivAt (fun s => (realTransferCoords u s (X s, V s)).2)
      (-w * regularCos u t * X t) t := by
  have hC := hasDerivAt_regularCos_time u t
  have hS := hasDerivAt_regularSin_time u t
  refine (((hS.const_mul (u ^ 2)).mul hX).add (hC.mul hV)).congr_deriv ?_
  ring

/-- With `X' = V` and `V' = -(u² + w)X` at `t`, the free coefficients solve the real-vector ODE
with generator `realTransferGenerator u t w` at `t`. -/
theorem hasDerivAt_realTransferCoords
    (hX : HasDerivAt X (V t) t) (hV : HasDerivAt V (-((u ^ 2 + w) * X t)) t) :
    HasDerivAt (fun s => realTransferCoords u s (X s, V s))
      (realTransferGenerator u t w (realTransferCoords u t (X t, V t))) t := by
  rw [real_transfer_generator_apply, real_transfer_phase_coords]
  exact (hasDerivAt_realTransferCoords_fst hX hV).prodMk
    (hasDerivAt_realTransferCoords_snd hX hV)

/-- For a twice differentiable scalar solution at `t`, the regular free coordinates of
`(X, X')` satisfy the coefficient ODE at `t`. -/
theorem hasDerivAt_realTransferCoords_of_ode {W : ℝ → ℝ}
    (hX : DifferentiableAt ℝ X t) (hV : DifferentiableAt ℝ (deriv X) t)
    (hODE : deriv (deriv X) t + (u ^ 2 + W t) * X t = 0) :
    HasDerivAt (fun s => realTransferCoords u s (X s, deriv X s))
      (realTransferGenerator u t (W t) (realTransferCoords u t (X t, deriv X t))) t :=
  hasDerivAt_realTransferCoords hX.hasDerivAt (hV.hasDerivAt.congr_deriv (eq_neg_of_add_eq_zero_left hODE))

end NLW
