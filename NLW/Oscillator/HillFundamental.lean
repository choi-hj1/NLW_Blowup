module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import NLW.Oscillator.LinearEvolution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# Global Hill evolution and its fundamental matrix

For a continuous real potential, evolve the position and velocity from any
initial time on the whole real line. The solutions with initial states
`(1, 0)` and `(0, 1)` give the columns of the phase transfer matrix.
-/

public section

open scoped Matrix

namespace NLW

/-- The phase generator of the Hill equation at potential value `w`. -/
@[expose] noncomputable def hillGenerator (u w : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (-(u ^ 2 + w)) • ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))

/-- The Hill generator sends position and velocity to velocity and acceleration. -/
theorem hill_generator_apply (u w : ℝ) (p : ℝ × ℝ) :
    hillGenerator u w p = (p.2, -((u ^ 2 + w) * p.1)) := by
  simp only [hillGenerator, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero,
    zero_add, neg_mul]

/-- A continuous potential gives an operator-norm continuous Hill generator. -/
theorem continuous_hill_generator (u : ℝ) {W : ℝ → ℝ} (hW : Continuous W) :
    Continuous (fun t => hillGenerator u (W t)) := by
  unfold hillGenerator
  exact continuous_const.add ((continuous_const.add hW).neg.smul continuous_const)

/-- Every initial state at any real time gives a unique global phase trajectory. -/
theorem existsUnique_hill_solution (u : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (a : ℝ) (p : ℝ × ℝ) :
    ∃! Y : ℝ → ℝ × ℝ, Y a = p ∧
      ∀ t, HasDerivAt Y (hillGenerator u (W t) (Y t)) t := by
  simpa only [add_zero] using
    existsUnique_global_affine_ode (g := fun _ => (0 : ℝ × ℝ))
      (continuous_hill_generator u hW) continuous_const a p

variable {W : ℝ → ℝ} {u a : ℝ}

/-- The global position-velocity trajectory starting from `p` at time `a`. -/
noncomputable def hillSolution (u : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (a : ℝ) (p : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  (existsUnique_hill_solution u hW a p).exists.choose

private theorem hill_solution_spec (hW : Continuous W) (p : ℝ × ℝ) :
    hillSolution u hW a p a = p ∧
      ∀ t, HasDerivAt (hillSolution u hW a p)
        (hillGenerator u (W t) (hillSolution u hW a p t)) t :=
  (existsUnique_hill_solution u hW a p).exists.choose_spec

/-- The trajectory takes the prescribed state at its initial time. -/
@[simp] theorem hill_solution_initial (hW : Continuous W) (p : ℝ × ℝ) :
    hillSolution u hW a p a = p :=
  (hill_solution_spec hW p).1

/-- The global trajectory satisfies the first-order Hill system at every time. -/
theorem hasDerivAt_hillSolution (hW : Continuous W) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (hillSolution u hW a p) (hillGenerator u (W t) (hillSolution u hW a p t)) t :=
  (hill_solution_spec hW p).2 t

/-- A global phase solution is determined by its state at any one time. -/
theorem eq_hill_solution (hW : Continuous W) {Y : ℝ → ℝ × ℝ}
    (hY : ∀ t, HasDerivAt Y (hillGenerator u (W t) (Y t)) t) :
    Y = hillSolution u hW a (Y a) :=
  (existsUnique_hill_solution u hW a (Y a)).unique ⟨rfl, hY⟩
    (hill_solution_spec hW (Y a))

/-- The scalar position of a Hill solution with prescribed initial phase. -/
@[expose] noncomputable def hillPosition (u : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (a : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  (hillSolution u hW a p t).1

/-- The scalar velocity of a Hill solution with prescribed initial phase. -/
@[expose] noncomputable def hillVelocity (u : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (a : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  (hillSolution u hW a p t).2

/-- The initial position is the first coordinate of the prescribed state. -/
@[simp] theorem hill_position_initial (hW : Continuous W) (p : ℝ × ℝ) :
    hillPosition u hW a p a = p.1 :=
  congrArg Prod.fst (hill_solution_initial hW p)

/-- The initial velocity is the second coordinate of the prescribed state. -/
@[simp] theorem hill_velocity_initial (hW : Continuous W) (p : ℝ × ℝ) :
    hillVelocity u hW a p a = p.2 :=
  congrArg Prod.snd (hill_solution_initial hW p)

/-- The derivative of the position equals the velocity. -/
theorem hasDerivAt_hillPosition (hW : Continuous W) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (hillPosition u hW a p) (hillVelocity u hW a p t) t := by
  have h := hasDerivAt_hillSolution (u := u) (a := a) hW p t
  rw [hill_generator_apply] at h
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- The derivative of the velocity equals the Hill acceleration. -/
theorem hasDerivAt_hillVelocity (hW : Continuous W) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (hillVelocity u hW a p) (-((u ^ 2 + W t) * hillPosition u hW a p t)) t := by
  have h := hasDerivAt_hillSolution (u := u) (a := a) hW p t
  rw [hill_generator_apply] at h
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- The scalar position satisfies the second-order Hill equation at every time. -/
theorem hill_position_ode (hW : Continuous W) (p : ℝ × ℝ) (t : ℝ) :
    deriv (deriv (hillPosition u hW a p)) t + (u ^ 2 + W t) * hillPosition u hW a p t = 0 := by
  have h : deriv (hillPosition u hW a p) = hillVelocity u hW a p :=
    funext fun s => (hasDerivAt_hillPosition hW p s).deriv
  rw [h, (hasDerivAt_hillVelocity hW p t).deriv, neg_add_cancel]

/-- Every pair of scalar functions satisfying the Hill system is the trajectory
through its position and velocity at the prescribed initial time. -/
theorem eq_hill_solution_of_hasDerivAt (hW : Continuous W) {X V : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (V t) t)
    (hV : ∀ t, HasDerivAt V (-((u ^ 2 + W t) * X t)) t) :
    (fun t => (X t, V t)) = hillSolution u hW a (X a, V a) := by
  apply eq_hill_solution
  intro t
  rw [hill_generator_apply]
  exact (hX t).prodMk (hV t)

/-- The Wronskian of any two solutions of the same Hill system is constant. -/
theorem hill_wronskian_conserved {X₁ V₁ X₂ V₂ : ℝ → ℝ}
    (hX₁ : ∀ t, HasDerivAt X₁ (V₁ t) t)
    (hV₁ : ∀ t, HasDerivAt V₁ (-((u ^ 2 + W t) * X₁ t)) t)
    (hX₂ : ∀ t, HasDerivAt X₂ (V₂ t) t)
    (hV₂ : ∀ t, HasDerivAt V₂ (-((u ^ 2 + W t) * X₂ t)) t) (s t : ℝ) :
    X₁ s * V₂ s - X₂ s * V₁ s = X₁ t * V₂ t - X₂ t * V₁ t := by
  have h (r : ℝ) : HasDerivAt (fun z => X₁ z * V₂ z - X₂ z * V₁ z) 0 r := by
    refine (((hX₁ r).mul (hV₂ r)).sub ((hX₂ r).mul (hV₁ r))).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) s t

/-- The first normalized trajectory has initial position one and initial velocity zero. -/
@[expose] noncomputable def hillFundamentalFirst (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a : ℝ) : ℝ → ℝ × ℝ :=
  hillSolution u hW a (1, 0)

/-- The second normalized trajectory has initial position zero and initial velocity one. -/
@[expose] noncomputable def hillFundamentalSecond (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a : ℝ) : ℝ → ℝ × ℝ :=
  hillSolution u hW a (0, 1)

/-- The normalized phase columns recover the first standard basis vector at the initial time. -/
@[simp] theorem hill_fundamental_first_initial (hW : Continuous W) :
    hillFundamentalFirst u hW a a = (1, 0) :=
  hill_solution_initial hW _

/-- The normalized phase columns recover the second standard basis vector at the initial time. -/
@[simp] theorem hill_fundamental_second_initial (hW : Continuous W) :
    hillFundamentalSecond u hW a a = (0, 1) :=
  hill_solution_initial hW _

/-- The initial position and velocity are the coefficients of the normalized columns. -/
theorem hill_solution_eq_basis (hW : Continuous W) (p : ℝ × ℝ) (t : ℝ) :
    hillSolution u hW a p t =
      p.1 • hillFundamentalFirst u hW a t + p.2 • hillFundamentalSecond u hW a t := by
  let Y (s : ℝ) :=
    p.1 • hillFundamentalFirst u hW a s + p.2 • hillFundamentalSecond u hW a s
  have hY (s : ℝ) : HasDerivAt Y (hillGenerator u (W s) (Y s)) s := by
    change HasDerivAt Y (hillGenerator u (W s)
      (p.1 • hillFundamentalFirst u hW a s + p.2 • hillFundamentalSecond u hW a s)) s
    rw [map_add, map_smul, map_smul]
    exact ((hasDerivAt_hillSolution (u := u) (a := a) hW (1, 0) s).const_smul p.1).add
      ((hasDerivAt_hillSolution (u := u) (a := a) hW (0, 1) s).const_smul p.2)
  have hYa : Y a = p := by
    apply Prod.ext <;>
      simp only [Y, hill_fundamental_first_initial, hill_fundamental_second_initial,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, mul_one, zero_add, add_zero]
  have h := eq_hill_solution (a := a) hW hY
  rw [hYa] at h
  exact (congrFun h t).symm

/-- The Wronskian of the two normalized columns is one at every time. -/
theorem hill_fundamental_wronskian (hW : Continuous W) (t : ℝ) :
    (hillFundamentalFirst u hW a t).1 * (hillFundamentalSecond u hW a t).2 -
      (hillFundamentalSecond u hW a t).1 * (hillFundamentalFirst u hW a t).2 = 1 := by
  have h := hill_wronskian_conserved
    (hasDerivAt_hillPosition (u := u) (a := a) hW (1, 0))
    (hasDerivAt_hillVelocity (u := u) (a := a) hW (1, 0))
    (hasDerivAt_hillPosition (u := u) (a := a) hW (0, 1))
    (hasDerivAt_hillVelocity (u := u) (a := a) hW (0, 1)) t a
  rw [hill_position_initial, hill_velocity_initial, hill_position_initial,
    hill_velocity_initial, mul_zero, mul_one, sub_zero] at h
  exact h

/-- The phase transfer matrix from `a` to `b`, with the normalized Hill trajectories as columns. -/
@[expose] noncomputable def hillFundamentalMatrix (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(hillFundamentalFirst u hW a b).1, (hillFundamentalSecond u hW a b).1;
    (hillFundamentalFirst u hW a b).2, (hillFundamentalSecond u hW a b).2]

/-- The transfer over a zero-length interval is the identity. -/
@[simp] theorem hill_fundamental_matrix_initial (hW : Continuous W) :
    hillFundamentalMatrix u hW a a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hillFundamentalMatrix]

/-- The phase transfer between arbitrary endpoints has determinant one. -/
@[simp] theorem det_hill_fundamental_matrix (hW : Continuous W) (b : ℝ) :
    (hillFundamentalMatrix u hW a b).det = 1 := by
  rw [hillFundamentalMatrix, Matrix.det_fin_two_of]
  exact hill_fundamental_wronskian hW b

/-- Applying the phase transfer matrix to the initial state gives the final state. -/
theorem hill_fundamental_matrix_mulVec (hW : Continuous W) (p : ℝ × ℝ) (b : ℝ) :
    hillFundamentalMatrix u hW a b *ᵥ ![p.1, p.2] =
      ![(hillSolution u hW a p b).1, (hillSolution u hW a p b).2] := by
  rw [hill_solution_eq_basis, hillFundamentalMatrix]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Restarting the evolution at any intermediate time preserves the global trajectory. -/
theorem hill_solution_restart (hW : Continuous W) (p : ℝ × ℝ) (b c : ℝ) :
    hillSolution u hW b (hillSolution u hW a p b) c = hillSolution u hW a p c :=
  (congrFun (eq_hill_solution (a := b) hW (hasDerivAt_hillSolution hW p)) c).symm

/-- Evolving back from the final state recovers the original initial state. -/
@[simp] theorem hill_solution_round_trip (hW : Continuous W) (p : ℝ × ℝ) (b : ℝ) :
    hillSolution u hW b (hillSolution u hW a p b) a = p :=
  (hill_solution_restart hW p b a).trans (hill_solution_initial hW p)

/-- Transfer through an intermediate time equals transfer directly to the final time. -/
theorem hill_fundamental_matrix_mul (hW : Continuous W) (a b c : ℝ) :
    hillFundamentalMatrix u hW b c * hillFundamentalMatrix u hW a b =
      hillFundamentalMatrix u hW a c := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, ← Matrix.mulVec_mulVec,
    hill_fundamental_matrix_mulVec hW (v 0, v 1) b,
    hill_fundamental_matrix_mulVec hW (hillSolution u hW a (v 0, v 1) b) c,
    hill_solution_restart, hill_fundamental_matrix_mulVec hW (v 0, v 1) c]

/-- The phase transfer in reverse order is a left inverse of the forward transfer. -/
@[simp] theorem hill_fundamental_matrix_round_trip (hW : Continuous W) (a b : ℝ) :
    hillFundamentalMatrix u hW b a * hillFundamentalMatrix u hW a b = 1 := by
  rw [hill_fundamental_matrix_mul, hill_fundamental_matrix_initial]

end NLW
