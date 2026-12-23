module

public import NLW.Angular.Orthogonality
public import NLW.Angular.Profiles
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # The angular potential and its first directional derivatives -/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- The sine expansion that produces the angular source under time differentiation. -/
@[expose] noncomputable def angularPotential (N : ℕ) (a : ℝ) (θ : ℝ × ℝ) : ℝ :=
  ∑ i : AngularIndex N, (a / angularTemporal N i) * angularSin N i θ

/-- The direction of the time derivative in the two angular variables. -/
@[expose] noncomputable def angularTime (N : ℕ) : ℝ × ℝ :=
  (1 / (10 * (N : ℝ)), Real.sqrt 2 / (10 * (N : ℝ)))

/-- The direction of the first planar derivative in the two angular variables. -/
@[expose] noncomputable def angularX (N : ℕ) (Λ : ℝ) : ℝ × ℝ :=
  (Λ / (10 * (N : ℝ)), 0)

/-- The direction of the second planar derivative in the two angular variables. -/
@[expose] noncomputable def angularY (N : ℕ) (Λ : ℝ) : ℝ × ℝ :=
  (0, Λ / (10 * (N : ℝ)))

theorem contDiff_angularPhase (u : ℤ × ℤ) (φ : ℝ) : ContDiff ℝ ∞ (angularPhase u φ) := by
  unfold angularPhase
  fun_prop

theorem contDiff_angularCos (N : ℕ) (i : AngularIndex N) : ContDiff ℝ ∞ (angularCos N i) :=
  Real.contDiff_cos.comp (contDiff_angularPhase _ _)

theorem contDiff_angularSin (N : ℕ) (i : AngularIndex N) : ContDiff ℝ ∞ (angularSin N i) :=
  Real.contDiff_sin.comp (contDiff_angularPhase _ _)

theorem contDiff_angularPotential (N : ℕ) (a : ℝ) : ContDiff ℝ ∞ (angularPotential N a) :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_angularSin N i)

theorem angularMean_angularPotential {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    angularMean (angularPotential N a) = 0 := by
  unfold angularPotential
  rw [angularMean_sum Finset.univ (f := fun i θ => a / angularTemporal N i * angularSin N i θ)
    (fun i _ => continuous_const.mul (continuous_angularSin N i))]
  simp only [angularMean_const_mul, angularMean_angularSin hN, mul_zero, Finset.sum_const_zero]

/-- The directional derivative of a phase is the integer label paired with the direction. -/
theorem fderiv_angularPhase_apply (u : ℤ × ℤ) (φ : ℝ) (θ z : ℝ × ℝ) :
    fderiv ℝ (angularPhase u φ) θ z = (u.1 : ℝ) * z.1 + (u.2 : ℝ) * z.2 := by
  have hfst := (hasFDerivAt_fst (𝕜 := ℝ) (p := θ)).const_mul (u.1 : ℝ)
  have hsnd := (hasFDerivAt_snd (𝕜 := ℝ) (p := θ)).const_mul (u.2 : ℝ)
  unfold angularPhase
  rw [((hfst.fun_add hsnd).add_const φ).fderiv]
  rfl

/-- The directional derivative of a cosine is minus the sine times the phase derivative. -/
theorem fderiv_angularCos_apply (N : ℕ) (i : AngularIndex N) (θ z : ℝ × ℝ) :
    fderiv ℝ (angularCos N i) θ z =
      -angularSin N i θ * (((angularLabel N i).1 : ℝ) * z.1 + ((angularLabel N i).2 : ℝ) * z.2) := by
  let phase := angularPhase (angularLabel N i) (angularOffset N i)
  have hphase : DifferentiableAt ℝ phase θ := (contDiff_angularPhase _ _).differentiable (by simp) θ
  have h := (Real.hasDerivAt_cos (phase θ)).comp_hasFDerivAt θ hphase.hasFDerivAt
  change fderiv ℝ (Real.cos ∘ phase) θ z = _
  rw [h.fderiv]
  change -Real.sin (phase θ) * fderiv ℝ phase θ z = _
  simp only [phase, fderiv_angularPhase_apply, angularSin]

/-- The directional derivative of a sine is the cosine times the phase derivative. -/
theorem fderiv_angularSin_apply (N : ℕ) (i : AngularIndex N) (θ z : ℝ × ℝ) :
    fderiv ℝ (angularSin N i) θ z =
      angularCos N i θ * (((angularLabel N i).1 : ℝ) * z.1 + ((angularLabel N i).2 : ℝ) * z.2) := by
  let phase := angularPhase (angularLabel N i) (angularOffset N i)
  have hphase : DifferentiableAt ℝ phase θ := (contDiff_angularPhase _ _).differentiable (by simp) θ
  have h := (Real.hasDerivAt_sin (phase θ)).comp_hasFDerivAt θ hphase.hasFDerivAt
  change fderiv ℝ (Real.sin ∘ phase) θ z = _
  rw [h.fderiv]
  change Real.cos (phase θ) * fderiv ℝ phase θ z = _
  simp only [phase, fderiv_angularPhase_apply, angularCos]

/-- A mode's pairing with the time direction gives its temporal frequency. -/
theorem angular_label_pair_time (N : ℕ) (i : AngularIndex N) :
    ((angularLabel N i).1 : ℝ) * (angularTime N).1 +
      ((angularLabel N i).2 : ℝ) * (angularTime N).2 = angularTemporal N i := by
  simp only [angularTime, angularTemporal, angularVector, div_eq_mul_inv]
  ring

/-- A mode's pairing with the first spatial direction gives its first frequency component. -/
theorem angular_label_pair_x (N : ℕ) (Λ : ℝ) (i : AngularIndex N) :
    ((angularLabel N i).1 : ℝ) * (angularX N Λ).1 +
      ((angularLabel N i).2 : ℝ) * (angularX N Λ).2 = (angularWaveVector N Λ i).1 := by
  simp only [angularX, angularWaveVector, angularVector, Prod.smul_fst, smul_eq_mul, div_eq_mul_inv]
  ring

/-- A mode's pairing with the second spatial direction gives its second frequency component. -/
theorem angular_label_pair_y (N : ℕ) (Λ : ℝ) (i : AngularIndex N) :
    ((angularLabel N i).1 : ℝ) * (angularY N Λ).1 +
      ((angularLabel N i).2 : ℝ) * (angularY N Λ).2 = (angularWaveVector N Λ i).2 := by
  simp only [angularY, angularWaveVector, angularVector, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Directional differentiation of the potential acts termwise on its sine expansion. -/
theorem fderiv_angularPotential_apply (N : ℕ) (a : ℝ) (θ z : ℝ × ℝ) :
    fderiv ℝ (angularPotential N a) θ z =
      ∑ i : AngularIndex N, (a / angularTemporal N i * angularCos N i θ) *
        (((angularLabel N i).1 : ℝ) * z.1 + ((angularLabel N i).2 : ℝ) * z.2) := by
  have hd (i : AngularIndex N) : DifferentiableAt ℝ (angularSin N i) θ :=
    (contDiff_angularSin N i).differentiable (by simp) θ
  unfold angularPotential
  rw [fderiv_fun_sum (fun i _ => (hd i).const_mul (a / angularTemporal N i))]
  change (ContinuousLinearMap.apply ℝ ℝ z) (∑ i : AngularIndex N,
    fderiv ℝ (fun t => a / angularTemporal N i * angularSin N i t) θ) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [((hd i).hasFDerivAt.const_mul (a / angularTemporal N i)).fderiv]
  change (a / angularTemporal N i) * fderiv ℝ (angularSin N i) θ z = _
  rw [fderiv_angularSin_apply, mul_assoc]

/-- The time derivative of the potential gives the cosine source profile. -/
theorem fderiv_angularPotential_time {N : ℕ} (hN : 1 ≤ N) (a : ℝ) (θ : ℝ × ℝ) :
    fderiv ℝ (angularPotential N a) θ (angularTime N) =
      angularSource N a (fun i => angularCos N i θ) := by
  rw [fderiv_angularPotential_apply, angularSource]
  apply Finset.sum_congr rfl
  intro i _
  have hν := (zero_lt_one.trans_le (angular_temporal_bounds hN i).1).ne'
  rw [angular_label_pair_time, mul_right_comm, div_mul_cancel₀ _ hν]

/-- The two spatial derivatives of the potential give the planar gradient profile. -/
theorem fderiv_angularPotential_planar (N : ℕ) (Λ a : ℝ) (θ : ℝ × ℝ) :
    (fderiv ℝ (angularPotential N a) θ (angularX N Λ),
      fderiv ℝ (angularPotential N a) θ (angularY N Λ)) =
      angularGradient N Λ a (fun i => angularCos N i θ) := by
  apply Prod.ext
  · simp only [fderiv_angularPotential_apply, angular_label_pair_x, angularGradient,
      Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
  · simp only [fderiv_angularPotential_apply, angular_label_pair_y, angularGradient,
      Prod.snd_sum, Prod.smul_snd, smul_eq_mul]

end NLW
