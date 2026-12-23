module

public import NLW.Scalar.ContinuousVirial
public import NLW.Scalar.CovarianceMeasure
public import NLW.Scalar.TorusRay

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! # The finite-frequency current transport symbol

The lower matrix and the first Weyl commutator contribute to the slow current
test. The frozen covariance identity converts the frequency symbol to the
position measure, while the Hill current gives the signed measure.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise

/-- The lower matrix of the positive-frequency carrier system. -/
@[expose] noncomputable def positiveHillDriftMatrix (r c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(r : ℂ), ((-2 * c : ℝ) : ℂ)]

/-- The lower matrix contributes the real scalar rate `r - 2c` to the current. -/
theorem positiveHillDriftMatrix_current (r c : ℝ) :
    (positiveHillDriftMatrix r c)ᴴ * hillCurrentMatrix +
      hillCurrentMatrix * positiveHillDriftMatrix r c = (r - 2 * c) • hillCurrentMatrix := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [positiveHillDriftMatrix, hillCurrentMatrix, Matrix.vecMul_diagonal,
      Complex.real_smul] <;> ring

/-- The principal Hill term is skew for the current pairing. -/
theorem complexScaledHillGenerator_conjTranspose_mul_current (k V : ℝ) :
    (complexScaledHillGenerator k V)ᴴ * hillCurrentMatrix =
      -(hillCurrentMatrix * complexScaledHillGenerator k V) :=
  eq_neg_of_add_eq_zero_left (complexScaledHillGenerator_current k V)

/-- The first current commutator symbol `-J A_k / i` has the two displayed diagonal weights. -/
theorem neg_hillCurrentFrequencySymbol_eq {k : ℝ} (hk : k ≠ 0) (V : ℝ) :
    -hillCurrentFrequencySymbol k V =
      !![(((V / k ^ 2 - 1) / 2 : ℝ) : ℂ), 0; 0, -(1 / 2)] := by
  rw [hillCurrentFrequencySymbol_eq hk V]
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_zero, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_ofNat]; ring

/-- On Hermitian covariance densities the trace test of the Hill current is the
imaginary part of the lower off-diagonal entry. -/
theorem trace_hillCurrentMatrix_mul {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    Matrix.trace (hillCurrentMatrix * M) = (M 1 0).im := by
  have h : M 0 1 = star (M 1 0) := by
    simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hM 0) 1).symm
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hillCurrentMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero, h]
  apply Complex.ext
  all_goals simp [div_eq_mul_inv, mul_inv_rev, Complex.inv_I, Complex.mul_re, Complex.mul_im]
  ring

section ContinuousPairings

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- The slow current test before the angle average. Its terms are the slow
derivative, the two lower matrix products and the first Weyl correction. -/
@[expose] noncomputable def hillCurrentTransportTest (slow : C(X, S))
    (k : C(S, ℝ)) (V : C(X, ℝ)) (hk : ∀ s, 0 < k s)
    (r Q TQ HQ : C(S, ℝ)) (c : ℝ) : C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun x =>
    covarianceOperator (positiveHillDriftMatrix (r (slow x)) c)
      (Q (slow x) • hillCurrentMatrix) (TQ (slow x) • hillCurrentMatrix) -
      HQ (slow x) • hillCurrentFrequencySymbol (k (slow x)) (V x), by
    have hC : Continuous (fun x => positiveHillDriftMatrix (r (slow x)) c) := by
      apply continuous_matrix
      simp only [Fin.forall_fin_two, positiveHillDriftMatrix, Matrix.diagonal_vec2,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨Complex.continuous_ofReal.comp (r.continuous.comp slow.continuous),
        continuous_const⟩, ⟨continuous_const, continuous_const⟩⟩
    have hQ := (Q.continuous.comp slow.continuous).smul
      (continuous_const (y := hillCurrentMatrix))
    have hT := (TQ.continuous.comp slow.continuous).smul
      (continuous_const (y := hillCurrentMatrix))
    have hF : Continuous (fun x => hillCurrentFrequencySymbol (k (slow x)) (V x)) := by
      exact (continuousHillCurrentFrequencySymbol (k.comp slow) V
        (fun x => (hk (slow x)).ne')).continuous.congr
          (continuousHillCurrentFrequencySymbol_apply _ _ _)
    exact ((hT.add (hC.matrix_conjTranspose.matrix_mul hQ)).add (hQ.matrix_mul hC)).sub
      ((HQ.continuous.comp slow.continuous).smul hF)⟩

/-- The raw slow current test collects into a current weight and a negative
frequency weight. -/
theorem hillCurrentTransportTest_eq (slow : C(X, S))
    (k : C(S, ℝ)) (V : C(X, ℝ)) (hk : ∀ s, 0 < k s)
    (r Q TQ HQ : C(S, ℝ)) (c : ℝ) :
    hillCurrentTransportTest slow k V hk r Q TQ HQ c =
      slowCovarianceTest slow hillCurrentMatrix (TQ + (r - ContinuousMap.const S (2 * c)) * Q) -
        HQ.comp slow • continuousHillCurrentFrequencySymbol (k.comp slow) V
          (fun x => (hk (slow x)).ne') := by
  apply ContinuousMap.ext
  intro x
  simp only [hillCurrentTransportTest, ContinuousMap.coe_mk, sub_apply,
    slowCovarianceTest_apply, add_apply, mul_apply,
    ContinuousMap.const_apply, ContinuousMap.smul_apply', ContinuousMap.comp_apply,
    continuousHillCurrentFrequencySymbol_apply, covarianceOperator, Matrix.mul_smul,
    Matrix.smul_mul, add_assoc, ← smul_add, positiveHillDriftMatrix_current,
    ← mul_smul, ← add_smul]
  rw [mul_comm (Q (slow x))]

variable [MeasurableSpace S]

/-- The position measure and the positive splitting of the signed current
convert the integrated slow matrix test to its two scalar measure pairings. -/
theorem integral_hillCurrentTransportTest
    {Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ}
    {slow : C(X, S)} {θ : C(X, Icc (0 : ℝ) (2 * Real.pi))} {k : C(S, ℝ)}
    {V : C(ℝ, ℝ)} {hk : ∀ s, 0 < k s}
    (hweak : IsContinuousFrozenCovariance Λ.toLinearMap slow θ k V hk)
    {μ νPos νNeg : Measure S}
    (hμ : ∀ f : C(S, ℝ), (∫ s, f s ∂μ) =
      Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f))
    (hν : ∀ f : C(S, ℝ), (∫ s, f s ∂νPos) - (∫ s, f s ∂νNeg) =
      Λ (slowCovarianceTest slow hillCurrentMatrix f))
    (r Q TQ HQ : C(S, ℝ)) (c : ℝ) :
    Λ (hillCurrentTransportTest slow k (V.comp (covarianceAngle θ)) hk r Q TQ HQ c) =
      ((∫ s, (TQ s + (r s - 2 * c) * Q s) ∂νPos) -
        (∫ s, (TQ s + (r s - 2 * c) * Q s) ∂νNeg)) - ∫ s, HQ s ∂μ := by
  rw [hillCurrentTransportTest_eq, map_sub, ← hν]
  have hf := hweak.frequency_virial HQ
  change Λ _ = Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) HQ) at hf
  rw [hf, ← hμ]
  rfl

end ContinuousPairings

section TorusPairings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The slow drift on tests at fixed scaled-covector coordinates, including
the negative radial term from the time-dependent scaling. -/
@[expose] noncomputable def torusRaySlowDeriv (m Q : TorusRayPhase E → ℝ)
    (ω : ℝ × ℝ) (δ : ℝ) (q : TorusRayPhase E) : ℝ :=
  torusRayTimeDeriv Q ω q + torusRayBracket m Q q -
    δ * fderiv ℝ Q q (0, 0, q.2.2)

/-- Testing the existing controlled field gives the Hamilton derivative minus
the control times the slow derivative. -/
theorem torus_ray_fderiv_velocity_eq_bracket_sub_slowDeriv
    (k m Q : TorusRayPhase E → ℝ) (ω : ℝ × ℝ) (δ v : ℝ) (q : TorusRayPhase E) :
    fderiv ℝ Q q (torusRayVelocity k m ω δ q v) =
      torusRayBracket k Q q - v * torusRaySlowDeriv m Q ω δ q := by
  have h (f : TorusRayPhase E → ℝ) :
      (0, torusRayFiberGrad f q, -torusRayBaseGrad f q) =
        ((0, torusRayFiberGrad f q, 0) : TorusRayPhase E) -
          (0, 0, torusRayBaseGrad f q) := by simp
  have hHam (f : TorusRayPhase E → ℝ) :
      fderiv ℝ Q q (0, torusRayFiberGrad f q, -torusRayBaseGrad f q) =
        torusRayBracket f Q q := by
    rw [h, map_sub, torusRayBracket, torus_ray_inner_baseGrad, torus_ray_inner_fiberGrad]
  have hSlow :
      ((torusAngularVelocity ω q.1, torusRayFiberGrad m q,
          -torusRayBaseGrad m q - δ • q.2.2) : TorusRayPhase E) =
        (torusAngularVelocity ω q.1, 0, 0) +
          (0, torusRayFiberGrad m q, -torusRayBaseGrad m q) - δ • (0, 0, q.2.2) := by
    simp
  have hVelocity :
      torusRayVelocity k m ω δ q v =
        (0, torusRayFiberGrad k q, -torusRayBaseGrad k q) -
          v • (torusAngularVelocity ω q.1, torusRayFiberGrad m q,
            -torusRayBaseGrad m q - δ • q.2.2) := by
    rw [torusRayVelocity_apply]
    simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_sub, smul_neg, zero_sub,
      smul_smul, mul_comm v δ, neg_smul, Prod.mk.injEq, true_and]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    ac_rfl
  rw [hVelocity, map_sub, hHam, map_smul, hSlow, map_sub, map_add, hHam, map_smul]
  rfl

/-- In the Weyl sign convention, the bracket of the test with the magnitude
is the negative of the Hamilton derivative of the test. -/
theorem torus_ray_bracket_swap (Q k : TorusRayPhase E → ℝ) (q : TorusRayPhase E) :
    torusRayBracket Q k q = -torusRayBracket k Q q := by
  simp only [torusRayBracket, neg_sub, real_inner_comm (torusRayBaseGrad Q q),
    real_inner_comm (torusRayFiberGrad Q q)]

/-- The logarithmic drift before the radial scaling term is the negative of
`torusRayError`. -/
theorem torus_ray_drift_rate_eq_neg_error (k m : TorusRayPhase E → ℝ)
    (ω : ℝ × ℝ) (q : TorusRayPhase E) :
    (torusRayTimeDeriv k ω q + torusRayBracket m k q) / k q =
      -torusRayError k m ω q := by
  rw [torusRayError, ← neg_div, torus_ray_bracket_swap m k q, neg_sub, sub_eq_add_neg]

/-- The slow derivative of the degree-one magnitude includes the scaling
term with the same negative sign as the torus error. -/
theorem torus_ray_slowDeriv_magnitude
    {k m : TorusRayPhase E → ℝ} (ω : ℝ × ℝ) (δ : ℝ) {q : TorusRayPhase E}
    (hk : torus_ray_pos_homogeneous k) (hkd : DifferentiableAt ℝ k q)
    (hmd : DifferentiableAt ℝ m q) (hpos : 0 < k q) :
    torusRaySlowDeriv m k ω δ q = -(δ + torusRayError k m ω q) * k q := by
  have h := torus_ray_fderiv_magnitude ω δ 1 hk hkd hmd hpos
  have hSelf : torusRayBracket k k q = 0 := by
    rw [torusRayBracket, real_inner_comm (torusRayBaseGrad k q), sub_self]
  rw [torus_ray_fderiv_velocity_eq_bracket_sub_slowDeriv, hSelf, one_mul,
    zero_sub, mul_one] at h
  rw [neg_mul, ← h, neg_neg]

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] [MeasurableSpace S]

/-- On a compact positive-frequency slow space, the frozen covariance
equation and the integrated slow matrix balance give the finite-frequency
two-measures identity with the exact torus drift and rate. -/
theorem integral_torus_two_measures_of_hillCurrentTransportTest
    {Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ}
    {slow : C(X, S)} {θ : C(X, Icc (0 : ℝ) (2 * Real.pi))} {V : C(ℝ, ℝ)}
    (p : C(S, TorusRayPhase E)) (k m Q : TorusRayPhase E → ℝ)
    (ω : ℝ × ℝ) (δ c : ℝ)
    (hkCont : Continuous (k ∘ p)) (hk : ∀ s, 0 < k (p s))
    (hweak : IsContinuousFrozenCovariance Λ.toLinearMap slow θ ⟨k ∘ p, hkCont⟩ V hk)
    {μ νPos νNeg : Measure S}
    (hμ : ∀ f : C(S, ℝ), (∫ s, f s ∂μ) =
      Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f))
    (hν : ∀ f : C(S, ℝ), (∫ s, f s ∂νPos) - (∫ s, f s ∂νNeg) =
      Λ (slowCovarianceTest slow hillCurrentMatrix f))
    (hRate : Continuous (fun s => (torusRayTimeDeriv k ω (p s) +
      torusRayBracket m k (p s)) / k (p s)))
    (hQ : Continuous (Q ∘ p)) (hTQ : Continuous (torusRaySlowDeriv m Q ω δ ∘ p))
    (hHQ : Continuous (torusRayBracket k Q ∘ p))
    (hbalance : Λ (hillCurrentTransportTest slow ⟨k ∘ p, hkCont⟩ (V.comp (covarianceAngle θ)) hk
      ⟨_, hRate⟩ ⟨_, hQ⟩ ⟨_, hTQ⟩ ⟨_, hHQ⟩ c) = 0) :
    (∫ s, torusRayBracket k Q (p s) ∂μ) =
      (∫ s, (torusRaySlowDeriv m Q ω δ (p s) -
        (2 * c + torusRayError k m ω (p s)) * Q (p s)) ∂νPos) -
      (∫ s, (torusRaySlowDeriv m Q ω δ (p s) -
        (2 * c + torusRayError k m ω (p s)) * Q (p s)) ∂νNeg) := by
  have h := integral_hillCurrentTransportTest hweak hμ hν
    ⟨_, hRate⟩ ⟨_, hQ⟩ ⟨_, hTQ⟩ ⟨_, hHQ⟩ c
  rw [hbalance] at h
  have hRateEq (s : S) :
      (torusRayTimeDeriv k ω (p s) + torusRayBracket m k (p s)) / k (p s) - 2 * c =
        -(2 * c + torusRayError k m ω (p s)) := by
    rw [torus_ray_drift_rate_eq_neg_error]
    ring
  simp only [ContinuousMap.coe_mk, Function.comp_apply, hRateEq, neg_mul, ← sub_eq_add_neg] at h
  exact (sub_eq_zero.mp h.symm).symm

end TorusPairings

end NLW
