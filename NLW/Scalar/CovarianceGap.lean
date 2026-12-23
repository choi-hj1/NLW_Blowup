module

public import NLW.Oscillator.GapWithForm
public import NLW.Oscillator.SmallChange

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Direct covariance elimination on a Hill gap

A positive covariance functional carries the coercive matrix comparison to
the localized trace. The trace in turn controls the position and current tests.
-/

public section

open WithLp
open scoped Matrix Matrix.Norms.Elementwise

namespace NLW

/-- The real part of the complex quadratic form of a two-component matrix test. -/
@[expose] def covarianceQuadratic (M : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) : ℝ :=
  (star z ⬝ᵥ (M *ᵥ z)).re

private theorem covarianceQuadratic_add (M N : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    covarianceQuadratic (M + N) z = covarianceQuadratic M z + covarianceQuadratic N z := by
  simp only [covarianceQuadratic, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private theorem covarianceQuadratic_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    covarianceQuadratic (M - N) z = covarianceQuadratic M z - covarianceQuadratic N z := by
  simp only [covarianceQuadratic, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

private theorem covarianceQuadratic_smul (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (z : Fin 2 → ℂ) : covarianceQuadratic (r • M) z = r * covarianceQuadratic M z := by
  simp only [covarianceQuadratic, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem covarianceQuadratic_one (z : Fin 2 → ℂ) :
    covarianceQuadratic 1 z = (z 0).re ^ 2 + (z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 := by
  simp only [covarianceQuadratic, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- On a real matrix, the real part of the complex quadratic form splits into
the two real quadratic forms on the real and imaginary parts of the vector. -/
theorem covarianceQuadratic_ofReal (B : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℂ) :
    covarianceQuadratic (Complex.ofRealHom.mapMatrix B) z =
      (fun i => (z i).re) ⬝ᵥ (B *ᵥ fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ (B *ᵥ fun i => (z i).im) := by
  simp only [covarianceQuadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Complex.star_def, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem isHermitian_ofReal_of_isSymm {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.IsSymm) : (Complex.ofRealHom.mapMatrix B).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.star_def, Complex.conj_ofReal, hB.apply i j]

private theorem pair_eq_zero_of_quadratic_bounds
    {X : Type*} (Λ : (X → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (hpos : ∀ F, (∀ x, (F x).IsHermitian ∧ ∀ z, 0 ≤ covarianceQuadratic (F x) z) → 0 ≤ Λ F)
    {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hzero : Λ (fun x => φ x • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0)
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.IsHermitian)
    (hlower : ∀ z, -covarianceQuadratic 1 z ≤ covarianceQuadratic T z)
    (hupper : ∀ z, covarianceQuadratic T z ≤ covarianceQuadratic 1 z) :
    Λ (fun x => φ x • T) = 0 := by
  have hadd := hpos ((fun x => φ x • 1) + (fun x => φ x • T)) (by
    intro x
    change (φ x • 1 + φ x • T).IsHermitian ∧
      ∀ z, 0 ≤ covarianceQuadratic (φ x • 1 + φ x • T) z
    rw [← smul_add]
    refine ⟨(Matrix.isHermitian_one.add hT).smul (IsSelfAdjoint.all _), fun z => ?_⟩
    rw [covarianceQuadratic_smul, covarianceQuadratic_add]
    exact mul_nonneg (hφ x) (neg_le_iff_add_nonneg'.mp (hlower z)))
  have hsub := hpos ((fun x => φ x • 1) - (fun x => φ x • T)) (by
    intro x
    change (φ x • 1 - φ x • T).IsHermitian ∧
      ∀ z, 0 ≤ covarianceQuadratic (φ x • 1 - φ x • T) z
    rw [← smul_sub]
    refine ⟨(Matrix.isHermitian_one.sub hT).smul (IsSelfAdjoint.all _), fun z => ?_⟩
    rw [covarianceQuadratic_smul, covarianceQuadratic_sub]
    exact mul_nonneg (hφ x) (sub_nonneg.mpr (hupper z)))
  rw [map_add, hzero, zero_add] at hadd
  rw [map_sub, hzero, sub_nonneg] at hsub
  exact le_antisymm hsub hadd

private theorem covarianceQuadratic_position (z : Fin 2 → ℂ) :
    covarianceQuadratic (Matrix.diagonal ![1, 0]) z = (z 0).re ^ 2 + (z 0).im ^ 2 := by
  simp [covarianceQuadratic, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem hillCurrentMatrix_entries :
    hillCurrentMatrix = !![0, -Complex.I / 2; Complex.I / 2, 0] := by
  have he : (1 : ℂ) / (2 * Complex.I) = -Complex.I / 2 := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)).2
    calc
      (1 : ℂ) = -(Complex.I * Complex.I) := by rw [Complex.I_mul_I, neg_neg]
      _ = -Complex.I / 2 * (2 * Complex.I) := by ring
  simp only [hillCurrentMatrix, he, neg_div, neg_neg]

private theorem covarianceQuadratic_current (z : Fin 2 → ℂ) :
    covarianceQuadratic hillCurrentMatrix z = (z 0).re * (z 1).im - (z 0).im * (z 1).re := by
  rw [hillCurrentMatrix_entries]
  simp [covarianceQuadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- A vanishing pairing with a uniformly coercive real symmetric test removes
the localized position, current, and trace pairings. Coercivity and symmetry
are needed only where the nonnegative localizer is nonzero. -/
theorem covariance_pairings_eq_zero_of_coercive
    {X : Type*} (Λ : (X → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (hpos : ∀ F, (∀ x, (F x).IsHermitian ∧ ∀ z, 0 ≤ covarianceQuadratic (F x) z) → 0 ≤ Λ F)
    {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) {B : X → Matrix (Fin 2) (Fin 2) ℝ}
    (hsymm : ∀ x, φ x ≠ 0 → (B x).IsSymm)
    {h : ℝ} (hh : 0 < h)
    (hcoercive : ∀ x, φ x ≠ 0 → ∀ y : Fin 2 → ℝ,
      h * (y 0 ^ 2 + y 1 ^ 2) ≤ y ⬝ᵥ (B x *ᵥ y))
    (hzero : Λ (fun x => φ x • Complex.ofRealHom.mapMatrix (B x)) = 0) :
    Λ (fun x => φ x • (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ∧
    Λ (fun x => φ x • hillCurrentMatrix) = 0 ∧
    Λ (fun x => φ x • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  let I : X → Matrix (Fin 2) (Fin 2) ℂ := fun x => φ x • 1
  let F : X → Matrix (Fin 2) (Fin 2) ℂ := fun x => φ x • Complex.ofRealHom.mapMatrix (B x)
  have hI := hpos I (by
    intro x
    refine ⟨Matrix.isHermitian_one.smul (IsSelfAdjoint.all _), fun z => ?_⟩
    change 0 ≤ covarianceQuadratic (φ x • 1) z
    rw [covarianceQuadratic_smul, covarianceQuadratic_one]
    exact mul_nonneg (hφ x) (by positivity))
  have hcompare := hpos (F - h • I) (by
    intro x
    change (φ x • Complex.ofRealHom.mapMatrix (B x) - h • (φ x • 1)).IsHermitian ∧
      ∀ z, 0 ≤ covarianceQuadratic (φ x • Complex.ofRealHom.mapMatrix (B x) - h • (φ x • 1)) z
    by_cases hx : φ x = 0
    · simp [hx, covarianceQuadratic]
    rw [smul_comm h (φ x), ← smul_sub]
    refine ⟨((isHermitian_ofReal_of_isSymm (hsymm x hx)).sub
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all h))).smul (IsSelfAdjoint.all _), fun z => ?_⟩
    rw [covarianceQuadratic_smul, covarianceQuadratic_sub, covarianceQuadratic_smul,
      covarianceQuadratic_one, covarianceQuadratic_ofReal]
    apply mul_nonneg (hφ x)
    have hre := hcoercive x hx (fun i => (z i).re)
    have him := hcoercive x hx (fun i => (z i).im)
    linarith only [hre, him])
  change Λ F = 0 at hzero
  rw [map_sub, map_smul, hzero, sub_nonneg, smul_eq_mul] at hcompare
  have htrace : Λ I = 0 := le_antisymm (nonpos_of_mul_nonpos_right hcompare hh) hI
  refine ⟨pair_eq_zero_of_quadratic_bounds Λ hpos hφ htrace ?_ ?_ ?_,
    pair_eq_zero_of_quadratic_bounds Λ hpos hφ htrace ?_ ?_ ?_, htrace⟩
  · apply Matrix.isHermitian_diagonal_of_self_adjoint
    apply Pi.isSelfAdjoint.mpr
    intro i
    fin_cases i <;> simp
  · intro z
    rw [covarianceQuadratic_one, covarianceQuadratic_position]
    linarith only [sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]
  · intro z
    rw [covarianceQuadratic_one, covarianceQuadratic_position]
    linarith only [sq_nonneg (z 1).re, sq_nonneg (z 1).im]
  · apply Matrix.IsHermitian.ext
    rw [hillCurrentMatrix_entries]
    have htwo : starRingEnd ℂ (2 : ℂ) = 2 := star_ofNat 2
    simp [Fin.forall_fin_two, Complex.conj_I, htwo]
  · intro z
    rw [covarianceQuadratic_one, covarianceQuadratic_current]
    nlinarith only [sq_nonneg ((z 0).re + (z 1).im), sq_nonneg ((z 0).im - (z 1).re),
      sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]
  · intro z
    rw [covarianceQuadratic_one, covarianceQuadratic_current]
    nlinarith only [sq_nonneg ((z 0).re - (z 1).im), sq_nonneg ((z 0).im + (z 1).re),
      sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]

/-- The covariant angle derivative of the centered periodic Hill form. -/
@[expose] noncomputable def centeredHillCovarianceMultiplier {V : ℝ → ℝ}
    (hV : Continuous V) (k σ h θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let S := centeredPeriodicHillForm k σ h hV
  let A := scaledHillGenerator k (V θ)
  deriv S θ + Aᵀ * S θ + S θ * A

/-- For a π-periodic potential, the covariant derivative is π-periodic in the
actual angle at each fixed frequency. -/
theorem periodic_centeredHillCovarianceMultiplier {V : ℝ → ℝ} (hV : Continuous V)
    (hper : Function.Periodic V Real.pi) (k σ h : ℝ) :
    Function.Periodic (centeredHillCovarianceMultiplier hV k σ h) Real.pi := by
  have hS := periodic_centeredPeriodicHillForm k σ h hV
  have hd (θ : ℝ) :
      deriv (centeredPeriodicHillForm k σ h hV) (θ + Real.pi) =
        deriv (centeredPeriodicHillForm k σ h hV) θ := by
    have hshift := deriv_comp_add_const (centeredPeriodicHillForm k σ h hV) Real.pi θ
    rw [show (fun t => centeredPeriodicHillForm k σ h hV (t + Real.pi)) =
      centeredPeriodicHillForm k σ h hV from funext hS] at hshift
    exact hshift.symm
  intro θ
  simp only [centeredHillCovarianceMultiplier, hS θ, hper θ, hd θ]

/-- The covariant derivative of the centered Hill form is symmetric. -/
theorem isSymm_centeredHillCovarianceMultiplier {V : ℝ → ℝ} (hV : Continuous V)
    (hper : Function.Periodic V Real.pi) {k σ h θ : ℝ} (hk : k ≠ 0) :
    (centeredHillCovarianceMultiplier hV k σ h θ).IsSymm := by
  let S := centeredPeriodicHillForm k σ h hV
  let A := scaledHillGenerator k (V θ)
  let transpose : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap
  have hs (t : ℝ) : (S t).IsSymm := isSymm_centeredPeriodicHillForm k σ h hV t
  have hd : HasDerivAt S (deriv S θ) θ :=
    ((contDiff_centeredPeriodicHillForm (σ := σ) (h := h) hV hk hper).differentiable
      (by decide) θ).hasDerivAt
  have ht : (fun t => transpose (S t)) = S := funext fun t => (hs t).eq
  have hdt := transpose.hasFDerivAt.comp_hasDerivAt θ hd
  rw [Function.comp_def, ht] at hdt
  have hsymm : (deriv S θ)ᵀ = deriv S θ := hdt.unique hd
  change (deriv S θ + Aᵀ * S θ + S θ * A)ᵀ = deriv S θ + Aᵀ * S θ + S θ * A
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (hs θ).eq, hsymm, add_right_comm]

/-- A zero weak pairing against the actual centered periodic Hill multiplier
eliminates the three localized covariance tests. The frequency and the angle
may vary independently on the phase space. The centered transfer estimates
are needed only at frequencies seen by the localizer. -/
theorem covariance_pairings_eq_zero_of_centered_hill_gap
    {X : Type*} (Λ : (X → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (hpos : ∀ F, (∀ x, (F x).IsHermitian ∧ ∀ z, 0 ≤ covarianceQuadratic (F x) z) → 0 ≤ Λ F)
    {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) (k θ : X → ℝ)
    {V : ℝ → ℝ} (hV : Continuous V) (hper : Function.Periodic V Real.pi)
    {σ h C : ℝ} (hC : ∀ t, |V t| ≤ C) (hσ : σ ^ 2 = 1) (hh : 0 < h) (hsmall : h ≤ 1 / 10)
    (hk : ∀ x, φ x ≠ 0 → 1 / 2 ≤ k x)
    (hgap : ∀ x, φ x ≠ 0 →
      let M := normalizedHillTransfer (k x) hV (-(Real.pi / 2)) (Real.pi / 2)
      ∀ y : Fin 2 → ℝ,
        h / 2 * (y 0 ^ 2 + y 1 ^ 2) ≤ y ⬝ᵥ (gapForm σ M *ᵥ y) ∧
        (y 0 ^ 2 + y 1 ^ 2) / 4 ≤ (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ∧
        (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ≤ 4 * (y 0 ^ 2 + y 1 ^ 2))
    (hzero : Λ (fun x => φ x • Complex.ofRealHom.mapMatrix
      (centeredHillCovarianceMultiplier hV (k x) σ h (θ x))) = 0) :
    Λ (fun x => φ x • (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ∧
    Λ (fun x => φ x • hillCurrentMatrix) = 0 ∧
    Λ (fun x => φ x • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  refine covariance_pairings_eq_zero_of_coercive Λ hpos hφ ?_
    (h := (1 / (160 * Real.exp (4 * Real.pi * C))) * h) (by positivity) ?_ hzero
  · intro x hx
    exact isSymm_centeredHillCovarianceMultiplier hV hper
      (((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hk x hx)).ne')
  · intro x hx y
    have hbound := (centered_periodic_hill_form_bounds hV hper (hk x hx) hC hσ hh hsmall
      (hgap x hx)).2 (θ x) y
    simpa only [centeredHillCovarianceMultiplier, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two] using hbound

end NLW
