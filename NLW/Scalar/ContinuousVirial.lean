module

public import NLW.Scalar.ContinuousCurrent
public import NLW.Scalar.CovarianceCurrent
public import NLW.Scalar.CovarianceVirial
public import NLW.Scalar.CovarianceWeight
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Continuous frozen Hill covariance pairings

Continuous slow weights multiply smooth periodic matrix profiles in the weak
equation. The constant off-diagonal profile, the periodized cutoff and the
periodic current primitive give the virial and current identities on compact
phase spaces. The identities use only continuity and real linearity.
-/

public section

open Function Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- The real coordinate of a continuous angle representative in the closed period. -/
def covarianceAngle (θ : C(X, Icc (0 : ℝ) (2 * Real.pi))) : C(X, ℝ) :=
  ⟨fun x => (θ x : ℝ), continuous_subtypeVal.comp θ.continuous⟩

/-- Evaluation of the real angle coordinate. -/
@[simp] theorem covarianceAngle_apply (θ : C(X, Icc (0 : ℝ) (2 * Real.pi))) (x : X) :
    covarianceAngle θ x = (θ x : ℝ) := by
  unfold covarianceAngle
  rfl

private theorem continuous_complexScaledHillGenerator (k V : C(X, ℝ))
    (hk : ∀ x, k x ≠ 0) : Continuous (fun x => complexScaledHillGenerator (k x) (V x)) := by
  apply continuous_matrix
  simp only [Fin.forall_fin_two, complexScaledHillGenerator, scaledHillGenerator,
    RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨continuous_const, Complex.continuous_ofReal.comp k.continuous⟩,
    ⟨Complex.continuous_ofReal.comp (k.continuous.neg.sub (V.continuous.div k.continuous hk)),
      continuous_const⟩⟩

/-- The covariance operator on a smooth angle profile, evaluated on continuous fields
of frequency, potential and angle. A slow weight can multiply the resulting map. -/
noncomputable def continuousCovarianceOperatorTest (k V t : C(X, ℝ)) (hk : ∀ x, k x ≠ 0)
    (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hR : ContDiff ℝ ∞ R) :
    C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun x => covarianceOperator (complexScaledHillGenerator (k x) (V x)) (R (t x))
      (deriv R (t x)), by
    have hA := continuous_complexScaledHillGenerator k V hk
    have hQ := hR.continuous.comp t.continuous
    have hd := (hR.continuous_deriv (by simp)).comp t.continuous
    exact (hd.add (hA.matrix_conjTranspose.matrix_mul hQ)).add (hQ.matrix_mul hA)⟩

/-- Pointwise evaluation of the continuous covariance test. -/
@[simp] theorem continuousCovarianceOperatorTest_apply (k V t : C(X, ℝ)) (hk : ∀ x, k x ≠ 0)
    (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hR : ContDiff ℝ ∞ R) (x : X) :
    continuousCovarianceOperatorTest k V t hk R hR x =
      covarianceOperator (complexScaledHillGenerator (k x) (V x)) (R (t x))
        (deriv R (t x)) := by
  unfold continuousCovarianceOperatorTest
  rfl

/-- The weak frozen Hill equation tested by products of a continuous slow weight
and a smooth periodic angle profile. The derivative acts on the angle profile. -/
@[expose] def IsContinuousFrozenCovariance
    (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (slow : C(X, S)) (θ : C(X, Icc (0 : ℝ) (2 * Real.pi))) (k : C(S, ℝ))
    (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s) : Prop :=
  ∀ (w : C(S, ℝ)) (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ContDiff ℝ ∞ R), Periodic R (2 * Real.pi) →
    Λ (w.comp slow • continuousCovarianceOperatorTest (k.comp slow) (V.comp (covarianceAngle θ))
      (covarianceAngle θ) (fun x => (hk (slow x)).ne') R hR) = 0

/-- The current-frequency symbol evaluated on continuous frequency and potential fields. -/
noncomputable def continuousHillCurrentFrequencySymbol (k V : C(X, ℝ))
    (hk : ∀ x, k x ≠ 0) : C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun x => hillCurrentFrequencySymbol (k x) (V x), by
    simp only [hillCurrentFrequencySymbol_eq (hk _)]
    apply continuous_matrix
    simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpot := V.continuous.div (k.continuous.pow 2) (fun x => pow_ne_zero 2 (hk x))
    exact ⟨⟨Complex.continuous_ofReal.comp ((continuous_const.sub hpot).div_const 2),
      continuous_const⟩, ⟨continuous_const, continuous_const⟩⟩⟩

/-- Pointwise evaluation of the continuous current-frequency symbol. -/
@[simp] theorem continuousHillCurrentFrequencySymbol_apply (k V : C(X, ℝ))
    (hk : ∀ x, k x ≠ 0) (x : X) :
    continuousHillCurrentFrequencySymbol k V hk x =
      hillCurrentFrequencySymbol (k x) (V x) := by
  unfold continuousHillCurrentFrequencySymbol
  rfl

private theorem contDiff_offDiag {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => hillCovarianceOffDiag (f t)) := by
  have hcoe : ContDiff ℝ ∞ (fun t => (f t : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  apply contDiff_pi.mpr
  simp only [Fin.forall_fin_two]
  constructor <;> apply contDiff_pi.mpr <;> simp only [Fin.forall_fin_two] <;>
    constructor <;>
    simp only [hillCovarianceOffDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact contDiff_const
  · exact hcoe
  · exact hcoe
  · exact contDiff_const

private theorem smul_hillCovarianceOffDiag (a r : ℝ) :
    a • hillCovarianceOffDiag r = hillCovarianceOffDiag (a * r) := by
  apply Matrix.ext
  simp [Fin.forall_fin_two, hillCovarianceOffDiag, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_mul]

private theorem deriv_periodicCovarianceCutoff_eq {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    deriv periodicCovarianceCutoff t = deriv covarianceCutoff t := by
  have hu := uniqueDiffOn_Icc (mul_pos (by norm_num) Real.pi_pos) t ht
  have h := (contDiff_covarianceCutoff.differentiable (by simp) t).hasDerivAt
  have hp := (contDiff_periodicCovarianceCutoff.differentiable (by simp) t).hasDerivAt
  exact (hp.hasDerivWithinAt.derivWithin hu).symm.trans
    ((h.hasDerivWithinAt.congr_of_mem (fun _ ha => periodicCovarianceCutoff_eq ha) ht).derivWithin hu)

variable {Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ}
  {slow : C(X, S)} {θ : C(X, Icc (0 : ℝ) (2 * Real.pi))} {k : C(S, ℝ)}
  {V : C(ℝ, ℝ)} {hk : ∀ s, 0 < k s}

/-- The angle profile with off-diagonal entry `χ²/2`, multiplied by the
continuous slow weight `w/k`, gives the weighted virial moment. -/
theorem IsContinuousFrozenCovariance.virial_moment
    (hweak : IsContinuousFrozenCovariance Λ slow θ k V hk)
    (w : C(S, ℝ)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hper : Periodic χ (2 * Real.pi)) :
    Λ (w.comp slow • continuousCovarianceVirialMatrix (k.comp slow) (V.comp (covarianceAngle θ))
      ((⟨χ, hχ.continuous⟩ : C(ℝ, ℝ)).comp (covarianceAngle θ))
      ((⟨deriv χ, hχ.continuous_deriv (by simp)⟩ : C(ℝ, ℝ)).comp (covarianceAngle θ))
      (fun x => (hk (slow x)).ne')) = 0 := by
  let R (t : ℝ) := hillCovarianceOffDiag (χ t ^ 2 / 2)
  have hR : ContDiff ℝ ∞ R := contDiff_offDiag ((hχ.pow 2).div_const 2)
  let u : C(S, ℝ) := ⟨fun s => w s / k s, w.continuous.div k.continuous (fun s => (hk s).ne')⟩
  have h := hweak u R hR (hper.comp (fun r : ℝ => hillCovarianceOffDiag (r ^ 2 / 2)))
  convert h using 2
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.smul_apply', ContinuousMap.comp_apply, continuousCovarianceOperatorTest_apply,
    continuousCovarianceVirialMatrix_apply, ContinuousMap.coe_mk, covarianceAngle_apply]
  have hd : deriv R (θ x) = hillCovarianceOffDiag (χ (θ x) * deriv χ (θ x)) := by
    simpa only [R, mul_one, div_one] using
      (hasDerivAt_hillCovarianceCutoff 1 (hχ.differentiable (by simp) (θ x : ℝ)).hasDerivAt).deriv
  rw [show u (slow x) = w (slow x) * (k (slow x))⁻¹ from div_eq_mul_inv ..,
    mul_smul, ← covarianceOperator_smul, hd]
  simp only [R, smul_hillCovarianceOffDiag]
  rw [show (k (slow x))⁻¹ * (χ (θ x) ^ 2 / 2) = χ (θ x) ^ 2 / (2 * k (slow x)) by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring,
    inv_mul_eq_div, covarianceOperator_hillCutoff (hk (slow x))]
  simp only [covarianceVirialMatrix, neg_mul]

/-- The compact cutoff gives the weighted virial moment through its smooth
periodization, whose value and derivative coincide on the closed period. -/
theorem IsContinuousFrozenCovariance.cutoff_virial_moment
    (hweak : IsContinuousFrozenCovariance Λ slow θ k V hk) (w : C(S, ℝ)) :
    Λ (w.comp slow • continuousCovarianceVirialMatrix (k.comp slow) (V.comp (covarianceAngle θ))
      ((⟨covarianceCutoff, contDiff_covarianceCutoff.continuous⟩ : C(ℝ, ℝ)).comp (covarianceAngle θ))
      ((⟨deriv covarianceCutoff,
        contDiff_covarianceCutoff.continuous_deriv (by simp)⟩ : C(ℝ, ℝ)).comp (covarianceAngle θ))
      (fun x => (hk (slow x)).ne')) = 0 := by
  have h := hweak.virial_moment w contDiff_periodicCovarianceCutoff periodic_periodicCovarianceCutoff
  convert h using 2
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.smul_apply', ContinuousMap.comp_apply,
    continuousCovarianceVirialMatrix_apply, ContinuousMap.coe_mk, covarianceAngle_apply,
    periodicCovarianceCutoff_eq (θ x).property, deriv_periodicCovarianceCutoff_eq (θ x).property]

/-- A constant angle profile equates the weighted velocity moment with the
weighted position moment multiplied by `1 + V/k²`. -/
theorem IsContinuousFrozenCovariance.velocity_virial
    (hweak : IsContinuousFrozenCovariance Λ slow θ k V hk) (w : C(S, ℝ)) :
    Λ (w.comp slow • ContinuousMap.const X (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)) =
      Λ (w.comp slow •
        ((⟨fun x => 1 + V (covarianceAngle θ x) / k (slow x) ^ 2,
          continuous_const.add ((V.comp (covarianceAngle θ)).continuous.div
            ((k.comp slow).continuous.pow 2) (fun x => pow_ne_zero 2 (hk (slow x)).ne'))⟩ :
          C(X, ℝ)) • ContinuousMap.const X (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have h := hweak.virial_moment w (χ := fun _ => 1) contDiff_const (fun _ => rfl)
  rw [← sub_eq_zero, ← map_sub]
  convert h using 2
  apply ContinuousMap.ext
  intro x
  simp only [sub_apply, ContinuousMap.smul_apply', ContinuousMap.comp_apply,
    ContinuousMap.const_apply, ContinuousMap.coe_mk, continuousCovarianceVirialMatrix_apply,
    covarianceAngle_apply, ← smul_sub]
  congr 1
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  norm_num [covarianceVirialMatrix, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The current-frequency symbol and the position projection have equal
pairings against each continuous slow weight. -/
theorem IsContinuousFrozenCovariance.frequency_virial
    (hweak : IsContinuousFrozenCovariance Λ slow θ k V hk) (w : C(S, ℝ)) :
    Λ (w.comp slow • continuousHillCurrentFrequencySymbol (k.comp slow)
      (V.comp (covarianceAngle θ)) (fun x => (hk (slow x)).ne')) =
      Λ (w.comp slow • ContinuousMap.const X (Matrix.diagonal ![(1 : ℂ), 0])) := by
  let u : C(S, ℝ) := ⟨fun s => w s / k s, w.continuous.div k.continuous (fun s => (hk s).ne')⟩
  have h := hweak u (fun _ => hillCovarianceOffDiag (1 / 4)) contDiff_const (fun _ => rfl)
  rw [← sub_eq_zero, ← map_sub]
  convert h using 2
  apply ContinuousMap.ext
  intro x
  simp only [sub_apply, ContinuousMap.smul_apply', ContinuousMap.comp_apply,
    continuousHillCurrentFrequencySymbol_apply, continuousCovarianceOperatorTest_apply,
    covarianceAngle_apply, ContinuousMap.const_apply, Matrix.diagonal_vec2, ← smul_sub]
  have hd : deriv (fun _ : ℝ => hillCovarianceOffDiag (1 / 4)) (θ x) = 0 :=
    (hasDerivAt_const (θ x : ℝ) (hillCovarianceOffDiag (1 / 4))).deriv
  rw [hd, hillCurrentFrequencySymbol_sub_projection (hk (slow x)),
    show u (slow x) = w (slow x) * (k (slow x))⁻¹ from div_eq_mul_inv ..,
    mul_smul, ← covarianceOperator_smul _ _ _ (k (slow x))⁻¹, smul_zero,
    smul_hillCovarianceOffDiag]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]

/-- The uncut current agrees with the normalized cutoff-square current against
each continuous slow weight, by the smooth periodic cutoff primitive. -/
theorem IsContinuousFrozenCovariance.current_average
    (hweak : IsContinuousFrozenCovariance Λ slow θ k V hk) (w : C(S, ℝ)) :
    Λ (w.comp slow • ContinuousMap.const X hillCurrentMatrix) =
      covarianceWeightScale * Λ (w.comp slow •
        ((((⟨covarianceCutoff, contDiff_covarianceCutoff.continuous⟩ : C(ℝ, ℝ)).comp (covarianceAngle θ)) ^ 2) •
          ContinuousMap.const X hillCurrentMatrix)) := by
  have h := hweak w (fun t => covarianceWeightPrimitive t • hillCurrentMatrix)
    (contDiff_covarianceWeightPrimitive.smul_const _)
    (periodic_covarianceWeightPrimitive.comp (fun r : ℝ => r • hillCurrentMatrix))
  rw [← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub]
  convert h using 2
  apply ContinuousMap.ext
  intro x
  have hd : deriv (fun t => covarianceWeightPrimitive t • hillCurrentMatrix) (θ x) =
      deriv covarianceWeightPrimitive (θ x) • hillCurrentMatrix :=
    deriv_smul_const (hasDerivAt_covarianceWeightPrimitive (θ x)).differentiableAt _
  simp only [sub_apply, ContinuousMap.smul_apply', ContinuousMap.comp_apply,
    ContinuousMap.const_apply, smul_apply, pow_apply,
    ContinuousMap.coe_mk, continuousCovarianceOperatorTest_apply, covarianceAngle_apply]
  rw [hd, covarianceOperator, add_assoc, covarianceWeightPrimitive_current_test
    (complexScaledHillGenerator_current (k (slow x)) (V (θ x))) (θ x).property,
    smul_sub, mul_smul, smul_comm (w (slow x)) covarianceWeightScale]

end NLW
