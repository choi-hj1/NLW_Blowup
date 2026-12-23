module

public import NLW.Oscillator.SmallChange
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Weak covariance tests for the Hill virial identity

The current symbol and the cutoff virial symbol are evaluated using explicit
matrix tests for the weak covariance equation at positive scaled frequencies.
-/

public section

namespace NLW

open scoped Matrix Matrix.Norms.Elementwise

/-- The operator on matrix tests obtained from the weak covariance equation,
where `Qθ` is the fast derivative of `Q`. -/
@[expose] def covarianceOperator (A Q Qθ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Qθ + Aᴴ * Q + Q * A

/-- Scaling a test and its fast derivative by the same real scalar scales the
covariance operator by that scalar. -/
theorem covarianceOperator_smul (A Q Qθ : Matrix (Fin 2) (Fin 2) ℂ) (w : ℝ) :
    covarianceOperator A (w • Q) (w • Qθ) = w • covarianceOperator A Q Qθ := by
  simp only [covarianceOperator, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- The complexification of the scaled Hill generator. -/
@[expose] noncomputable def complexScaledHillGenerator (k v : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.ofRealHom.mapMatrix (scaledHillGenerator k v)

/-- The symmetric zero-diagonal matrix with real off-diagonal entry `r`. -/
@[expose] noncomputable def hillCovarianceOffDiag (r : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (r : ℂ); (r : ℂ), 0]

/-- The derivative in frequency of the complexified Hill generator at fixed potential. -/
theorem hasDerivAt_complexScaledHillGenerator {k : ℝ} (hk : k ≠ 0) (v : ℝ) :
    HasDerivAt (fun q => complexScaledHillGenerator q v)
      !![0, 1; ((-1 + v / k ^ 2 : ℝ) : ℂ), 0] k := by
  have h : HasDerivAt (fun q : ℝ => -q - v / q) (-1 + v / k ^ 2) k := by
    simp only [div_eq_mul_inv]
    exact (((hasDerivAt_id k).neg).sub ((hasDerivAt_inv hk).const_mul v)).congr_deriv
      (by ring)
  apply hasDerivAt_pi.mpr
  simp only [Fin.forall_fin_two]
  constructor <;> apply hasDerivAt_pi.mpr <;> simp only [Fin.forall_fin_two] <;>
    constructor <;>
    simp only [complexScaledHillGenerator, scaledHillGenerator, RingHom.mapMatrix_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_zero]
  · exact hasDerivAt_const k 0
  · simpa only [Complex.ofReal_one, id_eq] using (hasDerivAt_id k).ofReal_comp
  · exact h.ofReal_comp
  · exact hasDerivAt_const k 0

/-- The symbol `J A_k / i` with the derivative taken at fixed potential. -/
@[expose] noncomputable def hillCurrentFrequencySymbol (k v : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I⁻¹ • (hillCurrentMatrix * deriv (fun q => complexScaledHillGenerator q v) k)

/-- The scaled Hill generator preserves the Hermitian current. -/
theorem complexScaledHillGenerator_current (k v : ℝ) :
    (complexScaledHillGenerator k v)ᴴ * hillCurrentMatrix +
      hillCurrentMatrix * complexScaledHillGenerator k v = 0 := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [complexScaledHillGenerator, scaledHillGenerator, hillCurrentMatrix,
      RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.zero_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_zero,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- The covariance operator on a symmetric off-diagonal test with its fast derivative. -/
theorem covarianceOperator_hillOffDiag (k v r rθ : ℝ) :
    covarianceOperator (complexScaledHillGenerator k v)
      (hillCovarianceOffDiag r) (hillCovarianceOffDiag rθ) =
      !![((-2 * r * (k + v / k) : ℝ) : ℂ), (rθ : ℂ);
        (rθ : ℂ), ((2 * r * k : ℝ) : ℂ)] := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [covarianceOperator, complexScaledHillGenerator, scaledHillGenerator,
      hillCovarianceOffDiag, RingHom.mapMatrix_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.add_apply, Complex.star_def, Complex.conj_ofReal, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_ofNat] <;> ring

/-- The current-frequency symbol is diagonal with entries
`(1 - v / k^2) / 2` and `1 / 2`. -/
theorem hillCurrentFrequencySymbol_eq {k : ℝ} (hk : k ≠ 0) (v : ℝ) :
    hillCurrentFrequencySymbol k v =
      !![(((1 - v / k ^ 2) / 2 : ℝ) : ℂ), 0; 0, 1 / 2] := by
  rw [hillCurrentFrequencySymbol, (hasDerivAt_complexScaledHillGenerator hk v).deriv]
  have hI : Complex.I⁻¹ * (1 / (2 * Complex.I)) = -(1 / 2) := by
    calc
      _ = (Complex.I⁻¹ * Complex.I⁻¹) * (2 : ℂ)⁻¹ := by
        rw [one_div, mul_inv_rev, ← mul_assoc]
      _ = -(1 / 2) := by rw [Complex.inv_I, neg_mul_neg, Complex.I_mul_I, neg_one_mul, one_div]
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [hillCurrentMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, mul_zero, add_zero, zero_add, mul_one, mul_neg, ← mul_assoc, hI,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_ofNat] <;> ring

/-- The current-frequency symbol minus the first-coordinate projection is the
covariance of the constant-in-angle test with off-diagonal entry `1 / (4*k)`. -/
theorem hillCurrentFrequencySymbol_sub_projection {k : ℝ} (hk : 0 < k) (v : ℝ) :
    hillCurrentFrequencySymbol k v - !![1, 0; 0, 0] =
      covarianceOperator (complexScaledHillGenerator k v)
        (hillCovarianceOffDiag (1 / (4 * k))) 0 := by
  have hzero : hillCovarianceOffDiag 0 = 0 := by
    apply Matrix.ext
    simp only [Fin.forall_fin_two]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  rw [hillCurrentFrequencySymbol_eq hk.ne' v, ← hzero, covarianceOperator_hillOffDiag]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat] <;>
    field_simp <;> ring

/-- The `χ²` virial test has diagonal entries
`-χ² * (1 + v / k²)` and `χ²`, and off-diagonal entry `χ * χθ / k`. -/
theorem covarianceOperator_hillCutoff {k : ℝ} (hk : 0 < k) (v χ χθ : ℝ) :
    covarianceOperator (complexScaledHillGenerator k v)
      (hillCovarianceOffDiag (χ ^ 2 / (2 * k))) (hillCovarianceOffDiag (χ * χθ / k)) =
      !![((-(χ ^ 2) * (1 + v / k ^ 2) : ℝ) : ℂ), ((χ * χθ / k : ℝ) : ℂ);
        ((χ * χθ / k : ℝ) : ℂ), ((χ ^ 2 : ℝ) : ℂ)] := by
  rw [covarianceOperator_hillOffDiag]
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_inj] <;> field_simp [hk.ne']

/-- A differentiable scalar off-diagonal entry differentiates entrywise. -/
theorem hasDerivAt_hillCovarianceOffDiag {r : ℝ → ℝ} {rθ θ : ℝ}
    (hr : HasDerivAt r rθ θ) :
    HasDerivAt (fun t => hillCovarianceOffDiag (r t)) (hillCovarianceOffDiag rθ) θ := by
  apply hasDerivAt_pi.mpr
  simp only [Fin.forall_fin_two]
  constructor <;> apply hasDerivAt_pi.mpr <;> simp only [Fin.forall_fin_two] <;>
    constructor <;>
    simp only [hillCovarianceOffDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact hasDerivAt_const θ 0
  · exact hr.ofReal_comp
  · exact hr.ofReal_comp
  · exact hasDerivAt_const θ 0

/-- At frozen frequency, the cutoff test has fast derivative with off-diagonal
entry `χ * χθ / k`. -/
theorem hasDerivAt_hillCovarianceCutoff (k : ℝ) {χ : ℝ → ℝ} {χθ θ : ℝ}
    (hχ : HasDerivAt χ χθ θ) :
    HasDerivAt (fun t => hillCovarianceOffDiag (χ t ^ 2 / (2 * k)))
      (hillCovarianceOffDiag (χ θ * χθ / k)) θ := by
  apply hasDerivAt_hillCovarianceOffDiag
  apply ((hχ.pow 2).div_const (2 * k)).congr_deriv
  simp only [Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev]
  ring

/-- A real linear functional satisfying the weighted weak covariance test for
the current correction gives the integral virial identity. The scalar field
`w` is the slow weight, so its fast derivative in the test is zero. -/
theorem weak_covariance_current_virial {X : Type*} (k V : X → ℝ)
    (hk : ∀ x, 0 < k x)
    (Λ : (X → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (w : X → ℝ)
    (hweak : Λ (fun x => covarianceOperator (complexScaledHillGenerator (k x) (V x))
      (w x • hillCovarianceOffDiag (1 / (4 * k x))) 0) = 0) :
    Λ (fun x => w x • hillCurrentFrequencySymbol (k x) (V x)) =
      Λ (fun x => w x • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have htest :
      (fun x => covarianceOperator (complexScaledHillGenerator (k x) (V x))
        (w x • hillCovarianceOffDiag (1 / (4 * k x))) 0) =
      (fun x => w x • hillCurrentFrequencySymbol (k x) (V x)) -
        (fun x => w x • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext x
    rw [Pi.sub_apply, ← smul_sub, hillCurrentFrequencySymbol_sub_projection (hk x),
      ← covarianceOperator_smul, smul_zero]
  rw [htest, map_sub, sub_eq_zero] at hweak
  exact hweak

/-- The weighted cutoff virial symbol has zero pairing with a real linear
functional satisfying the weak covariance test for the cutoff. -/
theorem weak_covariance_cutoff_virial {X : Type*} (k V χ χθ : X → ℝ)
    (hk : ∀ x, 0 < k x)
    (Λ : (X → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ) (w : X → ℝ)
    (hweak : Λ (fun x => covarianceOperator (complexScaledHillGenerator (k x) (V x))
      (w x • hillCovarianceOffDiag (χ x ^ 2 / (2 * k x)))
      (w x • hillCovarianceOffDiag (χ x * χθ x / k x))) = 0) :
    Λ (fun x => w x •
      !![((-(χ x ^ 2) * (1 + V x / k x ^ 2) : ℝ) : ℂ), ((χ x * χθ x / k x : ℝ) : ℂ);
        ((χ x * χθ x / k x : ℝ) : ℂ), ((χ x ^ 2 : ℝ) : ℂ)]) = 0 := by
  have htest :
      (fun x => covarianceOperator (complexScaledHillGenerator (k x) (V x))
        (w x • hillCovarianceOffDiag (χ x ^ 2 / (2 * k x)))
        (w x • hillCovarianceOffDiag (χ x * χθ x / k x))) =
      (fun x => w x •
        !![((-(χ x ^ 2) * (1 + V x / k x ^ 2) : ℝ) : ℂ), ((χ x * χθ x / k x : ℝ) : ℂ);
          ((χ x * χθ x / k x : ℝ) : ℂ), ((χ x ^ 2 : ℝ) : ℂ)]) := by
    funext x
    rw [covarianceOperator_smul, covarianceOperator_hillCutoff (hk x)]
  rwa [htest] at hweak

end NLW
