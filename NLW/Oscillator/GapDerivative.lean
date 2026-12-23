module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Pullback of a quadratic form by an inverse fundamental matrix

The inverse evolution cancels the two terms from differentiating the change of coordinates.
Twisted shift laws give periodicity, and a lower bound on vector lengths transfers coercivity.
-/

public section

namespace NLW

open scoped Matrix Matrix.Norms.Elementwise
open WithLp

/-- Pull back the bilinear form represented by `R` along the matrix `P`. -/
@[expose] def gapPullback (P R : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Pᵀ * R * P

private theorem hasDerivAt_matrix_iff {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {F' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun u => F u i j) (F' i j) t := by
  change HasDerivAt (fun u i j => F u i j) (fun i j => F' i j) t ↔ _
  rw [hasDerivAt_pi]
  exact forall_congr' fun _ => hasDerivAt_pi

private theorem hasDerivAt_matrix_transpose {F : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {F' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun u => (F u)ᵀ) F'ᵀ t :=
  hasDerivAt_matrix_iff.mpr fun i j => hasDerivAt_matrix_iff.mp hF j i

private theorem hasDerivAt_matrix_mul {F G : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {F' G' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun u => F u * G u) (F' * G t + F t * G') t := by
  refine hasDerivAt_matrix_iff.mpr fun i j => ?_
  simpa only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib] using!
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun k u => F u i k * G u k j) fun k _ =>
      (hasDerivAt_matrix_iff.mp hF i k).mul (hasDerivAt_matrix_iff.mp hG k j)

/-- The pulled-back form has the derivative given by the inverse evolution and the
derivative of the original form. -/
theorem hasDerivAt_gap_pullback {Ψ R : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A R' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hΨ : HasDerivAt Ψ (-(Ψ t * A)) t) (hR : HasDerivAt R R' t) :
    HasDerivAt (fun u => gapPullback (Ψ u) (R u))
      (gapPullback (Ψ t) R' - Aᵀ * gapPullback (Ψ t) (R t) -
        gapPullback (Ψ t) (R t) * A) t := by
  have h := hasDerivAt_matrix_mul
    (hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hΨ) hR) hΨ
  have heq : ((-(Ψ t * A))ᵀ * R t + (Ψ t)ᵀ * R') * Ψ t +
        (Ψ t)ᵀ * R t * (-(Ψ t * A)) =
      gapPullback (Ψ t) R' - Aᵀ * gapPullback (Ψ t) (R t) -
        gapPullback (Ψ t) (R t) * A := by
    simp only [gapPullback, Matrix.transpose_neg, Matrix.transpose_mul, add_mul, neg_mul,
      mul_neg, Matrix.mul_assoc]
    abel
  rw [heq] at h
  exact h

/-- The covariant derivative of the pulled-back form is the pullback of the derivative. -/
theorem deriv_gap_pullback_add {Ψ R : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A R' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hΨ : HasDerivAt Ψ (-(Ψ t * A)) t) (hR : HasDerivAt R R' t) :
    deriv (fun u => gapPullback (Ψ u) (R u)) t +
        Aᵀ * gapPullback (Ψ t) (R t) + gapPullback (Ψ t) (R t) * A =
      gapPullback (Ψ t) R' := by
  rw [(hasDerivAt_gap_pullback hΨ hR).deriv]
  abel

/-- The inverse fundamental matrix and the moving form have cancelling shift laws,
so the pulled-back form has period `Real.pi`. -/
theorem gap_pullback_periodic {Ψ R : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M.det)
    (hΨ : ∀ t, Ψ (t + Real.pi) = M⁻¹ * Ψ t)
    (hR : ∀ t, R (t + Real.pi) = Mᵀ * R t * M) :
    Function.Periodic (fun t => gapPullback (Ψ t) (R t)) Real.pi := by
  intro t
  change gapPullback (Ψ (t + Real.pi)) (R (t + Real.pi)) = gapPullback (Ψ t) (R t)
  rw [hΨ, hR]
  calc
    gapPullback (M⁻¹ * Ψ t) (Mᵀ * R t * M) =
        gapPullback (M * (M⁻¹ * Ψ t)) (R t) := by
      simp only [gapPullback, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = gapPullback (Ψ t) (R t) := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]

/-- Evaluation of the pulled-back quadratic form is evaluation on the transformed vector. -/
theorem gap_pullback_quadratic (P R : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (gapPullback P R *ᵥ x) = (P *ᵥ x) ⬝ᵥ (R *ᵥ (P *ᵥ x)) := by
  rw [gapPullback, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- A Euclidean norm lower bound by `μ` transfers a quadratic lower bound by `c`
to one by `c * μ ^ 2` after pullback. -/
theorem gap_pullback_quadratic_lower_bound {P R : Matrix (Fin 2) (Fin 2) ℝ} {c μ : ℝ}
    (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (hR : ∀ y : Fin 2 → ℝ, c * ‖toLp 2 y‖ ^ 2 ≤ y ⬝ᵥ (R *ᵥ y))
    {x : Fin 2 → ℝ} (hP : μ * ‖toLp 2 x‖ ≤ ‖toLp 2 (P *ᵥ x)‖) :
    c * μ ^ 2 * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (gapPullback P R *ᵥ x) := by
  rw [gap_pullback_quadratic]
  calc
    c * μ ^ 2 * ‖toLp 2 x‖ ^ 2 = c * (μ * ‖toLp 2 x‖) ^ 2 := by ring
    _ ≤ c * ‖toLp 2 (P *ᵥ x)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (mul_nonneg hμ (norm_nonneg _)) (norm_nonneg _)).mpr hP) hc
    _ ≤ (P *ᵥ x) ⬝ᵥ (R *ᵥ (P *ᵥ x)) := hR _

/-- Coercivity of the derivative of the moving form transfers to the covariant
derivative of the pulled-back form. -/
theorem deriv_gap_pullback_quadratic_lower_bound {Ψ R : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A R' : Matrix (Fin 2) (Fin 2) ℝ} {t c μ : ℝ}
    (hΨ : HasDerivAt Ψ (-(Ψ t * A)) t) (hR : HasDerivAt R R' t)
    (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (hR' : ∀ y : Fin 2 → ℝ, c * ‖toLp 2 y‖ ^ 2 ≤ y ⬝ᵥ (R' *ᵥ y))
    {x : Fin 2 → ℝ} (hΨx : μ * ‖toLp 2 x‖ ≤ ‖toLp 2 (Ψ t *ᵥ x)‖) :
    c * μ ^ 2 * ‖toLp 2 x‖ ^ 2 ≤
      x ⬝ᵥ ((deriv (fun u => gapPullback (Ψ u) (R u)) t +
        Aᵀ * gapPullback (Ψ t) (R t) + gapPullback (Ψ t) (R t) * A) *ᵥ x) := by
  rw [deriv_gap_pullback_add hΨ hR]
  exact gap_pullback_quadratic_lower_bound hc hμ hR' hΨx

end NLW
