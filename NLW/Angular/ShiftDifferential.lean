module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# The differential cancellation for one spatial shift

The commutator is `[M,D₀] = M D₀ - D₀ M`. The spatial momentum convention
is `D = -i ∂`, so `K_z² = D₁² + D₂² = -Δ_z`. The temporal derivative
`D₀` is the ordinary directional derivative, without the spatial factor.
-/

public section

open scoped ContDiff

namespace NLW

section Derivations

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The positive transverse momentum square, the sum of the two spatial squares. -/
@[expose] def shiftTransverseLaplacian (D₁ D₂ : Derivation ℂ R R) (u : R) : R :=
  D₁ (D₁ u) + D₂ (D₂ u)

/-- The commutator in Section 5.3, applied to an input field. -/
@[expose] noncomputable def shiftDifferentialCommutator (D₀ Dx D₁ D₂ : Derivation ℂ R R)
    (M : R →ₗ[ℂ] R) (u : R) : R :=
  Dx (M (D₀ (Dx u)) - D₀ (M (Dx u))) +
    (Complex.I / 4 : ℂ) •
      (Dx (M (shiftTransverseLaplacian D₁ D₂ u)) -
        shiftTransverseLaplacian D₁ D₂ (M (Dx u)))

/-- The expanded operator `𝒞(p)` of (5.32), called `T(p)` in this file. Each term uses at most two
derivatives of the input field. -/
@[expose] noncomputable def shiftDifferential (D₀ Dx D₁ D₂ : Derivation ℂ R R) (p u : R) : R :=
  -(D₀ p) * Dx (Dx u) - Dx (D₀ p) * Dx u +
    (Complex.I / 4 : ℂ) •
      (Dx p * shiftTransverseLaplacian D₁ D₂ u -
        2 * (D₁ p * D₁ (Dx u) + D₂ p * D₂ (Dx u)) -
        shiftTransverseLaplacian D₁ D₂ p * Dx u)

private theorem derivation_mul (D : Derivation ℂ R R) (p u : R) :
    D (p * u) = D p * u + p * D u := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm u, add_comm]

/-- The product rule for the transverse square, including the coefficient two
in the mixed terms. -/
theorem shift_transverse_laplacian_mul (D₁ D₂ : Derivation ℂ R R) (p u : R) :
    shiftTransverseLaplacian D₁ D₂ (p * u) =
      shiftTransverseLaplacian D₁ D₂ p * u + p * shiftTransverseLaplacian D₁ D₂ u +
        2 * (D₁ p * D₁ u + D₂ p * D₂ u) := by
  simp only [shiftTransverseLaplacian, derivation_mul, map_add]
  ring

/-- For multiplication by `p`, the temporal commutator contributes the two
negative terms and commutation of the spatial derivatives cancels the
third-order terms with coefficient `p`. -/
theorem shift_differential_commutator_mul
    (D₀ Dx D₁ D₂ : Derivation ℂ R R)
    (hx₁ : Function.Commute Dx D₁) (hx₂ : Function.Commute Dx D₂) (p u : R) :
    shiftDifferentialCommutator D₀ Dx D₁ D₂ (LinearMap.mul ℂ R p) u =
      shiftDifferential D₀ Dx D₁ D₂ p u := by
  have htime : p * D₀ (Dx u) - D₀ (p * Dx u) = -(D₀ p * Dx u) := by
    rw [derivation_mul]
    ring
  have hspace : Dx (shiftTransverseLaplacian D₁ D₂ u) =
      shiftTransverseLaplacian D₁ D₂ (Dx u) := by
    simp only [shiftTransverseLaplacian, map_add, hx₁.eq, hx₂.eq]
  simp only [shiftDifferentialCommutator, shiftDifferential, LinearMap.mul_apply', htime]
  simp only [map_neg, derivation_mul, hspace, shift_transverse_laplacian_mul, Algebra.smul_def]
  ring

/-- If the two multiplier factors commute with `D₀`, `Dx` and the transverse
square, the commutator for `A p B` factors exactly as `A T(p) B`. -/
theorem shift_differential_commutator_factor
    (D₀ Dx D₁ D₂ : Derivation ℂ R R)
    (hx₁ : Function.Commute Dx D₁) (hx₂ : Function.Commute Dx D₂)
    (A B : R →ₗ[ℂ] R)
    (hA₀ : Function.Commute D₀ A) (hAx : Function.Commute Dx A)
    (hAz : Function.Commute (shiftTransverseLaplacian D₁ D₂) A)
    (hB₀ : Function.Commute B D₀) (hBx : Function.Commute B Dx)
    (hBz : Function.Commute B (shiftTransverseLaplacian D₁ D₂))
    (p u : R) :
    shiftDifferentialCommutator D₀ Dx D₁ D₂ (A.comp ((LinearMap.mul ℂ R p).comp B)) u =
      A (shiftDifferential D₀ Dx D₁ D₂ p (B u)) := by
  rw [← shift_differential_commutator_mul D₀ Dx D₁ D₂ hx₁ hx₂]
  simp only [shiftDifferentialCommutator, LinearMap.comp_apply, LinearMap.mul_apply',
    hA₀.eq, hAx.eq, hAz.eq, hB₀.eq, hBx.eq, hBz.eq, map_add, map_sub, map_smul]

end Derivations

section SmoothFunctions

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The complex algebra of smooth functions on a real normed vector space. -/
@[expose] def shiftSmoothFunctions : Subalgebra ℂ (E → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' {f g} hf hg := show ContDiff ℝ ∞ (fun y ↦ f y * g y) from hf.mul hg
  add_mem' {f g} hf hg := show ContDiff ℝ ∞ (fun y ↦ f y + g y) from hf.add hg
  algebraMap_mem' c := show ContDiff ℝ ∞ (fun _ : E ↦ c) from contDiff_const

variable {E}

/-- Every element of the smooth function algebra is smooth as a function. -/
theorem shift_smooth_functions_contDiff (f : shiftSmoothFunctions E) :
    ContDiff ℝ ∞ f.val := by
  have h := f.property
  change ContDiff ℝ ∞ f.val at h
  exact h

private theorem contDiff_shift_direction (f : shiftSmoothFunctions E) (v : E) :
    ContDiff ℝ ∞ (fun y ↦ fderiv ℝ f.val y v) :=
  ((shift_smooth_functions_contDiff f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Ordinary differentiation in a constant real direction as a complex derivation. For the paper's
temporal derivative use the direction of the lifted flow. -/
noncomputable def shiftDirectionalDerivation (v : E) :
    Derivation ℂ (shiftSmoothFunctions E) (shiftSmoothFunctions E) :=
  Derivation.mk'
    { toFun := fun f ↦ ⟨fun y ↦ fderiv ℝ f.val y v,
        show ContDiff ℝ ∞ (fun y ↦ fderiv ℝ f.val y v) from contDiff_shift_direction f v⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun y ↦ by
        change fderiv ℝ (f.val + g.val) y v = _
        rw [fderiv_add ((shift_smooth_functions_contDiff f).differentiable (by simp) y)
          ((shift_smooth_functions_contDiff g).differentiable (by simp) y)]
        rfl)
      map_smul' := fun c f ↦ Subtype.ext (funext fun y ↦ by
        change fderiv ℝ (fun z ↦ c * f.val z) y v = _
        rw [fderiv_const_mul ((shift_smooth_functions_contDiff f).differentiable (by simp) y)]
        rfl) }
    (fun f g ↦ Subtype.ext (funext fun y ↦ by
      change fderiv ℝ (f.val * g.val) y v = _
      rw [fderiv_mul ((shift_smooth_functions_contDiff f).differentiable (by simp) y)
        ((shift_smooth_functions_contDiff g).differentiable (by simp) y)]
      rfl))

/-- Evaluation of the ordinary directional derivation. -/
theorem shift_directional_derivation_apply (v : E) (f : shiftSmoothFunctions E) (y : E) :
    (shiftDirectionalDerivation v f).val y = fderiv ℝ f.val y v := by
  with_unfolding_all rfl

/-- The spatial momentum derivative in a constant direction, with sign `-i ∂`. -/
noncomputable def shiftMomentumDerivation (v : E) :
    Derivation ℂ (shiftSmoothFunctions E) (shiftSmoothFunctions E) :=
  (-Complex.I : ℂ) • shiftDirectionalDerivation v

/-- Evaluation of the spatial momentum derivative, with the factor `-i` explicit. -/
theorem shift_momentum_derivation_apply (v : E) (f : shiftSmoothFunctions E) (y : E) :
    (shiftMomentumDerivation v f).val y = -Complex.I * fderiv ℝ f.val y v := by
  unfold shiftMomentumDerivation
  rw [smul_apply]
  change -Complex.I * (shiftDirectionalDerivation v f).val y = _
  rw [shift_directional_derivation_apply]

private theorem fderiv_directional_apply (f : shiftSmoothFunctions E) (y v w : E) :
    fderiv ℝ (fun z ↦ fderiv ℝ f.val z w) y v = fderiv ℝ (fderiv ℝ f.val) y v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f.val) y :=
    ((shift_smooth_functions_contDiff f).fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  rw [fderiv_clm_apply hd (differentiableAt_const w), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

private theorem shift_momentum_twice_apply (v w : E) (f : shiftSmoothFunctions E) (y : E) :
    (shiftMomentumDerivation v (shiftMomentumDerivation w f)).val y =
      -fderiv ℝ (fderiv ℝ f.val) y v w := by
  rw [shift_momentum_derivation_apply, show (shiftMomentumDerivation w f).val =
      (fun z ↦ -Complex.I * fderiv ℝ f.val z w) from
    funext (shift_momentum_derivation_apply w f)]
  rw [fderiv_const_mul ((contDiff_shift_direction f w).differentiable (by simp) y)]
  simp only [smul_apply, smul_eq_mul, fderiv_directional_apply, neg_mul, mul_neg, neg_neg,
    ← mul_assoc, Complex.I_mul_I, one_mul]

/-- Constant spatial momenta commute on smooth fields by symmetry of the
second Fréchet derivative. -/
theorem shift_momentum_derivation_commute (v w : E) :
    Function.Commute (shiftMomentumDerivation v) (shiftMomentumDerivation w) := by
  intro f
  apply Subtype.ext
  funext y
  rw [shift_momentum_twice_apply, shift_momentum_twice_apply]
  have hs := (shift_smooth_functions_contDiff f).contDiffAt (x := y)
  rw [(hs.isSymmSndFDerivAt (by simp)).eq v w]

/-- The transverse momentum square is the negative of the sum of the two
ordinary second directional derivatives. -/
theorem shift_transverse_laplacian_apply (v w : E) (f : shiftSmoothFunctions E) (y : E) :
    (shiftTransverseLaplacian (shiftMomentumDerivation v)
        (shiftMomentumDerivation w) f).val y =
      -(fderiv ℝ (fderiv ℝ f.val) y v v + fderiv ℝ (fderiv ℝ f.val) y w w) := by
  change (shiftMomentumDerivation v (shiftMomentumDerivation v f)).val y +
    (shiftMomentumDerivation w (shiftMomentumDerivation w f)).val y = _
  rw [shift_momentum_twice_apply, shift_momentum_twice_apply, neg_add]

/-- The differential expansion on smooth functions with the ordinary temporal
direction and the three spatial momentum directions. Taking coordinate
directions on `ℝ × (ℝ × ℝ × ℝ)` gives the Cartesian operator. -/
theorem shift_differential_commutator_smooth_mul
    (t x z₁ z₂ : E) (p u : shiftSmoothFunctions E) :
    shiftDifferentialCommutator (shiftDirectionalDerivation t) (shiftMomentumDerivation x)
        (shiftMomentumDerivation z₁) (shiftMomentumDerivation z₂)
        (LinearMap.mul ℂ (shiftSmoothFunctions E) p) u =
      shiftDifferential (shiftDirectionalDerivation t) (shiftMomentumDerivation x)
        (shiftMomentumDerivation z₁) (shiftMomentumDerivation z₂) p u :=
  shift_differential_commutator_mul _ _ _ _ (shift_momentum_derivation_commute x z₁)
    (shift_momentum_derivation_commute x z₂) p u

/-- Factoring the two multiplier operators on smooth fields gives the exact
expanded differential operator between them. Spatial mixed derivatives
commute on this algebra by smoothness. -/
theorem shift_differential_commutator_smooth_factor
    (t x z₁ z₂ : E) (A B : shiftSmoothFunctions E →ₗ[ℂ] shiftSmoothFunctions E)
    (hA₀ : Function.Commute (shiftDirectionalDerivation t) A)
    (hAx : Function.Commute (shiftMomentumDerivation x) A)
    (hAz : Function.Commute
      (shiftTransverseLaplacian (shiftMomentumDerivation z₁) (shiftMomentumDerivation z₂)) A)
    (hB₀ : Function.Commute B (shiftDirectionalDerivation t))
    (hBx : Function.Commute B (shiftMomentumDerivation x))
    (hBz : Function.Commute B
      (shiftTransverseLaplacian (shiftMomentumDerivation z₁) (shiftMomentumDerivation z₂)))
    (p u : shiftSmoothFunctions E) :
    shiftDifferentialCommutator (shiftDirectionalDerivation t) (shiftMomentumDerivation x)
        (shiftMomentumDerivation z₁) (shiftMomentumDerivation z₂)
        (A.comp ((LinearMap.mul ℂ (shiftSmoothFunctions E) p).comp B)) u =
      A (shiftDifferential (shiftDirectionalDerivation t) (shiftMomentumDerivation x)
        (shiftMomentumDerivation z₁) (shiftMomentumDerivation z₂) p (B u)) :=
  shift_differential_commutator_factor _ _ _ _ (shift_momentum_derivation_commute x z₁)
    (shift_momentum_derivation_commute x z₂) A B hA₀ hAx hAz hB₀ hBx hBz p u

end SmoothFunctions

end NLW
