module

public import NLW.Scalar.ContinuousVirial
public import NLW.Scalar.HermitianPart
public import NLW.Scalar.PositiveMatrices

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Current domination for continuous frozen covariances

On a compact Hausdorff phase space, positivity on continuous nonnegative weights
times constant Hermitian outer products suffices for the cutoff virial estimate.
The periodic cutoff primitive then bounds the uncut current pairing uniformly
over normalized odd oscillators.
-/

public section

open Function Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

/-- The continuous Hill potential obtained by linearizing the odd-power oscillator. -/
@[expose] noncomputable def oscillatorHillPotential (p : ℕ) (P : ℝ → ℝ)
    (hP : Continuous P) : C(ℝ, ℝ) :=
  ⟨fun t => (p : ℝ) * P t ^ (p - 1), continuous_const.mul (hP.pow _)⟩

/-- Pointwise evaluation of the odd-power oscillator potential. -/
@[simp] theorem oscillatorHillPotential_apply (p : ℕ) (P : ℝ → ℝ)
    (hP : Continuous P) (t : ℝ) :
    oscillatorHillPotential p P hP t = (p : ℝ) * P t ^ (p - 1) := rfl

/-- A single positive numerical constant bounds the absolute current pairing by
the position pairing for every normalized odd oscillator. The frequency must
be at least one sixteenth wherever the nonnegative continuous slow weight is nonzero. -/
theorem exists_frozen_current_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace S]
        (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ)
        (slow : C(X, S)) (θ : C(X, Icc (0 : ℝ) (2 * Real.pi))) (k : C(S, ℝ))
        (hk : ∀ s, 0 < k s) {p : ℕ} {P v : ℝ → ℝ}
        (hP : ∀ t, HasDerivAt P (v t) t),
        Odd p → 3 ≤ p → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
        0 < P 0 → v 0 = 0 → IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        (∀ A, Λ (star A) = Λ A) →
        (∀ (w : C(X, ℝ)), (∀ x, 0 ≤ w x) → ∀ z : Fin 2 → ℂ,
          0 ≤ Λ (weightedConst w (Matrix.vecMulVec z (star z)))) →
        IsContinuousFrozenCovariance Λ.toLinearMap slow θ k
          (oscillatorHillPotential p P (continuous_iff_continuousAt.mpr
            (fun t => (hP t).continuousAt))) hk →
        ∀ w : C(S, ℝ), (∀ s, 0 ≤ w s) →
          (∀ x, w (slow x) ≠ 0 → 1 / 16 ≤ k (slow x)) →
          |Λ (w.comp slow • ContinuousMap.const X hillCurrentMatrix)| ≤
            C * Λ (w.comp slow • ContinuousMap.const X (Matrix.diagonal ![(1 : ℂ), 0])) := by
  obtain ⟨D, hD, hbounds⟩ := exists_covarianceCutoff_bounds
  refine ⟨covarianceWeightScale * ((1539 / 2) * D ^ 2),
    mul_pos covarianceWeightScale_pos (by positivity), ?_⟩
  intro X S _ _ _ _ Λ slow θ k hk p P v hP hp hp₃ hv hP₀ hv₀ hleast
    hstar hpositive hweak w hw hwk
  let V := oscillatorHillPotential p P (continuous_iff_continuousAt.mpr
    (fun t => (hP t).continuousAt))
  let χ : C(X, ℝ) :=
    (⟨covarianceCutoff, contDiff_covarianceCutoff.continuous⟩ : C(ℝ, ℝ)).comp (covarianceAngle θ)
  let d : C(X, ℝ) :=
    (⟨deriv covarianceCutoff, contDiff_covarianceCutoff.continuous_deriv (by simp)⟩ : C(ℝ, ℝ)).comp
      (covarianceAngle θ)
  let K : C(X, ℝ) :=
    ⟨fun x => max (k (slow x)) (1 / 16), (k.comp slow).continuous.max continuous_const⟩
  have hK (x : X) : 1 / 16 ≤ K x := le_max_right _ _
  have hvirial :
      Λ (w.comp slow • continuousCovarianceVirialMatrix K (V.comp (covarianceAngle θ)) χ d
        (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num) (hK x)))) = 0 := by
    have hfield :
        w.comp slow • continuousCovarianceVirialMatrix K (V.comp (covarianceAngle θ)) χ d
          (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num) (hK x))) =
        w.comp slow • continuousCovarianceVirialMatrix (k.comp slow)
          (V.comp (covarianceAngle θ)) χ d (fun x => (hk (slow x)).ne') := by
      apply ContinuousMap.ext
      intro x
      simp only [ContinuousMap.smul_apply', ContinuousMap.comp_apply,
        continuousCovarianceVirialMatrix_apply]
      by_cases hx : w (slow x) = 0
      · rw [hx, zero_smul, zero_smul]
      · rw [show K x = k (slow x) from max_eq_left (hwk x hx)]
    rw [hfield]
    exact hweak.cutoff_virial_moment w
  have hcurrent :
      Λ (w.comp slow • ContinuousMap.const X hillCurrentMatrix) =
        covarianceWeightScale * Λ (w.comp slow • continuousScaledCurrentField χ) :=
    hweak.current_average w
  have hnonneg := linearMap_nonneg_of_posSemidef_of_star_invariant Λ.toLinearMap hstar
    (nonneg_apply_of_nonneg_weighted_outer_products Λ hpositive)
  refine abs_continuous_covariance_current_le Λ.toLinearMap hnonneg covarianceWeightScale_pos
    hK ?_ ?_ ?_ (fun x => hw (slow x)) hvirial hcurrent
  · intro x hx
    change covarianceCutoff (covarianceAngle θ x) ≠ 0 at hx
    change |V (covarianceAngle θ x)| ≤ 1
    rw [oscillatorHillPotential_apply]
    exact covarianceCutoff_hill_potential_bound hp hp₃ hP hv hP₀ hv₀ hleast (subset_tsupport _ hx)
  · intro x
    exact (hbounds (covarianceAngle θ x)).1
  · intro x
    exact (hbounds (covarianceAngle θ x)).2

end NLW
