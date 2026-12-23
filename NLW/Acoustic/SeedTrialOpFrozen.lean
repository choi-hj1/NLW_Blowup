module

public import NLW.Acoustic.SeedRadialTrialJets
public import NLW.Radial.ConjugationCoefficients
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The trial operator at the radial background

(5.1) and the proof of Lemma 6.2 in the ball. At the trial field zero the operator (6.1) on the
radial background is the radial linearization `L_b`. The statement is on jets in an orthonormal
frame with radial direction zero. After multiplication by `A_b` it is the operator of (5.14).
-/

public section

open scoped BigOperators

namespace NLW

variable {n : ℕ}

/-- The first jet of a time-independent radial graph with slope `v`, in an
orthonormal frame with radial direction zero. -/
@[expose] def seedTrialOpRadialJet (n : ℕ) (v : ℝ) : SeedFirstJet (n + 1) :=
  (0, Fin.cons (α := fun _ : Fin (n + 1) => ℝ) v fun _ => 0)

theorem seedSpacelike_seedTrialOpRadialJet (v : ℝ) :
    seedSpacelike (seedTrialOpRadialJet n v) = 1 - v ^ 2 := by
  simp [seedSpacelike, seedTrialOpRadialJet, Fin.sum_univ_succ]

/-- The derivative of the radial coefficient `A_b` along the background. -/
theorem hasDerivAt_radialA_comp {α ξ v' : ℝ} {v : ℝ → ℝ} (hv : HasDerivAt v v' ξ)
    (hW : 1 - v ξ ^ 2 ≠ 0) :
    HasDerivAt (fun s => radialA α (v s)) (-(4 * α * v ξ * v') / (1 - v ξ ^ 2) ^ 2) ξ := by
  have h1 : HasDerivAt (fun s => v s ^ 2) (2 * v ξ * v') ξ := by
    simpa using hv.fun_pow 2
  have h := ((h1.const_mul (1 + 2 * α)).const_sub 1).fun_div (h1.const_sub 1) hW
  refine h.congr_deriv ?_
  congr 1
  ring

/-- (5.1) and the proof of Lemma 6.2 in the ball: the operator at the trial field zero, on the
radial background, is `A_b f_ξξ + (A_b)_ξ f_ξ + tr_tan ∇²f - 2 k v ∂_τ f_ξ - k (1
- v²) ∂_τ² f` with `k = 1 + 2 α`. The tangential trace is `2 coth ξ f_ξ + Δ₀ f / sinh² ξ` for `n =
2`. -/
theorem seedTrialOperator_zero_radial (α c v vξ tangential : ℝ) (q : SeedFirstJet (n + 1))
    (K : SeedHessianJet (n + 1)) (hW : 1 - v ^ 2 ≠ 0) :
    seedTrialOperator α c (seedTrialOpRadialJet n v) 0 q (seedRadialHessian vξ tangential) K =
      radialA α v * K.1 0 0 + -(4 * α * v * vξ) / (1 - v ^ 2) ^ 2 * q.2 0 +
        (∑ i : Fin n, K.1 i.succ i.succ) - 2 * (1 + 2 * α) * v * K.2.1 0 -
        (1 + 2 * α) * (1 - v ^ 2) * K.2.2 := by
  have hvar : seedSpacelikeVariation (seedTrialOpRadialJet n v) q = -(2 * v * q.2 0) := by
    simp [seedSpacelikeVariation, seedTrialOpRadialJet, Fin.sum_univ_succ]
  have h1 : (seedTrialOpRadialJet n v).1 = 0 := rfl
  have h2 : (seedTrialOpRadialJet n v).2 0 = v := rfl
  have h3 (i : Fin n) : (seedTrialOpRadialJet n v).2 i.succ = 0 := rfl
  rw [seed_trial_operator_zero, seedContract_apply, seedContract_apply]
  simp only [seedTensor, seedTensorVariation, seedSpacelike_seedTrialOpRadialJet, hvar,
    seedRadialHessian, seedSlope, h1, h2, h3, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, ite_mul, zero_mul, mul_zero, zero_div, Finset.sum_const_zero, add_zero,
    sub_zero, mul_ite, mul_one, ite_true, Fin.succ_ne_zero, ite_false, zero_add, Pi.zero_apply,
    one_pow, div_one, (Fin.succ_ne_zero _).symm, Finset.sum_ite_eq,
    Finset.mem_univ, Fin.succ_inj]
  rw [radialA]
  field_simp
  ring

/-- The operator at trial zero times `A_b` in the variable `r` with `r_ξ = 1 / A_b`: it is the
scaled radial linearization whose conjugation is (5.14). Here the jet of `f` in `(r, ω)` has the
flux `A_b f_ξ` as radial derivative, and the tangential trace of the Hessian is `2 coth ξ f_ξ + Δ₀ f
/ sinh² ξ`. -/
theorem radialA_mul_seedTrialOperator_zero_radial (α c v vξ tangential ξ ang : ℝ)
    (q : SeedFirstJet 3) (K : SeedHessianJet 3) (hW : 1 - v ^ 2 ≠ 0)
    (htan : ∑ i : Fin 2, K.1 i.succ i.succ =
      2 * Real.coth ξ * q.2 0 + ang / Real.sinh ξ ^ 2) (value : ℝ) :
    radialA α v * seedTrialOperator α c (seedTrialOpRadialJet 2 v) 0 q
        (seedRadialHessian vξ tangential) K =
      radialScaledLinearJet α v ξ
        { value := value
          radial := radialA α v * q.2 0
          along := q.1
          radialRadial := radialA α v *
            (radialA α v * K.1 0 0 + -(4 * α * v * vξ) / (1 - v ^ 2) ^ 2 * q.2 0)
          alongRadial := radialA α v * K.2.1 0
          alongAlong := K.2.2
          angular := ang } := by
  rw [seedTrialOperator_zero_radial α c v vξ tangential q K hW, htan, radialScaledLinearJet]
  ring

end NLW
