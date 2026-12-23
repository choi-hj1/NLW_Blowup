module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Hamilton's equations under a change of coordinates

Section 7.3, the passage from (7.2) to (7.12) and (7.13): the pair of the new position `Φ z` and the
new covector `Q` satisfies Hamilton's equations of the same symbol.

The covector `P = Q ∘ DΦ` is pulled back from the new coordinates, which may live in a larger
space. No inverse of `Φ` is used, only the symmetry of its second derivative.

* `transported_covector_motion`: the motion of `Φ z` is the derivative of the symbol in `Q`.
* `transported_covector_force`: the derivative of `Q` on the image of `DΦ` is minus the
  derivative of the symbol along the position with `Q` fixed, plus the dilation term.
-/

public section

noncomputable section

open Filter
open scoped Topology ContDiff

namespace NLW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a parametrized line. -/
theorem hasDerivAt_affine_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x u : X)
    (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • u) u t := by
  have h := ((hasDerivAt_id t).smul_const u).const_add x
  rw [one_smul] at h
  exact h

/-- The first of Hamilton's equations in the new coordinates (7.12): the velocity of `Φ z`, tested
with a covector `S`, is the derivative of the symbol in the direction `S`. -/
theorem transported_covector_motion {Φ : E → F} {z vel : E} {Q S : F →L[ℝ] ℝ}
    {H : E × (E →L[ℝ] ℝ) → ℝ} {H' : E × (E →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hH : HasFDerivAt H H' (z, Q.comp (fderiv ℝ Φ z)))
    (hmotion : ∀ ζ : E →L[ℝ] ℝ, H' (0, ζ) = ζ vel) :
    HasDerivAt (fun t : ℝ ↦ H (z, (Q + t • S).comp (fderiv ℝ Φ z)))
      (S (fderiv ℝ Φ z vel)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (z, (Q + t • S).comp (fderiv ℝ Φ z)))
      ((0 : E), S.comp (fderiv ℝ Φ z)) 0 := by
    have h2 : (fun t : ℝ ↦ (Q + t • S).comp (fderiv ℝ Φ z)) =
        fun t : ℝ ↦ Q.comp (fderiv ℝ Φ z) + t • S.comp (fderiv ℝ Φ z) := by
      funext t
      ext u
      simp
    have h3 : HasDerivAt (fun t : ℝ ↦ (Q + t • S).comp (fderiv ℝ Φ z))
        (S.comp (fderiv ℝ Φ z)) 0 := by
      rw [h2]
      exact hasDerivAt_affine_line _ _ _
    exact (hasDerivAt_const (0 : ℝ) z).prodMk h3
  have hH' : HasFDerivAt H H' ((fun t : ℝ ↦ (z, (Q + t • S).comp (fderiv ℝ Φ z))) 0) := by
    simpa only [zero_smul, add_zero] using hH
  have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hH' h1
  rw [hmotion] at h
  exact h

/-- The second of Hamilton's equations in the new coordinates (7.13). The covector along the path is
`Q ∘ DΦ`, and the hypothesis `hforce` is the original force equation with the dilation rate `c`,
tested with the single vector `V`. -/
theorem transported_covector_force {Φ : E → F} {z : ℝ → E} {vel V : E} {Q : ℝ → F →L[ℝ] ℝ}
    {Q' : F →L[ℝ] ℝ} {s c : ℝ} {H : E × (E →L[ℝ] ℝ) → ℝ} {H' : E × (E →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (z s)) (hz : HasDerivAt z vel s) (hQ : HasDerivAt Q Q' s)
    (hH : HasFDerivAt H H' (z s, (Q s).comp (fderiv ℝ Φ (z s))))
    (hmotion : ∀ ζ : E →L[ℝ] ℝ, H' (0, ζ) = ζ vel)
    (hforce : HasDerivAt (fun t ↦ Q t (fderiv ℝ Φ (z t) V))
      (-H' (V, 0) + c * Q s (fderiv ℝ Φ (z s) V)) s) :
    DifferentiableAt ℝ
        (fun t : ℝ ↦ H (z s + t • V, (Q s).comp (fderiv ℝ Φ (z s + t • V)))) 0 ∧
      Q' (fderiv ℝ Φ (z s) V) =
        -deriv (fun t : ℝ ↦ H (z s + t • V, (Q s).comp (fderiv ℝ Φ (z s + t • V)))) 0 +
          c * Q s (fderiv ℝ Φ (z s) V) := by
  let A := fderiv ℝ (fderiv ℝ Φ) (z s)
  have hsym : IsSymmSndFDerivAt ℝ Φ (z s) := hΦ.isSymmSndFDerivAt (by simp)
  have hD : HasFDerivAt (fderiv ℝ Φ) A (z s) :=
    ((hΦ.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  -- the derivative of the covector along the path
  have hpath : HasDerivAt (fun t ↦ fderiv ℝ Φ (z t) V) (A vel V) s :=
    (hD.comp_hasDerivAt s hz).clm_apply (hasDerivAt_const s V) |>.congr_deriv (by simp)
  have h1 : HasDerivAt (fun t ↦ Q t (fderiv ℝ Φ (z t) V))
      (Q' (fderiv ℝ Φ (z s) V) + Q s (A vel V)) s := hQ.clm_apply hpath
  have h2 := h1.unique hforce
  -- the derivative of the symbol with the new covector fixed
  have hline : HasDerivAt (fun t : ℝ ↦ z s + t • V) V 0 := hasDerivAt_affine_line _ _ _
  have hD' : HasFDerivAt (fderiv ℝ Φ) A ((fun t : ℝ ↦ z s + t • V) 0) := by
    simpa only [zero_smul, add_zero] using hD
  have hcomp : HasDerivAt (fun t : ℝ ↦ (Q s).comp (fderiv ℝ Φ (z s + t • V)))
      ((Q s).comp (A V)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (Q s)).clm_comp
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hD' hline)
    rw [ContinuousLinearMap.zero_comp, zero_add] at h
    exact h
  have hpair : HasDerivAt (fun t : ℝ ↦ (z s + t • V, (Q s).comp (fderiv ℝ Φ (z s + t • V))))
      (V, (Q s).comp (A V)) 0 := hline.prodMk hcomp
  have hH₀ : HasFDerivAt H H' ((fun t : ℝ ↦
      (z s + t • V, (Q s).comp (fderiv ℝ Φ (z s + t • V)))) 0) := by
    simpa only [zero_smul, add_zero] using hH
  have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hH₀ hpair
  have h4 : H' (V, (Q s).comp (A V)) = H' (V, 0) + Q s (A V vel) := by
    have e : ((V, (Q s).comp (A V)) : E × (E →L[ℝ] ℝ)) = (V, 0) + (0, (Q s).comp (A V)) := by
      simp
    rw [e, map_add, hmotion]
    rfl
  rw [h4, show A V vel = A vel V from hsym V vel] at h3
  refine ⟨h3.differentiableAt, ?_⟩
  have h5 : deriv (fun t : ℝ ↦ H (z s + t • V, (Q s).comp (fderiv ℝ Φ (z s + t • V)))) 0 =
      H' (V, 0) + Q s (A vel V) := h3.deriv
  rw [h5]
  linarith only [h2]

end NLW
