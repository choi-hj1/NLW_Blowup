module

public import NLW.Scalar.BoxWeak

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Commutation of weak coordinate derivatives

The weak identities can be tested against coordinate derivatives of compact
smooth functions. Symmetry of the second Fréchet derivative then exchanges the
order of differentiation, allowing a base time identity to propagate along a
spatial derivative family.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff

variable {Ω : Set (Fin 4 → ℝ)} {i j : Fin 4}
variable {u v w z z' φ : (Fin 4 → ℝ) → ℝ}

/-- A coordinate derivative of a smooth test is smooth. -/
theorem contDiff_boxPartial (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) :
    ContDiff ℝ ∞ (boxPartial i φ) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

private theorem boxPartial_boxPartial_apply (hφ : ContDiff ℝ 2 φ)
    (i j : Fin 4) (x : Fin 4 → ℝ) :
    boxPartial i (boxPartial j φ) x =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable (by simp) x
  have hEval := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp x hd.hasFDerivAt
  exact DFunLike.congr_fun hEval.fderiv (Pi.single i 1)

/-- The classical coordinate derivatives of a twice continuously differentiable
function commute. -/
theorem boxPartial_comm (hφ : ContDiff ℝ 2 φ) (i j : Fin 4) :
    boxPartial i (boxPartial j φ) = boxPartial j (boxPartial i φ) := by
  funext x
  rw [boxPartial_boxPartial_apply hφ, boxPartial_boxPartial_apply hφ]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

namespace HasWeakPartialOn

/-- If the ith derivative of u is v, the jth derivative of u is w,
and the jth derivative of v is z, then the ith derivative of w is
represented by the same z. -/
theorem swap (hi : HasWeakPartialOn Ω i u v) (hj : HasWeakPartialOn Ω j u w)
    (hji : HasWeakPartialOn Ω j v z) : HasWeakPartialOn Ω i w z := by
  refine ⟨hj.locallyIntegrableOn_partial, hji.locallyIntegrableOn_partial, ?_⟩
  intro φ hd hc hs
  have hi_test := hi.test (contDiff_boxPartial hd j) (hasCompactSupport_boxPartial hc j)
    ((tsupport_boxPartial_subset j φ).trans hs)
  have hj_test := hj.test (contDiff_boxPartial hd i) (hasCompactSupport_boxPartial hc i)
    ((tsupport_boxPartial_subset i φ).trans hs)
  calc
    (∫ x, w x * boxPartial i φ x) =
        -(∫ x, u x * boxPartial j (boxPartial i φ) x) := by
      simpa only [neg_neg] using (congrArg Neg.neg hj_test).symm
    _ = -(∫ x, u x * boxPartial i (boxPartial j φ) x) := by
      rw [boxPartial_comm (hd.of_le (by simp)) j i]
    _ = ∫ x, v x * boxPartial j φ x := by rw [hi_test, neg_neg]
    _ = -∫ x, z x * φ x := hji.test hd hc hs

/-- Given both first partials, a common representative is a mixed weak
derivative in one order exactly when it is one in the other order. -/
theorem swap_iff (hi : HasWeakPartialOn Ω i u v) (hj : HasWeakPartialOn Ω j u w) :
    HasWeakPartialOn Ω j v z ↔ HasWeakPartialOn Ω i w z :=
  ⟨hi.swap hj, hj.swap hi⟩

/-- On an open domain, representatives of the two orders of a mixed weak
derivative agree almost everywhere. -/
theorem mixed_ae_eq (hi : HasWeakPartialOn Ω i u v) (hj : HasWeakPartialOn Ω j u w)
    (hji : HasWeakPartialOn Ω j v z) (hij : HasWeakPartialOn Ω i w z')
    (hΩ : IsOpen Ω) : z =ᵐ[volume.restrict Ω] z' :=
  (hi.swap hj hji).unique hij hΩ

end HasWeakPartialOn

/-- A weak time derivative at the empty word propagates to every spatial word.
Coordinate zero is time, and Fin.succ embeds the three spatial coordinates.
The head of the word acts outermost. -/
theorem hasWeakPartialOn_time_spatial_word
    {U V : List (Fin 3) → (Fin 4 → ℝ) → ℝ}
    (hU : ∀ i s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hV : ∀ i s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hTime : HasWeakPartialOn Ω 0 (U []) (V [])) (s : List (Fin 3)) :
    HasWeakPartialOn Ω 0 (U s) (V s) := by
  induction s with
  | nil => exact hTime
  | cons i s ih => exact ih.swap (hU i s) (hV i s)

end NLW
