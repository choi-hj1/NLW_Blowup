module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Fréchet derivatives and the Euclidean Laplacian under affine dilations. -/

public section

namespace NLW

open scoped ContDiff BigOperators

/-- Precomposing with `y ↦ x + t • y` multiplies the first derivative by `t`
and the second derivative and Laplacian by `t ^ 2`, evaluated at the image point. -/
theorem dilation_derivatives {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : Space) (t : ℝ) (y : Space) :
    let g := fun z : Space => f (x + t • z)
    (∀ v, fderiv ℝ g y v = t * fderiv ℝ f (x + t • y) v) ∧
    (∀ v w, fderiv ℝ (fderiv ℝ g) y v w =
      t ^ 2 * fderiv ℝ (fderiv ℝ f) (x + t • y) v w) ∧
    Laplacian.laplacian g y = t ^ 2 * Laplacian.laplacian f (x + t • y) := by
  let a : Space → Space := fun z => x + t • z
  let g : Space → ℝ := fun z => f (a z)
  change (∀ v, fderiv ℝ g y v = t * fderiv ℝ f (a y) v) ∧
    (∀ v w, fderiv ℝ (fderiv ℝ g) y v w =
      t ^ 2 * fderiv ℝ (fderiv ℝ f) (a y) v w) ∧
    Laplacian.laplacian g y = t ^ 2 * Laplacian.laplacian f (a y)
  have ha (z : Space) :
      HasFDerivAt a (t • ContinuousLinearMap.id ℝ Space) z :=
    ((hasFDerivAt_id z).const_smul t).const_add x
  obtain ⟨hf₁, hf₂⟩ := contDiff_infty_iff_fderiv.mp hf
  have hfirst : fderiv ℝ g = fun z => t • fderiv ℝ f (a z) := by
    funext z
    have hz := (hf₁ (a z)).hasFDerivAt.comp z (ha z)
    change fderiv ℝ (f ∘ a) z = _
    rw [hz.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
  have hsecond (v w : Space) : fderiv ℝ (fderiv ℝ g) y v w =
      t ^ 2 * fderiv ℝ (fderiv ℝ f) (a y) v w := by
    have hy := ((contDiff_infty_iff_fderiv.mp hf₂).1 (a y)).hasFDerivAt.comp y (ha y)
    rw [hfirst]
    change fderiv ℝ (t • (fderiv ℝ f ∘ a)) y v w = _
    rw [(hy.const_smul t).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, pow_two, mul_assoc]
  refine ⟨?_, hsecond, ?_⟩
  · intro v
    rw [hfirst]
    simp only [smul_apply, smul_eq_mul]
  · rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis g,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f]
    simp only [iteratedFDeriv_two_apply, hsecond, Finset.mul_sum]

end NLW

end
