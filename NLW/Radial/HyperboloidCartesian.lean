module

public import NLW.Radial.HyperboloidReference
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import NLW.Radial.EvenAxis
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The radial reference in Cartesian hyperboloid coordinates

The scalar primitive is evaluated at the hyperbolic radius
`Real.arsinh ‖x‖`. Its evenness gives regularity at the Cartesian axis.
-/

public section

open InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace NLW

private theorem even_comp_arsinh {g : ℝ → ℝ} (he : Function.Even g) :
    Function.Even (g ∘ Real.arsinh) := by
  intro r
  change g (Real.arsinh (-r)) = g (Real.arsinh r)
  rw [Real.arsinh_neg, he]

/-- The radial reference height in the Cartesian hyperboloid coordinate
`x = sinh ξ • ω`. -/
@[expose] noncomputable def hyperboloidReferenceHeight (g : ℝ → ℝ) (x : Space) : ℝ :=
  g (Real.arsinh ‖x‖)

/-- Evaluation on a radial ray recovers the original even profile. -/
theorem hyperboloidReferenceHeight_sinh_smul {g : ℝ → ℝ} (he : Function.Even g)
    {ang : Space} (hang : ‖ang‖ = 1) (ξ : ℝ) :
    hyperboloidReferenceHeight g (Real.sinh ξ • ang) = g ξ := by
  rw [hyperboloidReferenceHeight, norm_smul, hang, mul_one, Real.norm_eq_abs,
    Real.abs_sinh, Real.arsinh_sinh]
  rcases le_or_gt 0 ξ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, he ξ]

/-- A smooth even primitive gives a smooth Cartesian reference on all of space. -/
theorem contDiff_hyperboloidReferenceHeight {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g) :
    ContDiff ℝ ∞ (hyperboloidReferenceHeight g) := by
  exact contDiff_even_comp_norm (hg.comp Real.contDiff_arsinh)
    (even_comp_arsinh he)

/-- The hyperbolic dual gradient norm squared equals the squared radial slope.
The formula includes the Cartesian axis. -/
theorem norm_hyperboloidDualVector_gradient_reference_sq {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (he : Function.Even g) (x : Space) :
    ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2 =
      deriv g (Real.arsinh ‖x‖) ^ 2 := by
  have hbase := norm_hyperboloidDualVector_gradient_even_comp_norm_sq
    (hg.comp Real.contDiff_arsinh) (even_comp_arsinh he) x
  change ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2 =
    deriv (g ∘ Real.arsinh) ‖x‖ ^ 2 * (1 + ‖x‖ ^ 2) at hbase
  have hg' := (hg.differentiable (by norm_num) (Real.arsinh ‖x‖)).hasDerivAt
  have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hchain := (hg'.comp ‖x‖ (Real.hasDerivAt_arsinh ‖x‖)).deriv
  rw [hbase, hchain, mul_pow, inv_pow, Real.sq_sqrt hs.le, mul_assoc,
    inv_mul_cancel₀ hs.ne', mul_one]

/-- A lower bound on the scalar spacelike factor gives the same lower bound
for the Cartesian reference at every point. -/
theorem hyperboloidReferenceHeight_spacelike {g : ℝ → ℝ} {W₀ : ℝ}
    (hg : ContDiff ℝ 2 g) (he : Function.Even g)
    (hgap : ∀ r ≥ 0, W₀ ≤ 1 - deriv g r ^ 2) (x : Space) :
    W₀ ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2 := by
  rw [norm_hyperboloidDualVector_gradient_reference_sq hg he]
  exact hgap _ (Real.arsinh_nonneg_iff.mpr (norm_nonneg x))

/-- The regular radial slope and its normalized primitive give a smooth
Cartesian reference with the exact dual norm and the uniform gap `α`. -/
theorem exists_normalized_hyperboloid_reference {α : ℝ} (L : ℝ)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ v g : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Odd v ∧ v 0 = 0 ∧
      deriv v 0 = 2 * (1 - α) / 3 ∧
      (∀ t, t ≠ 0 → HasDerivAt v (radialField α t (v t)) t) ∧
      (∀ t, 0 < t → 0 < v t ∧ v t < 1 - α) ∧
      ContDiff ℝ ∞ g ∧ Function.Even g ∧ deriv g = v ∧
      g (radialXi α L 1) = radialXi α L 1 ∧
      (∀ t ≥ 0, α ≤ 1 - v t ^ 2) ∧
      ContDiff ℝ ∞ (hyperboloidReferenceHeight g) ∧
      (∀ x : Space, ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2 =
        v (Real.arsinh ‖x‖) ^ 2) ∧
      ∀ x : Space, α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2 := by
  obtain ⟨v, g, hv, hodd, hzero, hv₀, hfield, hrange, hg, he, hderiv, hnorm, hgap⟩ :=
    exists_normalized_radial_reference_profile L hα hα₁
  refine ⟨v, g, hv, hodd, hzero, hv₀, hfield, hrange, hg, he, hderiv, hnorm, hgap,
    contDiff_hyperboloidReferenceHeight hg he, ?_, ?_⟩
  · intro x
    rw [norm_hyperboloidDualVector_gradient_reference_sq (hg.of_le (by simp)) he, hderiv]
  · apply hyperboloidReferenceHeight_spacelike (hg.of_le (by simp)) he
    simpa only [hderiv] using hgap

/-- The stationary Cartesian reference has bounded displacement in similarity
coordinates, uniformly in time on the closed interior ball. -/
theorem exists_abs_interiorSimilarityGraph_cartesian_reference_le {g : ℝ → ℝ} {α L K : ℝ}
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      |interiorSimilarityGraph (fun z => hyperboloidReferenceHeight g z.2) (a, y)| ≤ C :=
  exists_abs_interiorSimilarityGraph_reference_le
    (contDiff_hyperboloidReferenceHeight hg he).continuous hα hL hK

/-- The radial parts of the interior premises of
`graph_full_cone_margin_of_phase_bounds`, with `c = 1`. They hold at every
chart point, in particular on the closed interior ball. -/
theorem hyperboloidReferenceHeight_interior_premises {g : ℝ → ℝ} {α : ℝ}
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g)
    (hgap : ∀ r ≥ 0, α ≤ 1 - deriv g r ^ 2) (y : Space) :
    let x := similarityToHyperboloid y
    DifferentiableAt ℝ (hyperboloidReferenceHeight g) x ∧
      1 * α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2 := by
  intro x
  refine ⟨(contDiff_hyperboloidReferenceHeight hg he).differentiable (by simp) x, ?_⟩
  rw [one_mul]
  exact hyperboloidReferenceHeight_spacelike (hg.of_le (by simp)) he hgap x

/-- The stationary reference has physical timelike gap `α / 4` throughout
the open unit similarity ball. -/
theorem interiorSimilarityGraph_cartesian_reference_gap {g : ℝ → ℝ} {α a : ℝ} {y : Space}
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g) (hα : 0 < α)
    (hgap : ∀ r ≥ 0, α ≤ 1 - deriv g r ^ 2) (hy : ‖y‖ < 1) :
    let p := gradient (fun u => interiorSimilarityGraph
      (fun z => hyperboloidReferenceHeight g z.2) (a, u)) y
    ‖p‖ + α / 4 ≤ 1 - ⟪p, y⟫ := by
  have hcart := (contDiff_hyperboloidReferenceHeight hg he).differentiable (by simp)
  have hgraph : Differentiable ℝ (fun z : ℝ × Space => hyperboloidReferenceHeight g z.2) :=
    hcart.comp differentiable_snd
  exact interiorSimilarityGraph_gap hy (hgraph _) hα
    (hyperboloidReferenceHeight_spacelike (hg.of_le (by simp)) he hgap _)

end NLW
