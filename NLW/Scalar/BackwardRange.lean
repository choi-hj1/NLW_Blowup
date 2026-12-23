module

public import NLW.Scalar.BackwardJointSpace
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Backward solution from the range on smooth tests

Weak adjoint uniqueness gives density of the range of the weighted test
operator. The simultaneous backward estimates identify the solution and
time derivative on each fiber, and their joint extension preserves the
closed relations verified on the tests.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace NLW

/-- A real-linear map into a real Hilbert space has dense range if every
vector orthogonal to its image vanishes. -/
theorem denseRange_of_real_inner_eq_zero
    {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : X →ₗ[ℝ] E) (h : ∀ w : E, (∀ x : X, ⟪L x, w⟫_ℝ = 0) → w = 0) :
    DenseRange L := by
  have horth : L.rangeᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    change w = 0
    exact h w (fun x ↦ L.range.inner_right_of_mem_orthogonal (L.mem_range_self x) hw)
  have hclosure : L.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
  change Dense (L.range : Set E)
  rw [dense_iff_closure_eq]
  change (L.range.topologicalClosure : Set E) = Set.univ
  rw [hclosure]
  rfl

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable {μ : Measure (ℝ × Space)} {U : ℤ → ℝ → ℝ}
variable (hU : ∀ p ∈ backwardWavePairs, Measurable (U p.2))
variable (hpos : ∀ᵐ q ∂μ, ∀ p ∈ backwardWavePairs, 0 < U p.2 q.1)
variable (L z dz : X →ₗ[ℝ] Lp ℂ 2 μ) (C : ↥backwardWavePairs → ℝ)

/-- The four estimates on tests make the joint output descend linearly to
the range of the weighted test operator. -/
theorem existsUnique_backward_range_factor
    (hbound : ∀ (p : ↥backwardWavePairs) (x : X),
      ‖backwardCoordinate hU hpos (loss := 0) p (z x)‖ +
        ‖backwardCoordinate hU hpos (loss := 1) p (dz x)‖ ≤
      C p * ‖backwardCoordinate hU hpos (loss := 1) p (L x)‖) :
    ∃! f : L.range →ₗ[ℝ] (Lp ℂ 2 μ × Lp ℂ 2 μ),
      ∀ x : X, f (L.rangeRestrict x) = (z x, dz x) := by
  have hker : LinearMap.ker L ≤ LinearMap.ker (z.prod dz) := by
    intro x hx
    have hx0 := LinearMap.mem_ker.mp hx
    have hone := (backward_joint_norm_bounds hU hpos (z x, dz x)).1
    have hsum : (∑ p : ↥backwardWavePairs,
        (‖backwardCoordinate hU hpos (loss := 0) p (z x)‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p (dz x)‖)) ≤ 0 := by
      refine Finset.sum_nonpos fun p _ ↦ ?_
      simpa only [hx0, map_zero, norm_zero, mul_zero] using hbound p x
    have hzero : ‖z x‖ + ‖dz x‖ = 0 :=
      le_antisymm (hone.trans hsum) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    obtain ⟨hz, hd⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp hzero
    exact LinearMap.mem_ker.mpr (Prod.ext (norm_eq_zero.mp hz) (norm_eq_zero.mp hd))
  have hker' : LinearMap.ker L.rangeRestrict ≤ LinearMap.ker (z.prod dz) := by
    rw [L.ker_rangeRestrict]
    exact hker
  let f := L.rangeRestrict.liftOfSurjective L.surjective_rangeRestrict ⟨z.prod dz, hker'⟩
  have hf (x : X) : f (L.rangeRestrict x) = (z x, dz x) :=
    LinearMap.equivOfSurjective_apply L.surjective_rangeRestrict hker'
  refine ⟨f, hf, fun g hg ↦ LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := L.surjective_rangeRestrict y
  exact (hg x).trans (hf x).symm

/-- Weak adjoint uniqueness for the real part of the complex L² pairing,
together with the four test estimates, yields one bounded real-linear
operator for the joint encoded output. The operator has the same four
estimates, its graph is the closure of the test graph, and every closed
relation on the test graph holds for the full operator. The operator norm
is bounded by the sum of the four constants. -/
theorem existsUnique_backward_joint_of_weak_adjoint
    (hC : ∀ p, 0 ≤ C p)
    (hbound : ∀ (p : ↥backwardWavePairs) (x : X),
      ‖backwardCoordinate hU hpos (loss := 0) p (z x)‖ +
        ‖backwardCoordinate hU hpos (loss := 1) p (dz x)‖ ≤
      C p * ‖backwardCoordinate hU hpos (loss := 1) p (L x)‖)
    (hadj : ∀ w : Lp ℂ 2 μ, (∀ x : X, (⟪L x, w⟫_ℂ).re = 0) → w = 0) :
    ∃! G : Lp ℂ 2 μ →L[ℝ] (Lp ℂ 2 μ × Lp ℂ 2 μ),
      (∀ x : X, G (L x) = (z x, dz x)) ∧
      (∀ (p : ↥backwardWavePairs) (y : Lp ℂ 2 μ),
        ‖backwardCoordinate hU hpos (loss := 0) p (G y).1‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p (G y).2‖ ≤
        C p * ‖backwardCoordinate hU hpos (loss := 1) p y‖) ∧
      (∀ R : Set (Lp ℂ 2 μ × (Lp ℂ 2 μ × Lp ℂ 2 μ)), IsClosed R →
        (∀ x : X, (L x, (z x, dz x)) ∈ R) → ∀ y, (y, G y) ∈ R) ∧
      closure (Set.range (fun x : X ↦ (L x, (z x, dz x)))) = (fun y ↦ G y).graph ∧
      ‖G‖ ≤ ∑ p, C p := by
  let _ : InnerProductSpace ℝ (Lp ℂ 2 μ) := InnerProductSpace.rclikeToReal ℂ _
  have hd : DenseRange L := denseRange_of_real_inner_eq_zero L hadj
  obtain ⟨f, hf, _⟩ := existsUnique_backward_range_factor hU hpos L z dz C hbound
  obtain ⟨G, ⟨hG, hest, hclosed, hop⟩, _⟩ :=
    existsUnique_backward_joint_extension hU hpos (D := L.range) hd f C hC (by
      intro p y
      obtain ⟨x, rfl⟩ := L.surjective_rangeRestrict y
      rw [hf x]
      exact hbound p x)
  have hagree (x : X) : G (L x) = (z x, dz x) := (hG (L.rangeRestrict x)).trans (hf x)
  have hrelation (R : Set (Lp ℂ 2 μ × (Lp ℂ 2 μ × Lp ℂ 2 μ))) (hR : IsClosed R)
      (hcore : ∀ x : X, (L x, (z x, dz x)) ∈ R) (y : Lp ℂ 2 μ) : (y, G y) ∈ R := by
    apply hclosed R hR _ y
    intro u
    obtain ⟨x, rfl⟩ := L.surjective_rangeRestrict u
    rw [hf x]
    exact hcore x
  refine ⟨G, ⟨hagree, hest, hrelation, ?_, hop⟩, ?_⟩
  · apply le_antisymm
    · apply closure_minimal _ G.continuous.isClosed_graph
      rintro _ ⟨x, rfl⟩
      exact hagree x
    · rintro ⟨y, v⟩ (hv : G y = v)
      rw [← hv]
      exact hrelation (closure (Set.range (fun x : X ↦ (L x, (z x, dz x)))))
        isClosed_closure (fun x ↦ subset_closure ⟨x, rfl⟩) y
  · intro G' hG'
    apply ContinuousLinearMap.ext
    exact congr_fun (hd.equalizer G'.continuous G.continuous
      (funext fun x ↦ (hG'.1 x).trans (hagree x).symm))

end NLW
