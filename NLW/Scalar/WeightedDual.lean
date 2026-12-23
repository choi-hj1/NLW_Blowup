module

public import NLW.Scalar.DualInverse
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Weighted Hilbert space duality

For Section 9.2, the two test multipliers are `W₋⁻¹` on the adjoint image and `|log h|^(-1/4) W₊⁻¹
λ` on the test itself. Multipliers are linear maps on submodule domains, so their use does not
require a bounded operator on the ambient Hilbert space.
-/

public section

open scoped RealInnerProductSpace

namespace NLW

variable {T E H : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A weighted test estimate gives a unique continuous linear solution map in weighted
coordinates. Its image lies in the closed span of the weighted adjoint tests. Each source
pairing is the inner product of the reciprocally weighted test with the weighted source. -/
theorem existsUnique_weightedDualInverse [CompleteSpace H]
    {DP : Submodule ℝ H} {Dw : Submodule ℝ E}
    (P : T →ₗ[ℝ] DP) (w : T →ₗ[ℝ] Dw)
    (A : DP →ₗ[ℝ] H) (B : Dw →ₗ[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (hEstimate : ∀ t, ‖B (w t)‖ ≤ C * ‖A (P t)‖) :
    ∃! S : E →L[ℝ] H, ‖S‖ ≤ C ∧
      (∀ f, S f ∈ (LinearMap.range (A.comp P)).topologicalClosure) ∧
      ∀ t f, ⟪A (P t), S f⟫ = ⟪B (w t), f⟫ := by
  apply existsUnique_dualInverse (A.comp P) ((innerₗ E).comp (B.comp w)) hC
  intro t f
  change |⟪B (w t), f⟫| ≤ C * ‖A (P t)‖ * ‖f‖
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hEstimate t) (norm_nonneg f))

/-- A weight is injective if its reciprocal transfers the pairing against a dense
test domain. Density is a condition on the multiplier domain. -/
theorem injective_of_reciprocal_inner {D Dtest : Submodule ℝ H}
    (W : D →ₗ[ℝ] H) (A : Dtest →ₗ[ℝ] H) (hDense : Dense (Dtest : Set H))
    (hAdj : ∀ (p : Dtest) (u : D), ⟪A p, W u⟫ = ⟪(p : H), (u : H)⟫) :
    Function.Injective W := by
  intro u v huv
  apply Subtype.ext
  apply hDense.eq_of_inner_right ℝ
  intro p hp
  calc
    ⟪p, (u : H)⟫ = ⟪A ⟨p, hp⟩, W u⟫ := (hAdj ⟨p, hp⟩ u).symm
    _ = ⟪A ⟨p, hp⟩, W v⟫ := by rw [huv]
    _ = ⟪p, (v : H)⟫ := hAdj ⟨p, hp⟩ v

/-- A surjective solution weight gives a linear solution in its Hilbert space domain.
The equation is a Hilbert test equality for every weighted source. When a source belongs
to the domain of the forward source weight, the right side also equals its unweighted
Hilbert pairing. The estimate and the choice in the closed span concern the weighted output. -/
theorem exists_weightedDualSolution [CompleteSpace H]
    {DP Du : Submodule ℝ H} {Dw Df : Submodule ℝ E}
    (P : T →ₗ[ℝ] DP) (w : T →ₗ[ℝ] Dw)
    (A : DP →ₗ[ℝ] H) (B : Dw →ₗ[ℝ] E)
    (Wu : Du →ₗ[ℝ] H) (Wf : Df →ₗ[ℝ] E)
    (hDense : Dense (DP : Set H)) (hSurj : Function.Surjective Wu)
    (hOutput : ∀ (p : DP) (u : Du), ⟪A p, Wu u⟫ = ⟪(p : H), (u : H)⟫)
    (hSource : ∀ (q : Dw) (f : Df), ⟪B q, Wf f⟫ = ⟪(q : E), (f : E)⟫)
    {C : ℝ} (hC : 0 ≤ C) (hEstimate : ∀ t, ‖B (w t)‖ ≤ C * ‖A (P t)‖) :
    ∃ S : E →ₗ[ℝ] Du,
      (∀ f, ‖Wu (S f)‖ ≤ C * ‖f‖) ∧
      (∀ f, Wu (S f) ∈ (LinearMap.range (A.comp P)).topologicalClosure) ∧
      (∀ t f, ⟪(P t : H), (S f : H)⟫ = ⟪B (w t), f⟫) ∧
      (∀ t (f : Df), ⟪(P t : H), (S (Wf f) : H)⟫ = ⟪(w t : E), (f : E)⟫) := by
  obtain ⟨V, ⟨hV, hRange, hTest⟩, _⟩ :=
    existsUnique_weightedDualInverse P w A B hC hEstimate
  let e := LinearEquiv.ofBijective Wu ⟨injective_of_reciprocal_inner Wu A hDense hOutput, hSurj⟩
  let S := e.symm.toLinearMap.comp V.toLinearMap
  have hWeight (f : E) : Wu (S f) = V f := e.apply_symm_apply (V f)
  have hEquation (t : T) (f : E) : ⟪(P t : H), (S f : H)⟫ = ⟪B (w t), f⟫ := by
    rw [← hOutput, hWeight, hTest]
  refine ⟨S, ?_, ?_, hEquation, ?_⟩
  · intro f
    rw [hWeight]
    exact (V.le_opNorm f).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg f))
  · intro f
    rw [hWeight]
    exact hRange f
  · intro t f
    exact (hEquation t (Wf f)).trans (hSource (w t) f)

end NLW
