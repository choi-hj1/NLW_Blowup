module

public import NLW.Scalar.LateSpace

/-! # Invariant submodules for the finite multilinear contraction -/

public section

open Filter Set
open scoped BigOperators Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def restrictMultilinearFamily {p : ℕ} (S : Submodule ℝ E)
    (B : ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E)
    (hB : ∀ l ∈ Finset.Icc 2 p, ∀ x : Fin l → E, (∀ i, x i ∈ S) → B l x ∈ S) :
    ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ S) S :=
  fun l ↦ if hl : l ∈ Finset.Icc 2 p then
    ((B l).compContinuousLinearMap (fun _ ↦ S.subtypeL)).codRestrict S
      (fun x ↦ hB l hl (fun i ↦ x i) (fun i ↦ (x i).property))
  else 0

private theorem coe_restrictMultilinearFamily_apply {p l : ℕ} (S : Submodule ℝ E)
    (B : ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E)
    (hB : ∀ l ∈ Finset.Icc 2 p, ∀ x : Fin l → E, (∀ i, x i ∈ S) → B l x ∈ S)
    (hl : l ∈ Finset.Icc 2 p) (x : Fin l → S) :
    (restrictMultilinearFamily S B hB l x : E) = B l (fun i ↦ x i) := by
  rw [restrictMultilinearFamily, dite_eq_left hl]
  rfl

private theorem norm_restrictMultilinearFamily_le {p l : ℕ} (S : Submodule ℝ E)
    (B : ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E)
    (hB : ∀ l ∈ Finset.Icc 2 p, ∀ x : Fin l → E, (∀ i, x i ∈ S) → B l x ∈ S)
    (hl : l ∈ Finset.Icc 2 p) :
    ‖restrictMultilinearFamily S B hB l‖ ≤ ‖B l‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  rw [← Submodule.norm_coe, coe_restrictMultilinearFamily_apply S B hB hl]
  exact (B l).le_opNorm (fun i ↦ (x i : E))

private theorem coe_restrictMultilinearFamily_fixedPoint {p : ℕ} (S : Submodule ℝ E)
    (R : S) (B : ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E)
    (hB : ∀ l ∈ Finset.Icc 2 p, ∀ x : Fin l → E, (∀ i, x i ∈ S) → B l x ∈ S)
    {F : S}
    (hF : F = R - ∑ l ∈ Finset.Icc 2 p, restrictMultilinearFamily S B hB l (fun _ ↦ F)) :
    (F : E) = (R : E) - ∑ l ∈ Finset.Icc 2 p, B l (fun _ ↦ (F : E)) := by
  have hcoe := congrArg (fun y : S ↦ (y : E)) hF
  simp only [Submodule.coe_sub, Submodule.coe_sum] at hcoe
  have hsum : (∑ l ∈ Finset.Icc 2 p, (restrictMultilinearFamily S B hB l (fun _ ↦ F) : E)) =
      ∑ l ∈ Finset.Icc 2 p, B l (fun _ ↦ (F : E)) :=
    Finset.sum_congr rfl fun _ hl ↦ coe_restrictMultilinearFamily_apply S B hB hl (fun _ ↦ F)
  rwa [hsum] at hcoe

/-- If the residual and each active multilinear map preserve a closed real submodule,
the contraction has a fixed point in that submodule. It is unique in the ambient
closed unit ball under the same operator-norm bounds. -/
theorem exists_multilinear_fixedPoint_mem_submodule [CompleteSpace E] {p : ℕ}
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    (R : E) (B : ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E)
    (hR : R ∈ S)
    (hB : ∀ l ∈ Finset.Icc 2 p, ∀ x : Fin l → E, (∀ i, x i ∈ S) → B l x ∈ S)
    (hsize : ‖R‖ + ∑ l ∈ Finset.Icc 2 p, ‖B l‖ ≤ 1)
    (hsmall : ∑ l ∈ Finset.Icc 2 p, (l : ℝ) * ‖B l‖ < 1) :
    ∃ F : E, ‖F‖ ≤ 1 ∧ F = R - ∑ l ∈ Finset.Icc 2 p, B l (fun _ ↦ F) ∧
      F ∈ S ∧ ∀ G : E, ‖G‖ ≤ 1 →
        G = R - ∑ l ∈ Finset.Icc 2 p, B l (fun _ ↦ G) → G = F := by
  let _ : CompleteSpace S := hS.completeSpace_coe
  let R' : S := ⟨R, hR⟩
  let B' := restrictMultilinearFamily S B hB
  have hnorm (l : ℕ) (hl : l ∈ Finset.Icc 2 p) : ‖B' l‖ ≤ ‖B l‖ :=
    norm_restrictMultilinearFamily_le S B hB hl
  have hsize' : ‖R'‖ + ∑ l ∈ Finset.Icc 2 p, ‖B' l‖ ≤ 1 :=
    (add_le_add_right (Finset.sum_le_sum hnorm) ‖R‖).trans hsize
  have hsmall' : ∑ l ∈ Finset.Icc 2 p, (l : ℝ) * ‖B' l‖ < 1 :=
    (Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left (hnorm l hl)
      (Nat.cast_nonneg l)).trans_lt hsmall
  obtain ⟨F, ⟨hFnorm, hF⟩, _⟩ := existsUnique_multilinear_fixedPoint R' B' hsize' hsmall'
  have hFeq := coe_restrictMultilinearFamily_fixedPoint S R' B hB hF
  obtain ⟨_, _, hunique⟩ := existsUnique_multilinear_fixedPoint R B hsize hsmall
  exact ⟨F, hFnorm, hFeq, F.property, fun G hGnorm hG ↦
    (hunique G ⟨hGnorm, hG⟩).trans (hunique (F : E) ⟨hFnorm, hFeq⟩).symm⟩

/-- The nonproduct tail estimates give fixed points in a family of invariant
closed real submodules at all sufficiently late starting times. Uniqueness holds
in the full ambient unit ball of each fiber. -/
theorem eventually_exists_multilinear_fixedPoint_mem_submodule_family_of_nonproduct_bound
    {E : ℝ → Type*} [∀ t, NormedAddCommGroup (E t)] [∀ t, NormedSpace ℝ (E t)]
    [∀ t, CompleteSpace (E t)] {p : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (S : ∀ t, Submodule ℝ (E t)) (hS : ∀ t, IsClosed (S t : Set (E t)))
    (R : ∀ t, E t)
    (B : ∀ t, ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E t) (E t))
    (hRS : ∀ t, R t ∈ S t)
    (hBS : ∀ t, ∀ l ∈ Finset.Icc 2 p, ∀ x : Fin l → E t,
      (∀ i, x i ∈ S t) → B t l x ∈ S t)
    (hR : Tendsto (fun t ↦ ‖R t‖) atTop (𝓝 0))
    (hB : ∀ l ∈ Finset.Icc 2 p, ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ C * (⨆ a : Ioi t, nonproductWeight h δ l a)) :
    ∀ᶠ t in atTop, ∃ F : E t, ‖F‖ ≤ 1 ∧ F = R t - ∑ l ∈ Finset.Icc 2 p, B t l (fun _ ↦ F) ∧
      F ∈ S t ∧ ∀ G : E t, ‖G‖ ≤ 1 →
        G = R t - ∑ l ∈ Finset.Icc 2 p, B t l (fun _ ↦ G) → G = F := by
  let _ : ∀ t, CompleteSpace (S t) := fun t ↦ (hS t).completeSpace_coe
  let R' (t : ℝ) : S t := ⟨R t, hRS t⟩
  let B' (t : ℝ) := restrictMultilinearFamily (S t) (B t) (hBS t)
  have hB' (l : ℕ) (hl : l ∈ Finset.Icc 2 p) : ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖B' t l‖ ≤ C * (⨆ a : Ioi t, nonproductWeight h δ l a) := by
    obtain ⟨C, hC⟩ := hB l hl
    exact ⟨C, hC.mono fun t ht ↦
      (norm_restrictMultilinearFamily_le (S t) (B t) (hBS t) hl).trans ht⟩
  have hrestricted :=
    eventually_existsUnique_multilinear_fixedPoint_family_of_nonproduct_bound hh hδ R' B' hR hB'
  have hambient :=
    eventually_existsUnique_multilinear_fixedPoint_family_of_nonproduct_bound hh hδ R B hR hB
  filter_upwards [hrestricted, hambient] with t htRestricted htAmbient
  obtain ⟨F, ⟨hFnorm, hF⟩, _⟩ := htRestricted
  have hFeq := coe_restrictMultilinearFamily_fixedPoint (S t) (R' t) (B t) (hBS t) hF
  obtain ⟨_, _, hunique⟩ := htAmbient
  exact ⟨F, hFnorm, hFeq, F.property, fun G hGnorm hG ↦
    (hunique G ⟨hGnorm, hG⟩).trans (hunique (F : E t) ⟨hFnorm, hFeq⟩).symm⟩

end NLW
