module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-! # Vertical convexification of scalar controls

Each control lies between two controls from the original set at the same base point.
The new graph is the continuous image of ordered pairs of endpoints with a common base
point, together with an interpolation parameter in the closed unit interval.
-/

public section

open Set

namespace NLW

variable {X : Type*}

/-- The controls between two members of the original fiber, allowing equal endpoints. -/
@[expose] def controlInterval (S : Set (X × ℝ)) (x : X) : Set ℝ :=
  {v | ∃ lo hi : ℝ, (x, lo) ∈ S ∧ (x, hi) ∈ S ∧ lo ≤ v ∧ v ≤ hi}

/-- The graph obtained by filling the intervals between controls at each base point. -/
@[expose] def controlIntervalGraph (S : Set (X × ℝ)) : Set (X × ℝ) :=
  {p | p.2 ∈ controlInterval S p.1}

variable {S : Set (X × ℝ)}

/-- Each original control belongs to the new graph by taking equal endpoints. -/
theorem subset_controlIntervalGraph : S ⊆ controlIntervalGraph S :=
  fun p hp ↦ ⟨p.2, p.2, hp, hp, le_rfl, le_rfl⟩

/-- The vertical fiber is convex, including when it is empty. -/
theorem convex_controlInterval (x : X) : Convex ℝ (controlInterval S x) := by
  apply convex_iff_add_mem.mpr
  rintro u ⟨lo, hi, hlo, hhi, hlu, huh⟩ v ⟨lo', hi', hlo', hhi', hlv, hvh⟩ a b ha hb hab
  have hmin : (x, min lo lo') ∈ S := by
    by_cases h : lo ≤ lo'
    · simpa only [min_eq_left h] using hlo
    · simpa only [min_eq_right (le_of_not_ge h)] using hlo'
  have hmax : (x, max hi hi') ∈ S := by
    by_cases h : hi ≤ hi'
    · simpa only [max_eq_right h] using hhi'
    · simpa only [max_eq_left (le_of_not_ge h)] using hhi
  have hu : u ∈ Icc (min lo lo') (max hi hi') :=
    ⟨(min_le_left _ _).trans hlu, huh.trans (le_max_left _ _)⟩
  have hv : v ∈ Icc (min lo lo') (max hi hi') :=
    ⟨(min_le_right _ _).trans hlv, hvh.trans (le_max_right _ _)⟩
  have hcombo := convex_iff_add_mem.mp (convex_Icc (𝕜 := ℝ) _ _) hu hv ha hb hab
  exact ⟨_, _, hmin, hmax, hcombo.1, hcombo.2⟩

/-- A constraint holds on the new graph exactly when it holds throughout each closed
interval with endpoints from a common original fiber. -/
theorem controlIntervalGraph_subset_iff {C : Set (X × ℝ)} :
    controlIntervalGraph S ⊆ C ↔
      ∀ ⦃x lo hi v⦄, (x, lo) ∈ S → (x, hi) ∈ S → lo ≤ v → v ≤ hi → (x, v) ∈ C := by
  constructor
  · intro h x lo hi v hlo hhi hl hv
    exact h ⟨lo, hi, hlo, hhi, hl, hv⟩
  · rintro h ⟨x, v⟩ ⟨lo, hi, hlo, hhi, hl, hv⟩
    exact h hlo hhi hl hv

/-- A fiberwise convex constraint on the original graph holds on the filled graph. -/
theorem controlIntervalGraph_subset_of_convex_fibers {C : Set (X × ℝ)} (hSC : S ⊆ C)
    (hC : ∀ x, Convex ℝ {v | (x, v) ∈ C}) : controlIntervalGraph S ⊆ C := by
  apply controlIntervalGraph_subset_iff.mpr
  intro x lo hi v hlo hhi hl hv
  apply (hC x).segment_subset (hSC hlo) (hSC hhi)
  rw [segment_eq_Icc (hl.trans hv)]
  exact ⟨hl, hv⟩

section Topology

variable [TopologicalSpace X]

/-- A compact set has a compact vertically convexified graph in a Hausdorff base. -/
theorem isCompact_controlIntervalGraph [T2Space X] (hS : IsCompact S) :
    IsCompact (controlIntervalGraph S) := by
  let D : Set ((X × ℝ) × (X × ℝ) × ℝ) :=
    (S ×ˢ (S ×ˢ Icc 0 1)) ∩ {q | q.1.1 = q.2.1.1 ∧ q.1.2 ≤ q.2.1.2}
  let F : (X × ℝ) × (X × ℝ) × ℝ → X × ℝ :=
    fun q ↦ (q.1.1, AffineMap.lineMap q.1.2 q.2.1.2 q.2.2)
  have hD : IsCompact D :=
    (hS.prod (hS.prod isCompact_Icc)).inter_right
      ((isClosed_eq continuous_fst.fst continuous_snd.fst.fst).inter
        (isClosed_le continuous_fst.snd continuous_snd.fst.snd))
  have hF : Continuous F := by
    change Continuous (fun q : (X × ℝ) × (X × ℝ) × ℝ ↦
      (q.1.1, AffineMap.lineMap q.1.2 q.2.1.2 q.2.2))
    simp only [AffineMap.lineMap_apply_ring]
    exact continuous_fst.fst.prodMk
      (((continuous_const.sub continuous_snd.snd).mul continuous_fst.snd).add
        (continuous_snd.snd.mul continuous_snd.fst.snd))
  have hImage : F '' D = controlIntervalGraph S := by
    ext ⟨x, v⟩
    constructor
    · rintro ⟨⟨⟨y, lo⟩, ⟨z, hi⟩, t⟩, ⟨⟨hlo, hhi, ht⟩, hbase, horder⟩, hFq⟩
      change y = z at hbase
      change lo ≤ hi at horder
      subst z
      change (y, AffineMap.lineMap lo hi t) = (x, v) at hFq
      cases hFq
      have ht' := lineMap_mem_segment ℝ lo hi ht
      rw [segment_eq_Icc horder] at ht'
      exact ⟨lo, hi, hlo, hhi, ht'.1, ht'.2⟩
    · rintro ⟨lo, hi, hlo, hhi, hl, hv⟩
      have hseg : v ∈ segment ℝ lo hi := by
        rw [segment_eq_Icc (hl.trans hv)]
        exact ⟨hl, hv⟩
      rw [segment_eq_image_lineMap] at hseg
      obtain ⟨t, ht, rfl⟩ := hseg
      exact ⟨((x, lo), (x, hi), t), ⟨⟨hlo, hhi, ht⟩, rfl, hl.trans hv⟩, rfl⟩
  rw [← hImage]
  exact hD.image hF

/-- The vertically convexified graph of a compact set is closed. -/
theorem isClosed_controlIntervalGraph [T2Space X] (hS : IsCompact S) :
    IsClosed (controlIntervalGraph S) :=
  (isCompact_controlIntervalGraph hS).isClosed

/-- Imposing any closed constraint on the filled graph gives a compact graph. -/
theorem isCompact_controlIntervalGraph_inter [T2Space X] (hS : IsCompact S)
    {C : Set (X × ℝ)} (hC : IsClosed C) : IsCompact (controlIntervalGraph S ∩ C) :=
  (isCompact_controlIntervalGraph hS).inter_right hC

end Topology


section AffineImage

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The graph of the images of the filled fibers under a family of affine maps. -/
@[expose] def controlIntervalImageGraph (S : Set (X × ℝ)) (A : X → ℝ →ᵃ[ℝ] E) :
    Set (X × E) :=
  (fun p : X × ℝ ↦ (p.1, A p.1 p.2)) '' controlIntervalGraph S

/-- The fiber of the image graph is the affine image of the corresponding control interval. -/
theorem controlIntervalImageGraph_fiber (A : X → ℝ →ᵃ[ℝ] E) (x : X) :
    {w | (x, w) ∈ controlIntervalImageGraph S A} = A x '' controlInterval S x := by
  ext w
  constructor
  · rintro ⟨⟨y, v⟩, hv, h⟩
    change (y, A y v) = (x, w) at h
    cases h
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(x, v), hv, rfl⟩

/-- Every fiber of the affine image graph is convex. -/
theorem convex_controlIntervalImageGraph_fiber (A : X → ℝ →ᵃ[ℝ] E) (x : X) :
    Convex ℝ {w | (x, w) ∈ controlIntervalImageGraph S A} := by
  rw [controlIntervalImageGraph_fiber]
  exact Convex.affine_image (A x) (convex_controlInterval x)

variable [TopologicalSpace X] [TopologicalSpace E]

/-- Joint continuity on the filled graph suffices for compactness of the affine image graph. -/
theorem isCompact_controlIntervalImageGraph [T2Space X] (hS : IsCompact S)
    {A : X → ℝ →ᵃ[ℝ] E}
    (hA : ContinuousOn (fun p : X × ℝ ↦ A p.1 p.2) (controlIntervalGraph S)) :
    IsCompact (controlIntervalImageGraph S A) :=
  (isCompact_controlIntervalGraph hS).image_of_continuousOn
    (continuous_fst.continuousOn.prodMk hA)

/-- The affine image graph is closed when the target is Hausdorff. -/
theorem isClosed_controlIntervalImageGraph [T2Space X] [T2Space E] (hS : IsCompact S)
    {A : X → ℝ →ᵃ[ℝ] E}
    (hA : ContinuousOn (fun p : X × ℝ ↦ A p.1 p.2) (controlIntervalGraph S)) :
    IsClosed (controlIntervalImageGraph S A) :=
  (isCompact_controlIntervalImageGraph hS hA).isClosed

end AffineImage

end NLW
