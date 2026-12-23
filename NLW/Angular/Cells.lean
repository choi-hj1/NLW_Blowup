module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith

/-!
# Finite Voronoi cells

An ordered family of centers partitions the ambient space by assigning each point to the least index
among its nearest centers. The ball inclusions give the inner and outer radii used in Section 3.3.
-/

public section

namespace NLW

variable {X ι : Type*} [MetricSpace X] [LinearOrder ι]

/-- The Voronoi cell of `p i`, with distance ties assigned to the smaller index. -/
@[expose] def angularCell (p : ι → X) (i : ι) : Set X :=
  {x | (∀ j, dist x (p i) ≤ dist x (p j)) ∧
       (∀ j < i, dist x (p i) < dist x (p j))}

/-- Membership means being nearest and strictly closer than every lower-index center. -/
theorem mem_angularCell {p : ι → X} {i : ι} {x : X} :
    x ∈ angularCell p i ↔
      (∀ j, dist x (p i) ≤ dist x (p j)) ∧ (∀ j < i, dist x (p i) < dist x (p j)) :=
  Iff.rfl

/-- Every cell of a finite family is measurable in the Borel σ-algebra. -/
theorem measurableSet_angularCell [Fintype ι] [MeasurableSpace X] [BorelSpace X]
    (p : ι → X) (i : ι) : MeasurableSet (angularCell p i) := by
  have hdist (j : ι) : Continuous (fun x : X => dist x (p j)) :=
    continuous_id.dist continuous_const
  have hcell : angularCell p i =
      (⋂ j : ι, {x | dist x (p i) ≤ dist x (p j)}) ∩
      (⋂ j : {j : ι // j < i}, {x | dist x (p i) < dist x (p j)}) := by
    ext x
    simp only [mem_angularCell, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall]
  rw [hcell]
  exact (MeasurableSet.iInter fun j => (isClosed_le (hdist i) (hdist j)).measurableSet).inter
    (MeasurableSet.iInter fun j => (isOpen_lt (hdist i) (hdist j)).measurableSet)

/-- Different indices have disjoint cells, even if their centers coincide. -/
theorem pairwise_disjoint_angularCell (p : ι → X) :
    Pairwise (fun i j => Disjoint (angularCell p i) (angularCell p j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact ((mem_angularCell.mp hj).2 i h).not_ge ((mem_angularCell.mp hi).1 j)
  · exact ((mem_angularCell.mp hi).2 j h).not_ge ((mem_angularCell.mp hj).1 i)

/-- The least index among the nearest centers yields a cell containing the point. -/
theorem exists_mem_angularCell [Fintype ι] [Nonempty ι] (p : ι → X) (x : X) :
    ∃ i, x ∈ angularCell p i := by
  obtain ⟨k, hk⟩ := Finite.exists_min (fun j => dist x (p j))
  let nearest : Set ι := {i | ∀ j, dist x (p i) ≤ dist x (p j)}
  let : Nonempty ↥nearest := ⟨⟨k, hk⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun j : nearest => j.val)
  refine ⟨i.val, mem_angularCell.mpr ⟨i.property, fun j hji => ?_⟩⟩
  have hnearest : ∀ l, dist x (p i.val) ≤ dist x (p l) := i.property
  apply lt_of_le_of_ne (hnearest j)
  intro heq
  have hj : j ∈ nearest := fun l => heq ▸ hnearest l
  exact hji.not_ge (hi ⟨j, hj⟩)

/-- The Voronoi cells of a nonempty finite family cover the whole space. -/
theorem iUnion_angularCell [Fintype ι] [Nonempty ι] (p : ι → X) :
    (⋃ i, angularCell p i) = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (exists_mem_angularCell p x)

/-- A `20 * D` separation puts the open `10 * D`-ball inside its center's cell. -/
theorem ball_subset_angularCell {p : ι → X} {D : ℝ}
    (hsep : Pairwise (fun i j => 20 * D ≤ dist (p i) (p j))) (i : ι) :
    Metric.ball (p i) (10 * D) ⊆ angularCell p i := by
  intro x hx
  have hxlt := Metric.mem_ball.mp hx
  have hcloser (j : ι) (hij : i ≠ j) : dist x (p i) < dist x (p j) := by
    have hbound := (hsep hij).trans (dist_triangle_left (p i) (p j) x)
    linarith only [hxlt, hbound]
  refine mem_angularCell.mpr ⟨fun j => ?_, fun j hji => hcloser j (ne_of_gt hji)⟩
  by_cases hij : i = j
  · subst j
    exact le_rfl
  · exact (hcloser j hij).le

/-- If the open `20 * D`-balls cover the space, each cell lies in its own ball. -/
theorem angularCell_subset_ball {p : ι → X} {D : ℝ}
    (hcover : (⋃ j, Metric.ball (p j) (20 * D)) = Set.univ) (i : ι) :
    angularCell p i ⊆ Metric.ball (p i) (20 * D) := by
  intro x hx
  have hxcover : x ∈ ⋃ j, Metric.ball (p j) (20 * D) := hcover.symm ▸ Set.mem_univ x
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxcover
  exact Metric.mem_ball.mpr (((mem_angularCell.mp hx).1 j).trans_lt (Metric.mem_ball.mp hj))

end NLW
