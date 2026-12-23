module

public import NLW.Angular.Cells
public import NLW.Angular.Nets
public import NLW.Cauchy.Sphere
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! # Outer Voronoi cells and inner packet centers on the unit sphere -/

public section

open Metric Set

namespace NLW

/-- Two scales of separated centers on the sphere, with each packet ball
contained in the cell of its outer center. -/
structure AngularPacketGeometry (D r : ℝ) {n : ℕ} (p : Fin n → UnitSphere)
    (S : Fin n → Finset UnitSphere) : Prop where
  outer_separated : Pairwise fun i j => 20 * D ≤ dist (p i) (p j)
  outer_cover : (⋃ i, ball (p i) (20 * D)) = univ
  inner_subset : ∀ i, (S i : Set UnitSphere) ⊆ ball (p i) D
  center_mem : ∀ i, p i ∈ S i
  inner_separated : ∀ i, (S i : Set UnitSphere).Pairwise fun q q' => r ≤ dist q q'
  inner_cover : ∀ i, ball (p i) D ⊆ ⋃ q ∈ S i, ball q r
  packet_subset_cell : ∀ i, ∀ q ∈ S i, ball q r ⊆ angularCell p i
  packets_separated : ∀ {i j}, i ≠ j → ∀ q ∈ S i, ∀ q' ∈ S j, r ≤ dist q q'
  cell_subset_ball : ∀ i, angularCell p i ⊆ ball (p i) (20 * D)

/-- For positive packet radius at most the inner radius, the sphere admits the outer and inner nets
and Voronoi containments of Section 3.3. -/
theorem exists_angular_packet_geometry {D r : ℝ} (hr : 0 < r) (hrD : r ≤ D) :
    ∃ n : ℕ, 0 < n ∧ ∃ (p : Fin n → UnitSphere) (S : Fin n → Finset UnitSphere),
      AngularPacketGeometry D r p S := by
  classical
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hD := hr.trans_le hrD
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space)) (r := 1)).mpr zero_le_one
  let ω : UnitSphere := ⟨x, hx⟩
  obtain ⟨T, _, hω, hTsep, hTcover⟩ := exists_finset_separated_net_of_isCompact
    isCompact_univ (mem_univ ω) (mul_pos (by norm_num : (0 : ℝ) < 20) hD)
  let p (i : Fin T.card) : UnitSphere := (T.equivFin.symm i).val
  have hpinj : Function.Injective p := fun _ _ h =>
    T.equivFin.symm.injective (Subtype.ext h)
  have hsep : Pairwise fun i j => 20 * D ≤ dist (p i) (p j) := by
    intro i j hij
    exact hTsep (T.equivFin.symm i).property (T.equivFin.symm j).property
      (fun h => hij (hpinj h))
  have hcover : (⋃ i, ball (p i) (20 * D)) = univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨z, hz, hq⟩ := mem_iUnion₂.mp (hTcover (mem_univ q))
    refine mem_iUnion.mpr ⟨T.equivFin ⟨z, hz⟩, ?_⟩
    simpa only [p, Equiv.symm_apply_apply] using hq
  have hlocal (i : Fin T.card) :
      ∃ S : Finset UnitSphere, (S : Set UnitSphere) ⊆ ball (p i) D ∧ p i ∈ S ∧
        (S : Set UnitSphere).Pairwise (fun q q' => r ≤ dist q q') ∧
        ball (p i) D ⊆ ⋃ q ∈ S, ball q r :=
    exists_finset_separated_net_of_totallyBounded
      (isCompact_univ.totallyBounded.subset (subset_univ _)) (mem_ball_self hD) hr
  choose S hsub hmem hinnersep hinnercover using hlocal
  refine ⟨T.card, Finset.card_pos.mpr ⟨ω, hω⟩, p, S, ?_⟩
  refine ⟨hsep, hcover, hsub, hmem, hinnersep, hinnercover, ?_, ?_,
    angularCell_subset_ball hcover⟩
  · intro i q hq y hy
    apply ball_subset_angularCell hsep i
    apply mem_ball.mpr
    have hdist := dist_triangle y q (p i)
    linarith only [hdist, mem_ball.mp hy, mem_ball.mp (hsub i hq), hrD, hD]
  · intro i j hij q hq q' hq'
    have houter := hsep hij
    have hi := mem_ball.mp (hsub i hq)
    have hj := mem_ball.mp (hsub j hq')
    have htriangle : dist (p i) (p j) ≤ dist q (p i) + (dist q q' + dist q' (p j)) := by
      rw [dist_comm q (p i)]
      exact (dist_triangle (p i) q (p j)).trans
        (add_le_add le_rfl (dist_triangle q q' (p j)))
    linarith only [houter, hi, hj, htriangle, hrD, hD]

end NLW
