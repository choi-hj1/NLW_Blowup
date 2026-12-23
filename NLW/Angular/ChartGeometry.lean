module

public import NLW.Angular.ChordAngle
public import NLW.Angular.Packets
public import NLW.Angular.PhysicalSphere

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Geodesic-radius bounds for the angular charts -/

public section

open Set

namespace NLW

/-- The open ball defined by arc length on the unit sphere. -/
@[expose] def sphericalArcBall (q : UnitSphere) (r : ℝ) : Set UnitSphere :=
  {x | sphericalArc x q < r}

/-- The arc differs from the chord by a factor of at most `21 / 20`
for chord lengths up to one fifth. -/
theorem sphericalArc_le_twentyOne_twentieth_mul_dist {u v : UnitSphere}
    (h : dist u v ≤ 1 / 5) : sphericalArc u v ≤ (21 / 20) * dist u v := by
  have hπ : (Real.pi / 2) ^ 3 ≤ (2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_le_four]) 3
  have hd : 0 ≤ dist u v := dist_nonneg
  have hd₂ : dist u v ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hd h 2
  have hc := (sphericalArc_sub_dist_le_cubic u v).2
  have hErr : sphericalArc u v - dist u v ≤ dist u v / 20 := by
    calc
      _ ≤ ((Real.pi / 2) ^ 3 / 24) * dist u v ^ 3 := hc
      _ ≤ ((2 : ℝ) ^ 3 / 24) * dist u v ^ 3 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hπ (by norm_num)) (pow_nonneg hd _)
      _ = (((2 : ℝ) ^ 3 / 24) * dist u v ^ 2) * dist u v := by ring
      _ ≤ _ := by
        rw [show dist u v / 20 = (1 / 20) * dist u v by ring]
        apply mul_le_mul_of_nonneg_right _ hd
        norm_num at hd₂ ⊢
        linarith only [hd₂]
  linarith only [hErr]

/-- A short chord bound implies the corresponding arc bound. -/
theorem ball_subset_sphericalArcBall {q : UnitSphere} {r : ℝ} (hr : r ≤ 1 / 5) :
    Metric.ball q r ⊆ sphericalArcBall q ((21 / 20) * r) := by
  intro x hx
  have hdist := Metric.mem_ball.mp hx
  exact (sphericalArc_le_twentyOne_twentieth_mul_dist (hdist.le.trans hr)).trans_lt
    (mul_lt_mul_of_pos_left hdist (by norm_num))

/-- An arc ball lies inside the chord ball of the same radius. -/
theorem sphericalArcBall_subset_ball (q : UnitSphere) (r : ℝ) :
    sphericalArcBall q r ⊆ Metric.ball q r := fun x hx =>
  Metric.mem_ball.mpr ((dist_le_sphericalArc x q).trans_lt hx)

/-- On either sphere, ties and nearest-center assignments are unchanged when
the angle replaces the chord in the distance comparisons. -/
theorem mem_angularCell_iff_sphericalArc {ι : Type*} [LinearOrder ι]
    {p : ι → UnitSphere} {i : ι} {x : UnitSphere} :
    x ∈ angularCell p i ↔
      (∀ j, sphericalArc x (p i) ≤ sphericalArc x (p j)) ∧
        (∀ j < i, sphericalArc x (p i) < sphericalArc x (p j)) := by
  simp only [mem_angularCell, sphericalArc_le_iff_dist_le, sphericalArc_lt_iff_dist_lt]

/-- The outer arc balls of radius `21D` cover the sphere. -/
theorem angular_arc_outer_cover {D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere}
    {S : Fin n → Finset UnitSphere} (hgeom : AngularPacketGeometry D r p S) (hD : D ≤ 1 / 100) :
    (⋃ i, sphericalArcBall (p i) (21 * D)) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ ⋃ i, Metric.ball (p i) (20 * D) := hgeom.outer_cover.symm ▸ mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hsmall : 20 * D ≤ 1 / 5 := by linarith only [hD]
  have hArc : sphericalArc x (p i) < (21 / 20) * (20 * D) :=
    ball_subset_sphericalArcBall hsmall hi
  exact mem_iUnion.mpr ⟨i, show sphericalArc x (p i) < 21 * D by linarith only [hArc]⟩

/-- Each packet center is in the arc ball of radius `11D / 10` about its outer center. -/
theorem angular_arc_inner_subset {D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere}
    {S : Fin n → Finset UnitSphere} (hgeom : AngularPacketGeometry D r p S)
    (hD₀ : 0 ≤ D) (hD : D ≤ 1 / 100) (i : Fin n) :
    (S i : Set UnitSphere) ⊆ sphericalArcBall (p i) ((11 / 10) * D) := by
  intro q hq
  have hsmall : D ≤ 1 / 5 := hD.trans (by norm_num)
  have hArc : sphericalArc q (p i) < (21 / 20) * D :=
    ball_subset_sphericalArcBall hsmall (hgeom.inner_subset i hq)
  exact hArc.trans_le (mul_le_mul_of_nonneg_right (by norm_num) hD₀)

/-- The outer charts of arc radius `6D` are pairwise disjoint. -/
theorem angular_arc_charts_disjoint {D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere}
    {S : Fin n → Finset UnitSphere} (hgeom : AngularPacketGeometry D r p S) (hD : 0 ≤ D) :
    Pairwise fun i j =>
      Disjoint (sphericalArcBall (p i) (6 * D)) (sphericalArcBall (p j) (6 * D)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hix hjx => ?_
  have hi := Metric.mem_ball.mp (sphericalArcBall_subset_ball _ _ hix)
  have hj := Metric.mem_ball.mp (sphericalArcBall_subset_ball _ _ hjx)
  have hsep := hgeom.outer_separated hij
  have htri := dist_triangle_left (p i) (p j) x
  linarith only [hi, hj, hsep, htri, hD]

/-- The inner arc ball of radius `D` is covered by packet arc balls of radius
`11r / 10`. -/
theorem angular_arc_inner_cover {D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere}
    {S : Fin n → Finset UnitSphere} (hgeom : AngularPacketGeometry D r p S)
    (hr : 0 < r) (hrD : r ≤ D) (hD : D ≤ 1 / 100) (i : Fin n) :
    sphericalArcBall (p i) D ⊆ ⋃ q ∈ S i, sphericalArcBall q ((11 / 10) * r) := by
  intro x hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hgeom.inner_cover i (sphericalArcBall_subset_ball _ _ hx))
  have hsmall : r ≤ 1 / 5 := (hrD.trans hD).trans (by norm_num)
  have hax : sphericalArc x q < (21 / 20) * r := ball_subset_sphericalArcBall hsmall hxq
  exact mem_iUnion₂.mpr ⟨q, hq, hax.trans_le (mul_le_mul_of_nonneg_right (by norm_num) hr.le)⟩

/-- The packet vanishes beyond arc radius `11r / 100` on the unit sphere. -/
theorem LocalPacketCutoffs.vanish_outer_arc {r : ℝ} {q : UnitSphere} {lam χ η : Space → ℝ}
    (hcut : LocalPacketCutoffs r q lam χ η) (hr : 0 < r) (hrSmall : r ≤ 1 / 100)
    (x : UnitSphere) (hx : (11 / 100) * r ≤ sphericalArc x q) :
    lam (x : Space) = 0 ∧ χ (x : Space) = 0 ∧ η (x : Space) = 0 := by
  apply hcut.vanish_outer
  change r / 10 ≤ dist x q
  apply le_of_not_gt
  intro h
  have hsmall : r / 10 ≤ 1 / 5 := by linarith only [hrSmall]
  have hArc : sphericalArc x q < (21 / 20) * (r / 10) :=
    ball_subset_sphericalArcBall hsmall (Metric.mem_ball.mpr h)
  linarith only [hArc, hx, hr]

/-- Arc length on the physical sphere, in units of the ambient distance. -/
@[expose] noncomputable def physicalSphericalArc {J : ℝ} (hJ : 0 < J)
    (x y : PhysicalSphere J) : ℝ :=
  J * sphericalArc ((sphereDilation hJ).symm x) ((sphereDilation hJ).symm y)

/-- Physical arc radius `J * r` corresponds exactly to unit arc radius `r`. -/
theorem physicalSphericalArc_lt_mul_iff {J : ℝ} (hJ : 0 < J) (u v : UnitSphere) (r : ℝ) :
    physicalSphericalArc hJ (sphereDilation hJ u) (sphereDilation hJ v) < J * r ↔
      sphericalArc u v < r := by
  simp only [physicalSphericalArc, Equiv.symm_apply_apply, mul_lt_mul_iff_of_pos_left hJ]

/-- The Voronoi predicates on the physical sphere agree with the unit-sphere
predicates written in arc lengths. -/
theorem mem_physical_angularCell_iff_sphericalArc {ι : Type*} [LinearOrder ι] {J : ℝ}
    (hJ : 0 < J) {p : ι → UnitSphere} {i : ι} {x : UnitSphere} :
    sphereDilation hJ x ∈ angularCell (fun j => sphereDilation hJ (p j)) i ↔
      (∀ j, sphericalArc x (p i) ≤ sphericalArc x (p j)) ∧
        (∀ j < i, sphericalArc x (p i) < sphericalArc x (p j)) := by
  simp only [mem_angularCell, dist_sphereDilation, mul_le_mul_iff_of_pos_left hJ,
    mul_lt_mul_iff_of_pos_left hJ, sphericalArc_le_iff_dist_le, sphericalArc_lt_iff_dist_lt]

/-- The physical outer covering radius is `21 * dOuter` when the normalized
outer radius `dOuter / J` is at most one hundredth. -/
theorem angular_physical_arc_outer_cover {J dOuter r : ℝ} {n : ℕ} {p : Fin n → UnitSphere}
    {S : Fin n → Finset UnitSphere} (hJ : 0 < J)
    (hgeom : AngularPacketGeometry (dOuter / J) r p S) (hD : dOuter / J ≤ 1 / 100)
    (x : PhysicalSphere J) :
    ∃ i, physicalSphericalArc hJ x (sphereDilation hJ (p i)) < 21 * dOuter := by
  obtain ⟨u, rfl⟩ := (sphereDilation hJ).surjective x
  have hu : u ∈ ⋃ i, sphericalArcBall (p i) (21 * (dOuter / J)) :=
    (angular_arc_outer_cover hgeom hD).symm ▸ mem_univ u
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu
  refine ⟨i, ?_⟩
  rw [show 21 * dOuter = J * (21 * (dOuter / J)) by
    rw [mul_left_comm, mul_div_cancel₀ _ hJ.ne']]
  exact (physicalSphericalArc_lt_mul_iff hJ u (p i) _).mpr hi

end NLW
