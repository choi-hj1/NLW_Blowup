module

public import NLW.Angular.FrameChart
public import NLW.Angular.Packets
public import NLW.Angular.PhysicalSphere

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Separation of projection charts and enclosure of physical packet envelopes -/

public section

open Metric Set
open scoped InnerProductSpace

namespace NLW

/-- The Euclidean radius of a planar coordinate pair. -/
noncomputable abbrev frameChartPlanarNorm (y : ℝ × ℝ) : ℝ :=
  ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖

/-- The chord from the center has planar and vertical squared components. -/
theorem norm_frameChart_sub_center_sq (p : UnitSphere) (J : ℝ) (y : ℝ × ℝ) :
    ‖frameChart p J y - J • (p : Space)‖ ^ 2 =
      frameChartPlanarNorm y ^ 2 + (projectionChartHeight J !₂[y.1, y.2] - J) ^ 2 := by
  rw [← (sphereFrame p).norm_map (frameChart p J y - J • (p : Space)),
    map_sub, frameChart, LinearIsometryEquiv.apply_symm_apply, map_smul,
    sphereFrame_apply_center, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    frameChart_pair_norm_sq]
  change (y.1 - J * 0) ^ 2 + (y.2 - J * 0) ^ 2 +
    (projectionChartHeight J !₂[y.1, y.2] - J * 1) ^ 2 = _
  rw [mul_zero, sub_zero, sub_zero, mul_one]

/-- The projected radius is a lower bound on the physical chord. -/
theorem frameChart_planarNorm_le_chord (p : UnitSphere) (J : ℝ) (y : ℝ × ℝ) :
    frameChartPlanarNorm y ≤ ‖frameChart p J y - J • (p : Space)‖ := by
  apply le_of_not_gt
  intro h
  have hs := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  linarith only [hs, norm_frameChart_sub_center_sq p J y,
    sq_nonneg (projectionChartHeight J !₂[y.1, y.2] - J)]

/-- On the closed projection disk the squared chord is at most twice the
squared projected radius. -/
theorem norm_frameChart_sub_center_sq_le (p : UnitSphere) {J : ℝ} {y : ℝ × ℝ}
    (hy : frameChartPlanarNorm y ≤ J) :
    ‖frameChart p J y - J • (p : Space)‖ ^ 2 ≤ 2 * frameChartPlanarNorm y ^ 2 := by
  have hJ : 0 ≤ J := (norm_nonneg _).trans hy
  have hh : 0 ≤ projectionChartHeight J !₂[y.1, y.2] := Real.sqrt_nonneg _
  have hs := projection_chart_sphere_identity hy
  have hhJ : projectionChartHeight J !₂[y.1, y.2] ≤ J := by
    apply le_of_not_gt
    intro h
    linarith only [hs, pow_lt_pow_left₀ h hJ two_ne_zero, sq_nonneg (frameChartPlanarNorm y)]
  rw [norm_frameChart_sub_center_sq]
  nlinarith only [hs, mul_nonneg hh (sub_nonneg.mpr hhJ)]

/-- On the closed projection disk the physical chord is at most
`sqrt 2` times the projected radius. -/
theorem norm_frameChart_sub_center_le (p : UnitSphere) {J : ℝ} {y : ℝ × ℝ}
    (hy : frameChartPlanarNorm y ≤ J) :
    ‖frameChart p J y - J • (p : Space)‖ ≤ Real.sqrt 2 * frameChartPlanarNorm y := by
  apply le_of_not_gt
  intro h
  have hs := pow_lt_pow_left₀ h (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
  exact hs.not_ge (norm_frameChart_sub_center_sq_le p hy)

/-- A closed projection disk of radius `4D` lifts into the open chord ball
of radius `6D`. -/
theorem norm_frameChart_sub_center_lt_six_mul (p : UnitSphere) {J D : ℝ}
    (hD : 0 < D) (hDJ : 4 * D ≤ J) {y : ℝ × ℝ} (hy : frameChartPlanarNorm y ≤ 4 * D) :
    ‖frameChart p J y - J • (p : Space)‖ < 6 * D := by
  have hs := norm_frameChart_sub_center_sq_le p (hy.trans hDJ)
  have hr := pow_le_pow_left₀ (norm_nonneg _) hy 2
  apply lt_of_not_ge
  intro h
  nlinarith only [hs, hr, pow_le_pow_left₀ (by positivity : 0 ≤ 6 * D) h 2,
    sq_pos_of_pos hD]

/-- On the physical sphere, a chord shorter than the sphere radius lies
in the facing hemisphere. -/
theorem mem_frameChartHemisphere_of_dist_lt {J : ℝ} (hJ : 0 < J)
    (p : UnitSphere) (x : PhysicalSphere J)
    (hx : dist x (sphereDilation hJ p) < J) :
    (x : Space) ∈ frameChartHemisphere p J := by
  have hxnorm := mem_sphere_zero_iff_norm.mp x.property
  have hcnorm := mem_sphere_zero_iff_norm.mp (sphereDilation hJ p).property
  change dist (x : Space) (J • (p : Space)) < J at hx
  rw [dist_eq_norm] at hx
  have hs := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
  rw [norm_sub_sq_real, hxnorm] at hs
  change ‖J • (p : Space)‖ = J at hcnorm
  rw [hcnorm, real_inner_smul_right] at hs
  refine mem_frameChartHemisphere_iff.mpr ⟨hxnorm, ?_⟩
  by_contra! h
  nlinarith only [hs, mul_nonpos_of_nonneg_of_nonpos hJ.le h, sq_nonneg J]

/-- A closed planar disk on the facing hemisphere, regarded as a subset of
the physical sphere. -/
@[expose] def frameChartSupport (p : UnitSphere) (J R : ℝ) : Set (PhysicalSphere J) :=
  {x | (x : Space) ∈ frameChartHemisphere p J ∧ frameChartPlanarNorm (frameProjection p x) ≤ R}

/-- The chart support is precisely the lift of the closed planar disk when
that disk is strictly inside the chart domain. -/
theorem mem_frameChartSupport_iff {p : UnitSphere} {J R : ℝ} (hRJ : R < J)
    {x : PhysicalSphere J} :
    x ∈ frameChartSupport p J R ↔
      ∃ y : ℝ × ℝ, frameChartPlanarNorm y ≤ R ∧ frameChart p J y = (x : Space) := by
  constructor
  · intro hx
    exact ⟨frameProjection p x, hx.2, frameChart_frameProjection hx.1⟩
  · rintro ⟨y, hy, heq⟩
    change (x : Space) ∈ frameChartHemisphere p J ∧ frameChartPlanarNorm (frameProjection p x) ≤ R
    rw [← heq, frameProjection_frameChart]
    exact ⟨frameChart_mem_hemisphere p (hy.trans_lt hRJ), hy⟩

/-- Dilation carries the prescribed outer separation to physical separation
at distance at least `20D`. -/
theorem AngularPacketGeometry.physical_outer_separated {J D d : ℝ} (hJ : 0 < J)
    {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) {i j : Fin n} (hij : i ≠ j) :
    20 * D ≤ dist (sphereDilation hJ (p i)) (sphereDilation hJ (p j)) := by
  rw [dist_sphereDilation]
  calc
    20 * D = J * (20 * (D / J)) := by rw [← mul_assoc, mul_comm J 20, mul_assoc,
      mul_div_cancel₀ _ hJ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hgeom.outer_separated hij) hJ.le

/-- The physical packet center is strictly within distance `D` of its chart center. -/
theorem AngularPacketGeometry.dist_physical_packet_center_lt {J D d : ℝ} (hJ : 0 < J)
    {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) {i : Fin n} {q : UnitSphere}
    (hq : q ∈ S i) :
    dist (sphereDilation hJ q) (sphereDilation hJ (p i)) < D := by
  rw [dist_sphereDilation]
  have hs : dist q (p i) < D / J := hgeom.inner_subset i hq
  calc
    J * dist q (p i) < J * (D / J) := mul_lt_mul_of_pos_left hs hJ
    _ = D := mul_div_cancel₀ _ hJ.ne'

/-- Every supported chart point lies within chord distance `6D` of its center. -/
theorem frameChartSupport_subset_ball {J D : ℝ} (hJ : 0 < J) (hD : 0 < D)
    (hDJ : 4 * D ≤ J) (p : UnitSphere) :
    frameChartSupport p J (4 * D) ⊆ ball (sphereDilation hJ p) (6 * D) := by
  intro x hx
  have heq := frameChart_frameProjection hx.1
  change ‖(x : Space) - J • (p : Space)‖ < 6 * D
  rw [← heq]
  exact norm_frameChart_sub_center_lt_six_mul p hD hDJ hx.2

/-- The closed `4D` projection supports of distinct outer charts are separated
by a physical chord gap strictly greater than `8D`. -/
theorem AngularPacketGeometry.dist_frameChartSupport_gt {J D d : ℝ} (hJ : 0 < J)
    (hD : 0 < D) (hDJ : 4 * D ≤ J) {n : ℕ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) {i j : Fin n} (hij : i ≠ j)
    {x z : PhysicalSphere J} (hx : x ∈ frameChartSupport (p i) J (4 * D))
    (hz : z ∈ frameChartSupport (p j) J (4 * D)) :
    8 * D < dist x z := by
  have hi := mem_ball.mp (frameChartSupport_subset_ball hJ hD hDJ (p i) hx)
  have hj := mem_ball.mp (frameChartSupport_subset_ball hJ hD hDJ (p j) hz)
  rw [dist_comm] at hi
  linarith only [hi, hj, hgeom.physical_outer_separated hJ hij,
    dist_triangle4 (sphereDilation hJ (p i)) x z (sphereDilation hJ (p j))]

/-- The chord gap also holds directly between the lifts of any two planar
pairs of radius at most `4D`, including at the endpoint `4D = J`. -/
theorem AngularPacketGeometry.dist_frameChart_gt {J D d : ℝ} (hJ : 0 < J)
    (hD : 0 < D) (hDJ : 4 * D ≤ J) {n : ℕ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) {i j : Fin n} (hij : i ≠ j)
    {y w : ℝ × ℝ} (hy : frameChartPlanarNorm y ≤ 4 * D) (hw : frameChartPlanarNorm w ≤ 4 * D) :
    8 * D < dist (frameChart (p i) J y) (frameChart (p j) J w) := by
  have hi := norm_frameChart_sub_center_lt_six_mul (p i) hD hDJ hy
  have hj := norm_frameChart_sub_center_lt_six_mul (p j) hD hDJ hw
  have hsep := hgeom.physical_outer_separated hJ hij
  change 20 * D ≤ dist (J • (p i : Space)) (J • (p j : Space)) at hsep
  rw [← dist_eq_norm, dist_comm] at hi
  rw [← dist_eq_norm] at hj
  linarith only [hi, hj, hsep,
    dist_triangle4 (J • (p i : Space)) (frameChart (p i) J y)
      (frameChart (p j) J w) (J • (p j : Space))]

/-- The closed `4D` projection supports are pairwise disjoint. -/
theorem AngularPacketGeometry.pairwise_disjoint_frameChartSupport {J D d : ℝ}
    (hJ : 0 < J) (hD : 0 < D) (hDJ : 4 * D ≤ J) {n : ℕ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) :
    Pairwise fun i j => Disjoint (frameChartSupport (p i) J (4 * D))
      (frameChartSupport (p j) J (4 * D)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hx hz => ?_
  have h := hgeom.dist_frameChartSupport_gt hJ hD hDJ hij hx hz
  rw [dist_self] at h
  linarith only [h, hD]

/-- The entire closed envelope ball has chord radius strictly below `11D/10`
relative to its outer center. -/
theorem AngularPacketGeometry.closedBall_envelope_subset {J D d : ℝ} (hJ : 0 < J)
    (hdD : d ≤ D) {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) {i : Fin n} {q : UnitSphere}
    (hq : q ∈ S i) :
    closedBall (sphereDilation hJ q) (d / 10) ⊆
      ball (sphereDilation hJ (p i)) (11 * D / 10) := by
  intro x hx
  apply mem_ball.mpr
  linarith only [mem_closedBall.mp hx, hgeom.dist_physical_packet_center_lt hJ hq, hdD,
    dist_triangle x (sphereDilation hJ q) (sphereDilation hJ (p i))]

/-- The open `2D` ball around a packet center is in the inner `3D` chart.
Throughout that neighborhood the projected radius is strictly below `3D`,
lifting the projection gives the original point, and every other closed
`4D` chart support is at chord distance strictly greater than `11D`. -/
theorem AngularPacketGeometry.frameChart_packet_neighborhood {J D d : ℝ} (hJ : 0 < J)
    (hD : 0 < D) (hDJ : 4 * D ≤ J) {n : ℕ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) (d / J) p S) {i : Fin n} {q : UnitSphere}
    (hq : q ∈ S i) {x : PhysicalSphere J}
    (hx : x ∈ ball (sphereDilation hJ q) (2 * D)) :
    dist x (sphereDilation hJ (p i)) < 3 * D ∧
      frameChartPlanarNorm (frameProjection (p i) x) < 3 * D ∧
      frameChart (p i) J (frameProjection (p i) x) = (x : Space) ∧
      ∀ {j : Fin n}, i ≠ j → ∀ z ∈ frameChartSupport (p j) J (4 * D), 11 * D < dist x z := by
  have hi : dist x (sphereDilation hJ (p i)) < 3 * D := by
    linarith only [mem_ball.mp hx, hgeom.dist_physical_packet_center_lt hJ hq,
      dist_triangle x (sphereDilation hJ q) (sphereDilation hJ (p i))]
  have hhem := mem_frameChartHemisphere_of_dist_lt hJ (p i) x
    (hi.trans_le (by linarith only [hDJ, hD]))
  have heq := frameChart_frameProjection hhem
  refine ⟨hi, ?_, heq, ?_⟩
  · apply (frameChart_planarNorm_le_chord (p i) J (frameProjection (p i) x)).trans_lt
    rw [heq]
    exact hi
  · intro j hij z hz
    have hj := mem_ball.mp (frameChartSupport_subset_ball hJ hD hDJ (p j) hz)
    rw [dist_comm] at hi
    linarith only [hi, hj, hgeom.physical_outer_separated hJ hij,
      dist_triangle4 (sphereDilation hJ (p i)) x z (sphereDilation hJ (p j))]

/-- Every closed envelope ball is contained in the open packet neighborhood
where the inner-chart inverse and strict separation hold. -/
theorem closedBall_envelope_subset_packet_neighborhood {J D d : ℝ} (hJ : 0 < J)
    (hD : 0 < D) (hdD : d ≤ D) (q : UnitSphere) :
    closedBall (sphereDilation hJ q) (d / 10) ⊆ ball (sphereDilation hJ q) (2 * D) := by
  apply closedBall_subset_ball
  linarith only [hD, hdD]

/-- An unrestricted projection also sends the opposite physical center to
the origin of the same chart plane. -/
theorem frameProjection_neg_center (p : UnitSphere) (J : ℝ) :
    frameProjection p (-(J • (p : Space))) = 0 := by
  rw [frameProjection, map_neg, map_smul, sphereFrame_apply_center]
  change (-(J * 0), -(J * 0)) = (0, 0)
  rw [mul_zero, neg_zero]

/-- An actual packet geometry with two antipodal centers has overlapping
projection-only disks. The north center is projected to the origin of both
planes, even though the facing-hemisphere supports are disjoint. -/
theorem exists_angularPacketGeometry_projection_overlap :
    ∃ (p : Fin 2 → UnitSphere) (S : Fin 2 → Finset UnitSphere),
      AngularPacketGeometry (3 / 40) (3 / 40) p S ∧
        ∃ x : PhysicalSphere 1, frameProjection (p 0) x = 0 ∧ frameProjection (p 1) x = 0 := by
  classical
  have hnorm : ‖sphereNorthPole‖ = 1 := by
    have hs : ‖sphereNorthPole‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1 ^ 2
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs
  let north : UnitSphere := ⟨sphereNorthPole, mem_sphere_zero_iff_norm.mpr hnorm⟩
  let south : UnitSphere := ⟨-sphereNorthPole, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_neg, hnorm])⟩
  let p : Fin 2 → UnitSphere := ![north, south]
  let S : Fin 2 → Finset UnitSphere := fun i => {p i}
  have hns : dist north south = 2 := by
    change dist sphereNorthPole (-sphereNorthPole) = 2
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ sphereNorthPole,
      norm_smul, hnorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_one]
  have hsep : Pairwise fun i j => 20 * (3 / 40 : ℝ) ≤ dist (p i) (p j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change 20 * (3 / 40 : ℝ) ≤ dist north south
      rw [hns]
      norm_num
    · change 20 * (3 / 40 : ℝ) ≤ dist south north
      rw [dist_comm, hns]
      norm_num
    · exact (hij rfl).elim
  have hcover : (⋃ i, ball (p i) (20 * (3 / 40 : ℝ))) = univ := by
    apply Set.eq_univ_of_forall
    intro q
    have hs : dist q north ^ 2 + dist q south ^ 2 = 4 := by
      change dist (q : Space) sphereNorthPole ^ 2 + dist (q : Space) (-sphereNorthPole) ^ 2 = 4
      rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
        inner_neg_right, norm_neg, hnorm, mem_sphere_zero_iff_norm.mp q.property]
      linarith
    by_cases hn : dist q north < 20 * (3 / 40 : ℝ)
    · exact mem_iUnion.mpr ⟨0, mem_ball.mpr hn⟩
    · refine mem_iUnion.mpr ⟨1, mem_ball.mpr ?_⟩
      change dist q south < 20 * (3 / 40 : ℝ)
      apply lt_of_not_ge
      intro hsouth
      have hb : 0 ≤ 20 * (3 / 40 : ℝ) := by norm_num
      nlinarith only [hs, pow_le_pow_left₀ hb (le_of_not_gt hn) 2,
        pow_le_pow_left₀ hb hsouth 2]
  refine ⟨p, S, ⟨hsep, hcover, ?_, ?_, ?_, ?_, ?_, ?_,
    angularCell_subset_ball hcover⟩, sphereDilation one_pos north, ?_, ?_⟩
  · intro i q hq
    have heq : q = p i := Finset.mem_singleton.mp hq
    rw [heq]
    exact mem_ball_self (by norm_num)
  · intro i
    exact Finset.mem_singleton_self _
  · intro i q hq z hz hne
    exact (hne ((Finset.mem_singleton.mp hq).trans (Finset.mem_singleton.mp hz).symm)).elim
  · intro i q hq
    exact mem_iUnion₂.mpr ⟨p i, Finset.mem_singleton_self _, hq⟩
  · intro i q hq
    rw [Finset.mem_singleton.mp hq]
    exact (ball_subset_ball (by norm_num)).trans (ball_subset_angularCell hsep i)
  · intro i j hij q hq z hz
    rw [Finset.mem_singleton.mp hq, Finset.mem_singleton.mp hz]
    exact (show (3 / 40 : ℝ) ≤ 20 * (3 / 40) by norm_num).trans (hsep hij)
  · change frameProjection north (1 • (north : Space)) = 0
    rw [← frameChart_zero north zero_le_one, frameProjection_frameChart]
  · have heq : (north : Space) = -(south : Space) := (neg_neg sphereNorthPole).symm
    change frameProjection south (1 • (north : Space)) = 0
    rw [heq, smul_neg]
    exact frameProjection_neg_center south 1

end NLW
