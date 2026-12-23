module

public import NLW.Angular.Packets
public import Mathlib.Data.Fintype.Option

import Mathlib.Tactic.Linarith

/-! # Uniform overlap of the outer packet charts -/

public section

namespace NLW

/-- The indices whose centers lie within the specified closed radius of the observation point. -/
noncomputable def nearbyChartIndices {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (p : ι → X) (R : ℝ) (y : X) : Finset ι := by
  classical
  exact Finset.univ.filter fun k ↦ dist (p k) y ≤ R

/-- Membership in the nearby index set is exactly the closed distance bound. -/
@[simp] theorem mem_nearbyChartIndices {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    {p : ι → X} {R : ℝ} {y : X} {k : ι} :
    k ∈ nearbyChartIndices p R y ↔ dist (p k) y ≤ R := by
  classical
  simp only [nearbyChartIndices, Finset.mem_filter, Finset.mem_univ, true_and]

/-- If the separation exceeds twice the radius, at most one center is nearby. -/
theorem card_nearbyChartIndices_le_one {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    {p : ι → X} {R δ : ℝ} (hsep : Pairwise fun i j ↦ δ ≤ dist (p i) (p j))
    (hR : R + R < δ) (y : X) : (nearbyChartIndices p R y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  have hdist := (dist_triangle_right (p i) (p j) y).trans
    (add_le_add (mem_nearbyChartIndices.mp hi) (mem_nearbyChartIndices.mp hj))
  exact (not_le_of_gt hR) ((hsep hij).trans hdist)

/-- Adding one base center with index `none` increases the nearby count by at most one. -/
theorem card_nearbyChartIndices_option_le {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (p : ι → X) (base y : X) (R : ℝ) :
    (nearbyChartIndices (fun k : Option ι ↦ k.elim base p) R y).card ≤
      (nearbyChartIndices p R y).card + 1 := by
  rw [← Finset.card_insertNone]
  apply Finset.card_le_card
  intro k hk
  cases k with
  | none => exact Finset.none_mem_insertNone
  | some i =>
    have hi := mem_nearbyChartIndices.mp hk
    exact Finset.some_mem_insertNone.mpr (mem_nearbyChartIndices.mpr hi)

/-- An excluded chart stays outside its outer taper radius on the whole
observation ball of radius `D / J`. -/
theorem chart_taper_outer_lt_dist_of_not_mem_nearbyChartIndices
    {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    {p : ι → X} {J D : ℝ} {y z : X} {k : ι}
    (hk : k ∉ nearbyChartIndices p (5 * D / J) y) (hz : dist z y ≤ D / J) :
    4 * D / J < dist z (p k) := by
  have hfar := lt_of_not_ge (fun h ↦ hk (mem_nearbyChartIndices.mpr h))
  have htri := dist_triangle_left (p k) y z
  rw [mul_div_assoc] at hfar ⊢
  linarith only [hfar, htri, hz]

namespace AngularPacketGeometry

variable {J D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}

/-- At most one outer center is within chord distance `5 * D / J`. This radius
leaves slack beyond the outer chart taper radius `4 * D / J`. -/
theorem card_nearbyChartIndices_le_one (hgeom : AngularPacketGeometry (D / J) r p S)
    (hJ : 0 < J) (hD : 0 < D) (y : UnitSphere) :
    (nearbyChartIndices p (5 * D / J) y).card ≤ 1 := by
  have hscale : 0 < D / J := div_pos hD hJ
  apply NLW.card_nearbyChartIndices_le_one hgeom.outer_separated _ y
  rw [mul_div_assoc]
  linarith only [hscale]

/-- The packet charts and one arbitrary base chart have at most two nearby
centers at the radius with slack. -/
theorem card_nearbyChartIndices_option_le_two (hgeom : AngularPacketGeometry (D / J) r p S)
    (hJ : 0 < J) (hD : 0 < D) (base y : UnitSphere) :
    (nearbyChartIndices (fun k : Option (Fin n) ↦ k.elim base p) (5 * D / J) y).card ≤ 2 :=
  (card_nearbyChartIndices_option_le p base y _).trans
    (Nat.succ_le_succ (hgeom.card_nearbyChartIndices_le_one hJ hD y))

end AngularPacketGeometry

end NLW
