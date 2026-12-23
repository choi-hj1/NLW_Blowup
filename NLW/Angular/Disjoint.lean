module

public import NLW.Angular.Packets
import Mathlib.Tactic.Linarith

/-! # Disjoint packet balls and local identities for packet sums -/

public section

open Metric
open scoped BigOperators Topology

namespace NLW.AngularPacketGeometry

variable {D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}

/-- Two indexed packet centers are at least `r` apart if their indices or centers differ. -/
theorem le_dist_of_ne (h : AngularPacketGeometry D r p S) {i j : Fin n}
    {q w : UnitSphere} (hq : q ∈ S i) (hw : w ∈ S j) (hne : i ≠ j ∨ q ≠ w) :
    r ≤ dist (q : Space) (w : Space) := by
  change r ≤ dist q w
  by_cases hij : i = j
  · subst j
    exact h.inner_separated i hq hw (hne.resolve_left (fun h ↦ h rfl))
  · exact h.packets_separated hij q hq w hw

/-- A point in two closed packet balls of radius `r / 5` determines the same index and center. -/
theorem eq_of_mem_closedBall (h : AngularPacketGeometry D r p S) (hr : 0 < r)
    {i j : Fin n} {q w : UnitSphere} (hq : q ∈ S i) (hw : w ∈ S j) {x : Space}
    (hxq : x ∈ closedBall (q : Space) (r / 5))
    (hxw : x ∈ closedBall (w : Space) (r / 5)) : i = j ∧ q = w := by
  have hdist := dist_triangle_left (q : Space) (w : Space) x
  have hlt : dist (q : Space) (w : Space) < r := by
    linarith only [hdist, mem_closedBall.mp hxq, mem_closedBall.mp hxw, hr]
  exact ⟨Classical.byContradiction fun hij ↦ (not_le_of_gt hlt) (h.le_dist_of_ne hq hw (Or.inl hij)),
    Classical.byContradiction fun hqw ↦ (not_le_of_gt hlt) (h.le_dist_of_ne hq hw (Or.inr hqw))⟩

/-- Near a point of a closed packet ball of radius `r / 5`, only its center's term can contribute
to a sum of functions that vanish at distance at least `r / 10` from their centers. -/
theorem eventuallyEq_sum_of_mem_closedBall (h : AngularPacketGeometry D r p S) (hr : 0 < r)
    {f : UnitSphere → Space → ℝ}
    (hf : ∀ j, ∀ w ∈ S j, ∀ y, r / 10 ≤ dist y (w : Space) → f w y = 0)
    {i : Fin n} {q : UnitSphere} (hq : q ∈ S i) {x : Space}
    (hxq : x ∈ closedBall (q : Space) (r / 5)) :
    (fun y ↦ ∑ j, ∑ w ∈ S j, f w y) =ᶠ[𝓝 x] f q := by
  classical
  refine Metric.eventually_nhds_iff_ball.mpr ⟨r / 10, by linarith only [hr], ?_⟩
  intro y hy
  have hzero (j : Fin n) (w : UnitSphere) (hw : w ∈ S j) (hne : i ≠ j ∨ q ≠ w) :
      f w y = 0 := by
    have hdist := dist_triangle4 (q : Space) x y (w : Space)
    rw [dist_comm (q : Space) x] at hdist
    apply hf j w hw y
    linarith only [h.le_dist_of_ne hq hw hne, hdist, mem_closedBall.mp hxq, mem_ball'.mp hy, hr]
  calc
    (∑ j, ∑ w ∈ S j, f w y) = ∑ w ∈ S i, f w y := by
      apply Fintype.sum_eq_single i
      intro j hji
      exact Finset.sum_eq_zero fun w hw ↦ hzero j w hw (Or.inl hji.symm)
    _ = f q y := Finset.sum_eq_single_of_mem q hq
      (fun w hw hwq ↦ hzero i w hw (Or.inr hwq.symm))

/-- At a point of a closed packet ball of radius `r / 5`, the packet sum equals its center's term. -/
theorem sum_eq_of_mem_closedBall (h : AngularPacketGeometry D r p S) (hr : 0 < r)
    {f : UnitSphere → Space → ℝ}
    (hf : ∀ j, ∀ w ∈ S j, ∀ y, r / 10 ≤ dist y (w : Space) → f w y = 0)
    {i : Fin n} {q : UnitSphere} (hq : q ∈ S i) {x : Space}
    (hxq : x ∈ closedBall (q : Space) (r / 5)) : (∑ j, ∑ w ∈ S j, f w x) = f q x :=
  (h.eventuallyEq_sum_of_mem_closedBall hr hf hq hxq).eq_of_nhds

/-- Outside every closed packet ball of radius `r / 5`, the packet sum vanishes on a neighborhood. -/
theorem eventuallyEq_zero_sum_of_forall_not_mem_closedBall (hr : 0 < r)
    {f : UnitSphere → Space → ℝ}
    (hf : ∀ j, ∀ w ∈ S j, ∀ y, r / 10 ≤ dist y (w : Space) → f w y = 0)
    {x : Space} (hx : ∀ j, ∀ w ∈ S j, x ∉ closedBall (w : Space) (r / 5)) :
    (fun y ↦ ∑ j, ∑ w ∈ S j, f w y) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  refine Metric.eventually_nhds_iff_ball.mpr ⟨r / 10, by linarith only [hr], ?_⟩
  intro y hy
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun w hw ↦ hf j w hw y ?_
  have hxw : r / 5 < dist x (w : Space) := lt_of_not_ge (fun h ↦ hx j w hw (mem_closedBall.mpr h))
  linarith only [hxw, dist_triangle x y (w : Space), mem_ball'.mp hy]

end NLW.AngularPacketGeometry
