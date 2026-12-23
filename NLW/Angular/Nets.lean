module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Separated nets for angular supports

A finite separated net can be chosen through a prescribed point of a compact set. The separation of
the outer centers in Section 3.3 also gives disjoint closed balls.
-/

public section

namespace NLW

open Set Metric

variable {α : Type*} [PseudoMetricSpace α]

private theorem finite_of_totally_bounded_of_pairwise_le_dist {S : Set α} {r : ℝ}
    (hS : TotallyBounded S) (hr : 0 < r) (hsep : S.Pairwise (fun u v => r ≤ dist u v)) :
    S.Finite := by
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp hS (r / 2) (half_pos hr)
  have hfinite : (⋃ t ∈ T, S ∩ ball t (r / 2)).Finite := hT.biUnion fun t _ => by
    apply Set.Subsingleton.finite
    intro u hu v hv
    by_contra huv
    have hdist : dist u v < r := calc
      dist u v ≤ dist u t + dist v t := dist_triangle_right ..
      _ < r / 2 + r / 2 := add_lt_add (mem_ball.mp hu.2) (mem_ball.mp hv.2)
      _ = r := add_halves r
    exact (not_lt_of_ge (hsep hu.1 hv.1 huv)) hdist
  refine hfinite.subset fun u hu => ?_
  obtain ⟨t, ht, hut⟩ := Set.mem_iUnion₂.mp (hcover hu)
  exact Set.mem_iUnion₂.mpr ⟨t, ht, hu, hut⟩

/-- A totally bounded set has a finite `r`-separated net through any prescribed point.
The open balls of radius `r` about the net points cover the set. -/
theorem exists_finset_separated_net_of_totallyBounded {K : Set α} {x : α} {r : ℝ}
    (hK : TotallyBounded K) (hx : x ∈ K) (hr : 0 < r) :
    ∃ S : Finset α, (S : Set α) ⊆ K ∧ x ∈ S ∧
      (S : Set α).Pairwise (fun u v => r ≤ dist u v) ∧ K ⊆ ⋃ u ∈ S, ball u r := by
  let 𝒮 : Set (Set α) := {S | S ⊆ K ∧ S.Pairwise (fun u v => r ≤ dist u v)}
  have hsingle : ({x} : Set α) ∈ 𝒮 := ⟨Set.singleton_subset_iff.mpr hx, Set.pairwise_singleton ..⟩
  obtain ⟨M, hxM, hmax⟩ := zorn_subset_nonempty 𝒮 (fun c hc hchain _ => by
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun S hS => (hc hS).1, ?_⟩,
      fun S hS => Set.subset_sUnion_of_mem hS⟩
    exact (Set.pairwise_sUnion hchain.directedOn).mpr fun S hS => (hc hS).2) {x} hsingle
  have hM : M ∈ 𝒮 := hmax.1
  have hfinite := finite_of_totally_bounded_of_pairwise_le_dist (hK.subset hM.1) hr hM.2
  have hcover : K ⊆ ⋃ u ∈ M, ball u r := by
    intro y hy
    by_contra hnot
    have hfar : ∀ u ∈ M, r ≤ dist y u := fun u hu =>
      le_of_not_gt fun h => hnot (Set.mem_iUnion₂.mpr ⟨u, hu, mem_ball.mpr h⟩)
    have hins : insert y M ∈ 𝒮 :=
      ⟨Set.insert_subset hy hM.1, hM.2.insert fun u hu _ =>
        ⟨hfar u hu, dist_comm y u ▸ hfar u hu⟩⟩
    have hyM : y ∈ M := hmax.2 hins (Set.subset_insert y M) (Set.mem_insert y M)
    exact hnot (Set.mem_iUnion₂.mpr ⟨y, hyM, mem_ball_self hr⟩)
  refine ⟨hfinite.toFinset, ?_⟩
  simpa only [Set.Finite.coe_toFinset, Set.Finite.mem_toFinset] using
    And.intro hM.1 (And.intro (hxM (Set.mem_singleton x)) (And.intro hM.2 hcover))

/-- A compact set admits a finite `r`-separated net containing `x` and covering the set
by open balls of radius `r`. -/
theorem exists_finset_separated_net_of_isCompact {K : Set α} {x : α} {r : ℝ}
    (hK : IsCompact K) (hx : x ∈ K) (hr : 0 < r) :
    ∃ S : Finset α, (S : Set α) ⊆ K ∧ x ∈ S ∧
      (S : Set α).Pairwise (fun u v => r ≤ dist u v) ∧ K ⊆ ⋃ u ∈ S, ball u r :=
  exists_finset_separated_net_of_totallyBounded hK.totallyBounded hx hr

/-- Centers at distance at least `20 * r` have disjoint closed balls of radius `6 * r`
when `r` is positive. -/
theorem disjoint_closedBall_six_mul_of_twenty_mul_le_dist {u v : α} {r : ℝ}
    (hr : 0 < r) (h : 20 * r ≤ dist u v) :
    Disjoint (closedBall u (6 * r)) (closedBall v (6 * r)) := by
  apply Metric.closedBall_disjoint_closedBall
  linarith only [hr, h]

end NLW
