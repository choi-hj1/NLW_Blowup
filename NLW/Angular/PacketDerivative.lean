module

public import NLW.Angular.CellIntegral
public import NLW.Angular.Disjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Derivative bounds for weighted sums of packets -/

public section

open Filter Metric
open scoped BigOperators ContDiff Topology

namespace NLW.AngularPacketGeometry

variable {D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}

/-- Near each point, a weighted packet sum either vanishes or agrees with one
weighted packet. The same geometric separation suffices for arbitrary weights. -/
theorem eventuallyEq_weighted_packetSum (h : AngularPacketGeometry D r p S) (hr : 0 < r)
    (b : Fin n → ℝ) {f : UnitSphere → Space → ℝ}
    (hzero : ∀ (q : UnitSphere) (y : Space), r / 10 ≤ dist y (q : Space) → f q y = 0)
    (x : Space) :
    ((fun y => ∑ i, b i * packetSum (S i) f y) =ᶠ[𝓝 x] fun _ => 0) ∨
      ∃ (i : Fin n) (q : UnitSphere), q ∈ S i ∧
        (fun y => ∑ j, b j * packetSum (S j) f y) =ᶠ[𝓝 x] fun y => b i * f q y := by
  classical
  let g (q : UnitSphere) (y : Space) :=
    if hq : ∃ i : Fin n, q ∈ S i then b hq.choose * f q y else 0
  have hg (i : Fin n) (q : UnitSphere) (hq : q ∈ S i) (y : Space) :
      g q y = b i * f q y := by
    have hex : ∃ j : Fin n, q ∈ S j := ⟨i, hq⟩
    have hidx : hex.choose = i := by
      by_contra hne
      have hdist := h.le_dist_of_ne hex.choose_spec hq (Or.inl hne)
      rw [dist_self] at hdist
      exact hr.not_ge hdist
    simp only [g, dite_eq_left hex, hidx]
  have hvan (i : Fin n) (q : UnitSphere) (hq : q ∈ S i) (y : Space)
      (hy : r / 10 ≤ dist y (q : Space)) : g q y = 0 := by
    rw [hg i q hq y, hzero q y hy, mul_zero]
  have hsum (y : Space) : (∑ i, b i * packetSum (S i) f y) = ∑ i, ∑ q ∈ S i, g q y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [packetSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq => (hg i q hq y).symm
  by_cases hx : ∃ (i : Fin n) (q : UnitSphere), q ∈ S i ∧ x ∈ closedBall (q : Space) (r / 5)
  · obtain ⟨i, q, hq, hxq⟩ := hx
    refine Or.inr ⟨i, q, hq, ?_⟩
    filter_upwards [h.eventuallyEq_sum_of_mem_closedBall hr hvan hq hxq] with y hy
    exact (hsum y).trans (hy.trans (hg i q hq y))
  · refine Or.inl ?_
    have hout (i : Fin n) (q : UnitSphere) (hq : q ∈ S i) :
        x ∉ closedBall (q : Space) (r / 5) := fun hxq => hx ⟨i, q, hq, hxq⟩
    filter_upwards [eventuallyEq_zero_sum_of_forall_not_mem_closedBall hr hvan hout] with y hy
    exact (hsum y).trans hy

/-- A derivative bound for individual packets transfers to any weighted sum
whose coefficients have absolute value at most one. -/
theorem norm_iteratedFDeriv_weighted_packetSum_le (h : AngularPacketGeometry D r p S)
    (hr : 0 < r) (b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 1)
    {f : UnitSphere → Space → ℝ} (hf : ∀ q, ContDiff ℝ ∞ (f q))
    (hzero : ∀ (q : UnitSphere) (y : Space), r / 10 ≤ dist y (q : Space) → f q y = 0)
    (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ q y, ‖iteratedFDeriv ℝ m (f q) y‖ ≤ B) (x : Space) :
    ‖iteratedFDeriv ℝ m (fun y => ∑ i, b i * packetSum (S i) f y) x‖ ≤ B := by
  rcases h.eventuallyEq_weighted_packetSum hr b hzero x with hz | ⟨i, q, _, hq⟩
  · rw [(hz.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero, norm_zero]
    exact hB
  · rw [(hq.iteratedFDeriv ℝ m).eq_of_nhds]
    have hF : ContDiffAt ℝ m (f q) x := ((hf q).of_le (by simp)).contDiffAt
    change ‖iteratedFDeriv ℝ m (fun y => b i • f q y) x‖ ≤ B
    rw [iteratedFDeriv_const_smul_apply' hF, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans (hbound q x)

end NLW.AngularPacketGeometry
