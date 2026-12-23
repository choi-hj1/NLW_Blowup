module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-! # Visit times for the ray argument in Section 7.4 -/

public section

open scoped InnerProductSpace

namespace NLW

private theorem dist_projected_visits_le {p : ℝ → ℝ} {I : Set ℝ} {c d s t : ℝ}
    (hd : 0 ≤ d)
    (hgrowth : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (19 / 20 : ℝ) * (t - s) ≤ p t - p s)
    (hs : s ∈ I) (ht : t ∈ I) (hsc : p s ∈ Metric.closedBall c (d / 4))
    (htc : p t ∈ Metric.closedBall c (d / 4)) : dist s t ≤ 3 * d / 5 := by
  have ordered {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t)
      (hsc : p s ∈ Metric.closedBall c (d / 4))
      (htc : p t ∈ Metric.closedBall c (d / 4)) : dist s t ≤ 3 * d / 5 := by
    rw [Metric.mem_closedBall, Real.dist_eq] at hsc htc
    have hlow := (abs_le.mp hsc).1
    have hhigh := (abs_le.mp htc).2
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith only [hgrowth s hs t ht hst, hlow, hhigh, hd]
  rcases le_total s t with hst | hts
  · exact ordered hs ht hst hsc htc
  · rw [dist_comm]
    exact ordered ht hs hts htc hsc

/-- If a scalar projection grows at rate at least `19 / 20` on the time domain,
its visits to a closed ball of radius `d / 4` have time diameter at most `3 * d / 5`. -/
theorem diam_projected_visit_times_le {p : ℝ → ℝ} {I : Set ℝ} {c d : ℝ}
    (hd : 0 ≤ d)
    (hgrowth : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (19 / 20 : ℝ) * (t - s) ≤ p t - p s) :
    Metric.diam {t ∈ I | p t ∈ Metric.closedBall c (d / 4)} ≤ 3 * d / 5 :=
  Metric.diam_le_of_forall_dist_le (by linarith only [hd]) fun _ hs _ ht =>
    dist_projected_visits_le hd hgrowth hs.1 ht.1 hs.2 ht.2

/-- A ball of radius `d / 4` confines the scalar projection along a unit direction
to the same radius about the projected center. The diameter bound then applies to
visits to the original ball. -/
theorem diam_ray_visit_times_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {I : Set ℝ} {e c : E} {d : ℝ} (hd : 0 ≤ d) (he : ‖e‖ = 1)
    (hgrowth : ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      (19 / 20 : ℝ) * (t - s) ≤ ⟪e, γ t⟫_ℝ - ⟪e, γ s⟫_ℝ) :
    Metric.diam {t ∈ I | γ t ∈ Metric.closedBall c (d / 4)} ≤ 3 * d / 5 := by
  have hproj {t : ℝ} (ht : γ t ∈ Metric.closedBall c (d / 4)) :
      ⟪e, γ t⟫_ℝ ∈ Metric.closedBall ⟪e, c⟫_ℝ (d / 4) := by
    rw [Metric.mem_closedBall, Real.dist_eq, ← inner_sub_right]
    calc
      |⟪e, γ t - c⟫_ℝ| ≤ ‖e‖ * ‖γ t - c‖ := abs_real_inner_le_norm _ _
      _ = dist (γ t) c := by rw [he, one_mul, dist_eq_norm]
      _ ≤ d / 4 := Metric.mem_closedBall.mp ht
  exact Metric.diam_le_of_forall_dist_le (by linarith only [hd]) fun _ hs _ ht =>
    dist_projected_visits_le (p := fun t => ⟪e, γ t⟫_ℝ) hd hgrowth
      hs.1 ht.1 (hproj hs.2) (hproj ht.2)

/-- Visits by a `1`-Lipschitz curve to two closed balls of radius `d / 4` whose
centers are at least `d` apart are separated by at least `d / 2` in time. -/
theorem half_le_dist_of_ray_visits {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {I : Set ℝ} {c₁ c₂ : X} {d s t : ℝ}
    (hγ : LipschitzOnWith 1 γ I) (hs : s ∈ I) (ht : t ∈ I)
    (hcenters : d ≤ dist c₁ c₂) (h₁ : γ s ∈ Metric.closedBall c₁ (d / 4))
    (h₂ : γ t ∈ Metric.closedBall c₂ (d / 4)) : d / 2 ≤ dist s t := by
  have hfirst := Metric.mem_closedBall'.mp h₁
  have hlast := Metric.mem_closedBall.mp h₂
  have htravel : dist (γ s) (γ t) ≤ dist s t := by
    simpa only [NNReal.coe_one, one_mul] using hγ.dist_le_mul s hs t ht
  linarith only [hcenters, dist_triangle4 c₁ (γ s) (γ t) c₂, hfirst, hlast, htravel]

end NLW
