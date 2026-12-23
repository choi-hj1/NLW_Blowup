module

public import NLW.Angular.Cap

import Mathlib.Analysis.Normed.MulAction
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A uniform comparison of chord-metric caps -/

public section

open MeasureTheory Set

namespace NLW

/-- Enlarging a chord radius by a fixed factor increases its spherical
probability by at most a constant depending on that factor. -/
theorem exists_sphereProb_ball_comparison (A : ℝ) (_hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : UnitSphere) (r : ℝ), 0 < r →
      sphereProb.real (Metric.ball x (A * r)) ≤ C * sphereProb.real (Metric.ball y r) := by
  classical
  obtain ⟨t, _, ht, hcover⟩ :=
    (isCompact_closedBall (0 : Space) A).finite_cover_balls (e := 1 / 3) (by norm_num)
  let T := ht.toFinset
  refine ⟨(T.card : ℝ) + 1, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one, ?_⟩
  intro x y r hr
  let rescale := fun u : UnitSphere => r⁻¹ • ((u : Space) - (x : Space))
  have hscale (u v : UnitSphere) : dist (rescale u) (rescale v) = r⁻¹ * dist u v := by
    change dist (r⁻¹ • ((u : Space) - (x : Space))) (r⁻¹ • ((v : Space) - (x : Space))) = _
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), dist_sub_right]
    rfl
  have hx₀ : rescale x = 0 := by simp [rescale]
  let cell := fun a : Space => {u : UnitSphere | rescale u ∈ Metric.ball a (1 / 3)}
  let center := fun a : Space => if h : (cell a).Nonempty then h.choose else x
  have hcell (a : Space) : cell a ⊆ Metric.ball (center a) r := by
    intro u hu
    have hn : (cell a).Nonempty := ⟨u, hu⟩
    have hc : center a ∈ cell a := by
      rw [show center a = hn.choose from dite_eq_left hn]
      exact hn.choose_spec
    have huDist : dist (rescale u) a < 1 / 3 := hu
    have hcDist : dist (rescale (center a)) a < 1 / 3 := hc
    have hd : dist (rescale u) (rescale (center a)) < 1 := by
      have htri := dist_triangle (rescale u) a (rescale (center a))
      rw [dist_comm a (rescale (center a))] at htri
      linarith only [htri, huDist, hcDist]
    rw [hscale] at hd
    change dist u (center a) < r
    rwa [← div_eq_inv_mul, div_lt_one hr] at hd
  have hsub : Metric.ball x (A * r) ⊆ ⋃ a ∈ T, Metric.ball (center a) r := by
    intro u hu
    have huDist : dist u x < A * r := hu
    have huBall : rescale u ∈ Metric.closedBall (0 : Space) A := by
      change dist (rescale u) 0 ≤ A
      rw [← hx₀, hscale, ← div_eq_inv_mul]
      exact (div_le_iff₀ hr).mpr huDist.le
    obtain ⟨a, ha, hua⟩ := mem_iUnion₂.mp (hcover huBall)
    have haT : a ∈ T := ht.mem_toFinset.mpr ha
    exact mem_iUnion₂.mpr ⟨a, haT, hcell a hua⟩
  calc
    _ ≤ sphereProb.real (⋃ a ∈ T, Metric.ball (center a) r) :=
      measureReal_mono hsub (measure_ne_top sphereProb _)
    _ ≤ ∑ a ∈ T, sphereProb.real (Metric.ball (center a) r) := measureReal_biUnion_finset_le T _
    _ = (T.card : ℝ) * sphereProb.real (Metric.ball y r) := by
      simp only [Measure.real, sphereProb_ball_eq (center _) y r, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((T.card : ℝ) + 1) * sphereProb.real (Metric.ball y r) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ENNReal.toReal_nonneg

end NLW
