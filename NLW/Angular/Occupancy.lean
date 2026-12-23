module

public import NLW.Angular.CapComparison

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A uniform bound on the measure of a covered cell -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace NLW

/-- The sum of the measures of caps of radius `r` is controlled by the sum for
caps with the same centers and radius `r / 60`. -/
theorem exists_sphereProb_ball_sum_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset UnitSphere) (r : ℝ), 0 < r →
      (∑ p ∈ S, sphereProb.real (Metric.ball p r)) ≤
        C * ∑ p ∈ S, sphereProb.real (Metric.ball p (r / 60)) := by
  obtain ⟨C, hC, hcap⟩ := exists_sphereProb_ball_comparison 60 (by norm_num)
  refine ⟨C, hC, fun S r hr => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := hcap p p (r / 60) (div_pos hr (by norm_num))
  rw [show 60 * (r / 60) = r by ring] at h
  exact h

/-- Covering the inner cap controls the measure of the cell by the sum of
smaller cap masses. One constant also bounds the original covering mass. -/
theorem exists_sphereProb_cell_occupancy_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : UnitSphere) (r D : ℝ), 0 < r → r ≤ D →
      ∀ (V : Set UnitSphere) (S : Finset UnitSphere),
        V ⊆ Metric.ball x (20 * D) →
        Metric.ball x D ⊆ ⋃ p ∈ S, Metric.ball p r →
        sphereProb.real V ≤ C * (∑ p ∈ S, sphereProb.real (Metric.ball p (r / 60))) ∧
        (∑ p ∈ S, sphereProb.real (Metric.ball p r)) ≤
          C * (∑ p ∈ S, sphereProb.real (Metric.ball p (r / 60))) := by
  obtain ⟨C₂₀, hC₂₀, hcap⟩ := exists_sphereProb_ball_comparison 20 (by norm_num)
  obtain ⟨C₆₀, hC₆₀, hsum⟩ := exists_sphereProb_ball_sum_comparison
  let C := max (C₂₀ * C₆₀) C₆₀
  refine ⟨C, hC₆₀.trans_le (le_max_right _ _), ?_⟩
  intro x r D hr hrD V S hV hcover
  let B := ∑ p ∈ S, sphereProb.real (Metric.ball p (r / 60))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hcovered : sphereProb.real (Metric.ball x D) ≤ ∑ p ∈ S, sphereProb.real (Metric.ball p r) :=
    (measureReal_mono hcover (measure_ne_top sphereProb _)).trans (measureReal_biUnion_finset_le S _)
  constructor
  · calc
      sphereProb.real V ≤ sphereProb.real (Metric.ball x (20 * D)) :=
        measureReal_mono hV (measure_ne_top sphereProb _)
      _ ≤ C₂₀ * sphereProb.real (Metric.ball x D) := hcap x x D (hr.trans_le hrD)
      _ ≤ C₂₀ * (∑ p ∈ S, sphereProb.real (Metric.ball p r)) :=
        mul_le_mul_of_nonneg_left hcovered hC₂₀.le
      _ ≤ C₂₀ * (C₆₀ * B) := mul_le_mul_of_nonneg_left (hsum S r hr) hC₂₀.le
      _ = (C₂₀ * C₆₀) * B := (mul_assoc _ _ _).symm
      _ ≤ C * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  · exact (hsum S r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

end NLW
