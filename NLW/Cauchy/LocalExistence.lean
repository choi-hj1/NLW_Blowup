module

public import NLW.Cauchy.ConeEquation
import NLW.Cauchy.ConeSmooth
import NLW.Cauchy.ConeFree
import NLW.Cauchy.Classical

/-! # Local smooth existence for the real semilinear wave equation -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

namespace NLW

/-- Smooth compactly supported data give a signed-time mild wave that is smooth
on a smaller open slab. Its restriction gives the classical forward solution. -/
theorem exists_smooth_signed_mild_wave (p : ℕ) {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) :
    ∃ d : ℝ, 0 < d ∧ ∃ u : (ℝ × Space) →ᵇ ℝ,
      ContDiffOn ℝ ∞ (u : ℝ × Space → ℝ) (Ioo (-d) d ×ˢ univ) ∧
      (∀ t ∈ Icc (-d) d, ∀ x : Space,
        u (t, x) = freeWave u₀ u₁ t x -
          t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
            ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb) ∧
      IsForwardSolution p u₀ u₁ (d / 2) (fun t x => u (t, x)) := by
  obtain ⟨b, hb, u, hmild, hcone⟩ := exists_bounded_continuous_mild_wave_cone p hu₀ hu₁ hs₀ hs₁
  obtain ⟨d, hd, hdb, hPull⟩ := contDiffOn_cone_fixedPoint coneDuhamel p
    (contDiff_coneFree hu₀ hu₁) (continuous_conePull u) (norm_nonneg u) (norm_conePull_le u) hb hcone
  have hu := contDiffOn_of_conePull hPull
  have htime : Icc (-d) d ⊆ Icc (-b) b := Icc_subset_Icc (neg_le_neg hdb) hdb
  refine ⟨d, hd, u, hu, fun t ht => hmild t (htime ht), ?_⟩
  exact isForwardSolution_of_rescaled_duhamel hd hu₀ hu₁ hu
    (fun t ht => hmild t (htime (abs_le.mp ht.le)))

/-- Every pair of smooth compactly supported real data admits a smooth
forward solution for a positive time. -/
theorem exists_isForwardSolution (p : ℕ) {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) :
    ∃ (T : ℝ) (u : ℝ → Space → ℝ), 0 < T ∧ IsForwardSolution p u₀ u₁ T u := by
  obtain ⟨d, hd, u, _, _, hforward⟩ := exists_smooth_signed_mild_wave p hu₀ hu₁ hs₀ hs₁
  exact ⟨d / 2, fun t x => u (t, x), half_pos hd, hforward⟩

end NLW

end
