module

public import NLW.Acoustic.SeedTrialOpPair
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Acoustic.ShiftedInteriorEndpointBudget
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Averages over the trial segment

(6.1): the first variation of the tensor is averaged over the segment from the approximation to the
trial field. The segment parameter is treated as one more variable. Bounds of the derivatives in all
variables, uniform on the segment, give the same bounds for the average and for the difference of
two averages.
-/

public section

set_option linter.concreteInstances false

open Filter Set MeasureTheory
open scoped ContDiff Topology Interval

namespace NLW

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint regularity at every point of the closed segment holds on a common
neighbourhood of the point. -/
private theorem exists_segment_open {m : ℕ} {F : E × ℝ → ℝ} {x : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ m F (x, t)) :
    ∃ (U : Set E) (V : Set (E × ℝ)), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ U ×ˢ Icc (0 : ℝ) 1 ⊆ V ∧
      ContDiffOn ℝ m F V := by
  let V := {z : E × ℝ | ContDiffAt ℝ m F z}
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr fun z hz => hz.eventually (by simp)
  have hsub : ({x} : Set E) ×ˢ Icc (0 : ℝ) 1 ⊆ V := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    obtain rfl : y = x := hy
    exact h t ht
  obtain ⟨U, W, hU, _, hxU, hW, hUW⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc hV hsub
  exact ⟨U, V, hU, hV, hxU rfl, (prod_mono_right hW).trans hUW, fun z hz => hz.contDiffWithinAt⟩

namespace SeedTrialOpJet

variable [SeedTrialOpWeight] {m : ℕ} {F G : E × ℝ → ℝ} {x : E} {A : ℝ}

/-- The average over the segment has the derivative bounds of the integrand. -/
theorem average (h : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpJet m F (x, t) A) :
    SeedTrialOpJet m (fun y => ∫ t in (0 : ℝ)..1, F (y, t)) x A := by
  obtain ⟨U, V, hU, hV, hxU, hUV, hF⟩ := exists_segment_open fun t ht => (h t ht).smooth
  refine ⟨?_, fun i hi => ?_⟩
  · have hs : ContDiffOn ℝ m (Function.uncurry fun y t => F (y, t)) (U ×ˢ [[(0 : ℝ), 1]]) :=
      hF.mono (by rwa [uIcc_of_le zero_le_one])
    exact (hs.parametric_intervalIntegral hU).contDiffAt (hU.mem_nhds hxU)
  · exact norm_iteratedFDeriv_seed_segment_integral_le i hU hV hUV
      (hF.of_le (by exact_mod_cast hi)) hxU fun t ht => (h t ht).slice.le_weight i hi

/-- Near the point the average of a difference is the difference of the averages. -/
theorem eventually_average_sub (hF : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpJet m F (x, t) A)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpJet m G (x, t) A) :
    (fun y => (∫ t in (0 : ℝ)..1, F (y, t)) - ∫ t in (0 : ℝ)..1, G (y, t)) =ᶠ[𝓝 x]
      fun y => ∫ t in (0 : ℝ)..1, (F (y, t) - G (y, t)) := by
  obtain ⟨U, V, hU, _, hxU, hUV, hFV⟩ := exists_segment_open fun t ht => (hF t ht).smooth
  obtain ⟨U', V', hU', _, hxU', hUV', hGV⟩ := exists_segment_open fun t ht => (hG t ht).smooth
  have hint {f : E × ℝ → ℝ} {W : Set (E × ℝ)} (hf : ContDiffOn ℝ m f W) {y : E}
      (hy : ∀ t ∈ Icc (0 : ℝ) 1, (y, t) ∈ W) :
      IntervalIntegrable (fun t => f (y, t)) volume 0 1 :=
    (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hy
      ).intervalIntegrable_of_Icc zero_le_one
  filter_upwards [hU.mem_nhds hxU, hU'.mem_nhds hxU'] with y hy hy'
  exact (intervalIntegral.integral_sub (hint hFV fun t ht => hUV ⟨hy, ht⟩)
    (hint hGV fun t ht => hUV' ⟨hy', ht⟩)).symm

end SeedTrialOpJet

/-- Averages over the segment keep the bounds of a pair and of its difference. -/
theorem SeedTrialOpPair.average [SeedTrialOpWeight] {m k : ℕ} {Λ η : ℝ} {F G : E × ℝ → ℝ} {x : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpPair m Λ η k F G (x, t)) :
    SeedTrialOpPair m Λ η k (fun y => ∫ t in (0 : ℝ)..1, F (y, t))
      (fun y => ∫ t in (0 : ℝ)..1, G (y, t)) x :=
  ⟨SeedTrialOpJet.average fun t ht => (h t ht).left,
    SeedTrialOpJet.average fun t ht => (h t ht).right,
    (SeedTrialOpJet.average fun t ht => (h t ht).diff).congr
      (SeedTrialOpJet.eventually_average_sub (fun t ht => (h t ht).left)
        fun t ht => (h t ht).right)⟩

end NLW
