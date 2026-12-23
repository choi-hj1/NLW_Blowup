module

public import NLW.Acoustic.OuterFlatCauchyBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrals over the period cell depending on a parameter

Appendix B.2: derivatives under the integral over one period cell and invariance of the integral of
a smooth periodic function under translations.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- Derivative under the integral over the period cell. -/
theorem hasDerivAt_flat_integral {g g' : ℝ → FlatPoint → ℝ} {s : Set ℝ} {t₀ : ℝ} (hs : s ∈ 𝓝 t₀)
    (hg : ∀ t ∈ s, Continuous (g t)) (hd : ∀ t ∈ s, ∀ x, HasDerivAt (fun t ↦ g t x) (g' t x) t)
    (hc : ContinuousOn (fun p : ℝ × FlatPoint ↦ g' p.1 p.2) (s ×ˢ univ)) :
    HasDerivAt (fun t ↦ ∫ x, g t x ∂flatMeasure) (∫ x, g' t₀ x ∂flatMeasure) t₀ := by
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have hs₀ := mem_of_mem_nhds hs
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ r).prod isCompact_flatCube).exists_bound_of_continuousOn
    (hc.mono (prod_mono hrs (subset_univ _)))
  have hmeas : MeasurableSet flatCube := isCompact_flatCube.measurableSet
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := flatMeasure) (F := g) (F' := g')
    (bound := fun _ ↦ M) (Metric.closedBall_mem_nhds t₀ hr) ?_ (integrable_flat (hg t₀ hs₀)) ?_ ?_
    (integrable_const M) ?_).2
  · filter_upwards [hs] with t ht using (hg t ht).aestronglyMeasurable
  · refine Continuous.aestronglyMeasurable (continuousOn_univ.mp ?_)
    exact hc.comp (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨hs₀, mem_univ _⟩
  · exact (ae_restrict_iff' hmeas).mpr (ae_of_all _ fun x hx t ht ↦ hM (t, x) ⟨ht, hx⟩)
  · exact ae_of_all _ fun x t ht ↦ hd t (hrs ht) x

/-- Each vector is a combination of the coordinate directions. -/
theorem flatDir_sum (v : FlatPoint) :
    v = v.2.1 • flatDir (Sum.inl 0) + v.2.2 • flatDir (Sum.inl 1) +
      (v.1.1 • flatDir (Sum.inr 0) + v.1.2 • flatDir (Sum.inr 1)) := by
  simp [flatDir]

/-- Translation of a smooth periodic function. -/
theorem IsFlat.translate {f : FlatPoint → ℝ} (hf : IsFlat f) (v : FlatPoint) :
    IsFlat fun x ↦ f (x + v) :=
  ⟨hf.smooth.comp (contDiff_id.add contDiff_const), fun l x ↦ by
    rw [add_right_comm]
    exact hf.periodic l _⟩

/-- The integral over the period cell is invariant under translations. -/
theorem integral_flat_translate {f : FlatPoint → ℝ} (hf : IsFlat f) (v : FlatPoint) :
    ∫ x, f (x + v) ∂flatMeasure = ∫ x, f x ∂flatMeasure := by
  have key (l : BootLetter) (f : FlatPoint → ℝ) (hf : IsFlat f) (r : ℝ) :
      ∫ x, f (x + r • flatDir l) ∂flatMeasure = ∫ x, f x ∂flatMeasure := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ ∫ x, f (x + t • flatDir l) ∂flatMeasure) 0 t := by
      have h₁ := hasDerivAt_flat_integral (g := fun t x ↦ f (x + t • flatDir l))
        (g' := fun t x ↦ flatWord [l] f (x + t • flatDir l)) (t₀ := t) Filter.univ_mem
        (fun t _ ↦ hf.continuous.comp (by fun_prop)) (fun t _ x ↦ hasDerivAt_flatWord hf l x t)
        ((hf.word [l]).continuous.comp (by fun_prop)).continuousOn
      have h₂ : ∫ x, flatWord [l] f (x + t • flatDir l) ∂flatMeasure = 0 := by
        rw [← integral_flatWord_single (hf.translate (t • flatDir l)) l]
        congr 1
        funext x
        have h₃ := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (t • flatDir l)
        exact congrArg (fun L : FlatPoint →L[ℝ] ℝ ↦ L (flatDir l)) h₃.symm
      rwa [h₂] at h₁
    have h := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) r 0
    simpa using h
  have h := flatDir_sum v
  set a := v.2.1 • flatDir (Sum.inl 0)
  set b := v.2.2 • flatDir (Sum.inl 1)
  set c := v.1.1 • flatDir (Sum.inr 0)
  set d := v.1.2 • flatDir (Sum.inr 1)
  calc
    ∫ x, f (x + v) ∂flatMeasure = ∫ x, f (x + a + b + c + d) ∂flatMeasure := by
      congr 1
      funext x
      rw [h]
      congr 1
      abel
    _ = ∫ x, f (x + b + c + d) ∂flatMeasure :=
      key _ (fun x ↦ f (x + b + c + d)) (((hf.translate d).translate c).translate b) _
    _ = ∫ x, f (x + c + d) ∂flatMeasure :=
      key _ (fun x ↦ f (x + c + d)) ((hf.translate d).translate c) _
    _ = ∫ x, f (x + d) ∂flatMeasure := key _ (fun x ↦ f (x + d)) (hf.translate d) _
    _ = _ := key _ f hf _

end NLW
