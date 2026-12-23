module

public import NLW.Scalar.SmoothPositiveDensity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Smooth mollifiers on finite real coordinate spaces -/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

/-- For every positive radius, the finite real coordinate space has a nonnegative smooth
kernel of volume integral one with compact topological support inside that open ball. -/
theorem exists_smooth_mollifier_pi {n : ℕ} {r : ℝ} (hr : 0 < r) :
    ∃ ρ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 ∧ tsupport ρ ⊆ ball 0 r := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  obtain ⟨g, hg, hgc, hg₀, hgm, hgr⟩ :=
    exists_smooth_mollifier (E := EuclideanSpace ℝ (Fin n)) hr
  let f : (Fin n → ℝ) → ℝ := g ∘ e
  have hf : ContDiff ℝ ∞ f := hg.comp e.toContinuousLinearMap.contDiff
  have hfc : HasCompactSupport f := hgc.comp_homeomorph e.toHomeomorph
  have hfn : ∀ x, 0 ≤ f x := fun x => hg₀ (e x)
  have hg_ne : g ≠ 0 := by
    intro hg_zero
    rw [hg_zero] at hgm
    exact zero_ne_one (by simpa only [Pi.zero_apply, integral_zero] using hgm)
  have hmass : 0 < ∫ x, f x := by
    apply (integral_pos_iff_support_of_nonneg hfn
      (hf.continuous.integrable_of_hasCompactSupport hfc)).mpr
    obtain ⟨y, hy⟩ := support_nonempty_iff.mpr hg_ne
    apply hf.continuous.isOpen_support.measure_pos volume
    refine ⟨e.symm y, ?_⟩
    change g (e (e.symm y)) ≠ 0
    rwa [e.apply_symm_apply]
  let ρ : (Fin n → ℝ) → ℝ := fun x => f x / ∫ y, f y
  have hs : support ρ = support f := by
    ext x
    change f x / (∫ y, f y) ≠ 0 ↔ f x ≠ 0
    rw [div_ne_zero_iff]
    exact and_iff_left hmass.ne'
  have ht : tsupport ρ = tsupport f := congrArg closure hs
  have hρc : HasCompactSupport ρ := by
    change IsCompact (tsupport ρ)
    rw [ht]
    exact hfc
  refine ⟨ρ, hf.div_const _, hρc, fun x => div_nonneg (hfn x) hmass.le, ?_, ?_⟩
  · change (∫ x, f x / (∫ y, f y)) = 1
    rw [integral_div, div_self hmass.ne']
  · have hpre : tsupport f ⊆ e ⁻¹' tsupport g :=
      closure_minimal (fun _ hx => subset_closure hx)
        ((isClosed_tsupport g).preimage e.continuous)
    intro x hx
    have he : ‖e x‖ < r := mem_ball_zero_iff.mp (hgr (hpre (ht ▸ hx)))
    apply mem_ball_zero_iff.mpr
    apply (pi_norm_lt_iff hr).mpr
    intro i
    exact (PiLp.norm_apply_le (e x) i).trans_lt he

/-- The radii `1 / (j + 2)` converge to zero as `j` tends to infinity. -/
theorem tendsto_shrinking_mollifier_radii :
    Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

/-- There is a sequence of normalized nonnegative smooth compactly supported mollifiers
whose topological supports lie in the open balls of radii `1 / (j + 2)`. -/
theorem exists_shrinking_mollifiers (n : ℕ) :
    ∃ ρ : ℕ → (Fin n → ℝ) → ℝ, ∀ j : ℕ,
      ContDiff ℝ ∞ (ρ j) ∧ HasCompactSupport (ρ j) ∧ (∀ x, 0 ≤ ρ j x) ∧
        (∫ x, ρ j x) = 1 ∧ tsupport (ρ j) ⊆ ball 0 (1 / ((j : ℝ) + 2)) := by
  have h (j : ℕ) := exists_smooth_mollifier_pi (n := n)
    (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) zero_lt_two))
  choose ρ hρ using h
  exact ⟨ρ, hρ⟩

end NLW
