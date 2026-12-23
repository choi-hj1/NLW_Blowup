module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import NLW.Statement

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.NormNum

/-! # Density of backward sources in time and spatial frequency -/

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace NLW

/-- Product volume restricted to times strictly after the starting time. -/
noncomputable abbrev backwardSourceMeasure (aStar : ℝ) : Measure (ℝ × Space) :=
  volume.restrict (Set.Ioi aStar ×ˢ Set.univ)

/-- The complex submodule represented by globally smooth compactly supported sources
on time and spatial frequency. Representatives may cross the starting time. -/
@[expose] def backwardSmoothSources (aStar : ℝ) :
    Submodule ℂ (Lp ℂ 2 (backwardSourceMeasure aStar)) where
  carrier := {u | ∃ f : ℝ × Space → ℂ, u =ᵐ[backwardSourceMeasure aStar] f ∧
    HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  zero_mem' := ⟨0, Lp.coeFn_zero ℂ 2 (backwardSourceMeasure aStar),
    HasCompactSupport.zero, contDiff_const⟩
  add_mem' := by
    rintro u v ⟨f, hf, hfcompact, hfsmooth⟩ ⟨g, hg, hgcompact, hgsmooth⟩
    refine ⟨f + g, (Lp.coeFn_add u v).trans ?_, hfcompact.add hgcompact,
      hfsmooth.add hgsmooth⟩
    filter_upwards [hf, hg] with x hfx hgx
    change u x + v x = f x + g x
    rw [hfx, hgx]
  smul_mem' := by
    rintro c u ⟨f, hf, hfcompact, hfsmooth⟩
    refine ⟨c • f, (Lp.coeFn_smul c u).trans ?_, hfcompact.smul_left,
      hfsmooth.const_smul c⟩
    filter_upwards [hf] with x hfx
    change c • u x = c • f x
    rw [hfx]

/-- Membership in the backward source submodule is witnessed by a smooth compact representative. -/
theorem mem_backwardSmoothSources_iff {aStar : ℝ}
    {u : Lp ℂ 2 (backwardSourceMeasure aStar)} :
    u ∈ backwardSmoothSources aStar ↔
      ∃ f : ℝ × Space → ℂ, u =ᵐ[backwardSourceMeasure aStar] f ∧
        HasCompactSupport f ∧ ContDiff ℝ ∞ f :=
  Iff.rfl

/-- Smooth compactly supported sources are dense in the restricted time-frequency `L²` space. -/
theorem dense_backwardSmoothSources (aStar : ℝ) :
    Dense (backwardSmoothSources aStar : Set (Lp ℂ 2 (backwardSourceMeasure aStar))) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact Lp.dense_hasCompactSupport_contDiff (μ := backwardSourceMeasure aStar)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)

/-- A continuous compact source times a continuous weight represents a restricted `L²` element. -/
theorem memLp_weighted_backwardSource (aStar : ℝ) {W : ℝ × Space → ℝ}
    {f : ℝ × Space → ℂ} (hW : Continuous W) (hf : Continuous f)
    (hfcompact : HasCompactSupport f) :
    MemLp (fun x ↦ W x • f x) 2 (backwardSourceMeasure aStar) :=
  (hW.smul hf).memLp_of_hasCompactSupport (hfcompact.smul_left (f := W))

/-- Multiplication by a globally smooth strictly positive weight preserves the class of smooth
compactly supported representatives in restricted `L²`. -/
theorem mem_backwardSmoothSources_iff_weighted {aStar : ℝ}
    {u : Lp ℂ 2 (backwardSourceMeasure aStar)} {W : ℝ × Space → ℝ}
    (hW : ContDiff ℝ ∞ W) (hWpos : ∀ x, 0 < W x) :
    u ∈ backwardSmoothSources aStar ↔
      ∃ f : ℝ × Space → ℂ, (u : ℝ × Space → ℂ) =ᵐ[backwardSourceMeasure aStar]
        (fun x ↦ W x • f x) ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f := by
  rw [mem_backwardSmoothSources_iff]
  constructor
  · rintro ⟨g, hg, hgcompact, hgsmooth⟩
    have hWinv : ContDiff ℝ ∞ (fun x ↦ (W x)⁻¹) := hW.inv fun x ↦ (hWpos x).ne'
    refine ⟨(fun x ↦ (W x)⁻¹ • g x), hg.trans (.of_forall fun x ↦ ?_),
      hgcompact.smul_left (f := fun x ↦ (W x)⁻¹), hWinv.smul hgsmooth⟩
    change g x = W x • ((W x)⁻¹ • g x)
    rw [smul_smul, mul_inv_cancel₀ (hWpos x).ne', one_smul]
  · rintro ⟨f, hf, hfcompact, hfsmooth⟩
    exact ⟨fun x ↦ W x • f x, hf, hfcompact.smul_left (f := W), hW.smul hfsmooth⟩

/-- Weighted smooth compact sources are dense in restricted `L²` for every globally smooth
strictly positive weight. -/
theorem dense_weighted_backwardSmoothSources (aStar : ℝ) {W : ℝ × Space → ℝ}
    (hW : ContDiff ℝ ∞ W) (hWpos : ∀ x, 0 < W x) :
    Dense {u : Lp ℂ 2 (backwardSourceMeasure aStar) |
      ∃ f : ℝ × Space → ℂ, (u : ℝ × Space → ℂ) =ᵐ[backwardSourceMeasure aStar]
        (fun x ↦ W x • f x) ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f} :=
  (dense_backwardSmoothSources aStar).mono fun _ hu ↦
    (mem_backwardSmoothSources_iff_weighted hW hWpos).mp hu

end NLW

end
