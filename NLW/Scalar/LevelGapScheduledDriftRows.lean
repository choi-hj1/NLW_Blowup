module

public import NLW.Scalar.LevelGapPhysicalAssembly
public import NLW.Scalar.LevelPhysicalGapEnergy
public import NLW.Scalar.LevelGapPhysicalInterval

import all NLW.Scalar.LevelGapPhysicalEvolution
import Mathlib.Tactic.FinCases

public section

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform SchwartzMap Matrix

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

theorem fourier_physical_gap_scheduled_drift_rows
    {B : Fin 3 → ST → ℝ} {Z₁ Z₂ : ScalarCoordinates 3 → ℝ} {t : ℝ}
    (bs : Fin 3 → Sc) (hbs : ∀ i y, bs i y = (B i (t, y) : ℂ))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ y, p₁ (t, y) = (Z₁ (scalarSliceMap t y) : ℂ))
    (hp₂ : ∀ y, p₂ (t, y) = (Z₂ (scalarSliceMap t y) : ℂ))
    (hB : ∀ i, Differentiable ℝ (B i ∘ levelPhysicalCoordinates))
    (hZ₁ : Differentiable ℝ Z₁) (hZ₂ : Differentiable ℝ Z₂)
    (d : L² × L²)
    (hd₁ : (d.1 : Space → ℂ) =ᵐ[volume] fun y ↦
      (annularPhysicalDrift (fun i ↦ B i ∘ levelPhysicalCoordinates) Z₁
        (scalarSliceMap t y) : ℂ))
    (hd₂ : (d.2 : Space → ℂ) =ᵐ[volume] fun y ↦
      (annularPhysicalDrift (fun i ↦ B i ∘ levelPhysicalCoordinates) Z₂
        (scalarSliceMap t y) : ℂ)) :
    let f : Fin 2 → Sc := ![𝓕 (physicalGapSchwartzSlice p₁ t),
      𝓕 (physicalGapSchwartzSlice p₂ t)]
    ∀ i : Fin 2,
      (Lp.fourierTransformₗᵢ Space ℂ (physicalGapRow (WithLp.toLp 2 d) i) : L²)
        =ᵐ[volume] (levelGapTransportKernel B t).action (fun j ↦ f j) i := by
  let B' : Fin 3 → ScalarCoordinates 3 → ℝ := fun i ↦ B i ∘ levelPhysicalCoordinates
  have hbs' : ∀ i y, bs i y = (B' i (scalarSliceMap t y) : ℂ) := by
    intro i y
    simpa only [B', Function.comp_apply, levelPhysicalCoordinates_scalarSliceMap]
      using hbs i y
  have hcomponent (Z : ScalarCoordinates 3 → ℝ) (hZ : Differentiable ℝ Z)
      (p : 𝓢(ST, ℂ)) (hp : ∀ y, p (t, y) = (Z (scalarSliceMap t y) : ℂ))
      (w : L²)
      (hw : (w : Space → ℂ) =ᵐ[volume] fun y ↦
        (annularPhysicalDrift B' Z (scalarSliceMap t y) : ℂ)) :
      w = (adjointSpatialDriftSlice bs (physicalGapSchwartzSlice p t)).toLp 2 := by
    have hv : ∀ y, physicalGapSchwartzSlice p t y = (Z (scalarSliceMap t y) : ℂ) :=
      fun y ↦ (physicalGapSchwartzSlice_apply p t y).trans (hp y)
    have hpoint : ∀ y, adjointSpatialDriftSlice bs (physicalGapSchwartzSlice p t) y =
        (annularPhysicalDrift B' Z (scalarSliceMap t y) : ℂ) := by
      intro y
      exact adjointSpatialDriftSlice_eq_annularPhysicalDrift
        t y (fun k ↦ (hB k).differentiableAt) hZ.differentiableAt hbs' hv
    have hcoe :
        (((adjointSpatialDriftSlice bs (physicalGapSchwartzSlice p t)).toLp 2 :
            L²) : Space → ℂ) =ᵐ[volume]
          adjointSpatialDriftSlice bs (physicalGapSchwartzSlice p t) :=
      (adjointSpatialDriftSlice bs (physicalGapSchwartzSlice p t)).coeFn_toLp
        two_ne_zero volume
    apply Lp.ext
    exact hw.trans ((Filter.EventuallyEq.of_eq (funext hpoint)).symm.trans hcoe.symm)
  let v₁ := physicalGapSchwartzSlice p₁ t
  let v₂ := physicalGapSchwartzSlice p₂ t
  have hd : d = ((adjointSpatialDriftSlice bs v₁).toLp 2,
      (adjointSpatialDriftSlice bs v₂).toLp 2) :=
    Prod.ext (hcomponent Z₁ hZ₁ p₁ hp₁ d.1 hd₁) (hcomponent Z₂ hZ₂ p₂ hp₂ d.2 hd₂)
  have hf : (fun j : Fin 2 ↦ (𝓕 ((![v₁, v₂] : Fin 2 → Sc) j) : Sc)) =
      (![𝓕 v₁, 𝓕 v₂] : Fin 2 → Sc) := by
    funext j
    fin_cases j <;> rfl
  dsimp only
  intro i
  rw [hd]
  change (𝓕 (physicalGapRow (WithLp.toLp 2
    ((adjointSpatialDriftSlice bs v₁).toLp 2,
     (adjointSpatialDriftSlice bs v₂).toLp 2)) i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action
        (fun j ↦ ((![𝓕 v₁, 𝓕 v₂] : Fin 2 → Sc) j : Space → ℂ)) i
  rw [← hf]
  exact fourier_level_gap_transport_rows bs hbs v₁ v₂ i

end NLW
