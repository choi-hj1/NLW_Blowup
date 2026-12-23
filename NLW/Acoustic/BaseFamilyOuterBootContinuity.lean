module

public import NLW.Acoustic.BaseFamilyOuterBootBulk

import Mathlib.Tactic.FunProp

/-! # Continuity of the outgoing densities and fluxes

Joint continuity of the corrected density of (4.30), of its fluxes and of their derivatives in the
coefficients and differentiated fields.
-/

public section

namespace NLW

open scoped BigOperators

variable {ι X : Type*} [Fintype ι] [TopologicalSpace X] {s : Set X}

theorem continuousOn_bootForm {S : X → ι → ι → ℝ} {u v : X → ι → ℝ} (hS : ContinuousOn S s)
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ bootForm (S x) (u x) (v x)) s :=
  Continuous.comp_continuousOn (g := fun p : (ι → ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
    bootForm p.1 p.2.1 p.2.2) (f := fun x ↦ (S x, u x, v x)) continuous_bootForm
    (hS.prodMk (hu.prodMk hv))

theorem continuous_bootLen : Continuous (bootLen : (ι → ℝ) → ℝ) := by
  unfold bootLen
  fun_prop

theorem continuous_bootLen₂ : Continuous (bootLen₂ : (Fin 2 → ι → ℝ) → ℝ) := by
  unfold bootLen₂
  fun_prop

theorem continuousOn_bootDensity {A : X → ℝ} {S : X → ι → ι → ℝ} {W : X → ι → ℝ}
    {P : X → Fin 2 → ι → ℝ} (hA : ContinuousOn A s) (hS : ContinuousOn S s)
    (hW : ContinuousOn W s) (hP : ContinuousOn P s) :
    ContinuousOn (fun x ↦ bootDensity (A x) (S x) (W x) (P x)) s := by
  have hPv (v : Fin 2) : ContinuousOn (fun x ↦ P x v) s :=
    (continuous_apply v).comp_continuousOn hP
  have h₁ := continuousOn_bootForm hS hW hW
  have h₂ (v : Fin 2) := continuousOn_bootForm hS (hPv v) (hPv v)
  unfold bootDensity
  fun_prop

private theorem scalar_densityTime {A As f₁ f₂ f₃ : X → ℝ} {f₄ f₅ : Fin 2 → X → ℝ}
    (hA : ContinuousOn A s) (hAs : ContinuousOn As s) (h₁ : ContinuousOn f₁ s)
    (h₂ : ContinuousOn f₂ s) (h₃ : ContinuousOn f₃ s) (h₄ : ∀ v, ContinuousOn (f₄ v) s)
    (h₅ : ∀ v, ContinuousOn (f₅ v) s) :
    ContinuousOn (fun x ↦ As x * f₁ x + A x * (f₂ x + 2 * f₃ x) +
      ∑ v, (f₄ v x + 2 * f₅ v x)) s := by
  fun_prop

private theorem scalar_fluxSpace {η : Fin 2 → ℝ} {T dT e e' f₁ f₅ f₆ : X → ℝ}
    {f₂ f₇ f₈ f₉ : Fin 2 → X → ℝ} (hT : ContinuousOn T s) (hdT : ContinuousOn dT s)
    (he : ContinuousOn e s) (he' : ContinuousOn e' s) (h₁ : ContinuousOn f₁ s)
    (h₅ : ContinuousOn f₅ s) (h₆ : ContinuousOn f₆ s) (h₂ : ∀ v, ContinuousOn (f₂ v) s)
    (h₇ : ∀ v, ContinuousOn (f₇ v) s) (h₈ : ∀ v, ContinuousOn (f₈ v) s)
    (h₉ : ∀ v, ContinuousOn (f₉ v) s) :
    ContinuousOn (fun x ↦ dT x * f₁ x + T x * (f₅ x + 2 * f₆ x) +
      (e' x * ∑ v, η v * f₂ v x + e x * ∑ v, η v * (f₇ v x + f₈ v x + f₉ v x))) s := by
  fun_prop

theorem continuousOn_bootDensityTime{A As : X → ℝ} {S Ss : X → ι → ι → ℝ} {W Wt : X → ι → ℝ}
    {P Pt : X → Fin 2 → ι → ℝ} (hA : ContinuousOn A s) (hAs : ContinuousOn As s)
    (hS : ContinuousOn S s) (hSs : ContinuousOn Ss s) (hW : ContinuousOn W s)
    (hWt : ContinuousOn Wt s) (hP : ContinuousOn P s) (hPt : ContinuousOn Pt s) :
    ContinuousOn (fun x ↦ bootDensityTime (A x) (As x) (S x) (Ss x) (W x) (Wt x) (P x) (Pt x)) s := by
  have hPv (v : Fin 2) : ContinuousOn (fun x ↦ P x v) s :=
    (continuous_apply v).comp_continuousOn hP
  have hPtv (v : Fin 2) : ContinuousOn (fun x ↦ Pt x v) s :=
    (continuous_apply v).comp_continuousOn hPt
  have h₁ := continuousOn_bootForm hS hW hW
  have h₂ := continuousOn_bootForm hSs hW hW
  have h₃ := continuousOn_bootForm hS hW hWt
  have h₄ (v : Fin 2) := continuousOn_bootForm hSs (hPv v) (hPv v)
  have h₅ (v : Fin 2) := continuousOn_bootForm hS (hPv v) (hPtv v)
  exact scalar_densityTime hA hAs h₁ h₂ h₃ h₄ h₅

theorem continuousOn_bootFlux {ε : ℝ} {T d : X → ℝ} {η : Fin 2 → ℝ} {S : X → ι → ι → ℝ}
    {W : X → ι → ℝ} {P : X → Fin 2 → ι → ℝ} (hT : ContinuousOn T s) (hd : ContinuousOn d s)
    (hS : ContinuousOn S s) (hW : ContinuousOn W s) (hP : ContinuousOn P s) :
    ContinuousOn (fun x ↦ bootFlux ε (T x) (d x) η (S x) (W x) (P x)) s := by
  have hPv (v : Fin 2) : ContinuousOn (fun x ↦ P x v) s :=
    (continuous_apply v).comp_continuousOn hP
  have h₁ := continuousOn_bootForm hS hW hW
  have h₂ (v : Fin 2) := continuousOn_bootForm hS hW (hPv v)
  have h₃ := hd.div_const ε
  unfold bootFlux
  fun_prop

theorem continuousOn_bootFluxSpace {ε : ℝ} {T dT d dd : X → ℝ} {η : Fin 2 → ℝ}
    {S DS : X → ι → ι → ℝ} {W DW : X → ι → ℝ} {P DP : X → Fin 2 → ι → ℝ}
    (hT : ContinuousOn T s) (hdT : ContinuousOn dT s) (hd : ContinuousOn d s)
    (hdd : ContinuousOn dd s) (hS : ContinuousOn S s) (hDS : ContinuousOn DS s)
    (hW : ContinuousOn W s) (hDW : ContinuousOn DW s) (hP : ContinuousOn P s)
    (hDP : ContinuousOn DP s) :
    ContinuousOn (fun x ↦ bootFluxSpace ε (T x) (dT x) (d x) (dd x) η (S x) (DS x) (W x) (DW x)
      (P x) (DP x)) s := by
  have hPv (v : Fin 2) : ContinuousOn (fun x ↦ P x v) s :=
    (continuous_apply v).comp_continuousOn hP
  have hDPv (v : Fin 2) : ContinuousOn (fun x ↦ DP x v) s :=
    (continuous_apply v).comp_continuousOn hDP
  have h₁ := continuousOn_bootForm hS hW hW
  have h₂ (v : Fin 2) := continuousOn_bootForm hS hW (hPv v)
  have h₃ := hd.div_const ε
  have h₄ := hdd.div_const ε
  have h₅ := continuousOn_bootForm hDS hW hW
  have h₆ := continuousOn_bootForm hS hW hDW
  have h₇ (v : Fin 2) := continuousOn_bootForm hDS hW (hPv v)
  have h₈ (v : Fin 2) := continuousOn_bootForm hS (hPv v) hDW
  have h₉ (v : Fin 2) := continuousOn_bootForm hS hW (hDPv v)
  exact scalar_fluxSpace hT hdT h₃ h₄ h₁ h₅ h₆ h₂ h₇ h₈ h₉

end NLW
