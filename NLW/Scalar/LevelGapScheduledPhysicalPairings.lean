module

public import NLW.Scalar.LevelGapScheduledDriftRows
public import NLW.Scalar.LevelGapScheduledPairings

import NLW.Scalar.LevelGapPhysicalAssembly
import all NLW.Scalar.LevelGapPhysicalEvolution

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PairL²" => WithLp 2 (L² × L²)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

theorem exists_physical_gap_scheduled_pairings_of_dynamics
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ}
    {a b h δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hw : ContDiff ℝ ∞ w)
    (p₁ p₂ : 𝓢(ST, ℂ))
    (V₀ : ℝ → ℝ) (y₀ : Space) (g₁ : ℝ → Fin 3 → Fin 3 → Sc)
    (q : ℝ → GapMatrixShiftKernel)
    (E : ℝ → Fin 2 → Fin 2 → Space → ℝ) (bs : ℝ → Fin 3 → Sc)
    (Q : ℝ → Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (d : ℝ → L² × L²) (v0 : ℝ → PairL²)
    (Eq : ℝ → Fin 2 → Fin 2 → Space → ℝ)
    (hsym : ∀ t i j, g₁ t j i = g₁ t i j)
    (hsplit : ∀ t i j y, (g i j (t, y) : ℂ) = (g i j (t, y₀) : ℂ) + g₁ t i j y) :
    let H := sourceScheduleScale h δ
    let z : ℝ → PairL² := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    let f : ℝ → Fin 2 → Sc := fun t ↦ ![𝓕 (physicalGapSchwartzSlice p₁ t),
      𝓕 (physicalGapSchwartzSlice p₂ t)]
    let g₀ := fun t i j ↦ (g i j (t, y₀) : ℂ)
    let K := fun t ↦ annularHillMatrixKernel (H t) (V₀ (levelGapFastPhase h δ t)) (g₀ t) (g₁ t)
    let M := fun t ↦ annularPhysicalHillAction (H t) (V₀ (levelGapFastPhase h δ t))
      (g₀ t) (g₁ t) (physicalGapSchwartzSlice p₁ t, physicalGapSchwartzSlice p₂ t)
    let Az : ℝ → PairL² := fun t ↦ WithLp.toLp 2
      ((annularRealSchwartzPart (M t).1).toLp 2, (annularRealSchwartzPart (M t).2).toLp 2)
    let B' := fun j ↦ B j ∘ levelPhysicalCoordinates
    let Z₁ := fun x : CT ↦ (H x.1)⁻¹ * w (levelPhysicalCoordinates x)
    let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
    let Bz : ℝ → PairL² := fun t ↦ WithLp.toLp 2 (d t)
    let Qp := fun t ↦ levelGapWeylBlock (Q t)
    (∀ t y, p₁ (t, y) = (Z₁ (scalarSliceMap t y) : ℂ)) →
    (∀ t y, p₂ (t, y) = (Z₂ (scalarSliceMap t y) : ℂ)) →
    (∀ t, ((d t).1 : Space → ℂ) =ᵐ[volume] fun y ↦
      (annularPhysicalDrift B' Z₁ (scalarSliceMap t y) : ℂ)) →
    (∀ t, ((d t).2 : Space → ℂ) =ᵐ[volume] fun y ↦
      (annularPhysicalDrift B' Z₂ (scalarSliceMap t y) : ℂ)) →
    (∀ t i j (x : L²), Q t i j x =ᵐ[volume]
      weylFourierOp (q t).measure (fun z ξ ↦ (q t).amplitude z ξ i j) x) →
    (∀ t i j, Measurable (Function.uncurry fun z ξ ↦ (q t).amplitude z ξ i j)) →
    (∀ t i j, Measurable (E t i j)) →
    (∀ t i j z, 0 ≤ E t i j z) →
    (∀ t i j, Integrable (fun z ↦ E t i j z * (1 + ‖z‖) ^ 2) (K t).measure) →
    (∀ t i j z ξ, ‖(K t).amplitude z ξ i j‖ ≤ E t i j z * (1 + H t * ‖ξ‖) ^ 2) →
    (∀ t i y, bs t i y = (B i (t, y) : ℂ)) →
    (∀ t, Integrable (fun z ↦ levelGapDriftDensity B t z * (1 + ‖z‖) ^ 2)) →
    (∀ t i, (T (physicalGapRow (v0 t) i) : L²) =ᵐ[volume]
      (K t).adjoint.action ((q t).action (fun j ↦ f t j)) i) →
    (∀ t i j, Integrable (fun z ↦ Eq t i j z * japaneseBracket z ^ (2 : ℝ)) (q t).measure) →
    (∀ t i j z ξ, ‖(q t).amplitude z ξ i j‖ ≤ Eq t i j z) →
    ∃ BQz : ℝ → PairL²,
      (∀ t i, (T (physicalGapRow (BQz t) i) : L²) =ᵐ[volume]
        (levelGapTransportKernel B t).action ((q t).action (fun j ↦ f t j)) i) ∧
      (∀ t i, MemLp ((levelGapTransportKernel B t).action
        ((q t).action (fun j ↦ f t j)) i) 2 volume) ∧
      (∀ t ∈ uIcc a b, inner ℝ (Az t) (Qp t (z t)) = inner ℝ (z t) (v0 t)) ∧
      (∀ t ∈ uIcc a b, inner ℝ (Bz t) (Qp t (z t)) = -inner ℝ (z t) (BQz t)) := by
  intro H z f g₀ K M Az B' Z₁ Z₂ Bz Qp hp₁ hp₂ hd₁ hd₂ hQ hq hEm hEn hEi hEa hbs hDi hv0 hEqi hEqa
  have hsmall : ∀ t ∈ uIcc a b, H t ≤ 1 := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht₀ : 0 ≤ t := ha.trans ht.1
    have hexp : Real.exp (-δ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ht₀)
    change h * Real.exp (-δ * t) ≤ 1
    calc
      h * Real.exp (-δ * t) ≤ h * 1 := mul_le_mul_of_nonneg_left hexp hh.le
      _ ≤ 1 := by rw [mul_one]; exact hh₁.le
  have hH : ContDiff ℝ ∞ H := by
    change ContDiff ℝ ∞ (fun t : ℝ ↦ h * Real.exp (-δ * t))
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHinv : ContDiff ℝ ∞ (fun t ↦ (H t)⁻¹) := by
    refine hH.inv ?_
    intro t
    change h * Real.exp (-δ * t) ≠ 0
    exact mul_ne_zero hh.ne' (Real.exp_pos _).ne'
  have hBd (j : Fin 3) : ContDiff ℝ ∞ (B' j) :=
    (hB j).comp levelPhysicalCoordinates.contDiff
  have hwd : ContDiff ℝ ∞ (w ∘ levelPhysicalCoordinates) :=
    hw.comp levelPhysicalCoordinates.contDiff
  have hZ₁ : ContDiff ℝ ∞ Z₁ := (hHinv.comp contDiff_fst).mul hwd
  have hZ₂ : ContDiff ℝ ∞ Z₂ := contDiff_levelGap_transport hBd hwd
  let w₁ : ST → ℝ := fun x ↦ (p₁ x).re
  let w₂ : ST → ℝ := fun x ↦ (p₂ x).re
  have hw₁ : ContDiff ℝ ∞ w₁ := Complex.reCLM.contDiff.comp p₁.smooth'
  have hs₁ (t : ℝ) (y : Space) :
      physicalGapSchwartzSlice p₁ t y = (w₁ (t, y) : ℂ) := by
    simp only [physicalGapSchwartzSlice_apply, w₁, hp₁ t y, Complex.ofReal_re]
  have hs₂ (t : ℝ) (y : Space) :
      physicalGapSchwartzSlice p₂ t y = (w₂ (t, y) : ℂ) := by
    simp only [physicalGapSchwartzSlice_apply, w₂, hp₂ t y, Complex.ofReal_re]
  have hAz (t : ℝ) (i : Fin 2) :
      (T (physicalGapRow (Az t) i) : L²) =ᵐ[volume]
        (K t).action (fun j ↦ f t j) i :=
    fourier_physical_gap_fast_clock_hill_rows (w₁ := w₁) (w₂ := w₂)
      hg hw₁ h δ t V₀ y₀ (g₁ t) (hsym t) (hsplit t)
      (physicalGapSchwartzSlice p₁ t) (physicalGapSchwartzSlice p₂ t) (hs₁ t) (hs₂ t) i
  have hBz (t : ℝ) (i : Fin 2) :
      (T (physicalGapRow (Bz t) i) : L²) =ᵐ[volume]
        (levelGapTransportKernel B t).action (fun j ↦ f t j) i :=
    fourier_physical_gap_scheduled_drift_rows (bs t) (hbs t) p₁ p₂ (hp₁ t) (hp₂ t)
      (fun j ↦ (hBd j).differentiable (by simp))
      (hZ₁.differentiable (by simp)) (hZ₂.differentiable (by simp)) (d t) (hd₁ t) (hd₂ t) i
  exact exists_physical_gap_scheduled_pairings (a := a) (b := b) (δ := δ)
    hh p₁ p₂ V₀ g₀ g₁ q E bs Q Az Bz v0 Eq
    hsmall hQ hq hEm hEn hEi hEa hbs hDi hAz hBz hv0 hEqi hEqa

end NLW
