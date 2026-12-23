module

public import NLW.Radial.WavePacketActualChart

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The chart Laplacian on real Schwartz functions

Lemma 5.5, step 4 of the proof. On a real Schwartz function the chart operator `K` is minus the flat
transverse Laplacian plus the metric terms, computed on the transverse slice through the point.
-/

public section

open Set
open scoped ContDiff SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j
local notation "ê" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The transverse directions in the chart. -/
@[expose] noncomputable def wavePacketTransverse : Plane →L[ℝ] Space :=
  ∑ i : Fin 2, (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (𝕜 := ℝ) i).smulRight (b[i.succ])

theorem wavePacketTransverse_basis (i : Fin 2) : wavePacketTransverse (ê i) = b[i.succ] := by
  rw [wavePacketTransverse, sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The transverse slice through the point `v`, as a function on the plane. -/
@[expose] noncomputable def wavePacketSlice (φ : Space → ℝ) (v : Space) (z : Plane) : ℝ :=
  φ (v + wavePacketTransverse (z - wavePacketAngular v))

theorem contDiff_wavePacketSlice {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : Space) :
    ContDiff ℝ ∞ (wavePacketSlice φ v) :=
  hφ.comp (contDiff_const.add (wavePacketTransverse.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem wavePacketSlice_angular (φ : Space → ℝ) (v : Space) :
    wavePacketSlice φ v (wavePacketAngular v) = φ v := by
  rw [wavePacketSlice, sub_self, map_zero, add_zero]

private theorem fderiv_wavePacketSlice {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : Space)
    (z : Plane) (i : Fin 2) : fderiv ℝ (wavePacketSlice φ v) z (ê i) =
      wavePacketSlice (fun y => fderiv ℝ φ y (b[i.succ])) v z := by
  have h₁ : HasFDerivAt (fun z : Plane => v + wavePacketTransverse (z - wavePacketAngular v))
      wavePacketTransverse z :=
    (wavePacketTransverse.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const _)).const_add v
  have h₂ := ((hφ.differentiable (by simp) _).hasFDerivAt).comp z h₁
  rw [show wavePacketSlice φ v =
    φ ∘ fun z : Plane => v + wavePacketTransverse (z - wavePacketAngular v) from rfl, h₂.fderiv,
    ContinuousLinearMap.comp_apply, wavePacketTransverse_basis]
  rfl

private theorem contDiff_fderiv_basis {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (w : Space) :
    ContDiff ℝ ∞ fun y => fderiv ℝ φ y w :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem hessian_wavePacketSlice {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : Space)
    (z : Plane) (i j : Fin 2) : iteratedFDeriv ℝ 2 (wavePacketSlice φ v) z ![ê i, ê j] =
      wavePacketSlice (fun y => fderiv ℝ (fun y => fderiv ℝ φ y (b[j.succ])) y (b[i.succ])) v z := by
  have h := contDiff_wavePacketSlice hφ v
  have hd : DifferentiableAt ℝ (fderiv ℝ (wavePacketSlice φ v)) z :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have h₁ : iteratedFDeriv ℝ 2 (wavePacketSlice φ v) z ![ê i, ê j] =
      fderiv ℝ (fun z => fderiv ℝ (wavePacketSlice φ v) z (ê j)) z (ê i) := by
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h₁, funext fun z => fderiv_wavePacketSlice hφ v z j,
    fderiv_wavePacketSlice (contDiff_fderiv_basis hφ _) v z i]

private theorem wavePacketY_apply_real {f : S} {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {c : ℂ} (hf : ∀ y, f y = c * (φ y : ℂ)) (j : Fin 2) (v : Space) :
    wavePacketY j f v = (-Complex.I * c) * ((fderiv ℝ φ v (b[j.succ]) : ℝ) : ℂ) := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp v
    (hφ.differentiable (by simp) v).hasFDerivAt).const_mul c)
  have hf' : (f : Space → ℂ) = fun y => c * (Complex.ofRealCLM ∘ φ) y := funext hf
  change FM (waveMomentumSymbol (b[j.succ])) f v = _
  rw [wavePacket_momentum_apply, hf', h.fderiv]
  simp
  ring

/-- Lemma 5.5, step 4 of the proof: the chart operator on a real Schwartz function at a point,
through the derivatives of its transverse slice. -/
theorem wavePacketLaplacian_apply_real {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R) {f : S}
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ∀ y, f y = (φ y : ℂ)) (v : Space) :
    let h := wavePacketSlice φ v
    let z := wavePacketAngular v
    wavePacketLaplacian R d f v = ((-(Laplacian.laplacian h z) +
      ((∑ i, ∑ j, extendedChartMetricCoefficient R d (.second i j) z *
          iteratedFDeriv ℝ 2 h z ![ê i, ê j]) +
        (∑ i, extendedChartMetricCoefficient R d (.first i) z * fderiv ℝ h z (ê i)) +
        extendedChartMetricCoefficient R d .zeroth z * h z) : ℝ) : ℂ) := by
  intro h z
  have hf₁ : ∀ y, f y = 1 * (φ y : ℂ) := fun y => by rw [one_mul, hf y]
  have h₁ (j : Fin 2) (y : Space) : wavePacketY j f y =
      -Complex.I * ((fderiv ℝ φ y (b[j.succ]) : ℝ) : ℂ) := by
    rw [wavePacketY_apply_real hφ hf₁, mul_one]
  have h₂ (i j : Fin 2) : wavePacketY i (wavePacketY j f) v =
      -((iteratedFDeriv ℝ 2 h z ![ê i, ê j] : ℝ) : ℂ) := by
    rw [wavePacketY_apply_real (contDiff_fderiv_basis hφ _) (h₁ j) i v,
      hessian_wavePacketSlice hφ v z i j, wavePacketSlice_angular,
      show -Complex.I * -Complex.I = -1 by rw [neg_mul_neg, Complex.I_mul_I], neg_one_mul]
  have h₃ (j : Fin 2) : Complex.I * wavePacketY j f v = ((fderiv ℝ h z (ê j) : ℝ) : ℂ) := by
    rw [h₁, fderiv_wavePacketSlice hφ v z j, wavePacketSlice_angular, ← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul]
  have hc (t : ChartMetricTerm) (g : S) :
      CM (liftedWaveMetricCoefficient wavePacketAngular R d t) g v =
        ((extendedChartMetricCoefficient R d t z : ℝ) : ℂ) * g v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (hasTemperateGrowth_liftedWaveMetricCoefficient wavePacketAngular
        norm_wavePacketAngular_le hd hR t)]
    rfl
  have hK : wavePacketK f v = ((-(Laplacian.laplacian h z) : ℝ) : ℂ) := by
    change wavePacketY 0 (wavePacketY 0 f) v + wavePacketY 1 (wavePacketY 1 f) v = _
    have hl : Laplacian.laplacian h z = ∑ i, iteratedFDeriv ℝ 2 h z ![ê i, ê i] :=
      congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h ê) z
    rw [h₂, h₂, hl, Fin.sum_univ_two]
    push_cast
    ring
  have h₄ (i j : Fin 2) : wavePacketWord (.second i j) f v =
      ((iteratedFDeriv ℝ 2 h z ![ê i, ê j] : ℝ) : ℂ) := by
    change -(wavePacketY i (wavePacketY j f) v) = _
    rw [h₂, neg_neg]
  have h₅ (i : Fin 2) : wavePacketWord (.first i) f v = ((fderiv ℝ h z (ê i) : ℝ) : ℂ) := h₃ i
  have h₆ : wavePacketWord .zeroth f v = ((h z : ℝ) : ℂ) := by
    change f v = _
    rw [hf, show h z = φ v from wavePacketSlice_angular φ v]
  have hE : wavePacketMetric wavePacketAngular R d f v =
      ∑ t, ((extendedChartMetricCoefficient R d (wavePacketTerm t) z : ℝ) : ℂ) *
        wavePacketWord (wavePacketTerm t) f v := by
    rw [wavePacketMetric, LinearMap.sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun t _ => hc _ _
  change wavePacketK f v + wavePacketMetric wavePacketAngular R d f v = _
  rw [hK, hE, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [wavePacketTerm, h₄, h₅, h₆, Finset.univ_unique, Finset.sum_singleton]
  push_cast
  ring

end NLW
