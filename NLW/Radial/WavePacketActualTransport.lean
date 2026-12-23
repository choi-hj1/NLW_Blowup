module

public import NLW.Radial.WavePacketActualVector
public import NLW.Radial.WavePacketActualFlux

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pullbacks of derivatives along the translations and rotations

Lemma 5.5, step 4 of the proof. The pullback to a chart of the derivative of a field along a
translation of the line or a scaled rotation of the sphere is a derivative of first order of the
pullback of the field, up to a term of order zero from the half density. The coefficients of the
operator of first order have derivatives bounded uniformly in the chart and in the radius.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j

/-- The coefficients of the field of a flow, extended to the whole space of the chart. -/
@[expose] noncomputable def wavePacketCoefficient (p : UnitSphere) (R a : ℝ) (v : Space) :
    Fin 3 → Space → ℂ :=
  Fin.cons (fun _ => (a : ℂ)) fun j : Fin 2 => fun y =>
    ((wavePacketTangent p v (wavePacketDiskCutoff (R⁻¹ • wavePacketAngular y) •
      wavePacketGraph (R⁻¹ • wavePacketAngular y)) j.castSucc : ℝ) : ℂ)

private noncomputable def tangentMap (p : UnitSphere) (v : Space) (j : Fin 3) : Space →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp
    ((sphereFrame p).toContinuousLinearEquiv.toContinuousLinearMap.comp ((smallCross v).comp
      (sphereFrame p).symm.toContinuousLinearEquiv.toContinuousLinearMap)))

private theorem tangentMap_apply (p : UnitSphere) (v w : Space) (j : Fin 3) :
    tangentMap p v j w = ((wavePacketTangent p v w j : ℝ) : ℂ) := rfl

private theorem norm_tangentMap_le (p : UnitSphere) {v : Space} (hv : ‖v‖ ≤ 1) (j : Fin 3) :
    ‖tangentMap p v j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [tangentMap_apply, Complex.norm_real]
  exact (PiLp.norm_apply_le _ j).trans ((norm_wavePacketTangent_le p v w).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))

private theorem contDiff_cutGraph :
    ContDiff ℝ ∞ fun ζ : Plane => wavePacketDiskCutoff ζ • wavePacketGraph ζ :=
  contDiff_wavePacketDiskCutoff_smul fun _ h => contDiffAt_wavePacketGraph h

private theorem norm_iteratedFDeriv_const_le (a : ℂ) (i : ℕ) (y : Space) :
    ‖iteratedFDeriv ℝ i (fun _ : Space => a) y‖ ≤ ‖a‖ := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hi, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

/-- The coefficients have derivatives bounded uniformly in the chart, the radius and the
flow. -/
theorem exists_wavePacketCoefficient_jets (n : ℕ) : ∃ B ≥ (1 : ℝ), ∀ {p : UnitSphere} {R a : ℝ}
    {v : Space}, 1 ≤ R → |a| ≤ 1 → ‖v‖ ≤ 1 → ∀ j, ∀ i ≤ n, ∀ y,
      ‖iteratedFDeriv ℝ i (wavePacketCoefficient p R a v j) y‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_wavePacket_scaled_jets contDiff_cutGraph
    (hasCompactSupport_wavePacketDiskCutoff.smul_right) n
  refine ⟨max 1 B, le_max_left _ _, fun {p R a v} hR ha hv j i hi y => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · refine (norm_iteratedFDeriv_const_le (a : ℂ) i y).trans ?_
    rw [Complex.norm_real]
    exact le_max_of_le_left ha
  · refine (hb (tangentMap p v j.castSucc) hR i hi y).trans (le_max_of_le_right ?_)
    exact mul_le_of_le_one_left hB (norm_tangentMap_le p hv _)

theorem hasTemperateGrowth_wavePacketCoefficient {p : UnitSphere} {R a : ℝ} {v : Space}
    (hR : 1 ≤ R) (ha : |a| ≤ 1) (hv : ‖v‖ ≤ 1) (j : Fin 3) :
    (wavePacketCoefficient p R a v j).HasTemperateGrowth := by
  refine ⟨?_, fun n => ?_⟩
  · refine Fin.cases contDiff_const (fun j => ?_) j
    exact (tangentMap p v j.castSucc).contDiff.comp (contDiff_cutGraph.comp
      (R⁻¹ • wavePacketAngular : Space →L[ℝ] Plane).contDiff)
  · obtain ⟨B, _, hb⟩ := exists_wavePacketCoefficient_jets n
    exact ⟨0, B, fun y => by simpa only [pow_zero, mul_one] using hb hR ha hv j n le_rfl y⟩

theorem conj_wavePacketCoefficient (p : UnitSphere) (R a : ℝ) (v : Space) (j : Fin 3) (y : Space) :
    conj (wavePacketCoefficient p R a v j y) = wavePacketCoefficient p R a v j y := by
  refine Fin.cases ?_ (fun j => ?_) j
  exacts [Complex.conj_ofReal _, Complex.conj_ofReal _]

/-- Near the center of the chart the coefficients are the components of the field. -/
theorem wavePacketCoefficient_eq {p : UnitSphere} {R a : ℝ} {v y : Space} (hR : 0 < R)
    (hy : 2 * ‖wavePacketAngular y‖ ≤ R) (j : Fin 3) :
    wavePacketCoefficient p R a v j y = (wavePacketVector p R a v y j : ℂ) := by
  have h : wavePacketDiskCutoff (R⁻¹ • wavePacketAngular y) = 1 := by
    refine wavePacketDiskCutoff_eq_one ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_iff₀ hR]
    linarith only [hy]
  refine Fin.cases rfl (fun j => ?_) j
  change ((wavePacketTangent p v (wavePacketDiskCutoff (R⁻¹ • wavePacketAngular y) •
    wavePacketGraph (R⁻¹ • wavePacketAngular y)) j.castSucc : ℝ) : ℂ) = _
  rw [h, one_smul]
  fin_cases j <;> rfl

private theorem sum_components (w : Space) : ∑ j, w j • b[j] = w := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- The pullback of the derivative of a field along a flow. -/
theorem norm_wavePacketPullback_deriv_sub_le {p : UnitSphere} {R a B : ℝ} {v y : Space}
    (hR : 0 < R) (hy : 2 * ‖wavePacketAngular y‖ < R) (ha : |a| ≤ 1) (hv : ‖v‖ ≤ 1)
    (hB : ‖fderiv ℝ (wavePacketHalfDensity R) y‖ ≤ B) {b : Space → ℝ} (hb : b =ᶠ[𝓝 y] 1)
    {f : ℝ × Space → ℝ} (hf : ContDiff ℝ ∞ f) {u : S}
    (hu : ∀ y, u y = (wavePacketPullback p R b f y : ℂ)) :
    ‖(wavePacketPullback p R b (wavePacketFlowDeriv R a v f) y : ℂ) -
      ∑ j, wavePacketCoefficient p R a v j y * fderiv ℝ u y (b[j])‖ ≤ 3 * B * ‖u y‖ := by
  let w := wavePacketVector p R a v y
  let z : ℝ × Space := (y 0, wavePacketDirection p R y)
  have hyR : ‖wavePacketAngular y‖ < R := by linarith only [hy, norm_nonneg (wavePacketAngular y)]
  have hline : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y)
  have h₀ : y + (0 : ℝ) • w = y := by rw [zero_smul, add_zero]
  have hJ : HasDerivAt (fun s : ℝ => wavePacketHalfDensity R (y + s • w))
      (fderiv ℝ (wavePacketHalfDensity R) y w) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := wavePacketHalfDensity R)
      (l' := fderiv ℝ (wavePacketHalfDensity R) y) (f := fun s : ℝ => y + s • w) ?_ hline
    rw [h₀]
    exact ((contDiffAt_wavePacketHalfDensity hyR).differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt (fun s : ℝ => ((y + s • w) 0, wavePacketDirection p R (y + s • w)))
      ((a, R⁻¹ • smallCross v (wavePacketDirection p R y)) : ℝ × Space) 0 :=
    ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hline).prodMk
      (hasDerivAt_wavePacketDirection hR hyR)
  have hF : HasDerivAt (fun s : ℝ => f ((y + s • w) 0, wavePacketDirection p R (y + s • w)))
      (wavePacketFlowDeriv R a v f z) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := f) (l' := fderiv ℝ f z)
      (f := fun s : ℝ => ((y + s • w) 0, wavePacketDirection p R (y + s • w))) ?_ hp
    rw [h₀]
    exact ((hf.differentiable (by simp)) z).hasFDerivAt
  have h₁ := (hJ.mul hF).ofReal_comp
  have h₂ : HasDerivAt (fun s : ℝ => u (y + s • w)) (fderiv ℝ u y w) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := u) (l' := fderiv ℝ u y)
      (f := fun s : ℝ => y + s • w) ?_ hline
    rw [h₀]
    exact u.differentiableAt.hasFDerivAt
  have hloc : (fun s : ℝ => u (y + s • w)) =ᶠ[𝓝 0] fun s : ℝ =>
      ((wavePacketHalfDensity R (y + s • w) *
        f ((y + s • w) 0, wavePacketDirection p R (y + s • w)) : ℝ) : ℂ) := by
    have ht : Tendsto (fun s : ℝ => y + s • w) (𝓝 0) (𝓝 y) := by
      have := hline.continuousAt.tendsto
      rwa [h₀] at this
    filter_upwards [ht.eventually hb] with s hs
    rw [hu, wavePacketPullback, hs, Pi.one_apply, one_mul]
  have hd := (h₂.congr_of_eventuallyEq hloc.symm).unique h₁
  have hsum : ∑ j, wavePacketCoefficient p R a v j y * fderiv ℝ u y (b[j]) = fderiv ℝ u y w := by
    conv_rhs => rw [← sum_components w, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wavePacketCoefficient_eq hR hy.le, map_smul, Complex.real_smul]
  have hone := one_le_wavePacketHalfDensity hR hyR
  have hBn : 0 ≤ B := (norm_nonneg _).trans hB
  have hw : ‖w‖ ≤ 3 := norm_wavePacketVector_le hR hyR ha hv
  rw [hsum, hd, h₀, hu, wavePacketPullback, wavePacketPullback, hb.self_of_nhds, Pi.one_apply,
    one_mul, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real]
  change ‖wavePacketHalfDensity R y * wavePacketFlowDeriv R a v f z -
    (fderiv ℝ (wavePacketHalfDensity R) y w * f z +
      wavePacketHalfDensity R y * wavePacketFlowDeriv R a v f z)‖ ≤
    3 * B * ‖wavePacketHalfDensity R y * f z‖
  rw [sub_add_cancel_right, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg (zero_le_one.trans hone),
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    _ ≤ B * 3 := ((fderiv ℝ (wavePacketHalfDensity R) y).le_opNorm w).trans
      (mul_le_mul hB hw (norm_nonneg _) hBn)
    _ ≤ 3 * B * wavePacketHalfDensity R y := by
      rw [mul_comm B]
      exact le_mul_of_one_le_right (by positivity) hone

end NLW
