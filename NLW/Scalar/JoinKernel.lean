module

public import NLW.Scalar.AbsoluteConvolution
public import Mathlib.Analysis.Distribution.FourierMultiplier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Finite-radius kernels for joined Fourier multipliers -/

public section

open FourierTransform MeasureTheory Set
open scoped ComplexConjugate ContDiff Convolution FourierTransform Pointwise RealInnerProductSpace
  SchwartzMap Topology

namespace NLW

/-- Every positive radius has a real even Schwartz cutoff with topological support inside the prescribed open ball
and equal to one near the origin. -/
theorem exists_join_cutoff {r : ℝ} (hr : 0 < r) :
    ∃ χ : 𝓢(Space, ℂ),
      (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] (fun _ => 1) ∧
      tsupport (χ : Space → ℂ) ⊆ Metric.ball 0 r ∧
      Function.Even χ ∧ (∀ x, (χ x).im = 0) := by
  let b : ContDiffBump (0 : Space) :=
    ⟨r / 2 / 2, r / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  have hb : HasCompactSupport (Complex.ofRealCLM ∘ (b : Space → ℝ)) :=
    b.hasCompactSupport.comp_left rfl
  let χ := hb.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hχ (x : Space) : χ x = (b x : ℂ) := rfl
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0 : Space) (half_pos (half_pos hr))] with x hx
    rw [hχ, b.one_of_mem_closedBall hx, Complex.ofReal_one]
  · have hs : tsupport (χ : Space → ℂ) ⊆ Metric.closedBall 0 (r / 2) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      by_contra hxball
      have hd : b.rOut ≤ dist x 0 := le_of_lt (not_le.mp hxball)
      exact hx (by rw [hχ, b.zero_of_le_dist hd, Complex.ofReal_zero])
    exact hs.trans (Metric.closedBall_subset_ball (half_lt_self hr))
  · intro x
    rw [hχ, hχ, b.neg]
  · intro x
    rw [hχ, Complex.ofReal_im]

/-- The Schwartz Fourier transform preserves evenness. -/
theorem even_fourier_of_even {χ : 𝓢(Space, ℂ)} (hχ : Function.Even χ) :
    Function.Even (𝓕 χ : 𝓢(Space, ℂ)) := by
  intro ξ
  rw [SchwartzMap.fourier_coe]
  let A := LinearIsometryEquiv.neg ℝ (E := Space)
  have hcomp : (χ : Space → ℂ) ∘ A = χ := funext hχ
  exact (Real.fourier_comp_linearIsometry A (χ : Space → ℂ) ξ).symm.trans
    (congrFun (congrArg (fun f : Space → ℂ => 𝓕 f) hcomp) ξ)

/-- The Fourier transform of a real even cutoff is real at every frequency. -/
theorem im_fourier_eq_zero_of_real_even {χ : 𝓢(Space, ℂ)} (he : Function.Even χ)
    (hr : ∀ x, (χ x).im = 0) (ξ : Space) : ((𝓕 χ) ξ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have hconj : 𝓕 (χ : Space → ℂ) (-ξ) = conj (𝓕 (χ : Space → ℂ) ξ) := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    have hx : conj (χ x) = χ x := Complex.conj_eq_iff_im.mpr (hr x)
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, map_neg, hx,
      Complex.conj_ofReal, Complex.conj_I, inner_neg_right, mul_neg, Complex.ofReal_neg,
      neg_mul]
  rw [SchwartzMap.fourier_coe, ← hconj]
  exact even_fourier_of_even he ξ

/-- Frequency convolution with the Fourier transform of a cutoff corresponds to
multiplication by the cutoff on the physical inverse kernel. -/
theorem fourierInv_complexConvolution_fourier_cutoff (χ : 𝓢(Space, ℂ))
    {p : Space → ℂ} (hp : Integrable p) (x : Space) :
    𝓕⁻ (complexConvolution (𝓕 (χ : Space → ℂ)) p) x = χ x * 𝓕⁻ p x := by
  have hK : Integrable (𝓕 (χ : Space → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 χ).integrable
  rw [fourierInv_complexConvolution hK hp, ← SchwartzMap.fourier_coe,
    ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]

/-- Truncating in physical space confines the inverse kernel to the support of the cutoff. -/
theorem tsupport_fourierInv_complexConvolution_fourier_cutoff_subset
    (χ : 𝓢(Space, ℂ)) {p : Space → ℂ} (hp : Integrable p) :
    tsupport (𝓕⁻ (complexConvolution (𝓕 (χ : Space → ℂ)) p)) ⊆
      tsupport (χ : Space → ℂ) := by
  rw [funext (fourierInv_complexConvolution_fourier_cutoff χ hp)]
  exact tsupport_mul_subset_left

private noncomputable def joinKernel (χ p : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ (𝓕⁻ p)

private theorem joinKernel_apply (χ p : 𝓢(Space, ℂ)) (x : Space) :
    joinKernel χ p x = χ x * 𝓕⁻ (p : Space → ℂ) x := by
  rw [joinKernel, SchwartzMap.pairing_apply_apply, SchwartzMap.fourierInv_coe]
  rfl

private theorem fourier_joinKernel (χ p : 𝓢(Space, ℂ)) :
    ((𝓕 (joinKernel χ p) : 𝓢(Space, ℂ)) : Space → ℂ) =
      complexConvolution (𝓕 (χ : Space → ℂ)) p := by
  let c := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 χ) p
  have hc (x : Space) : c x = complexConvolution (𝓕 (χ : Space → ℂ)) p x := by
    rw [complexConvolution_eq, ← SchwartzMap.fourier_coe]
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 χ) p x
  have hinv : 𝓕⁻ c = joinKernel χ p := by
    ext x
    rw [SchwartzMap.fourierInv_coe, funext hc, joinKernel_apply]
    exact fourierInv_complexConvolution_fourier_cutoff χ p.integrable x
  rw [← hinv, fourier_fourierInv_eq]
  exact funext hc

/-- For a smooth compactly supported symbol, the joined symbol is the Fourier transform
of the physical kernel after multiplication by the cutoff. -/
theorem fourier_mul_fourierInv_eq_join (χ : 𝓢(Space, ℂ)) {p : Space → ℂ}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) :
    𝓕 (fun y => χ y * 𝓕⁻ p y) = complexConvolution (𝓕 (χ : Space → ℂ)) p := by
  let ps := hpc.toSchwartzMap hp
  have hk : (joinKernel χ ps : Space → ℂ) = fun y => χ y * 𝓕⁻ p y :=
    funext (joinKernel_apply χ ps)
  rw [← hk, ← SchwartzMap.fourier_coe]
  exact fourier_joinKernel χ ps

/-- When the uncut symbol is Schwartz, the joined Fourier multiplier on a Schwartz test
is convolution with the physical inverse kernel multiplied by the cutoff. -/
theorem fourierMultiplier_join_apply_schwartz (χ p u : 𝓢(Space, ℂ)) (x : Space) :
    SchwartzMap.fourierMultiplierCLM ℂ (complexConvolution (𝓕 (χ : Space → ℂ)) p) u x =
      complexConvolution (fun y => χ y * 𝓕⁻ (p : Space → ℂ) y) u x := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  let k := joinKernel χ p
  have hmul :
      SchwartzMap.smulLeftCLM ℂ (𝓕 k : 𝓢(Space, ℂ)) (𝓕 u) =
        SchwartzMap.pairing B (𝓕 k) (𝓕 u) := by
    ext y
    rw [SchwartzMap.smulLeftCLM_apply_apply (𝓕 k).hasTemperateGrowth,
      SchwartzMap.pairing_apply_apply]
    rfl
  have hk : (k : Space → ℂ) = fun y => χ y * 𝓕⁻ (p : Space → ℂ) y :=
    funext (joinKernel_apply χ p)
  rw [← fourier_joinKernel, SchwartzMap.fourierMultiplierCLM_apply]
  change (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (𝓕 k : 𝓢(Space, ℂ)) (𝓕 u))) x = _
  rw [hmul, ← SchwartzMap.fourier_convolution, fourierInv_fourier_eq,
    SchwartzMap.convolution_apply, ← complexConvolution_eq, hk]

/-- A smooth compactly supported symbol gives the same physical convolution formula. -/
theorem fourierMultiplier_join_apply (χ : 𝓢(Space, ℂ)) {p : Space → ℂ}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) (u : 𝓢(Space, ℂ)) (x : Space) :
    SchwartzMap.fourierMultiplierCLM ℂ (complexConvolution (𝓕 (χ : Space → ℂ)) p) u x =
      complexConvolution (fun y => χ y * 𝓕⁻ p y) u x :=
  fourierMultiplier_join_apply_schwartz χ (hpc.toSchwartzMap hp) u x

/-- At a given point the joined multiplier depends only on the input on the closed
ball of kernel radius centered there. -/
theorem fourierMultiplier_join_eq_of_eqOn_closedBall (χ : 𝓢(Space, ℂ))
    {p : Space → ℂ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    {r : ℝ} (hχ : tsupport (χ : Space → ℂ) ⊆ Metric.closedBall 0 r)
    {u v : 𝓢(Space, ℂ)} {x : Space}
    (huv : EqOn u v (Metric.closedBall x r)) :
    SchwartzMap.fourierMultiplierCLM ℂ (complexConvolution (𝓕 (χ : Space → ℂ)) p) u x =
      SchwartzMap.fourierMultiplierCLM ℂ (complexConvolution (𝓕 (χ : Space → ℂ)) p) v x := by
  rw [fourierMultiplier_join_apply χ hp hpc, fourierMultiplier_join_apply χ hp hpc]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : χ y = 0
  · simp only [hy, zero_mul]
  · have hyr := hχ (subset_closure (show y ∈ Function.support (χ : Space → ℂ) from hy))
    have hxy : x - y ∈ Metric.closedBall x r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, sub_zero] using hyr
    rw [huv hxy]

/-- The topological support of the joined multiplier applied to a compactly supported
smooth test is contained in its input support enlarged by the closed kernel ball. -/
theorem tsupport_fourierMultiplier_join_subset (χ : 𝓢(Space, ℂ))
    {p u : Space → ℂ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    {r : ℝ} (hχ : tsupport (χ : Space → ℂ) ⊆ Metric.closedBall 0 r) :
    tsupport (⇑(SchwartzMap.fourierMultiplierCLM ℂ
      (complexConvolution (𝓕 (χ : Space → ℂ)) p) (huc.toSchwartzMap hu))) ⊆
      Metric.closedBall 0 r + tsupport u := by
  have heq :
      (⇑(SchwartzMap.fourierMultiplierCLM ℂ
        (complexConvolution (𝓕 (χ : Space → ℂ)) p) (huc.toSchwartzMap hu))) =
      complexConvolution (fun y => χ y * 𝓕⁻ p y) u :=
    funext (fourierMultiplier_join_apply χ hp hpc (huc.toSchwartzMap hu))
  rw [heq, complexConvolution_eq]
  apply closure_minimal _ ((isCompact_closedBall (0 : Space) r).add huc).isClosed
  apply (support_convolution_subset (ContinuousLinearMap.mul ℂ ℂ)).trans
  refine add_subset_add ?_ subset_closure
  exact (subset_closure.trans tsupport_mul_subset_left).trans hχ

end NLW
