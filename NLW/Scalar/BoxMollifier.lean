module

public import NLW.Scalar.ShrinkingMollifier
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Mollification in real coordinates

Volume convolution with a normalized nonnegative smooth kernel smooths locally integrable
functions. As the support of the kernel shrinks to zero, the convolutions converge in
integral norm for integrable inputs and locally uniformly for continuous inputs.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution Pointwise Topology

variable {n : ℕ} {ρ u : (Fin n → ℝ) → ℝ}

/-- Volume convolution of real functions is the integral against the translated input. -/
theorem box_convolution_apply (x : Fin n → ℝ) :
    (ρ ⋆ u) x = ∫ y, ρ y * u (x - y) := by
  rw [convolution_lsmul]
  rfl

/-- A smooth compactly supported kernel smooths any locally integrable input. -/
theorem contDiff_box_convolution (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hu : LocallyIntegrable u volume) : ContDiff ℝ ∞ (ρ ⋆ u) :=
  hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ hu

/-- A directional derivative of the convolution differentiates the kernel. -/
theorem fderiv_box_convolution (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (hu : LocallyIntegrable u volume) (x v : Fin n → ℝ) :
    fderiv ℝ (ρ ⋆ u) x v = ∫ y, fderiv ℝ ρ y v * u (x - y) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hi := (hc.fderiv ℝ).convolutionExists_left (L.precompL (Fin n → ℝ))
    (hρ.continuous_fderiv one_ne_zero) hu x
  rw [(hc.hasFDerivAt_convolution_left L hρ hu x).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply hi.integrable]
  rfl

/-- The support of the convolution is contained in the sum of the two closed supports. -/
theorem tsupport_box_convolution_subset (hρ : HasCompactSupport ρ)
    (hu : HasCompactSupport u) : tsupport (ρ ⋆ u) ⊆ tsupport u + tsupport ρ :=
  closure_minimal ((support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ)).trans
    (add_subset_add subset_closure subset_closure)) (hu.isCompact.add hρ.isCompact).isClosed

/-- A nonnegative kernel of integral one is a contraction for the integral norm. -/
theorem integral_norm_box_convolution_le (hρ : ∀ x, 0 ≤ ρ x) (hm : (∫ x, ρ x) = 1)
    (hu : Integrable u) : (∫ x, ‖(ρ ⋆ u) x‖) ≤ ∫ x, ‖u x‖ := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hi := integrable_of_integral_eq_one hm
  calc
    (∫ x, ‖(ρ ⋆ u) x‖) ≤ ∫ x, (ρ ⋆ (fun y => ‖u y‖)) x := by
      apply integral_mono (hi.integrable_convolution L hu).norm
        (hi.integrable_convolution L hu.norm)
      intro x
      change ‖(ρ ⋆ u) x‖ ≤ (ρ ⋆ (fun y => ‖u y‖)) x
      rw [box_convolution_apply, box_convolution_apply]
      simpa only [norm_mul, Real.norm_of_nonneg (hρ _)] using
        (norm_integral_le_integral_norm (fun y => ρ y * u (x - y)))
    _ = ∫ x, ‖u x‖ := by
      rw [integral_convolution L hi hu.norm, hm]
      exact one_smul ℝ _

/-- Normalized nonnegative kernels with support radii tending to zero converge uniformly
on each compact set when convolved with a continuous input. -/
theorem tendstoLocallyUniformly_box_convolution {ρ : ℕ → (Fin n → ℝ) → ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hρ : ∀ j x, 0 ≤ ρ j x)
    (hm : ∀ j, (∫ x, ρ j x) = 1) (hs : ∀ j, support (ρ j) ⊆ ball 0 (r j))
    (hu : Continuous u) : TendstoLocallyUniformly (fun j => ρ j ⋆ u) u atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  let K' := K + closedBall (0 : Fin n → ℝ) 1
  have hK' : IsCompact K' := hK.add (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK'.uniformContinuousOn_of_continuous hu.continuousOn) (ε / 2) (half_pos hε)
  filter_upwards [hr.eventually_lt_const (lt_min hδ zero_lt_one)] with j hj x hx
  have hx' : x ∈ K' := by
    simpa only [add_zero] using Set.add_mem_add hx (mem_closedBall_self (x := (0 : Fin n → ℝ)) zero_le_one)
  rw [dist_comm]
  refine (dist_convolution_le (half_pos hε).le (hs j) (hρ j) (hm j)
    hu.aestronglyMeasurable (fun y hy => ?_)).trans_lt (half_lt_self hε)
  have hy' : y ∈ K' := by
    have hyx : y - x ∈ closedBall (0 : Fin n → ℝ) 1 := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact ((mem_ball.mp hy).trans_le ((lt_min_iff.mp hj).2.le)).le
    simpa only [add_sub_cancel] using Set.add_mem_add hx hyx
  exact (hmod y hy' x hx' ((mem_ball.mp hy).trans_le ((lt_min_iff.mp hj).1.le))).le

private theorem tendsto_integral_norm_box_convolution_sub_of_continuous
    {ρ : ℕ → (Fin n → ℝ) → ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hρ : ∀ j x, 0 ≤ ρ j x)
    (hm : ∀ j, (∫ x, ρ j x) = 1) (hs : ∀ j, support (ρ j) ⊆ ball 0 (r j))
    (hu : Continuous u) (hc : HasCompactSupport u) :
    Tendsto (fun j => ∫ x, ‖(ρ j ⋆ u) x - u x‖) atTop (𝓝 0) := by
  let K := tsupport u + closedBall (0 : Fin n → ℝ) 1
  have hK : IsCompact K := hc.isCompact.add (isCompact_closedBall _ _)
  have hsub : support u ⊆ K := by
    intro x hx
    have hxt : x ∈ tsupport u := subset_closure hx
    rw [← add_zero x]
    exact Set.add_mem_add hxt (mem_closedBall_self zero_le_one)
  have hconv := (tendstoLocallyUniformly_iff_forall_isCompact.mp
    (tendstoLocallyUniformly_box_convolution hr hρ hm hs hu)) K hK
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hvol : 0 < volume.real K + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let δ := ε / (volume.real K + 1)
  have hδ : 0 < δ := div_pos hε hvol
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv δ hδ,
    hr.eventually_lt_const zero_lt_one] with j hj hrj
  have hsup : support (ρ j ⋆ u) ⊆ K :=
    (support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ)).trans
      (add_subset_add subset_closure
        ((hs j).trans ((ball_subset_ball hrj.le).trans ball_subset_closedBall)))
  rw [dist_zero_right, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := K) (f := fun x => ‖(ρ j ⋆ u) x - u x‖) (μ := volume) (fun x hx => by
      rw [notMem_support.mp (fun h => hx (hsup h)), notMem_support.mp (fun h => hx (hsub h)),
        sub_self, norm_zero])]
  calc
    ‖∫ x in K, ‖(ρ j ⋆ u) x - u x‖‖ ≤ volume.real K * δ := by
      rw [mul_comm (volume.real K)]
      refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (fun x hx => ?_)
      simpa only [Real.norm_of_nonneg (norm_nonneg _), dist_comm (u x), dist_eq_norm]
        using (hj x hx).le
    _ < (volume.real K + 1) * δ := by
      exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hδ
    _ = ε := mul_div_cancel₀ ε hvol.ne'

/-- Normalized nonnegative smooth compactly supported kernels with shrinking radii
approximate any integrable input in the integral of the absolute error. -/
theorem tendsto_integral_norm_box_convolution_sub {ρ : ℕ → (Fin n → ℝ) → ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hc : ∀ j, HasCompactSupport (ρ j))
    (hρ : ∀ j, ContDiff ℝ ∞ (ρ j)) (hn : ∀ j x, 0 ≤ ρ j x)
    (hm : ∀ j, (∫ x, ρ j x) = 1) (hs : ∀ j, support (ρ j) ⊆ ball 0 (r j))
    (hu : Integrable u) :
    Tendsto (fun j => ∫ x, ‖(ρ j ⋆ u) x - u x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hvc, huv, hv, hvi⟩ :=
    hu.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
  have ht := tendsto_integral_norm_box_convolution_sub_of_continuous hr hn hm hs hv hvc
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with j hj
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hri := integrable_of_integral_eq_one (hm j)
  have hCu := hri.integrable_convolution L hu
  have hCv := hri.integrable_convolution L hvi
  have hCsub := hri.integrable_convolution L (hu.sub hvi)
  have hex {w : (Fin n → ℝ) → ℝ} (hw : Integrable w) :
      ConvolutionExists (ρ j) w L volume :=
    (hc j).convolutionExists_left L (hρ j).continuous hw.locallyIntegrable
  have hsub : ρ j ⋆ (u - v) = ρ j ⋆ u - ρ j ⋆ v := by
    have he := (hex (hu.sub hvi)).distrib_add (hex hvi)
    rw [sub_add_cancel] at he
    exact eq_sub_iff_add_eq.mpr he.symm
  have hb := integral_norm_box_convolution_le (hn j) (hm j) (hu.sub hvi)
  have hnonneg : 0 ≤ ∫ x, ‖(ρ j ⋆ u) x - u x‖ := integral_nonneg fun _ => norm_nonneg _
  rw [dist_zero_right, Real.norm_of_nonneg hnonneg]
  calc
    (∫ x, ‖(ρ j ⋆ u) x - u x‖) ≤
        ∫ x, ‖(ρ j ⋆ (u - v)) x‖ + ‖(ρ j ⋆ v) x - v x‖ + ‖v x - u x‖ := by
      refine integral_mono (hCu.sub hu).norm
        ((hCsub.norm.add (hCv.sub hvi).norm).add (hvi.sub hu).norm) (fun x => ?_)
      rw [hsub, Pi.sub_apply]
      have he : (ρ j ⋆ u) x - u x =
          ((ρ j ⋆ u) x - (ρ j ⋆ v) x) + ((ρ j ⋆ v) x - v x) + (v x - u x) := by ring
      conv_lhs => rw [he]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = (∫ x, ‖(ρ j ⋆ (u - v)) x‖) + (∫ x, ‖(ρ j ⋆ v) x - v x‖) +
        (∫ x, ‖u x - v x‖) := by
      have hadd := integral_add (hCsub.norm.add (hCv.sub hvi).norm) (hvi.sub hu).norm
      have hadd' := integral_add hCsub.norm (hCv.sub hvi).norm
      simp only [Pi.add_apply, Pi.sub_apply] at hadd hadd'
      rw [hadd, hadd']
      simp_rw [norm_sub_rev (v _) (u _)]
      rfl
    _ < ε := by
      change (∫ x, ‖(ρ j ⋆ (u - v)) x‖) ≤ (∫ x, ‖u x - v x‖) at hb
      linarith only [hb, hj, huv]

/-- In four real coordinates there is a single sequence of smooth probability kernels
giving smooth compactly supported approximants to every compactly supported integrable
input, with convergence in integral norm and locally uniform convergence for continuous inputs. -/
theorem exists_box_mollifier_approximation :
    ∃ ρ : ℕ → (Fin 4 → ℝ) → ℝ,
      (∀ j, ContDiff ℝ ∞ (ρ j) ∧ HasCompactSupport (ρ j) ∧ (∀ x, 0 ≤ ρ j x) ∧
        (∫ x, ρ j x) = 1 ∧ tsupport (ρ j) ⊆ ball 0 (1 / ((j : ℝ) + 2))) ∧
      (∀ u : (Fin 4 → ℝ) → ℝ, Integrable u → HasCompactSupport u →
        (∀ j, ContDiff ℝ ∞ (ρ j ⋆ u) ∧ HasCompactSupport (ρ j ⋆ u)) ∧
        Tendsto (fun j => ∫ x, ‖(ρ j ⋆ u) x - u x‖) atTop (𝓝 0)) ∧
      (∀ u : (Fin 4 → ℝ) → ℝ, Continuous u →
        TendstoLocallyUniformly (fun j => ρ j ⋆ u) u atTop) := by
  obtain ⟨ρ, hρ⟩ := exists_shrinking_mollifiers 4
  have hs (j : ℕ) := subset_closure.trans (hρ j).2.2.2.2
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro u hu hc
    refine ⟨fun j => ⟨contDiff_box_convolution (hρ j).1 (hρ j).2.1 hu.locallyIntegrable,
      HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ) (hρ j).2.1 hc⟩, ?_⟩
    exact tendsto_integral_norm_box_convolution_sub tendsto_shrinking_mollifier_radii
      (fun j => (hρ j).2.1) (fun j => (hρ j).1) (fun j => (hρ j).2.2.1)
      (fun j => (hρ j).2.2.2.1) hs hu
  · intro u hu
    exact tendstoLocallyUniformly_box_convolution tendsto_shrinking_mollifier_radii
      (fun j => (hρ j).2.2.1) (fun j => (hρ j).2.2.2.1) hs hu

end NLW
