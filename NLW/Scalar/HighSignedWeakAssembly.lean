module

public import NLW.Scalar.HighSignedIntegratedCurrent
public import NLW.Scalar.PositiveWeakSliceTransfer
public import NLW.Scalar.AdjointCarrierBounds

import all NLW.Scalar.AdjointCarrierBounds
import NLW.Angular.CommutatorLimit
import NLW.Scalar.LevelGapCommutator
import NLW.Scalar.LowCrossTime
import NLW.Scalar.ShrinkingMollifier
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak time and Fourier regularization of the high signed current

The time convolution is removed at fixed upper Fourier cutoff. The spatial
ordering and paired commutator estimates then apply to square-integrable
Fourier fields.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped Convolution ContDiff ENNReal InnerProductSpace NNReal Pointwise Topology

section TimeConvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Time convolution in the translated-kernel convention of the weak row identities. -/
@[expose] noncomputable def highSignedTimeMollify (ρ : ℝ → ℝ) (u : ℝ → E) (t : ℝ) : E :=
  ∫ s, ρ (t - s) • u s

omit [CompleteSpace E] in
private theorem highSignedTimeMollify_eq (ρ : ℝ → ℝ) (u : ℝ → E) :
    highSignedTimeMollify ρ u = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  funext t
  exact convolution_lsmul_swap.symm

omit [CompleteSpace E] in
private theorem highSignedTimeMollify_sub {ρ : ℝ → ℝ} {u v : ℝ → E}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume) :
    highSignedTimeMollify ρ (u - v) = highSignedTimeMollify ρ u - highSignedTimeMollify ρ v := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
  have hex {w : ℝ → E} (hw : LocallyIntegrable w volume) :
      ConvolutionExists ρ w L volume := hρc.convolutionExists_left L hρ hw
  simp only [highSignedTimeMollify_eq]
  have he := (hex (hu.sub hv)).distrib_add (hex hv)
  rw [sub_add_cancel] at he
  exact eq_sub_iff_add_eq.mpr he.symm

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem lpNorm_two_time_eq_sqrt {u : ℝ → E} (hu : AEStronglyMeasurable u volume) :
    lpNorm u 2 volume = Real.sqrt (∫ t, ‖u t‖ ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

omit [CompleteSpace E] in
/-- A nonnegative normalized smooth time mollifier is a contraction on time L². -/
theorem memLp_highSignedTimeMollify {ρ : ℝ → ℝ} {u : ℝ → E}
    (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ s, 0 ≤ ρ s) (hm : (∫ s, ρ s) = 1) (hu : MemLp u 2 volume) :
    MemLp (highSignedTimeMollify ρ u) 2 volume ∧
      lpNorm (highSignedTimeMollify ρ u) 2 volume ≤ lpNorm u 2 volume := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hρi := hρ.integrable_of_hasCompactSupport (μ := volume) hc
  have hUi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hul := hu.locallyIntegrable (by norm_num)
  let v (t : ℝ) := ∫ s, ρ s • ‖u (t - s)‖ ^ 2
  have hv : Integrable v volume := hρi.integrable_convolution L hUi
  have hvint : (∫ t, v t) = ∫ t, ‖u t‖ ^ 2 := by
    change (∫ t, (ρ ⋆[L, volume] (fun t ↦ ‖u t‖ ^ 2)) t) = _
    rw [integral_convolution L hρi hUi, hm]
    exact one_smul ℝ _
  have hbound (t : ℝ) : ‖highSignedTimeMollify ρ u t‖ ^ 2 ≤ v t := by
    let w (s : ℝ) := ‖u (t - s)‖
    let m := ∫ s, ρ s * w s
    have hw : Integrable (fun s ↦ ρ s * w s) := by
      simpa only [w, L, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (hc.convolutionExists_left L hρ (hu.norm.locallyIntegrable (by norm_num)) t).integrable
    have hq : Integrable (fun s ↦ ρ s * w s ^ 2) := by
      simpa only [w, L, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (hc.convolutionExists_left L hρ hUi.locallyIntegrable t).integrable
    have hnorm : ‖highSignedTimeMollify ρ u t‖ ≤ m := by
      rw [highSignedTimeMollify_eq, convolution_lsmul]
      simpa only [norm_smul, Real.norm_of_nonneg (hn _), m, w] using
        (norm_integral_le_integral_norm (fun s ↦ ρ s • u (t - s)))
    have hm₂ : m ^ 2 ≤ v t := by
      have hnonneg : 0 ≤ ∫ s, ρ s * (w s - m) ^ 2 :=
        integral_nonneg fun s ↦ mul_nonneg (hn s) (sq_nonneg _)
      have he (s : ℝ) : ρ s * (w s - m) ^ 2 =
          (ρ s * w s ^ 2 - (2 * m) * (ρ s * w s)) + m ^ 2 * ρ s := by ring
      simp_rw [he] at hnonneg
      have hsum := integral_add (hq.sub (hw.const_mul (2 * m))) (hρi.const_mul (m ^ 2))
      simp only [Pi.sub_apply] at hsum
      rw [hsum, integral_sub hq (hw.const_mul (2 * m)), integral_const_mul,
        integral_const_mul, hm] at hnonneg
      change 0 ≤ v t - (2 * m) * m + m ^ 2 * 1 at hnonneg
      nlinarith only [hnonneg]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hm₂
  have hmu : AEStronglyMeasurable (highSignedTimeMollify ρ u) volume := by
    rw [highSignedTimeMollify_eq]
    exact (hc.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ hul).aestronglyMeasurable
  have hI : Integrable (fun t ↦ ‖highSignedTimeMollify ρ u t‖ ^ 2) volume :=
    hv.mono' (hmu.norm.pow 2) (.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound t)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmu).mpr hI, ?_⟩
  rw [lpNorm_two_time_eq_sqrt hmu, lpNorm_two_time_eq_sqrt hu.aestronglyMeasurable, ← hvint]
  exact Real.sqrt_le_sqrt (integral_mono hI hv hbound)

private theorem tendsto_lpNorm_timeMollify_sub_of_continuous
    {ρ : ℕ → ℝ → ℝ} {r : ℕ → ℝ} {u : ℝ → E}
    (hr : Tendsto r atTop (𝓝 0)) (hr₁ : ∀ n, r n ≤ 1)
    (hρ : ∀ n, Continuous (ρ n)) (hc : ∀ n, HasCompactSupport (ρ n))
    (hn : ∀ n s, 0 ≤ ρ n s) (hm : ∀ n, (∫ s, ρ n s) = 1)
    (hs : ∀ n, support (ρ n) ⊆ ball 0 (r n))
    (hu : Continuous u) (huc : HasCompactSupport u) :
    Tendsto (fun n ↦ lpNorm (highSignedTimeMollify (ρ n) u - u) 2 volume) atTop (𝓝 0) := by
  let K := tsupport u + closedBall (0 : ℝ) 1
  have hK : IsCompact K := huc.isCompact.add (isCompact_closedBall _ _)
  have huK : support u ⊆ K := by
    intro x hx
    rw [← add_zero x]
    exact Set.add_mem_add (subset_closure hx) (mem_closedBall_self zero_le_one)
  have hCK (n : ℕ) : support (highSignedTimeMollify (ρ n) u) ⊆ K := by
    rw [highSignedTimeMollify_eq]
    exact (support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ)).trans
      (add_subset_add subset_closure
        ((hs n).trans ((ball_subset_ball (hr₁ n)).trans ball_subset_closedBall)))
  obtain ⟨M, hM⟩ := hu.norm.bddAbove_range_of_hasCompactSupport huc.norm
  have hb (x : ℝ) : ‖u x‖ ≤ M := hM (mem_range_self x)
  have hM₀ : 0 ≤ M := (norm_nonneg (u 0)).trans (hb 0)
  have hC (n : ℕ) (x : ℝ) : ‖highSignedTimeMollify (ρ n) u x‖ ≤ M := by
    simpa only [highSignedTimeMollify_eq, dist_zero_right] using
      (dist_convolution_le (x₀ := x) (z₀ := (0 : E)) hM₀ (hs n) (hn n) (hm n)
        hu.aestronglyMeasurable (fun y _ ↦ by simpa only [dist_zero_right] using hb y))
  have hpt (x : ℝ) : Tendsto (fun n ↦ highSignedTimeMollify (ρ n) u x) atTop (𝓝 (u x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδu⟩ := Metric.continuousAt_iff.mp hu.continuousAt (ε / 2) (half_pos hε)
    filter_upwards [hr.eventually_lt_const hδ] with n hrn
    rw [highSignedTimeMollify_eq]
    refine (dist_convolution_le (half_pos hε).le (hs n) (hn n) (hm n)
      hu.aestronglyMeasurable ?_).trans_lt (half_lt_self hε)
    exact fun y hy ↦ (hδu ((mem_ball.mp hy).trans hrn)).le
  have hu₂ := hu.memLp_of_hasCompactSupport (μ := volume) (p := 2) huc
  have he (n : ℕ) := ((memLp_highSignedTimeMollify (hρ n) (hc n) (hn n) (hm n) hu₂).1.sub hu₂)
  have hlim : Tendsto (fun n ↦ ∫ t, ‖(highSignedTimeMollify (ρ n) u - u) t‖ ^ 2)
      atTop (𝓝 0) := by
    suffices h : Tendsto (fun n ↦ ∫ t, ‖(highSignedTimeMollify (ρ n) u - u) t‖ ^ 2)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) by simpa only [integral_zero] using h
    refine tendsto_integral_of_dominated_convergence (K.indicator (fun _ ↦ (M + M) ^ 2))
      (fun n ↦ (he n).aestronglyMeasurable.norm.pow 2)
      ((integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)) (fun n ↦ .of_forall fun t ↦ ?_)
      (.of_forall fun t ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases ht : t ∈ K
      · rw [indicator_of_mem ht, Pi.sub_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (hC n t) (hb t))) 2
      · rw [indicator_of_notMem ht, Pi.sub_apply, notMem_support.mp (fun h ↦ ht (hCK n h)),
          notMem_support.mp (fun h ↦ ht (huK h)), sub_self, norm_zero]
        norm_num
    · simpa only [Pi.sub_apply, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((hpt t).sub (tendsto_const_nhds (x := u t))).norm.pow 2
  have ht := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at ht
  exact ht.congr fun n ↦ (lpNorm_two_time_eq_sqrt (he n).aestronglyMeasurable).symm

/-- At a fixed spatial cutoff, normalized shrinking time mollifiers converge strongly in L²
on both the field and its square-integrable projected weak rate. -/
theorem tendsto_lpNorm_highSignedTimeMollify_sub
    {ρ : ℕ → ℝ → ℝ} {r : ℕ → ℝ} {u : ℝ → E}
    (hr : Tendsto r atTop (𝓝 0)) (hr₁ : ∀ n, r n ≤ 1)
    (hρ : ∀ n, Continuous (ρ n)) (hc : ∀ n, HasCompactSupport (ρ n))
    (hn : ∀ n s, 0 ≤ ρ n s) (hm : ∀ n, (∫ s, ρ n s) = 1)
    (hs : ∀ n, support (ρ n) ⊆ ball 0 (r n)) (hu : MemLp u 2 volume) :
    Tendsto (fun n ↦ lpNorm (highSignedTimeMollify (ρ n) u - u) 2 volume) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hvc, huv, hv, hv₂⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ε := ENNReal.ofReal (ε / 4))
    (by simp [hε])
  have huv' : lpNorm (u - v) 2 volume ≤ ε / 4 := by
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top huv).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have ht := tendsto_lpNorm_timeMollify_sub_of_continuous hr hr₁ hρ hc hn hm hs hv hvc
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with n htn
  obtain ⟨hCuv, hCuvle⟩ := memLp_highSignedTimeMollify (hρ n) (hc n) (hn n) (hm n) (hu.sub hv₂)
  have hCv := (memLp_highSignedTimeMollify (hρ n) (hc n) (hn n) (hm n) hv₂).1
  have he : highSignedTimeMollify (ρ n) u - u =
      highSignedTimeMollify (ρ n) (u - v) + (highSignedTimeMollify (ρ n) v - v) - (u - v) := by
    rw [highSignedTimeMollify_sub (hρ n) (hc n) (hu.locallyIntegrable (by norm_num))
      (hv₂.locallyIntegrable (by norm_num))]
    abel
  rw [dist_zero_right, Real.norm_of_nonneg lpNorm_nonneg, he]
  have hle := (lpNorm_sub_le (hCuv.add (hCv.sub hv₂)) (g := u - v) (by norm_num)).trans
    (add_le_add (lpNorm_add_le hCuv (g := highSignedTimeMollify (ρ n) v - v) (by norm_num)) le_rfl)
  linarith only [hle, hCuvle, huv', htn]

end TimeConvolution

section WeakCurrent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem memLp_time_operator_apply {A : ℝ → E →L[ℂ] E} {u : ℝ → E} {C : ℝ}
    (hA : Continuous A) (hC : ∀ t, ‖A t‖ ≤ C) (hu : MemLp u 2 volume) :
    MemLp (fun t ↦ A t (u t)) 2 volume ∧
      lpNorm (fun t ↦ A t (u t)) 2 volume ≤ C * lpNorm u 2 volume := by
  have hC₀ := (norm_nonneg (A 0)).trans (hC 0)
  have hm : AEStronglyMeasurable (fun t ↦ A t (u t)) volume :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  have hb (t : ℝ) : ‖A t (u t)‖ ≤ C * ‖u t‖ :=
    ((A t).le_opNorm (u t)).trans (mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))
  have hd (t : ℝ) : ‖A t (u t)‖ ≤ ‖(C • u) t‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC₀] using hb t
  have h := lpNorm_mono_real (hu.norm.const_smul C) hb
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC₀,
    lpNorm_norm hu.aestronglyMeasurable] at h
  exact ⟨(hu.const_smul C).mono hm (.of_forall hd), h⟩

omit [CompleteSpace E] in
private theorem integral_inner_time_eq_L2 {u v : ℝ → E}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ t, ⟪u t, v t⟫_ℂ) = ⟪hu.toLp u, hv.toLp v⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with t ht hs
  rw [ht, hs]

omit [CompleteSpace E] in
private theorem integrable_time_inner {u v : ℝ → E}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun t ↦ ⟪u t, v t⟫_ℂ) volume := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with t ht hs
  rw [ht, hs]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem tendsto_toLp_time {u : ℕ → ℝ → E} {v : ℝ → E}
    (hu : ∀ n, MemLp (u n) 2 volume) (hv : MemLp v 2 volume)
    (h : Tendsto (fun n ↦ lpNorm (u n - v) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine h.congr fun n ↦ ?_
  rw [← MemLp.toLp_sub, Lp.norm_toLp,
    toReal_eLpNorm]

omit [CompleteSpace E] in
private theorem tendsto_integral_time_inner_operator {A : ℝ → E →L[ℂ] E} {C : ℝ}
    {u v : ℕ → ℝ → E} {u₀ v₀ : ℝ → E}
    (hA : Continuous A) (hC : ∀ t, ‖A t‖ ≤ C)
    (hu : ∀ n, MemLp (u n) 2 volume) (hv : ∀ n, MemLp (v n) 2 volume)
    (hu₀ : MemLp u₀ 2 volume) (hv₀ : MemLp v₀ 2 volume)
    (huL : Tendsto (fun n ↦ lpNorm (u n - u₀) 2 volume) atTop (𝓝 0))
    (hvL : Tendsto (fun n ↦ lpNorm (v n - v₀) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ t, (⟪u n t, A t (v n t)⟫_ℂ).im) atTop
      (𝓝 (∫ t, (⟪u₀ t, A t (v₀ t)⟫_ℂ).im)) := by
  let W (w : ℝ → E) := fun t ↦ A t (w t)
  have hW {w : ℝ → E} (hw : MemLp w 2 volume) :=
    memLp_time_operator_apply hA hC hw
  have hWL : Tendsto (fun n ↦ lpNorm (W (v n) - W v₀) 2 volume) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n ↦ C * lpNorm (v n - v₀) 2 volume) (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) ?_
    · have he : W (v n) - W v₀ = W (v n - v₀) := by
        funext t
        exact ((A t).map_sub (v n t) (v₀ t)).symm
      rw [he]
      exact (hW ((hv n).sub hv₀)).2
    · simpa only [mul_zero] using hvL.const_mul C
  have hu' := tendsto_toLp_time hu hu₀ huL
  have hw' := tendsto_toLp_time (fun n ↦ (hW (hv n)).1) (hW hv₀).1 hWL
  have hil (f g : ℝ → E) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
      (∫ t, (⟪f t, A t (g t)⟫_ℂ).im) = (⟪hf.toLp f, (hW hg).1.toLp (W g)⟫_ℂ).im := by
    calc
      _ = (∫ t, ⟪f t, W g t⟫_ℂ).im :=
        integral_im (integrable_time_inner hf (hW hg).1)
      _ = _ := congrArg Complex.im (integral_inner_time_eq_L2 hf (hW hg).1)
  simp_rw [hil (u _) (v _) (hu _) (hv _)]
  rw [hil u₀ v₀ hu₀ hv₀]
  exact (Complex.continuous_im.tendsto _).comp (hu'.inner hw')

/-- A fixed spatial regularizer transports the distributional time row to the regularized field
and its regularized rate. -/
theorem high_signed_project_weak_time_row {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : E →L[ℝ] F) {u f : ℝ → E} {a b : ℝ}
    (hu : LocallyIntegrable u volume) (hf : LocallyIntegrable f volume)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • u t) = -(∫ t, φ t • f t)) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • P (u t)) = -(∫ t, φ t • P (f t)) := by
  intro φ hφ hφc hφs
  have h₁ := hu.integrable_smul_left_of_hasCompactSupport
    ((contDiff_infty_iff_deriv.mp hφ).2.continuous) hφc.deriv
  have h₂ := hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  simp only [← P.map_smul]
  rw [P.integral_comp_comm h₁, P.integral_comp_comm h₂, hw φ hφ hφc hφs, map_neg]

/-- A weak row tested against a dense collection of fixed spatial vectors determines
the Bochner distributional time row. This allows the scalar tests to be supplied
using smooth compact spatial inputs. -/
theorem high_signed_weak_time_row_of_dense_tests
    {u f : ℝ → E} {a b : ℝ} {D : Set E} (hD : Dense D)
    (hu : LocallyIntegrable u volume) (hf : LocallyIntegrable f volume)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∀ v ∈ D, (∫ t, ⟪v, deriv φ t • u t⟫_ℂ) = -(∫ t, ⟪v, φ t • f t⟫_ℂ)) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • u t) = -(∫ t, φ t • f t) := by
  intro φ hφ hφc hφs
  have h₁ := hu.integrable_smul_left_of_hasCompactSupport
    ((contDiff_infty_iff_deriv.mp hφ).2.continuous) hφc.deriv
  have h₂ := hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  let x := ∫ t, deriv φ t • u t
  let y := ∫ t, φ t • f t
  have he : (fun v ↦ ⟪v, x⟫_ℂ) = fun v ↦ ⟪v, -y⟫_ℂ :=
    Continuous.ext_on hD (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (fun v hv ↦ by
        rw [inner_neg_right, ← integral_inner h₁, ← integral_inner h₂]
        exact hw φ hφ hφc hφs v hv)
  have hx := congrFun he (x + y)
  rw [← sub_eq_zero, ← inner_sub_right, sub_neg_eq_add, inner_self_eq_zero] at hx
  exact eq_neg_of_add_eq_zero_left hx

/-- Removing the time mollifier at a fixed Fourier cutoff gives the tested
current balance for the weak state and rate. All three pairings are integrable. -/
theorem integral_high_signed_current_of_weak_time_rows
    {a₀ a b b₀ : ℝ} {A : ℝ → E →L[ℂ] E} {z₁ z₂ f₁ f₂ : ℝ → E}
    {ρ : ℕ → ℝ → ℝ} {r : ℕ → ℝ}
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (hr : Tendsto r atTop (𝓝 0)) (hr₁ : ∀ n, r n ≤ 1)
    (hρ : ∀ n, ContDiff ℝ ∞ (ρ n)) (hn : ∀ n s, 0 ≤ ρ n s)
    (hm : ∀ n, (∫ s, ρ n s) = 1) (hs : ∀ n, tsupport (ρ n) ⊆ ball 0 (r n))
    (hz₁ : MemLp z₁ 2 volume) (hz₂ : MemLp z₂ 2 volume)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    (hw₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s, deriv φ s • z₁ s) = -(∫ s, φ s • f₁ s))
    (hw₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s, deriv φ s • z₂ s) = -(∫ s, φ s • f₂ s)) :
    (∫ t, (⟪z₁ t, deriv A t (z₂ t)⟫_ℂ).im + (⟪z₁ t, A t (f₂ t)⟫_ℂ).im +
      (⟪f₁ t, A t (z₂ t)⟫_ℂ).im) = 0 := by
  have hAc : HasCompactSupport A :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport A) (hAs.trans Ioo_subset_Icc_self)
  have hA' : Continuous (deriv A) := hA.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hA.continuous.bounded_above_of_compact_support hAc
  obtain ⟨D, hD⟩ := hA'.bounded_above_of_compact_support hAc.deriv
  have hρs (n : ℕ) : tsupport (ρ n) ⊆ Icc (-r n) (r n) := by
    intro x hx
    have h := mem_ball_zero_iff.mp (hs n hx)
    exact ⟨(neg_lt_of_abs_lt h).le, (lt_of_abs_lt h).le⟩
  have hρc (n : ℕ) : HasCompactSupport (ρ n) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport (ρ n)) (hρs n)
  let u (n : ℕ) (x : ℝ → E) := highSignedTimeMollify (ρ n) x
  have hm₂ {x : ℝ → E} (hx : MemLp x 2 volume) (n : ℕ) : MemLp (u n x) 2 volume :=
    (memLp_highSignedTimeMollify (hρ n).continuous (hρc n) (hn n) (hm n) hx).1
  have hlim {x : ℝ → E} (hx : MemLp x 2 volume) :
      Tendsto (fun n ↦ lpNorm (u n x - x) 2 volume) atTop (𝓝 0) :=
    tendsto_lpNorm_highSignedTimeMollify_sub hr hr₁ (fun n ↦ (hρ n).continuous)
      hρc hn hm (fun n ↦ subset_closure.trans (hs n)) hx
  have hpair {B : ℝ → E →L[ℂ] E} {M : ℝ} (hB : Continuous B) (hM : ∀ t, ‖B t‖ ≤ M)
      {x y : ℝ → E} (hx : MemLp x 2 volume) (hy : MemLp y 2 volume) :=
    tendsto_integral_time_inner_operator hB hM (hm₂ hx) (hm₂ hy) hx hy (hlim hx) (hlim hy)
  have hsplit {x y v w : ℝ → E} (hx : MemLp x 2 volume) (hy : MemLp y 2 volume)
      (hv : MemLp v 2 volume) (hw : MemLp w 2 volume) :
      (∫ t, (⟪x t, deriv A t (y t)⟫_ℂ).im + (⟪x t, A t (w t)⟫_ℂ).im +
        (⟪v t, A t (y t)⟫_ℂ).im) =
      ((∫ t, (⟪x t, deriv A t (y t)⟫_ℂ).im) + (∫ t, (⟪x t, A t (w t)⟫_ℂ).im)) +
        (∫ t, (⟪v t, A t (y t)⟫_ℂ).im) := by
    have h₁ : Integrable (fun t ↦ (⟪x t, deriv A t (y t)⟫_ℂ).im) :=
      (integrable_time_inner hx (memLp_time_operator_apply hA' hD hy).1).im
    have h₂ : Integrable (fun t ↦ (⟪x t, A t (w t)⟫_ℂ).im) :=
      (integrable_time_inner hx (memLp_time_operator_apply hA.continuous hC hw).1).im
    have h₃ : Integrable (fun t ↦ (⟪v t, A t (y t)⟫_ℂ).im) :=
      (integrable_time_inner hv (memLp_time_operator_apply hA.continuous hC hy).1).im
    have hsum := integral_add (h₁.add h₂) h₃
    simp only [Pi.add_apply] at hsum
    rw [hsum, integral_add h₁ h₂]
  rw [hsplit hz₁ hz₂ hf₁ hf₂]
  have ht := ((hpair hA' hD hz₁ hz₂).add (hpair hA.continuous hC hz₁ hf₂)).add
    (hpair hA.continuous hC hf₁ hz₂)
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [hr.eventually_lt_const (sub_pos.mpr ha),
    hr.eventually_lt_const (sub_pos.mpr hb)] with n hna hnb
  rw [← hsplit (hm₂ hz₁ n) (hm₂ hz₂ n) (hm₂ hf₁ n) (hm₂ hf₂ n)]
  let j (t : ℝ) :=
    (⟪u n z₁ t, deriv A t (u n z₂ t)⟫_ℂ).im + (⟪u n z₁ t, A t (u n f₂ t)⟫_ℂ).im +
      (⟪u n f₁ t, A t (u n z₂ t)⟫_ℂ).im
  change 0 = ∫ t, j t
  have hzero (t : ℝ) (ht : t ∉ Ioc a b) : j t = 0 := by
    have hnot : t ∉ tsupport A := fun h ↦ ht (Ioo_subset_Ioc_self (hAs h))
    have hz := image_eq_zero_of_notMem_tsupport hnot
    have hdz := image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (tsupport_deriv_subset h))
    simp only [j, hz, hdz, zero_apply, inner_zero_right, Complex.zero_im,
      add_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← intervalIntegral.integral_of_le hab]
  have h := integral_high_signed_mollified_current hab
    (show a₀ < a - r n by linarith only [hna]) (show b + r n < b₀ by linarith only [hnb])
    (hz₁.locallyIntegrable (by norm_num)) (hz₂.locallyIntegrable (by norm_num))
    (hρ n) (hρs n) hw₁ hw₂ hA hAs
  simpa only [highSignedTimeMollify, j, u, inner_add_right, Complex.add_im] using h.symm

end WeakCurrent

section FourierCutoff

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "J" => japaneseBracket

private theorem high_signed_upper_cutoff_weight_bound {R b : ℝ} {χ : ℝ → ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ b, χ t = 0) (m : ℕ) (ξ : Space) :
    ‖((J ξ ^ m * carrierP χ R⁻¹ ξ : ℝ) : ℂ)‖ ≤ (b * R) ^ m := by
  have hk : carrierP χ R⁻¹ ξ ∈ Icc (0 : ℝ) 1 := hχ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _) hk.1)]
  by_cases h : b ≤ R⁻¹ * J ξ
  · rw [show carrierP χ R⁻¹ ξ = 0 from hzero _ h, mul_zero]
    exact pow_nonneg (mul_nonneg hb hR.le) _
  · have hJR : J ξ ≤ b * R := by
      rw [inv_mul_eq_div] at h
      exact (div_le_iff₀ hR).mp (le_of_not_ge h)
    exact (mul_le_of_le_one_right (pow_nonneg (japaneseBracket_pos ξ).le _) (hχ _).2).trans
      (pow_le_pow_left₀ (japaneseBracket_pos ξ).le hJR _)

/-- The upper Fourier cutoff followed by conversion out of order-minus-`m` coordinates. -/
noncomputable def highSignedUpperCutoff {R b : ℝ} {χ : ℝ → ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ b, χ t = 0) (m : ℕ) : L² →L[ℂ] L² :=
  mulCoefficientL2CLM (fun ξ ↦ ((J ξ ^ m * carrierP χ R⁻¹ ξ : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      ((lipschitzWith_japaneseBracket.continuous.measurable.pow_const m).mul
        (hχm.comp (lipschitzWith_japaneseBracket.continuous.measurable.const_mul R⁻¹))))
    (high_signed_upper_cutoff_weight_bound hR hb hχ hzero m)

/-- The cutoff map has its stated real Fourier multiplier on each spatial slice. -/
theorem highSignedUpperCutoff_ae {R b : ℝ} {χ : ℝ → ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ b, χ t = 0) (m : ℕ) (v : L²) :
    highSignedUpperCutoff hR hb hχm hχ hzero m v =ᵐ[volume]
      fun ξ ↦ (J ξ ^ m * carrierP χ R⁻¹ ξ) • v ξ := by
  unfold highSignedUpperCutoff mulCoefficientL2CLM
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, Complex.real_smul]
  exact coeFn_mulCoefficientL2 _ _ _ _

/-- In negative Fourier coordinates the fixed cutoff recovers precisely the cutoff
of the unweighted field or rate, even when the unweighted rate is distributional in space. -/
theorem highSignedUpperCutoff_of_weighted_slice {R b : ℝ} {χ : ℝ → ℝ}
    (hR : 0 < R) (hb : 0 ≤ b) (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ b, χ t = 0) (m : ℕ) {v : L²} {f : Space → ℂ}
    (hrep : v =ᵐ[volume] fun ξ ↦ (J ξ ^ m)⁻¹ • f ξ) :
    highSignedUpperCutoff hR hb hχm hχ hzero m v =ᵐ[volume]
      fun ξ ↦ carrierP χ R⁻¹ ξ • f ξ := by
  filter_upwards [highSignedUpperCutoff_ae hR hb hχm hχ hzero m v, hrep] with ξ hP hξ
  rw [hP, hξ, smul_smul, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (japaneseBracket_pos ξ).ne'),
    one_mul]

/-- The weak row on negative Fourier coordinates yields the tested balance at a fixed
upper cutoff. The projected rates are square-integrable by boundedness of the same
Fourier multiplier that projects the state. -/
theorem integral_high_signed_current_of_weighted_weak_rows
    {a₀ a b b₀ R B : ℝ} {A : ℝ → L² →L[ℂ] L²} {z₁ z₂ f₁ f₂ : ℝ → L²}
    {χ : ℝ → ℝ} (m : ℕ)
    (hR : 0 < R) (hB : 0 ≤ B) (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ B, χ t = 0)
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (hz₁ : MemLp z₁ 2 volume) (hz₂ : MemLp z₂ 2 volume)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    (hw₁ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s, deriv φ s • z₁ s) = -(∫ s, φ s • f₁ s))
    (hw₂ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s, deriv φ s • z₂ s) = -(∫ s, φ s • f₂ s)) :
    let P := highSignedUpperCutoff hR hB hχm hχ hzero m
    (∫ t, (⟪P (z₁ t), deriv A t (P (z₂ t))⟫_ℂ).im +
      (⟪P (z₁ t), A t (P (f₂ t))⟫_ℂ).im +
      (⟪P (f₁ t), A t (P (z₂ t))⟫_ℂ).im) = 0 := by
  intro P
  have hmap {u : ℝ → L²} (hu : MemLp u 2 volume) : MemLp (fun t ↦ P (u t)) 2 volume :=
    P.comp_memLp' hu
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hr₀ (n : ℕ) : 0 < r n := by
    exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two)
  have hr₁ (n : ℕ) : r n ≤ 1 := by
    exact (div_le_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two)).mpr
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  choose ρ hρ using fun n ↦ exists_smooth_mollifier (E := ℝ) (hr₀ n)
  exact integral_high_signed_current_of_weak_time_rows hab ha hb hA hAs
    tendsto_shrinking_mollifier_radii hr₁ (fun n ↦ (hρ n).1) (fun n ↦ (hρ n).2.2.1)
    (fun n ↦ (hρ n).2.2.2.1) (fun n ↦ (hρ n).2.2.2.2)
    (hmap hz₁) (hmap hz₂) (hmap hf₁) (hmap hf₂)
    (high_signed_project_weak_time_row (P.restrictScalars ℝ)
      (hz₁.locallyIntegrable (by norm_num)) (hf₁.locallyIntegrable (by norm_num)) hw₁)
    (high_signed_project_weak_time_row (P.restrictScalars ℝ)
      (hz₂.locallyIntegrable (by norm_num)) (hf₂.locallyIntegrable (by norm_num)) hw₂)

/-- The upper spatial cutoffs converge in the time–Fourier L² norm of any
square-integrable spatial L² curve. The radius may follow any sequence tending to infinity. -/
theorem tendsto_lpNorm_highSignedUpperCutoff_sub
    {R : ℕ → ℝ} {a b : ℝ} {χ : ℝ → ℝ} {v : ℝ → L²}
    (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop) (ha : 0 < a) (hb : 0 ≤ b)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t ≤ a, χ t = 1) (hzero : ∀ t ≥ b, χ t = 0) (hv : MemLp v 2 volume) :
    Tendsto (fun n ↦ lpNorm
      (fun t ↦ highSignedUpperCutoff (hR n) hb hχm hχ hzero 0 (v t) - v t) 2 volume)
      atTop (𝓝 0) := by
  let e (n : ℕ) (t : ℝ) := highSignedUpperCutoff (hR n) hb hχm hχ hzero 0 (v t) - v t
  have hem (n : ℕ) : AEStronglyMeasurable (e n) volume :=
    (((highSignedUpperCutoff (hR n) hb hχm hχ hzero 0).continuous.comp_aestronglyMeasurable
      hv.aestronglyMeasurable).sub hv.aestronglyMeasurable)
  have hre (n : ℕ) (t : ℝ) : e n t =ᵐ[volume]
      fun ξ ↦ carrierP χ (R n)⁻¹ ξ • v t ξ - v t ξ := by
    filter_upwards [Lp.coeFn_sub (highSignedUpperCutoff (hR n) hb hχm hχ hzero 0 (v t)) (v t),
      highSignedUpperCutoff_ae (hR n) hb hχm hχ hzero 0 (v t)] with ξ hs hp
    simp only [e, hp, hs, Pi.sub_apply, pow_zero, one_mul]
  have hdom (n : ℕ) (t : ℝ) : ‖e n t‖ ≤ ‖v t‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hre n t] with ξ hξ
    have hk := hχ ((R n)⁻¹ * J ξ)
    change carrierP χ (R n)⁻¹ ξ ∈ Icc (0 : ℝ) 1 at hk
    rw [hξ, show carrierP χ (R n)⁻¹ ξ • v t ξ - v t ξ =
      (carrierP χ (R n)⁻¹ ξ - 1) • v t ξ by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hk.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hk.1])
  have hpt (t : ℝ) : Tendsto (fun n ↦ ‖e n t‖ ^ 2) atTop (𝓝 0) := by
    have he (n : ℕ) : ‖e n t‖ =
        lpNorm (fun ξ ↦ carrierP χ (R n)⁻¹ ξ • v t ξ - v t ξ) 2 volume := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hre n t), toReal_eLpNorm]
    have h := (tendsto_lpNorm_upper_cutoff_sub ha hχm hχ hone measurable_id
      (Lp.memLp (v t))).comp hRlim
    have ht : Tendsto (fun n ↦ ‖e n t‖) atTop (𝓝 0) := by
      refine h.congr fun n ↦ (he n).symm
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht.pow 2
  have hvI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have h : Tendsto (fun n ↦ ∫ t, ‖e n t‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_zero, Pi.pow_apply] using tendsto_integral_of_dominated_convergence
      (μ := volume) (f := fun _ : ℝ ↦ (0 : ℝ)) (fun t ↦ ‖v t‖ ^ 2)
      (fun n ↦ (hem n).norm.pow 2) hvI
      (fun n ↦ .of_forall fun t ↦ by
        rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdom n t) 2) (.of_forall hpt)
  have ht := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at ht
  exact ht.congr fun n ↦ (lpNorm_two_time_eq_sqrt (hem n)).symm

end FourierCutoff

section FourierOrdering

local notation "J" => japaneseBracket

/-- The uncut order-one row has an absolutely integrable shift kernel almost everywhere
on spacetime for a square-integrable Fourier field. -/
theorem ae_integrable_high_signed_order_one_shift
    {τ : Measure ℝ} [SFinite τ] {σ : Measure Space} [SFinite σ]
    {q : ℝ → Space → Space → ℂ} {u : ℝ × Space → ℂ} {C : ℝ}
    (hq : Measurable (fun p : (ℝ × Space) × Space ↦ q p.1.1 p.1.2 p.2))
    (hb : ∀ᵐ t ∂τ, ∀ z ξ, ‖q t z ξ‖ ≤ C * J ξ)
    (hσ : Integrable (fun z : Space ↦ (2 * J z) ^ (2 : ℕ)) σ)
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume)) :
    ∀ᵐ p : ℝ × Space ∂(τ.prod volume),
      Integrable (fun z ↦ q p.1 z (p.2 - (1 / 2 : ℝ) • z) * u (p.1, p.2 - z)) σ := by
  have hk : Measurable (fun p : (ℝ × Space) × Space ↦
      q p.1.1 p.2 (p.1.2 - (1 / 2 : ℝ) • p.2) * u (p.1.1, p.1.2 - p.2)) :=
    (hq.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      (measurable_fst.snd.sub (measurable_snd.fun_const_smul _)))).mul
      (hu.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_integrable hk.stronglyMeasurable)).mpr
  filter_upwards [hb, (memLp_slice_two_and_lpNorm_eq_of_prod hu hu₂).1] with t ht htu
  have hqt : Measurable (Function.uncurry (q t)) :=
    hq.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact (memLp_weylShiftIntegral (μ := σ) (A := fun _ ↦ C) 0 1 hqt
    (.of_forall fun z ξ ↦ by simpa only [Real.rpow_one] using ht z ξ)
    (by simpa only [zero_sub, abs_neg, abs_one, ← two_mul, mul_one, one_add_one_eq_two,
      Real.rpow_two] using hσ.const_mul C)
    (by simpa only [Real.rpow_zero, one_smul] using htu)).1

/-- Removing the upper spatial cutoff from the order-one term commutes with the
spacetime pairing against the equally cut test field. The kernel's integrability
and the test field's uniform L² bound follow from their uncut data. -/
theorem tendsto_integral_high_signed_ordering_of_fields
    {τ : Measure ℝ} [SFinite τ] {σ : Measure Space} [SFinite σ]
    {a b C : ℝ} {L : ℝ≥0} {χ : ℝ → ℝ}
    {q : ℝ → Space → Space → ℂ} {u v : ℝ × Space → ℂ}
    (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hL : LipschitzWith L χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ a → χ t = 1) (hzero : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (fun p : (ℝ × Space) × Space ↦ q p.1.1 p.1.2 p.2))
    (hqb : ∀ᵐ t ∂τ, ∀ z ξ, ‖q t z ξ‖ ≤ C * J ξ)
    (hσ : Integrable (fun z : Space ↦ ‖z‖) σ)
    (hσ₂ : Integrable (fun z : Space ↦ (2 * J z) ^ (2 : ℕ)) σ)
    (hu : MemLp u 2 (τ.prod volume)) (hv : Measurable v)
    (hv₂ : MemLp v 2 (τ.prod volume)) :
    let P (R : ℝ) (x : Space) := (carrierP χ R⁻¹ x : ℂ)
    Tendsto (fun R : ℝ ↦ ∫ p : ℝ × Space,
      (weylFourierOp σ (q p.1) (fun x ↦ P R x * v (p.1, x)) p.2 -
        P R p.2 * weylFourierOp σ (q p.1) (fun x ↦ v (p.1, x)) p.2) *
          star (P R p.2 * u p) ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro P
  have hcut (R : ℝ) : MemLp (fun p : ℝ × Space ↦ P R p.2 * u p) 2 (τ.prod volume) ∧
      lpNorm (fun p : ℝ × Space ↦ P R p.2 * u p) 2 (τ.prod volume) ≤ lpNorm u 2 (τ.prod volume) := by
    have hPm : Measurable (fun p : ℝ × Space ↦ P R p.2) :=
      Complex.continuous_ofReal.measurable.comp (hL.continuous.measurable.comp
        ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).const_mul _))
    have hdom (p : ℝ × Space) : ‖P R p.2 * u p‖ ≤ ‖u p‖ := by
      have hk : carrierP χ R⁻¹ p.2 ∈ Icc (0 : ℝ) 1 := hχ _
      change ‖(carrierP χ R⁻¹ p.2 : ℂ) * u p‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hk.2
    refine ⟨hu.mono (hPm.aestronglyMeasurable.mul hu.aestronglyMeasurable) (.of_forall hdom), ?_⟩
    exact (lpNorm_mono_real hu.norm hdom).trans_eq (lpNorm_norm hu.aestronglyMeasurable 2)
  exact tendsto_integral_high_signed_upper_cutoff_ordering_error
    ha hb hC hL hχ hone hzero hq hqb hσ hv hv₂ (.of_forall hcut)
    (ae_integrable_high_signed_order_one_shift hq hqb hσ₂ hv hv₂)

end FourierOrdering

/-- The actual positive-frequency displacement and velocity are jointly measurable
and square-integrable, with the slice energy estimates uniform in the carrier scale. -/
theorem memLp_positiveFrequencyState_joint
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {q : ℝ → Space → Space → ℂ} {χ : ℝ → ℝ} {H : ℝ → ℝ}
    {a : ℝ} {W : Space → ℝ} {w v : ℝ × Space → ℂ}
    (hH : ∀ᵐ t ∂τ, 0 ≤ H t) (hHm : Measurable H) (ha : 0 < a)
    (hχm : Measurable χ) (hχ : ∀ t, |χ t| ≤ 1)
    (hzero : ∀ t, t ≤ a → χ t = 0)
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqb : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ x, ‖q t z x‖ ≤ W z * japaneseBracket x)
    (hW : Integrable (fun z ↦ W z * (2 * japaneseBracket z)) ν)
    (hw : Measurable w) (hv : Measurable v)
    (hw₂ : MemLp (fun p : ℝ × Space ↦ japaneseBracket p.2 • w p) 2 (τ.prod volume))
    (hv₂ : MemLp (fun p : ℝ × Space ↦ carrierR (H p.1) p.2 • v p) 2 (τ.prod volume)) :
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (H t) (fun x ↦ w (t, x)) (fun x ↦ v (t, x))
    let Z₁ := fun p : ℝ × Space ↦ (Z p.1).1 p.2
    let Z₂ := fun p : ℝ × Space ↦ (Z p.1).2 p.2
    Measurable Z₁ ∧ Measurable Z₂ ∧
      (MemLp Z₁ 2 (τ.prod volume) ∧ lpNorm Z₁ 2 (τ.prod volume) ≤
        max 0 (∫ z, W z * (2 * japaneseBracket z) ∂ν) *
          lpNorm (fun p : ℝ × Space ↦ japaneseBracket p.2 • w p) 2 (τ.prod volume)) ∧
      (MemLp Z₂ 2 (τ.prod volume) ∧ lpNorm Z₂ 2 (τ.prod volume) ≤
        (Real.sqrt 2 / min 1 a) *
          lpNorm (fun p : ℝ × Space ↦ carrierR (H p.1) p.2 • v p) 2 (τ.prod volume)) := by
  intro Z Z₁ Z₂
  have hp : Measurable (fun p : ℝ × Space ↦ carrierP χ (H p.1) p.2) :=
    hχm.comp ((hHm.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))
  have hZ₁ : Measurable Z₁ :=
    measurable_timeWeylShiftIntegral hq (hp.smul hw)
  have hZ₂ : Measurable Z₂ := hp.smul hv
  refine ⟨hZ₁, hZ₂, ?_, ?_⟩
  · apply spacetime_memLp_two_of_slice_bound (le_max_left _ _) hw₂ hZ₁.aestronglyMeasurable
    filter_upwards [hqb] with t ht htw
    have hqt : Measurable (Function.uncurry (q t)) := hq.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hb, hn⟩ := memLp_weyl_high_carrierP_field (H := H t) hχm hχ hqt ht hW htw
    exact ⟨hb, hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg)⟩
  · apply spacetime_memLp_two_of_slice_bound
      (div_nonneg (Real.sqrt_nonneg _) (le_min zero_le_one ha.le)) hv₂ hZ₂.aestronglyMeasurable
    filter_upwards [hH] with t ht htv
    exact memLp_high_carrierP_velocity ht ha hχm (hv.comp measurable_prodMk_left) hχ hzero htv

section FourierComposition

local notation "J" => japaneseBracket

private theorem weylFourierOp_comp_eq_pair_of_integrable
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ} {x : Space}
    (hi : Integrable (fun p : Space × Space ↦
      weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (μ.prod ν)) :
    weylFourierOp μ q (weylFourierOp ν f u) x =
      weylPairIntegral μ ν (fun p y ↦ weylComposeAmplitude q f p.1 p.2 y) u x := by
  let K (z w : Space) := q z (x - (1 / 2 : ℝ) • z) *
    (f w (x - z - (1 / 2 : ℝ) • w) * u (x - z - w))
  have half (z : Space) : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
    rw [← add_smul]
    norm_num
  have he (p : Space × Space) : Function.uncurry K p =
      weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2)) := by
    simp only [K, Function.uncurry, weylComposeAmplitude, smul_add]
    rw [show x - ((1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.2) + (1 / 2 : ℝ) • p.2 =
        x - (1 / 2 : ℝ) • p.1 by abel,
      show x - ((1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.2) - (1 / 2 : ℝ) • p.1 =
        x - p.1 - (1 / 2 : ℝ) • p.2 by
          calc
            _ = x - ((1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.1) -
                (1 / 2 : ℝ) • p.2 := by abel
            _ = _ := by rw [half],
      sub_add_eq_sub_sub, mul_assoc]
  have hK := hi.congr (.of_forall fun p ↦ (he p).symm)
  calc
    _ = ∫ z, ∫ w, K z w ∂ν ∂μ := by simp only [weylFourierOp, K, integral_const_mul]
    _ = ∫ p, Function.uncurry K p ∂(μ.prod ν) := (integral_prod _ hK).symm
    _ = _ := integral_congr_ae (.of_forall he)

private theorem ae_integrable_weyl_compose_order_one
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ} {j k : ℕ}
    {A B : Space → ℝ} (hqm : Measurable (Function.uncurry q))
    (hfm : Measurable (Function.uncurry f)) (hum : Measurable u)
    (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ z, 0 ≤ A z) (hB₀ : ∀ z, 0 ≤ B z)
    (hq : ∀ z ξ, ‖q z ξ‖ ≤ A z * J ξ ^ j)
    (hf : ∀ z ξ, ‖f z ξ‖ ≤ B z * J ξ ^ k)
    (hAi : Integrable (fun z ↦ A z * (2 * J z) ^ (j + k)) μ)
    (hBi : Integrable (fun z ↦ B z * (2 * J z) ^ (j + k)) ν)
    (hu : MemLp (fun x ↦ J x ^ (j + k) • u x) 2 volume) :
    ∀ᵐ x ∂(volume : Measure Space), Integrable (fun p : Space × Space ↦
      weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        u (x - (p.1 + p.2))) (μ.prod ν) := by
  let g (x : Space) := J x ^ (j + k) • u x
  let W (p : Space × Space) :=
    (A p.1 * (2 * J p.1) ^ (j + k)) * (B p.2 * (2 * J p.2) ^ (j + k))
  let K (x : Space) (p : Space × Space) :=
    weylComposeAmplitude q f p.1 p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
      u (x - (p.1 + p.2))
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
  have hgm : Measurable g := (hJ.measurable.pow_const _).smul hum
  have hWm : Measurable W :=
    ((hA.mul ((hJ.measurable.const_mul 2).pow_const _)).comp measurable_fst).mul
      ((hB.mul ((hJ.measurable.const_mul 2).pow_const _)).comp measurable_snd)
  have hKm : Measurable (Function.uncurry K) := by
    let S (p : Space × (Space × Space)) := p.2.1 + p.2.2
    let M (p : Space × (Space × Space)) := p.1 - (1 / 2 : ℝ) • S p
    have hs : Measurable S := measurable_snd.fst.add measurable_snd.snd
    have hm : Measurable M := measurable_fst.sub (hs.fun_const_smul _)
    exact ((hqm.comp (measurable_snd.fst.prodMk
      (hm.add (measurable_snd.snd.fun_const_smul _)))).mul
      (hfm.comp (measurable_snd.snd.prodMk (hm.sub (measurable_snd.fst.fun_const_smul _))))).mul
      (hum.comp (measurable_fst.sub hs))
  have hJ₂ (z : Space) : 0 ≤ 2 * J z :=
    mul_nonneg (by norm_num) (japaneseBracket_pos z).le
  refine (memLp_integral_of_norm_le_parametric_shift (s := fun p : Space × Space ↦ p.1 + p.2)
    (K := K) (B := W) (measurable_fst.add measurable_snd) hKm hWm (hAi.mul_prod hBi)
    (fun p ↦ mul_nonneg (mul_nonneg (hA₀ _) (pow_nonneg (hJ₂ _) _))
      (mul_nonneg (hB₀ _) (pow_nonneg (hJ₂ _) _)))
    hgm hu ?_).1
  intro x p
  let y := x - (p.1 + p.2)
  let z := x - (1 / 2 : ℝ) • (p.1 + p.2)
  have hle (v w : Space) : J (v + (1 / 2 : ℝ) • w) ≤ (2 * J w) * J v := by
    simpa only [Real.rpow_one, abs_one] using
      japaneseBracket_add_smul_rpow_le v w (s := 1 / 2) (by norm_num) 1
  have h₁ : J (z + (1 / 2 : ℝ) • p.2) ≤ (2 * J p.1) * (2 * J p.2) * J y := by
    have he : z + (1 / 2 : ℝ) • p.2 = y + p.2 + (1 / 2 : ℝ) • p.1 := by
      dsimp only [z, y]
      rw [smul_add]
      module
    rw [he]
    exact (hle (y + p.2) p.1).trans ((mul_le_mul_of_nonneg_left
      (japaneseBracket_add_le_mul y p.2) (hJ₂ _)).trans_eq (by ring))
  have h₂ : J (z - (1 / 2 : ℝ) • p.1) ≤ (2 * J p.1) * (2 * J p.2) * J y := by
    have he : z - (1 / 2 : ℝ) • p.1 = y + (1 / 2 : ℝ) • p.2 := by
      dsimp only [z, y]
      rw [smul_add]
      module
    rw [he]
    refine (hle y p.2).trans ?_
    have hp₁ : 1 ≤ 2 * J p.1 :=
      (one_le_japaneseBracket p.1).trans (by linarith only [(japaneseBracket_pos p.1).le])
    exact (le_mul_of_one_le_left (mul_nonneg (hJ₂ p.2) (japaneseBracket_pos y).le)
      hp₁).trans_eq (mul_assoc _ _ _).symm
  change ‖q p.1 (z + (1 / 2 : ℝ) • p.2) * f p.2 (z - (1 / 2 : ℝ) • p.1) * u y‖ ≤ W p * ‖g y‖
  simp only [norm_mul, g, norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos y).le _)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul ((hq _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (japaneseBracket_pos _).le h₁ _) (hA₀ _)))
      ((hf _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (japaneseBracket_pos _).le h₂ _) (hB₀ _)))
      (norm_nonneg _) (mul_nonneg (hA₀ _)
        (pow_nonneg (mul_nonneg (mul_nonneg (hJ₂ _) (hJ₂ _)) (japaneseBracket_pos _).le) _)))
    (norm_nonneg _)).trans_eq ?_
  simp only [W, mul_pow, pow_add]
  ring

/-- On the order-one Fourier domain the actual commutator equals the paired
midpoint kernel. Both compositions are absolutely integrable almost everywhere. -/
theorem ae_high_signed_commutator_eq_pair
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ} {A B : Space → ℝ}
    (hqm : Measurable (Function.uncurry q)) (hfm : Measurable (Function.uncurry f))
    (hum : Measurable u) (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ z, 0 ≤ A z) (hB₀ : ∀ z, 0 ≤ B z)
    (hq : ∀ z ξ, ‖q z ξ‖ ≤ A z) (hf : ∀ z ξ, ‖f z ξ‖ ≤ B z * J ξ)
    (hAi : Integrable (fun z ↦ A z * (2 * J z)) μ)
    (hBi : Integrable (fun z ↦ B z * (2 * J z)) ν)
    (hu : MemLp (fun x ↦ J x • u x) 2 volume) :
    (fun x ↦ weylFourierOp μ q (weylFourierOp ν f u) x -
      weylFourierOp ν f (weylFourierOp μ q u) x) =ᵐ[volume]
      weylPairIntegral μ ν (adjointWeylCommutatorAmplitude q f) u := by
  have hqf := ae_integrable_weyl_compose_order_one (j := 0) (k := 1) hqm hfm hum hA hB
    hA₀ hB₀ (by simpa only [pow_zero, mul_one] using hq) (by simpa only [pow_one] using hf)
    (by simpa only [zero_add, pow_one] using hAi) (by simpa only [zero_add, pow_one] using hBi)
    (by simpa only [zero_add, pow_one] using hu)
  have hfq := ae_integrable_weyl_compose_order_one (j := 1) (k := 0) hfm hqm hum hB hA
    hB₀ hA₀ (by simpa only [pow_one] using hf) (by simpa only [pow_zero, mul_one] using hq)
    (by simpa only [add_zero, pow_one] using hBi) (by simpa only [add_zero, pow_one] using hAi)
    (by simpa only [add_zero, pow_one] using hu)
  filter_upwards [hqf, hfq] with x hx hy
  rw [weylFourierOp_comp_eq_pair_of_integrable hx, weylFourierOp_comp_eq_pair_of_integrable hy]
  exact adjoint_weyl_pair_integral_sub_swap q f u x hx hy

/-- The exact midpoint commutator formula applies to the actual upper-cutoff
field on almost every time slice, even for a merely measurable uncut field. -/
theorem ae_high_signed_upper_commutator_eq_pair
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : ℝ → Space → Space → ℂ} {u : ℝ × Space → ℂ} {A B : Space → ℝ}
    {R b : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (hb : 0 ≤ b)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ b, χ t = 0)
    (hqm : ∀ t, Measurable (Function.uncurry (q t)))
    (hfm : ∀ t, Measurable (Function.uncurry (f t)))
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hA : Measurable A) (hB : Measurable B)
    (hA₀ : ∀ z, 0 ≤ A z) (hB₀ : ∀ z, 0 ≤ B z)
    (hq : ∀ᵐ t ∂τ, ∀ z ξ, ‖q t z ξ‖ ≤ A z)
    (hf : ∀ᵐ t ∂τ, ∀ z ξ, ‖f t z ξ‖ ≤ B z * J ξ)
    (hAi : Integrable (fun z ↦ A z * (2 * J z)) μ)
    (hBi : Integrable (fun z ↦ B z * (2 * J z)) ν) :
    let v (t : ℝ) (x : Space) := carrierP χ R⁻¹ x • u (t, x)
    ∀ᵐ t ∂τ, (fun x ↦ weylFourierOp μ (q t) (weylFourierOp ν (f t) (v t)) x -
      weylFourierOp ν (f t) (weylFourierOp μ (q t) (v t)) x) =ᵐ[volume]
      weylPairIntegral μ ν (adjointWeylCommutatorAmplitude (q t) (f t)) (v t) := by
  intro v
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hP : Measurable (carrierP χ R⁻¹ : Space → ℝ) := hχm.comp (hJ.const_mul _)
  filter_upwards [hq, hf, (memLp_slice_two_and_lpNorm_eq_of_prod hu hu₂).1] with t hqt hft hut
  have hum : Measurable (fun x ↦ u (t, x)) := hu.comp measurable_prodMk_left
  have hv : Measurable (v t) := hP.smul hum
  have hv₂ : MemLp (fun x ↦ J x • v t x) 2 volume := by
    refine (hut.const_smul (b * R)).mono (hJ.smul hv).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    change ‖J x • (carrierP χ R⁻¹ x • u (t, x))‖ ≤ ‖(b * R) • u (t, x)‖
    simp only [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hb hR.le)]
    rw [← Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using
      high_signed_upper_cutoff_weight_bound hR hb hχ hzero 1 x) (norm_nonneg _)
  exact ae_high_signed_commutator_eq_pair (hqm t) (hfm t) hv hA hB hA₀ hB₀ hqt hft hAi hBi hv₂

private theorem high_signed_joint_pair_bound {τ : Measure ℝ} [SFinite τ]
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {a : ℝ → Space × Space → Space → ℂ} {W : Space × Space → ℝ}
    {u : ℝ × Space → ℂ}
    (ha : Measurable (fun p : ℝ × (Space × Space) × Space ↦ a p.1 p.2.1 p.2.2))
    (hW : Measurable W) (hWi : Integrable W (μ.prod ν)) (hW₀ : ∀ z, 0 ≤ W z)
    (hb : ∀ᵐ t ∂τ, ∀ z x, ‖a t z x‖ ≤ W z) (hu : Measurable u)
    (hu₂ : MemLp u 2 (τ.prod volume)) :
    let K (p : ℝ × Space) (z : Space × Space) :=
      a p.1 z (p.2 - (1 / 2 : ℝ) • (z.1 + z.2)) * u (p.1, p.2 - (z.1 + z.2))
    let U (p : ℝ × Space) := ∫ z, K p z ∂(μ.prod ν)
    (∀ᵐ p ∂(τ.prod volume), Integrable (K p) (μ.prod ν)) ∧
      MemLp U 2 (τ.prod volume) ∧
      lpNorm U 2 (τ.prod volume) ≤ (∫ z, W z ∂(μ.prod ν)) * lpNorm u 2 (τ.prod volume) := by
  intro K U
  have hKm : Measurable (Function.uncurry K) := by
    let S (p : (ℝ × Space) × (Space × Space)) := p.2.1 + p.2.2
    have hs : Measurable S := measurable_snd.fst.add measurable_snd.snd
    have hη := measurable_fst.snd.sub (hs.fun_const_smul (1 / 2 : ℝ))
    exact (ha.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk hη))).mul
      (hu.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub hs)))
  have hUm : Measurable U := hKm.stronglyMeasurable.integral_prod_right'.measurable
  have hslice : ∀ᵐ t ∂τ, MemLp (fun x ↦ u (t, x)) 2 volume →
      (∀ᵐ x ∂(volume : Measure Space), Integrable (K (t, x)) (μ.prod ν)) ∧
      MemLp (fun x ↦ U (t, x)) 2 volume ∧
      lpNorm (fun x ↦ U (t, x)) 2 volume ≤
        (∫ z, W z ∂(μ.prod ν)) * lpNorm (fun x ↦ u (t, x)) 2 volume := by
    filter_upwards [hb] with t ht htu
    exact memLp_integral_of_norm_le_parametric_shift (s := fun z : Space × Space ↦ z.1 + z.2)
      (K := fun x z ↦ K (t, x) z) (measurable_fst.add measurable_snd)
      (hKm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hW hWi hW₀
      (hu.comp measurable_prodMk_left) htu
      (fun x z ↦ by simpa only [K, norm_mul] using
        mul_le_mul_of_nonneg_right (ht z (x - (1 / 2 : ℝ) • (z.1 + z.2))) (norm_nonneg _))
  refine ⟨(Measure.ae_prod_iff_ae_ae (measurableSet_integrable hKm.stronglyMeasurable)).mpr ?_,
    spacetime_memLp_two_of_slice_bound (integral_nonneg hW₀) hu₂ hUm.aestronglyMeasurable
      (hslice.mono fun _ h hs ↦ (h hs).2)⟩
  exact ((memLp_slice_two_and_lpNorm_eq_of_prod hu hu₂).1.mp hslice).mono fun _ h ↦ h.1

/-- The order-zero paired Weyl action commutes with removal of the upper frequency
cutoff in the input, strongly in the joint time–frequency norm. -/
theorem tendsto_lpNorm_high_signed_paired_action_sub
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {a : ℝ → Space × Space → Space → ℂ} {W : Space × Space → ℝ}
    {u : ℝ × Space → ℂ} {c : ℝ} {χ : ℝ → ℝ}
    (ha : Measurable (fun p : ℝ × (Space × Space) × Space ↦ a p.1 p.2.1 p.2.2))
    (hW : Measurable W) (hWi : Integrable W (μ.prod ν)) (hW₀ : ∀ z, 0 ≤ W z)
    (hb : ∀ᵐ t ∂τ, ∀ z x, ‖a t z x‖ ≤ W z) (hu : Measurable u)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hc : 0 < c)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t ≤ c, χ t = 1) :
    let P (R : ℝ) (p : ℝ × Space) := carrierP χ R⁻¹ p.2 • u p
    let T (w : ℝ × Space → ℂ) (p : ℝ × Space) :=
      weylPairIntegral μ ν (a p.1) (fun x ↦ w (p.1, x)) p.2
    Tendsto (fun R : ℝ ↦ lpNorm (T (P R) - T u) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro P T
  have hJ : Measurable (fun p : ℝ × Space ↦ J p.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hPm (R : ℝ) : Measurable (P R) :=
    (hχm.comp (hJ.const_mul R⁻¹)).smul hu
  have hP (R : ℝ) : MemLp (P R) 2 (τ.prod volume) := by
    refine hu₂.mono (hPm R).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have h : carrierP χ R⁻¹ p.2 ∈ Icc (0 : ℝ) 1 := hχ _
    change ‖carrierP χ R⁻¹ p.2 • u p‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hlim : Tendsto (fun R : ℝ ↦ lpNorm (P R - u) 2 (τ.prod volume)) atTop (𝓝 0) :=
    tendsto_lpNorm_upper_cutoff_sub hc hχm hχ hone measurable_snd hu₂
  refine squeeze_zero (g := fun R ↦ (∫ z, W z ∂(μ.prod ν)) * lpNorm (P R - u) 2 (τ.prod volume))
    (fun _ ↦ lpNorm_nonneg) (fun R ↦ ?_) ?_
  swap
  · simpa only [mul_zero] using hlim.const_mul (∫ z, W z ∂(μ.prod ν))
  obtain ⟨hKP, _, _⟩ := high_signed_joint_pair_bound ha hW hWi hW₀ hb (hPm R) (hP R)
  obtain ⟨hKu, _, _⟩ := high_signed_joint_pair_bound ha hW hWi hW₀ hb hu hu₂
  obtain ⟨_, _, hn⟩ := high_signed_joint_pair_bound ha hW hWi hW₀ hb ((hPm R).sub hu) ((hP R).sub hu₂)
  have he : T (P R) - T u =ᵐ[τ.prod volume] T (P R - u) := by
    filter_upwards [hKP, hKu] with p hp hu'
    change (T (P R) p - T u p) = T (P R - u) p
    unfold T weylPairIntegral
    simp only [Pi.sub_apply, mul_sub]
    exact (integral_sub hp hu').symm
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
  exact hn

/-- The exact signed commutator of a bounded Weyl test and an order-one
generator acts in joint L², and removing the upper input cutoff converges
strongly to this action. This uses the full midpoint cancellation. -/
theorem tendsto_lpNorm_high_signed_upper_commutator_sub
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q g : ℝ → Space → Space → ℂ} {A B : Space → ℝ}
    {u : ℝ × Space → ℂ} {c : ℝ} {χ : ℝ → ℝ}
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hgm : Measurable (fun p : ℝ × Space × Space ↦ g p.1 p.2.1 p.2.2))
    (hAm : Measurable A) (hBm : Measurable B)
    (hA₀ : ∀ z, 0 ≤ A z) (hB₀ : ∀ z, 0 ≤ B z)
    (hq : ∀ t z, Differentiable ℝ (q t z)) (hg : ∀ t z, Differentiable ℝ (g t z))
    (hq₀ : ∀ t z x, ‖q t z x‖ ≤ A z)
    (hq₁ : ∀ t z x, ‖fderiv ℝ (q t z) x‖ ≤ A z * (J x)⁻¹)
    (hg₀ : ∀ t z x, ‖g t z x‖ ≤ B z * J x)
    (hg₁ : ∀ t z x, ‖fderiv ℝ (g t z) x‖ ≤ B z)
    (hAi : Integrable (fun z ↦ A z * (2 * J z)) μ)
    (hBi : Integrable (fun z ↦ B z * (2 * J z) ^ (2 : ℕ)) ν)
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume)) (hc : 0 < c)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t ≤ c, χ t = 1) :
    let P (R : ℝ) (p : ℝ × Space) := carrierP χ R⁻¹ p.2 • u p
    let T (w : ℝ × Space → ℂ) (p : ℝ × Space) :=
      weylPairIntegral μ ν (adjointWeylCommutatorAmplitude (q p.1) (g p.1))
        (fun x ↦ w (p.1, x)) p.2
    MemLp (T u) 2 (τ.prod volume) ∧
      Tendsto (fun R : ℝ ↦ lpNorm (T (P R) - T u) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro P T
  let a (t : ℝ) := adjointWeylCommutatorAmplitude (q t) (g t)
  let U (z : Space) := A z * (2 * J z)
  let V (z : Space) := B z * (2 * J z) ^ (2 : ℕ)
  let W (z : Space × Space) := 2 * (U z.1 * V z.2)
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hWm : Measurable W :=
    (((hAm.mul (hJ.const_mul 2)).comp measurable_fst).mul
      ((hBm.mul ((hJ.const_mul 2).pow_const 2)).comp measurable_snd)).const_mul 2
  have hWi : Integrable W (μ.prod ν) := (hAi.mul_prod hBi).const_mul 2
  have hW₀ (z : Space × Space) : 0 ≤ W z :=
    mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg (hA₀ _) (mul_nonneg (by norm_num) (japaneseBracket_pos _).le))
      (mul_nonneg (hB₀ _) (sq_nonneg _)))
  have ham : Measurable (fun p : ℝ × (Space × Space) × Space ↦ a p.1 p.2.1 p.2.2) := by
    let t (p : ℝ × (Space × Space) × Space) := p.1
    let z (p : ℝ × (Space × Space) × Space) := p.2.1.1
    let w (p : ℝ × (Space × Space) × Space) := p.2.1.2
    let x (p : ℝ × (Space × Space) × Space) := p.2.2
    have ht : Measurable t := measurable_fst
    have hz : Measurable z := measurable_snd.fst.fst
    have hw : Measurable w := measurable_snd.fst.snd
    have hx : Measurable x := measurable_snd.snd
    exact ((hqm.comp (ht.prodMk (hz.prodMk (hx.add (hw.fun_const_smul _))))).mul
      (hgm.comp (ht.prodMk (hw.prodMk (hx.sub (hz.fun_const_smul _)))))).sub
      ((hgm.comp (ht.prodMk (hw.prodMk (hx.add (hz.fun_const_smul _))))).mul
        (hqm.comp (ht.prodMk (hz.prodMk (hx.sub (hw.fun_const_smul _))))))
  have hab (t : ℝ) (z : Space × Space) (x : Space) : ‖a t z x‖ ≤ W z := by
    have he : a t z x = -adjointWeylCommutatorAmplitude (g t) (q t) z.swap x := by
      simp only [a, adjointWeylCommutatorAmplitude, Prod.fst_swap, Prod.snd_swap, neg_sub]
    rw [he, norm_neg]
    have h := norm_adjoint_weyl_commutator_amplitude_le hB₀ hA₀ (hg t) (hq t)
      (hg₀ t) (hg₁ t) (hq₀ t) (hq₁ t) z.2 z.1 x
    exact h.trans_eq (by dsimp only [W, U, V]; ring)
  have hb : ∀ᵐ t ∂τ, ∀ z x, ‖a t z x‖ ≤ W z := .of_forall hab
  have hmem := (high_signed_joint_pair_bound ham hWm hWi hW₀ hb hu hu₂).2.1
  have hlim := tendsto_lpNorm_high_signed_paired_action_sub ham hWm hWi hW₀ hb hu hu₂ hc hχm hχ hone
  exact ⟨hmem, hlim⟩

private theorem integrable_bounded_midpoint_schwartz {Z : Type*} [MeasurableSpace Z]
    {σ : Measure Z} [SFinite σ] {s : Z → Space} {a : Z → Space → ℂ} {W : Z → ℝ}
    (hs : Measurable s) (ha : Measurable (Function.uncurry a)) (hWi : Integrable W σ)
    (hb : ∀ z ξ, ‖a z ξ‖ ≤ W z) (f g : SchwartzMap Space ℂ) :
    Integrable (fun p : Z × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (f (p.2 - s p.1) * star (g p.2))) (σ.prod volume) := by
  let M := SchwartzMap.seminorm ℝ 0 0 f
  have hM := f.norm_le_seminorm ℝ
  have hmajor := (hWi.mul_prod (g.integrable (μ := (volume : Measure Space))).norm).const_mul M
  refine hmajor.mono' ?_ (.of_forall fun p ↦ ?_)
  · have hη := measurable_snd.sub ((hs.comp measurable_fst).fun_const_smul (1 / 2 : ℝ))
    exact ((ha.comp (measurable_fst.prodMk hη)).mul
      ((f.continuous.measurable.comp (measurable_snd.sub (hs.comp measurable_fst))).mul
        ((Complex.continuous_conj.comp g.continuous).measurable.comp measurable_snd))).aestronglyMeasurable
  · have hW₀ := (norm_nonneg _).trans (hb p.1 p.2)
    simp only [norm_mul, norm_star]
    change _ ≤ M * (W p.1 * ‖g p.2‖)
    exact (mul_le_mul (hb _ _) (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hW₀).trans_eq (by ring)

/-- Equal radian syntheses identify the paired and single Weyl actions on
measurable spatial L² fields. Compact Schwartz tests determine the bounded
operators, and translation invariance transfers the result to representatives. -/
theorem ae_high_signed_pair_eq_weyl_of_radian_symbols_eq
    {μ ν σ : Measure Space} [SFinite μ] [SFinite ν] [SFinite σ]
    {a : Space × Space → Space → ℂ} {b : Space → Space → ℂ}
    {U : Space × Space → ℝ} {V : Space → ℝ}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (hUm : Measurable U) (hU : Integrable U (μ.prod ν)) (hV : Integrable V σ)
    (hAu : ∀ z ξ, ‖a z ξ‖ ≤ U z) (hBv : ∀ z ξ, ‖b z ξ‖ ≤ V z)
    (hrec : ∀ y ξ, weylPairShiftSymbol μ ν a y ξ = weylShiftSymbol σ b y ξ)
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    weylPairIntegral μ ν a u =ᵐ[volume] weylFourierOp σ b u := by
  let L := Lp ℂ 2 (volume : Measure Space)
  obtain ⟨C, hC, _⟩ := exists_weyl_pair_integral_clm ha hUm hU hAu
  obtain ⟨D, hD, _⟩ := exists_weylFourierOp_clm hb hV (.of_forall hBv)
  let S (z : Space × Space) := z.1 + z.2
  have hS : Measurable S := measurable_fst.add measurable_snd
  have hC' (w : L) {v : Space → ℂ} (hv : Measurable v) (hw : w =ᵐ[volume] v) :
      C w =ᵐ[volume] weylPairIntegral μ ν a v :=
    (hC w).trans (weyl_pair_integral_congr_ae (Lp.stronglyMeasurable w).measurable hv hw)
  have hD' (w : L) {v : Space → ℂ} (hw : w =ᵐ[volume] v) :
      D w =ᵐ[volume] weylFourierOp σ b v := by
    apply (hD w).trans
    have hshift : QuasiMeasurePreserving (fun x : Space × Space ↦ x.1 - x.2)
        ((volume : Measure Space).prod σ) volume :=
      Measure.quasiMeasurePreserving_fst.comp
        (measurePreserving_sub_prod volume σ).quasiMeasurePreserving
    filter_upwards [Measure.ae_ae_of_ae_prod (hshift.ae hw)] with x hx
    exact integral_congr_ae (hx.mono fun z hz ↦ congrArg (b z (x - (1 / 2 : ℝ) • z) * ·) hz)
  have haI (x : Space) : Integrable (fun p ↦ a p x) (μ.prod ν) :=
    hU.mono' (ha.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun p ↦ hAu p x)
  have hbI (x : Space) : Integrable (fun z ↦ b z x) σ :=
    hV.mono' (hb.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun z ↦ hBv z x)
  have hDense := Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure Space))
    (F := ℂ) (p := 2) (by norm_num)
  have hEq : (fun w : L ↦ C w) = fun w ↦ D w := by
    apply Continuous.ext_on hDense C.continuous D.continuous
    rintro w ⟨f, hfw, hfc, hfs⟩
    let fS := hfc.toSchwartzMap hfs
    have hfw' : w =ᵐ[volume] (fS : Space → ℂ) := hfw
    have hCw := hC' w fS.continuous.measurable hfw'
    have hDw := hD' w hfw'
    have hEqInner : (fun v : L ↦ ⟪v, C w⟫_ℂ) = fun v ↦ ⟪v, D w⟫_ℂ := by
      apply Continuous.ext_on hDense (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)
      rintro v ⟨g, hgv, hgc, hgs⟩
      let gS := hgc.toSchwartzMap hgs
      have hgv' : v =ᵐ[volume] (gS : Space → ℂ) := hgv
      have hiC : ⟪v, C w⟫_ℂ = ∫ x, weylPairIntegral μ ν a fS x * star (gS x) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hgv', hCw] with x hx hCx
        rw [RCLike.inner_apply', hx, hCx, mul_comm]
        rfl
      have hiD : ⟪v, D w⟫_ℂ = ∫ x, weylFourierOp σ b fS x * star (gS x) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hgv', hDw] with x hx hDx
        rw [RCLike.inner_apply', hx, hDx, mul_comm]
        rfl
      change ⟪v, C w⟫_ℂ = ⟪v, D w⟫_ℂ
      rw [hiC, hiD]
      exact integral_weyl_pairing_eq_of_radian_symbols_eq hS measurable_id haI hbI
        (fun x y ↦ hrec y x) fS gS
        (integrable_bounded_midpoint_schwartz hS ha hU hAu fS gS)
        (integrable_bounded_midpoint_schwartz measurable_id hb hV hBv fS gS)
    have h := congrFun hEqInner (C w - D w)
    rw [← sub_eq_zero, ← inner_sub_right, inner_self_eq_zero, sub_eq_zero] at h
    exact h
  let w := hu₂.toLp u
  exact ((hC' w hu hu₂.coeFn_toLp).symm.trans
    (.of_forall fun x ↦ congrArg (fun v : L ↦ v x) (congrFun hEq w))).trans
      (hD' w hu₂.coeFn_toLp)

/-- On a measurable Fourier L² slice the physical first signed correction is
the sum of the free and potential Weyl symbols. The test has a lower magnitude
bound, with its whole high-frequency tail allowed. -/
theorem ae_high_signed_physical_first_correction
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {Q : Space × Space → ℂ} {lam : Space × Space → ℝ}
    {K : Set Space} {H V k₀ : ℝ} {χ : ℝ → ℝ} {u : Space → ℂ}
    {A : Space × Space → ℝ} {B₀ B₁ : Space → ℝ}
    (hK : IsCompact K) (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hQ : ContDiff ℝ ∞ Q) (hlam : ContDiff ℝ ∞ lam) (hχd : ContDiff ℝ ∞ χ)
    (hqrec : ∀ y ξ, weylShiftSymbol μ q y ξ = Q (y, ξ))
    (hfrec : ∀ y ξ, weylShiftSymbol ν f y ξ = cutoffHighSignedProfile χ H V lam (y, ξ))
    (hH : H ≠ 0) (hl : ∀ w, lam w ≠ 0) (hχ : ∀ k, k₀ < k → χ k = 1)
    (hs : ∀ w ∈ tsupport Q, w.1 ∈ K) (hbig : ∀ w ∈ tsupport Q, k₀ < H * lam w)
    (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let a := fun p x ↦ weylPairPoissonAmplitude q
      (fun z ξ ↦ (Complex.I / 2) * f z ξ) p x / Complex.I
    let b₀ := signedCompactAmplitude (highSignedFreeSymbol lam Q)
    let b₁ := signedCompactAmplitude (highSignedPotentialSymbol H V lam Q)
    Measurable (Function.uncurry a) → Measurable A → Integrable A (μ.prod ν) →
    (∀ z ξ, ‖a z ξ‖ ≤ A z) →
    Measurable (Function.uncurry b₀) → Measurable (Function.uncurry b₁) →
    Integrable B₀ radianShiftMeasure → Integrable B₁ radianShiftMeasure →
    (∀ z ξ, ‖b₀ z ξ‖ ≤ B₀ z) → (∀ z ξ, ‖b₁ z ξ‖ ≤ B₁ z) →
    weylPairIntegral μ ν a u =ᵐ[volume]
      weylFourierOp radianShiftMeasure (fun z ξ ↦ b₀ z ξ + b₁ z ξ) u := by
  intro a b₀ b₁ ham hAm hAi ha hbm₀ hbm₁ hBi₀ hBi₁ hb₀ hb₁
  have hbm : Measurable (Function.uncurry (fun z ξ ↦ b₀ z ξ + b₁ z ξ)) := hbm₀.add hbm₁
  refine ae_high_signed_pair_eq_weyl_of_radian_symbols_eq (V := fun z ↦ B₀ z + B₁ z)
    ham hbm hAm hAi (hBi₀.add hBi₁) ha
    (fun z x ↦ (norm_add_le _ _).trans (add_le_add (hb₀ z x) (hb₁ z x)))
    (fun y ξ ↦ ?_) hu hu₂
  have h := weyl_pair_shift_symbol_high_signed_compact_reconstruction hK hq hf hμ hν
    hQ hlam hχd hqrec hfrec hH hl hχ hs hbig y ξ
  change weylPairShiftSymbol μ ν a y ξ = _ at h
  rw [h]
  have hphase : Measurable (fun z : Space ↦ radianPhase y z) := by
    have hi : Continuous (fun z : Space ↦ inner ℝ y z) := continuous_const.inner continuous_id
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hi).mul continuous_const)).measurable
  have hI₀ : Integrable (fun z ↦ radianPhase y z * b₀ z ξ) radianShiftMeasure :=
    hBi₀.mono' (hphase.mul
      (hbm₀.comp measurable_prodMk_right)).aestronglyMeasurable
      (.of_forall fun z ↦ by simpa only [norm_mul, norm_radianPhase, one_mul] using hb₀ z ξ)
  have hI₁ : Integrable (fun z ↦ radianPhase y z * b₁ z ξ) radianShiftMeasure :=
    hBi₁.mono' (hphase.mul
      (hbm₁.comp measurable_prodMk_right)).aestronglyMeasurable
      (.of_forall fun z ↦ by simpa only [norm_mul, norm_radianPhase, one_mul] using hb₁ z ξ)
  simp only [weylShiftSymbol, mul_add]
  exact (integral_add hI₀ hI₁).symm

end FourierComposition

end NLW
