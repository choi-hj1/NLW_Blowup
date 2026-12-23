module

public import NLW.Scalar.PositiveFrequencySystem
public import NLW.Scalar.NarrowWindowTime

import NLW.Scalar.PositiveMetricRemainder
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier regularization for positive-frequency pairings

A fixed-time upper Fourier cutoff cancels one order of a midpoint shift
amplitude. The absolute commutator kernel is controlled by a first shift moment.
-/

public section

namespace NLW

open MeasureTheory Set Filter
open scoped Topology NNReal ContDiff InnerProductSpace Convolution

local notation "J" => japaneseBracket

/-- A smooth upper cutoff profile with unit inner radius and outer radius two.
Applying it to the Japanese bracket divided by the cutoff radius gives a
smooth compactly supported Fourier multiplier. -/
theorem exists_smooth_upper_cutoff :
    ∃ (χ : ℝ → ℝ) (L : ℝ≥0), ContDiff ℝ ∞ χ ∧ LipschitzWith L χ ∧
      (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, t ≤ 1 → χ t = 1) ∧ (∀ t, 2 ≤ t → χ t = 0) := by
  let χ (t : ℝ) := Real.smoothTransition (2 - t)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h₁ (t : ℝ) (ht : t ≤ 1) : χ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [ht])
  have h₀ (t : ℝ) (ht : 2 ≤ t) : χ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
  have hD : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hs : HasCompactSupport (fderiv ℝ χ) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (1 : ℝ) 2) isCompact_Icc
    intro t ht
    by_contra hn
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · have he : χ =ᶠ[𝓝 t] fun _ ↦ 1 :=
        (show ∀ᶠ u in 𝓝 t, u < 1 from Iio_mem_nhds h).mono fun u hu ↦ h₁ u hu.le
      exact ht (he.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (x := t) (1 : ℝ)))
    · have he : χ =ᶠ[𝓝 t] fun _ ↦ 0 :=
        (show ∀ᶠ u in 𝓝 t, 2 < u from Ioi_mem_nhds h).mono fun u hu ↦ h₀ u hu.le
      exact ht (he.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (x := t) (0 : ℝ)))
  obtain ⟨t, ht⟩ := hD.continuous.norm.exists_forall_ge_of_hasCompactSupport hs.norm
  exact ⟨χ, ‖fderiv ℝ χ t‖₊, hχ,
    lipschitzWith_of_nnNorm_fderiv_le (hχ.differentiable (by simp)) ht,
    fun u ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, h₁, h₀⟩

/-- The midpoint estimate for the commutator with the upper multiplier
`χ (J ξ / R)`. A nonzero multiplier difference places at least one endpoint
below the upper edge of the transition. -/
theorem norm_upper_cutoff_commutator_kernel_le
    {R b A : ℝ} {L : ℝ≥0} {χ : ℝ → ℝ}
    {q : Space → Space → ℂ} {v : Space → ℂ}
    (hR : 0 < R) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hL : LipschitzWith L χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hz : ∀ t, b ≤ t → χ t = 0) (hq : ∀ z x, ‖q z x‖ ≤ A * J x)
    (x z : Space) :
    ‖highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) q v x z‖ ≤
      (A * (b * (L : ℝ) + 1) * ‖z‖) * ‖v (x - z)‖ := by
  let d := |χ (R⁻¹ * J (x - z)) - χ (R⁻¹ * J x)|
  have hD : 0 ≤ d := abs_nonneg _
  have hd₁ : d ≤ 1 := by
    have hi := hχ (R⁻¹ * J (x - z))
    have ho := hχ (R⁻¹ * J x)
    exact abs_le.2 ⟨by linarith only [hi.1, ho.2], by linarith only [hi.2, ho.1]⟩
  have hJ (u w : Space) : |J u - J w| ≤ ‖u - w‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
      (lipschitzWith_japaneseBracket (E := Space)).dist_le_mul u w
  have hdL : d ≤ (L : ℝ) * R⁻¹ * ‖z‖ := by
    have hh := hL.dist_le_mul (R⁻¹ * J (x - z)) (R⁻¹ * J x)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hR.le), ← mul_assoc] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sub_sub_cancel_left, norm_neg] using hJ (x - z) x
  have hmid : J (x - (1 / 2 : ℝ) • z) * d ≤ (b * (L : ℝ) + 1) * ‖z‖ := by
    by_cases hd : d = 0
    · rw [hd, mul_zero]
      positivity
    have hend : J x ≤ b * R ∨ J (x - z) ≤ b * R := by
      by_contra! h
      have hr (u : Space) (hu : b * R < J u) : b ≤ R⁻¹ * J u := by
        rw [inv_mul_eq_div, le_div_iff₀ hR]
        exact hu.le
      exact hd (by simp only [d, hz _ (hr _ h.1), hz _ (hr _ h.2), sub_self, abs_zero])
    have hmid (w : Space) (hw : J w ≤ b * R)
        (hw' : ‖(x - (1 / 2 : ℝ) • z) - w‖ ≤ ‖z‖) :
        J (x - (1 / 2 : ℝ) • z) ≤ b * R + ‖z‖ := by
      have hh := (le_abs_self _).trans ((hJ _ _).trans hw')
      linarith only [hh, hw]
    have hm : J (x - (1 / 2 : ℝ) • z) ≤ b * R + ‖z‖ := by
      rcases hend with hx | hy
      · apply hmid x hx
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
        linarith only [norm_nonneg z]
      · apply hmid (x - z) hy
        have he : (x - (1 / 2 : ℝ) • z) - (x - z) = (1 / 2 : ℝ) • z := by module
        rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
        linarith only [norm_nonneg z]
    calc
      _ ≤ (b * R + ‖z‖) * d := mul_le_mul_of_nonneg_right hm hD
      _ ≤ b * R * ((L : ℝ) * R⁻¹ * ‖z‖) + ‖z‖ * 1 := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hdL (mul_nonneg hb hR.le))
          (mul_le_mul_of_nonneg_left hd₁ (norm_nonneg _))
      _ = _ := by
        have hInv : R * R⁻¹ = 1 := mul_inv_cancel₀ hR.ne'
        rw [show b * R * ((L : ℝ) * R⁻¹ * ‖z‖) = b * L * ‖z‖ * (R * R⁻¹) by ring,
          hInv]
        ring
  simp only [highCutoffCommutatorKernel, carrierP, Complex.ofReal_one, one_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  change ‖q z (x - (1 / 2 : ℝ) • z)‖ * d * ‖v (x - z)‖ ≤ _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (A * J (x - (1 / 2 : ℝ) • z)) * d := mul_le_mul_of_nonneg_right (hq _ _) hD
    _ = A * (J (x - (1 / 2 : ℝ) • z) * d) := mul_assoc _ _ _
    _ ≤ A * ((b * (L : ℝ) + 1) * ‖z‖) := mul_le_mul_of_nonneg_left hmid hA
    _ = _ := (mul_assoc _ _ _).symm

private theorem measurable_upper_cutoff_kernel {R : ℝ} {χ : ℝ → ℝ}
    {q : Space → Space → ℂ} {v : Space → ℂ}
    (hχ : Measurable χ) (hq : Measurable (Function.uncurry q)) (hv : Measurable v) :
    Measurable (Function.uncurry (highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) q v)) := by
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hc : Measurable (carrierP χ R⁻¹ : Space → ℝ) := hχ.comp (hJ.const_mul _)
  have hs : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hm : Measurable (fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2)) :=
    measurable_snd.prodMk (measurable_fst.sub (measurable_snd.fun_const_smul _))
  change Measurable (fun p : Space × Space ↦
    highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) q v p.1 p.2)
  simp only [highCutoffCommutatorKernel, carrierP, Complex.ofReal_one, one_mul]
  exact ((hq.comp hm).mul (Complex.continuous_ofReal.measurable.comp
    ((hc.comp hs).sub (hc.comp measurable_fst)))).mul (hv.comp hs)

/-- The order-one commutator with the upper Fourier cutoff extends to
unweighted square-integrable inputs, with a bound independent of its radius. -/
theorem memLp_upper_cutoff_commutator
    {σ : Measure Space} [SFinite σ] {R b A : ℝ} {L : ℝ≥0}
    {χ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ}
    (hR : 0 < R) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hL : LipschitzWith L χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hz : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (Function.uncurry q)) (hqA : ∀ z x, ‖q z x‖ ≤ A * J x)
    (hσ : Integrable (fun z : Space ↦ ‖z‖) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
    let K := highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) q v
    (∀ᵐ x ∂(volume : Measure Space), Integrable (K x) σ) ∧
      MemLp (fun x ↦ ∫ z, K x z ∂σ) 2 volume ∧
      lpNorm (fun x ↦ ∫ z, K x z ∂σ) 2 volume ≤
        (A * (b * (L : ℝ) + 1) * ∫ z, ‖z‖ ∂σ) * lpNorm v 2 volume := by
  let B (z : Space) := A * (b * (L : ℝ) + 1) * ‖z‖
  have hB₀ (z : Space) : 0 ≤ B z := by dsimp only [B]; positivity
  simpa only [B, Pi.mul_apply, integral_const_mul] using
    memLp_integral_of_norm_le_parametric_shift (s := id) (B := B)
      measurable_id (measurable_upper_cutoff_kernel (R := R) hL.continuous.measurable hq hv)
      (measurable_const.mul continuous_norm.measurable) (hσ.const_mul _)
      hB₀ hv hv₂ (norm_upper_cutoff_commutator_kernel_le hR hb hA hL hχ hz hqA)

/-- On bounded input frequencies the upper cutoff commutator uses only the
first absolute moment on the separated shift tail. -/
theorem lpNorm_upper_cutoff_commutator_le_shift_tail
    {σ : Measure Space} [SFinite σ] {R a b A M : ℝ} {L : ℝ≥0}
    {χ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ}
    (hR : 0 < R) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hL : LipschitzWith L χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ a → χ t = 1) (hz : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (Function.uncurry q)) (hqA : ∀ z x, ‖q z x‖ ≤ A * J x)
    (hσ : Integrable (fun z : Space ↦ ‖z‖) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 volume)
    (hM : ∀ x, M < J x → v x = 0) (hMR : M ≤ a * R) :
    lpNorm (fun x ↦ ∫ z, highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) q v x z ∂σ)
      2 (volume : Measure Space) ≤
      (A * (b * (L : ℝ) + 1) * ∫ z in {z : Space | a * R - M < ‖z‖}, ‖z‖ ∂σ) *
        lpNorm v 2 volume := by
  let T := {z : Space | a * R - M < ‖z‖}
  let C := A * (b * (L : ℝ) + 1)
  let B := T.indicator (fun z ↦ C * ‖z‖)
  have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_norm.measurable
  have hB₀ : ∀ z, 0 ≤ B z := fun z ↦
    indicator_nonneg (fun y _ ↦ mul_nonneg (by dsimp only [C]; positivity) (norm_nonneg y)) z
  have hdom (x z : Space) :
      ‖highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) q v x z‖ ≤ B z * ‖v (x - z)‖ := by
    by_cases ht : z ∈ T
    · rw [show B z = C * ‖z‖ from indicator_of_mem ht _]
      exact norm_upper_cutoff_commutator_kernel_le hR hb hA hL hχ hz hqA x z
    rw [show B z = 0 from indicator_of_notMem ht _, zero_mul]
    by_cases hs : M < J (x - z)
    · simp only [highCutoffCommutatorKernel, hM _ hs, mul_zero, norm_zero, le_refl]
    have hshift : ‖z‖ ≤ a * R - M := le_of_not_gt ht
    have hdiff := (lipschitzWith_japaneseBracket (E := Space)).dist_le_mul x (x - z)
    have hdiff' : J x - J (x - z) ≤ ‖z‖ := (le_abs_self _).trans (by
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul, sub_sub_cancel]
        using hdiff)
    have hin : J (x - z) ≤ a * R := (le_of_not_gt hs).trans hMR
    have hout : J x ≤ a * R := by linarith only [le_of_not_gt hs, hshift, hdiff']
    have hc (u : Space) (hu : J u ≤ a * R) : carrierP χ R⁻¹ u = 1 := by
      apply hone
      rwa [inv_mul_eq_div, div_le_iff₀ hR]
    simp only [highCutoffCommutatorKernel, hc _ hin, hc _ hout, sub_self,
      Complex.ofReal_zero, mul_zero, zero_mul, norm_zero, le_refl]
  obtain ⟨_, _, hn⟩ := memLp_integral_of_norm_le_parametric_shift (s := id) (B := B)
    measurable_id (measurable_upper_cutoff_kernel (R := R) hL.continuous.measurable hq hv)
    ((measurable_const.mul continuous_norm.measurable).indicator hT)
    ((hσ.const_mul C).indicator hT) hB₀ hv hv₂ hdom
  rw [show (∫ z, B z ∂σ) = C * ∫ z in T, ‖z‖ ∂σ by
    change (∫ z, T.indicator (fun z ↦ C * ‖z‖) z ∂σ) = _
    rw [integral_indicator hT, integral_const_mul]] at hn
  exact hn

/-- The upper cutoff commutator tends strongly to zero for each square-integrable
input. A single convolution with the first shift moment dominates all radii. -/
theorem tendsto_lpNorm_upper_cutoff_commutator
    {σ : Measure Space} [SFinite σ] {a b A : ℝ} {L : ℝ≥0}
    {χ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ}
    (ha : 0 < a) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hL : LipschitzWith L χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ a → χ t = 1) (hz : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (Function.uncurry q)) (hqA : ∀ z x, ‖q z x‖ ≤ A * J x)
    (hσ : Integrable (fun z : Space ↦ ‖z‖) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
    Tendsto (fun R : ℝ ↦ lpNorm
      (fun x ↦ ∫ z, highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) q v x z ∂σ)
      2 (volume : Measure Space)) atTop (𝓝 0) := by
  let K (R : ℝ) := highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1) q v
  let B (z : Space) := A * (b * (L : ℝ) + 1) * ‖z‖
  let G (x z : Space) : ℝ := B z * ‖v (x - z)‖
  let g (x : Space) : ℂ := ∫ z, (G x z : ℂ) ∂σ
  let V (R : ℝ) (x : Space) := ∫ z, K R x z ∂σ
  have hB₀ (z : Space) : 0 ≤ B z := by dsimp only [B]; positivity
  have hG₀ (x z : Space) : 0 ≤ G x z := mul_nonneg (hB₀ z) (norm_nonneg _)
  have hGnorm (x z : Space) : ‖(G x z : ℂ)‖ = G x z := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ x z)]
  have hBm : Measurable B := measurable_const.mul continuous_norm.measurable
  have hGm : Measurable (Function.uncurry (fun x z ↦ (G x z : ℂ))) :=
    Complex.continuous_ofReal.measurable.comp
      ((hBm.comp measurable_snd).mul (hv.comp (measurable_fst.sub measurable_snd)).norm)
  obtain ⟨hGi, hg, _⟩ := memLp_integral_of_norm_le_parametric_shift (s := id)
    measurable_id hGm hBm (hσ.const_mul _) hB₀ hv hv₂ (fun x z ↦ (hGnorm x z).le)
  have hGi' : ∀ᵐ x ∂(volume : Measure Space), Integrable (G x) σ := by
    filter_upwards [hGi] with x hx
    simpa only [hGnorm] using hx.norm
  have hK (R : ℝ) := measurable_upper_cutoff_kernel (R := R) hL.continuous.measurable hq hv
  have hKm (R : ℝ) (x : Space) : Measurable (K R x) := (hK R).comp measurable_prodMk_left
  have hbound (R : ℝ) (hR : 0 < R) (x z : Space) : ‖K R x z‖ ≤ G x z :=
    norm_upper_cutoff_commutator_kernel_le hR hb hA hL hχ hz hqA x z
  have hVm (R : ℝ) : AEStronglyMeasurable (V R) (volume : Measure Space) :=
    (hK R).aestronglyMeasurable.integral_prod_right'
  have hVlim : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun R ↦ V R x) atTop (𝓝 0) := by
    filter_upwards [hGi'] with x hx
    have hdom : ∀ᶠ R : ℝ in atTop, ∀ᵐ z ∂σ, ‖K R x z‖ ≤ G x z :=
      (eventually_gt_atTop 0).mono fun R hR ↦ .of_forall (hbound R hR x)
    have hlim (z : Space) : Tendsto (fun R ↦ K R x z) atTop (𝓝 (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (J x) (J (x - z)) / a)] with R hR
      have hrad (u : Space) (hu : J u ≤ max (J x) (J (x - z))) : J u / a ≤ R :=
        (div_le_div_of_nonneg_right hu ha.le).trans hR
      have hr : 0 < R := (div_pos (japaneseBracket_pos x) ha).trans_le (hrad x (le_max_left _ _))
      have hone' (u : Space) (hu : J u ≤ max (J x) (J (x - z))) :
          χ (R⁻¹ * J u) = 1 := by
        apply hone
        rw [inv_mul_eq_div, div_le_iff₀ hr]
        exact ((div_le_iff₀ ha).mp (hrad u hu)).trans_eq (mul_comm _ _)
      simp only [K, highCutoffCommutatorKernel, carrierP, hone' x (le_max_left _ _),
        hone' (x - z) (le_max_right _ _), sub_self, Complex.ofReal_zero, mul_zero, zero_mul]
    simpa only [V, integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (G x) (.of_forall fun R ↦ (hKm R x).aestronglyMeasurable) hdom hx (.of_forall hlim)
  have hVI : Tendsto (fun R ↦ ∫ x, ‖V R x‖ ^ 2) atTop (𝓝 0) := by
    have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    have hlim : ∀ᵐ x ∂(volume : Measure Space),
        Tendsto (fun R ↦ ‖V R x‖ ^ 2) atTop (𝓝 ((fun _ : Space ↦ (0 : ℝ)) x)) := by
      filter_upwards [hVlim] with x hx
      simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hx.norm.pow 2
    have hbound' : ∀ᶠ R : ℝ in atTop, ∀ᵐ x ∂(volume : Measure Space),
        ‖‖V R x‖ ^ 2‖ ≤ ‖g x‖ ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      filter_upwards [hGi'] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      change ‖V R x‖ ≤ ‖∫ z, (G x z : ℂ) ∂σ‖
      rw [integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg (hG₀ x))]
      have hiK := hx.mono' (hKm R x).aestronglyMeasurable (.of_forall (hbound R hR x))
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono hiK.norm hx (hbound R hR x))
    simpa only [integral_zero, Pi.pow_apply] using
      tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖ ^ 2)
        (.of_forall fun R ↦ (hVm R).norm.pow 2) hbound' hi hlim
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hVI
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun R ↦ ?_
  change Real.sqrt (∫ x, ‖V R x‖ ^ 2) = lpNorm (V R) 2 volume
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (hVm R),
    Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

private theorem upper_pairing_lpNorm_two_eq_sqrt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two]

/-- The upper commutator converges in joint spacetime L² when the
first shift moment and the order-one amplitude bound are uniform on the slab.
The time measure can be the restriction to that slab. -/
theorem tendsto_lpNorm_upper_cutoff_commutator_spacetime
    {τ : Measure ℝ} [SFinite τ] {σ : Measure Space} [SFinite σ]
    {a b A : ℝ} {L : ℝ≥0} {χ : ℝ → ℝ}
    {q : ℝ → Space → Space → ℂ} {v : ℝ × Space → ℂ}
    (ha : 0 < a) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hL : LipschitzWith L χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ a → χ t = 1) (hz : ∀ t, b ≤ t → χ t = 0)
    (hq : Measurable (fun p : (ℝ × Space) × Space ↦ q p.1.1 p.1.2 p.2))
    (hqA : ∀ᵐ t ∂τ, ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hσ : Integrable (fun z : Space ↦ ‖z‖) σ)
    (hv : Measurable v) (hv₂ : MemLp v 2 (τ.prod volume)) :
    Tendsto (fun R : ℝ ↦ lpNorm
      (fun p : ℝ × Space ↦ ∫ z, highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1)
        (q p.1) (fun y ↦ v (p.1, y)) p.2 z ∂σ)
      2 (τ.prod volume)) atTop (𝓝 0) := by
  let V (R : ℝ) (p : ℝ × Space) := ∫ z, highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1)
    (q p.1) (fun y ↦ v (p.1, y)) p.2 z ∂σ
  let C := A * (b * (L : ℝ) + 1) * ∫ z, ‖z‖ ∂σ
  let j (t : ℝ) := ∫ x : Space, ‖v (t, x)‖ ^ 2
  let g (R t : ℝ) := ∫ x : Space, ‖V R (t, x)‖ ^ 2
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (by positivity) (integral_nonneg fun z ↦ norm_nonneg z)
  have hVm (R : ℝ) : Measurable (V R) := by
    have hs : Measurable (fun p : (ℝ × Space) × Space ↦ p.1.2 - p.2) :=
      measurable_fst.snd.sub measurable_snd
    have hm : Measurable (fun p : (ℝ × Space) × Space ↦
        ((p.1.1, p.2), p.1.2 - (1 / 2 : ℝ) • p.2)) :=
      (measurable_fst.fst.prodMk measurable_snd).prodMk
        (measurable_fst.snd.sub (measurable_snd.fun_const_smul _))
    have hc : Measurable (carrierP χ R⁻¹ : Space → ℝ) :=
      hL.continuous.measurable.comp
        ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul _)
    have hk : Measurable (fun p : (ℝ × Space) × Space ↦
        highCutoffCommutatorKernel R⁻¹ χ (fun _ ↦ 1)
          (q p.1.1) (fun y ↦ v (p.1.1, y)) p.1.2 p.2) := by
      simp only [highCutoffCommutatorKernel, Complex.ofReal_one, carrierP, one_mul]
      exact ((hq.comp hm).mul (Complex.continuous_ofReal.measurable.comp
        ((hc.comp hs).sub (hc.comp measurable_fst.snd)))).mul
          (hv.comp (measurable_fst.fst.prodMk hs))
    exact hk.stronglyMeasurable.integral_prod_right'.measurable
  have hq' (t : ℝ) : Measurable (Function.uncurry (q t)) :=
    hq.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hv' (t : ℝ) : Measurable (fun x ↦ v (t, x)) := hv.comp measurable_prodMk_left
  have hVi (R t : ℝ) : AEStronglyMeasurable (fun x ↦ V R (t, x)) volume :=
    ((hVm R).comp measurable_prodMk_left).aestronglyMeasurable
  have hjI := (memLp_two_iff_integrable_sq_norm hv₂.aestronglyMeasurable).mp hv₂
  have hs : ∀ᵐ t ∂τ, MemLp (fun x ↦ v (t, x)) 2 volume := by
    filter_upwards [hjI.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq_norm (hv' t).aestronglyMeasurable).mpr ht
  have hV₂ (R : ℝ) (hR : 0 < R) :
      ∀ᵐ t ∂τ, MemLp (fun x ↦ V R (t, x)) 2 volume ∧
        lpNorm (fun x ↦ V R (t, x)) 2 volume ≤ C * lpNorm (fun x ↦ v (t, x)) 2 volume := by
    filter_upwards [hqA, hs] with t ht ht₂
    exact (memLp_upper_cutoff_commutator hR hb hA hL hχ hz (hq' t) ht hσ (hv' t) ht₂).2
  have hlim : ∀ᵐ t ∂τ, Tendsto (fun R ↦ g R t) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hqA, hs] with t ht ht₂
    have hh := tendsto_lpNorm_upper_cutoff_commutator ha hb hA hL hχ hone hz (hq' t) ht hσ (hv' t) ht₂
    refine (show Tendsto (fun R ↦ lpNorm (fun x ↦ V R (t, x)) 2 volume ^ 2)
      atTop (𝓝 0) by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh.pow 2).congr fun R ↦ ?_
    rw [upper_pairing_lpNorm_two_eq_sqrt (hVi R t),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ᵐ t ∂τ, ‖g R t‖ ≤ C ^ 2 * j t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    filter_upwards [hV₂ R hR] with t ht
    have hh := pow_le_pow_left₀ lpNorm_nonneg ht.2 2
    rw [upper_pairing_lpNorm_two_eq_sqrt (hVi R t),
      upper_pairing_lpNorm_two_eq_sqrt (hv' t).aestronglyMeasurable, mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hh
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hh
  have hI : Tendsto (fun R ↦ ∫ t, g R t ∂τ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (f := fun _ ↦ (0 : ℝ)) (fun t ↦ C ^ 2 * j t)
      (.of_forall fun R ↦ ((hVm R).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      hbound (hjI.integral_prod_left.const_mul _) hlim
  have hh := (Real.continuous_sqrt.tendsto 0).comp hI
  simp only [Real.sqrt_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hV := (memLp_metric_remainder_of_slice_bound hC hv₂ (hVm R) (hV₂ R hR)).1
  have hVI := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  change Real.sqrt (∫ t, g R t ∂τ) = lpNorm (V R) 2 (τ.prod volume)
  rw [upper_pairing_lpNorm_two_eq_sqrt hV.aestronglyMeasurable, integral_prod _ hVI]

/-- An upper cutoff with a unit inner plateau converges strongly to the
identity. The sample map can be spatial frequency on spacetime. -/
theorem tendsto_lpNorm_upper_cutoff_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : ℝ} {χ : ℝ → ℝ} {ξ : X → Space} {v : X → ℂ}
    (ha : 0 < a) (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ a → χ t = 1) (hξ : Measurable ξ) (hv : MemLp v 2 μ) :
    Tendsto (fun R : ℝ ↦ lpNorm (fun x ↦ carrierP χ R⁻¹ (ξ x) • v x - v x) 2 μ)
      atTop (𝓝 0) := by
  let e (R : ℝ) (x : X) := carrierP χ R⁻¹ (ξ x) • v x - v x
  have hem (R : ℝ) : AEStronglyMeasurable (e R) μ := by
    have hc : Measurable (fun x ↦ carrierP χ R⁻¹ (ξ x)) := hχm.comp
      (((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp hξ).const_mul _)
    exact (hc.aestronglyMeasurable.smul hv.aestronglyMeasurable).sub hv.aestronglyMeasurable
  have hui := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hb (R : ℝ) (x : X) : ‖e R x‖ ≤ ‖v x‖ := by
    let k := carrierP χ R⁻¹ (ξ x)
    have hk : k ∈ Icc (0 : ℝ) 1 := hχ _
    change ‖k • v x - v x‖ ≤ ‖v x‖
    rw [show k • v x - v x = (k - 1) • v x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hk.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hk.1])
  have hl (x : X) : Tendsto (fun R ↦ ‖e R x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (J (ξ x) / a)] with R hR
    have hr : 0 < R := (div_pos (japaneseBracket_pos _) ha).trans_le hR
    have hc : carrierP χ R⁻¹ (ξ x) = 1 := by
      apply hone
      rw [inv_mul_eq_div, div_le_iff₀ hr, mul_comm a R]
      exact (div_le_iff₀ ha).mp hR
    simp only [e, hc, one_smul, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hI : Tendsto (fun R ↦ ∫ x, ‖e R x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero, Pi.pow_apply] using
      tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun x ↦ ‖v x‖ ^ 2) (.of_forall fun R ↦ (hem R).norm.pow 2)
        (.of_forall fun R ↦ .of_forall fun x ↦ by
          rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hb R x) 2)
        hui (.of_forall hl)
  have hh := (Real.continuous_sqrt.tendsto 0).comp hI
  simp only [Real.sqrt_zero] at hh
  exact hh.congr fun R ↦ (upper_pairing_lpNorm_two_eq_sqrt (hem R)).symm

/-- Time mollification commutes with a distributional time derivative at
points whose translated kernel support lies in the open slab. -/
theorem hasDerivAt_time_convolution_of_weak_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b t r : ℝ} {ρ : ℝ → ℝ} {u v : ℝ → E}
    (hu : LocallyIntegrable u volume)
    (hρ : ContDiff ℝ ∞ ρ) (hs : tsupport ρ ⊆ Icc (-r) r)
    (hat : a < t - r) (htb : t + r < b)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ s, deriv φ s • u s) = -(∫ s, φ s • v s)) :
    HasDerivAt (fun x ↦ ∫ s, ρ (x - s) • u s) (∫ s, ρ (t - s) • v s) t := by
  let φ (s : ℝ) := ρ (t - s)
  have hφ : ContDiff ℝ ∞ φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hφs : tsupport φ ⊆ Icc (t - r) (t + r) := by
    apply closure_minimal _ isClosed_Icc
    intro s h
    have hh := hs (subset_tsupport ρ (show t - s ∈ Function.support ρ from h))
    exact ⟨by linarith only [hh.2], by linarith only [hh.1]⟩
  have hφc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset isClosed_closure hφs
  have hφab : tsupport φ ⊆ Ioo a b := fun s h ↦
    ⟨hat.trans_le (hφs h).1, (hφs h).2.trans_lt htb⟩
  have hw := hweak φ hφ hφc hφab
  have hρd := hρ.differentiable (by simp)
  have hφd (s : ℝ) : deriv φ s = -deriv ρ (t - s) := by
    have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) s := by
      simpa only [id_eq] using (hasDerivAt_id s).const_sub t
    change deriv (ρ ∘ fun x : ℝ ↦ t - x) s = _
    simpa only [mul_neg, mul_one] using ((hρd (t - s)).hasDerivAt.comp s hsub).deriv
  have hcρ : HasCompactSupport ρ := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hc := hcρ.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hρ.of_le (by simp)) hu t
  have heq : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) =
      (fun x ↦ ∫ s, ρ (x - s) • u s) :=
    funext fun _ ↦ convolution_lsmul_swap
  rw [heq, convolution_lsmul_swap] at hc
  simp only [hφd, neg_smul, integral_neg, neg_inj] at hw
  exact hc.congr_deriv hw

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "MatC" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Op" => PairL² →L[ℂ] PairL²

/-- For a continuously differentiable regularization, the narrow-window
quadratic derivative integrates to zero on a slab containing the time support. -/
theorem integral_narrowWindow_weighted_pairing_deriv_eq_zero_of_tsupport
    {a b : ℝ} {y₀ : Space} {H : ℝ → ℝ} {q : ℝ → Space → Space → MatC}
    {W : ℝ → Op} {Z : ℝ → PairL²}
    (hH : ContDiff ℝ 1 H) (hW : ContDiff ℝ 1 W) (hZ : ContDiff ℝ 1 Z)
    (hrep : ∀ t u v, ⟪v, W t u⟫_ℂ = narrowWindowWeylPairing y₀ (H t) (q t) u v)
    (hs : tsupport Z ⊆ Ioo a b) :
    (∫ t in a..b,
        deriv H t • ⟪Z t, W t (Z t)⟫_ℂ +
          H t • (⟪Z t, deriv W t (Z t) + W t (deriv Z t)⟫_ℂ +
            ⟪deriv Z t, W t (Z t)⟫_ℂ)) = 0 := by
  let e (t : ℝ) := H t • narrowWindowWeylPairing y₀ (H t) (q t) (Z t) (Z t)
  let p (t : ℝ) := deriv H t • ⟪Z t, W t (Z t)⟫_ℂ +
    H t • (⟪Z t, deriv W t (Z t) + W t (deriv Z t)⟫_ℂ +
      ⟪deriv Z t, W t (Z t)⟫_ℂ)
  have hd (t : ℝ) : HasDerivAt e (p t) t :=
    hasDerivAt_narrowWindow_weighted_pairing (.of_forall hrep)
      ((hH.differentiable one_ne_zero t).hasDerivAt)
      ((hW.differentiable one_ne_zero t).hasDerivAt)
      ((hZ.differentiable one_ne_zero t).hasDerivAt)
      ((hZ.differentiable one_ne_zero t).hasDerivAt)
  have hHd : Continuous (deriv H) := hH.continuous_deriv le_rfl
  have hWd : Continuous (deriv W) := hW.continuous_deriv le_rfl
  have hZd : Continuous (deriv Z) := hZ.continuous_deriv le_rfl
  have hWZ := hW.continuous.clm_apply hZ.continuous
  have hp : Continuous p :=
    (hHd.smul (hZ.continuous.inner hWZ)).add
      (hH.continuous.smul
        ((hZ.continuous.inner ((hWd.clm_apply hZ.continuous).add
          (hW.continuous.clm_apply hZd))).add (hZd.inner hWZ)))
  have hzero (t : ℝ) (ht : t ∉ Ioo a b) : e t = 0 := by
    have htZ : Z t = 0 := image_eq_zero_of_notMem_tsupport (fun ht' ↦ ht (hs ht'))
    rw [show e t = H t • ⟪Z t, W t (Z t)⟫_ℂ from congrArg (H t • ·) (hrep t _ _).symm,
      htZ, inner_zero_left, smul_zero]
  change (∫ t in a..b, p t) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (hp.intervalIntegrable a b), hzero a (fun h ↦ lt_irrefl _ h.1),
    hzero b (fun h ↦ lt_irrefl _ h.2), sub_self]

/-- A compactly supported weak time equation gives the integrated narrow-window
pairing for its mollification. The slab `(a₀,b₀)` contains the translated kernels
throughout the interval of integration. The support of the mollification
is contained in `[c-r,d+r]`. -/
theorem integral_narrowWindow_mollified_pairing_of_weak_deriv
    {a₀ b₀ a b c d r : ℝ} {y₀ : Space} {H : ℝ → ℝ}
    {q : ℝ → Space → Space → MatC} {W : ℝ → Op} {u v : ℝ → PairL²}
    {ρ : ℝ → ℝ} (hab : a ≤ b)
    (ha₀ : a₀ < a - r) (hb₀ : b + r < b₀) (hac : a < c - r) (hdb : d + r < b)
    (hu : LocallyIntegrable u volume) (huS : tsupport u ⊆ Icc c d)
    (hρ : ContDiff ℝ ∞ ρ) (hρS : tsupport ρ ⊆ Icc (-r) r)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a₀ b₀ →
      (∫ s, deriv φ s • u s) = -(∫ s, φ s • v s))
    (hH : ContDiff ℝ 1 H) (hW : ContDiff ℝ 1 W)
    (hrep : ∀ t u v, ⟪v, W t u⟫_ℂ = narrowWindowWeylPairing y₀ (H t) (q t) u v) :
    let U (t : ℝ) := ∫ s, ρ (t - s) • u s
    let V (t : ℝ) := ∫ s, ρ (t - s) • v s
    (∫ t in a..b, deriv H t • ⟪U t, W t (U t)⟫_ℂ +
      H t • (⟪U t, deriv W t (U t) + W t (V t)⟫_ℂ + ⟪V t, W t (U t)⟫_ℂ)) = 0 := by
  intro U V
  have hcρ : HasCompactSupport ρ := isCompact_Icc.of_isClosed_subset isClosed_closure hρS
  have hU : ContDiff ℝ 1 U := by
    have heq : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) = U :=
      funext fun _ ↦ convolution_lsmul_swap
    rw [← heq]
    exact hcρ.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hρ.of_le (by simp)) hu
  have hUs : tsupport U ⊆ Icc (c - r) (d + r) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra h
    apply ht
    have hz (s : ℝ) : ρ (t - s) • u s = 0 := by
      by_cases hs : s ∈ tsupport u
      · have hρz : t - s ∉ tsupport ρ := by
          intro h'
          have hx := huS hs
          have hy := hρS h'
          exact h ⟨by linarith only [hx.1, hy.1], by linarith only [hx.2, hy.2]⟩
        rw [image_eq_zero_of_notMem_tsupport hρz, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport hs, smul_zero]
    change (∫ s, ρ (t - s) • u s) = 0
    simp only [hz, integral_zero]
  have hUs' : tsupport U ⊆ Ioo a b := fun t ht ↦
    ⟨hac.trans_le (hUs ht).1, (hUs ht).2.trans_lt hdb⟩
  rw [← integral_narrowWindow_weighted_pairing_deriv_eq_zero_of_tsupport hH hW hU hrep hUs']
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  have hder : deriv U t = V t :=
    (hasDerivAt_time_convolution_of_weak_deriv hu hρ hρS
      (ha₀.trans_le (sub_le_sub_right ht.1 r)) ((add_le_add_left ht.2 r).trans_lt hb₀) hweak).deriv
  dsimp only
  rw [hder]

end NLW
