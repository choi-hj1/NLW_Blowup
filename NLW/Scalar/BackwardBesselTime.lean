module

public import NLW.Scalar.BackwardBesselProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import NLW.Scalar.FourierField

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Time regularity of coefficient multiplication

Dominated convergence in the weighted Fourier moment gives convergence in
operator norm. A local derivative bound also dominates the difference quotients.
-/

public section

namespace NLW

open Filter MeasureTheory
open scoped Topology

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "w[" s "]" => (fun ξ : Space ↦ japaneseBracket ξ ^ Int.natAbs s)

private theorem weight_nonneg (s : ℤ) (ξ : Space) : 0 ≤ w[s] ξ :=
  pow_nonneg (japaneseBracket_pos ξ).le _

private theorem weight_aestronglyMeasurable (s : ℤ) :
    AEStronglyMeasurable w[s] volume :=
  (lipschitzWith_japaneseBracket.continuous.pow s.natAbs).aestronglyMeasurable

private theorem integrable_weighted_smul_sub (s : ℤ) (c : ℝ) {a b : Space → ℂ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (hma : Integrable (fun ξ ↦ w[s] ξ * ‖a ξ‖))
    (hmb : Integrable (fun ξ ↦ w[s] ξ * ‖b ξ‖)) :
    Integrable (fun ξ ↦ w[s] ξ * ‖(c • (a - b)) ξ‖) := by
  refine ((hma.add hmb).const_mul ‖c‖).mono'
    ((weight_aestronglyMeasurable s).mul ((ha.sub hb).const_smul c).norm)
    (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg s ξ) (norm_nonneg _))]
  change w[s] ξ * ‖c • (a ξ - b ξ)‖ ≤ ‖c‖ * (w[s] ξ * ‖a ξ‖ + w[s] ξ * ‖b ξ‖)
  rw [norm_smul, mul_left_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_nonneg s ξ)) (norm_nonneg c)

private theorem backwardBesselProduct_smul_sub (s : ℤ) (c : ℝ) {a b : Space → ℂ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (hma : Integrable (fun ξ ↦ w[s] ξ * ‖a ξ‖))
    (hmb : Integrable (fun ξ ↦ w[s] ξ * ‖b ξ‖)) :
    backwardBesselProduct s (c • (a - b)) ((ha.sub hb).const_smul c)
      (integrable_weighted_smul_sub s c ha hb hma hmb) =
      c • (backwardBesselProduct s a ha hma - backwardBesselProduct s b hb hmb) := by
  ext1 u
  change _ = c • (backwardBesselProduct s a ha hma u - backwardBesselProduct s b hb hmb u)
  apply Lp.ext
  filter_upwards [coeFn_backwardBesselProduct_apply s (c • (a - b))
      ((ha.sub hb).const_smul c) (integrable_weighted_smul_sub s c ha hb hma hmb) u,
    Lp.coeFn_smul c (backwardBesselProduct s a ha hma u - backwardBesselProduct s b hb hmb u),
    Lp.coeFn_sub (backwardBesselProduct s a ha hma u) (backwardBesselProduct s b hb hmb u),
    coeFn_backwardBesselProduct_apply s a ha hma u,
    coeFn_backwardBesselProduct_apply s b hb hmb u,
    (memLp_backwardBesselProductFourier s ha hma (Lp.memLp u)).1,
    (memLp_backwardBesselProductFourier s hb hmb (Lp.memLp u)).1]
    with ξ hξ hscalar hsub hξa hξb hia hib
  rw [hξ, hscalar, Pi.smul_apply, hsub, Pi.sub_apply, hξa, hξb]
  unfold backwardBesselProductFourier
  rw [← integral_sub hia hib, ← integral_smul]
  apply integral_congr_ae
  exact .of_forall fun η ↦ by
    simp only [backwardBesselProductIntegrand, Pi.smul_apply, Pi.sub_apply, smul_mul_assoc, sub_mul]

/-- Almost-everywhere convergence and an eventually dominated weighted difference
imply convergence of coefficient multiplication in operator norm. -/
theorem tendsto_backwardBesselProduct_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (s : ℤ) {a : ι → Space → ℂ} {b : Space → ℂ}
    (ha : ∀ i, AEStronglyMeasurable (a i) volume) (hb : AEStronglyMeasurable b volume)
    (hma : ∀ i, Integrable (fun ξ ↦ w[s] ξ * ‖a i ξ‖))
    (hmb : Integrable (fun ξ ↦ w[s] ξ * ‖b ξ‖))
    {bound : Space → ℝ} (hbound : Integrable bound)
    (hdom : ∀ᶠ i in l, ∀ᵐ ξ ∂(volume : Measure Space), w[s] ξ * ‖a i ξ - b ξ‖ ≤ bound ξ)
    (hlim : ∀ᵐ ξ ∂(volume : Measure Space), Tendsto (fun i ↦ a i ξ) l (𝓝 (b ξ))) :
    Tendsto (fun i ↦ backwardBesselProduct s (a i) (ha i) (hma i)) l
      (𝓝 (backwardBesselProduct s b hb hmb)) := by
  have hmoment : Tendsto (fun i ↦ backwardBesselMoment s (a i - b)) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := fun i ξ ↦ w[s] ξ * ‖a i ξ - b ξ‖) (f := fun _ : Space ↦ (0 : ℝ))
      bound (.of_forall fun i ↦ (weight_aestronglyMeasurable s).mul ((ha i).sub hb).norm)
      (by
        filter_upwards [hdom] with i hi
        filter_upwards [hi] with ξ hξ
        exact (Real.norm_of_nonneg (mul_nonneg (weight_nonneg s ξ) (norm_nonneg _))).trans_le hξ)
      hbound (by
        filter_upwards [hlim] with ξ hξ
        simpa only [sub_self, norm_zero, mul_zero] using
          (hξ.sub (tendsto_const_nhds (x := b ξ))).norm.const_mul (w[s] ξ))
    simpa only [backwardBesselMoment, Pi.sub_apply, integral_zero] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ norm_nonneg _) (fun i ↦ norm_backwardBesselProduct_sub_le s (ha i) hb (hma i) hmb)
  simpa only [mul_zero] using hmoment.const_mul ((2 : ℝ) ^ s.natAbs)

/-- A locally dominated pointwise time derivative gives the operator-norm derivative
of coefficient multiplication. -/
theorem hasDerivAt_backwardBesselProduct (s : ℤ) {a da : ℝ → Space → ℂ} {t r : ℝ}
    (ha : ∀ u, AEStronglyMeasurable (a u) volume)
    (hma : ∀ u, Integrable (fun ξ ↦ w[s] ξ * ‖a u ξ‖))
    (hda : AEStronglyMeasurable (da t) volume)
    (hmda : Integrable (fun ξ ↦ w[s] ξ * ‖da t ξ‖))
    (hr : 0 < r)
    (hdiff : ∀ ξ u, u ∈ Metric.ball t r → HasDerivAt (fun v ↦ a v ξ) (da u ξ) u)
    {bound : Space → ℝ} (hbound : Integrable (fun ξ ↦ w[s] ξ * bound ξ))
    (hdom : ∀ᵐ ξ ∂(volume : Measure Space), ∀ u ∈ Metric.ball t r, ‖da u ξ‖ ≤ bound ξ) :
    HasDerivAt (fun u ↦ backwardBesselProduct s (a u) (ha u) (hma u))
      (backwardBesselProduct s (da t) hda hmda) t := by
  let q := fun u : ℝ ↦ (u - t)⁻¹ • (a u - a t)
  have hq u : AEStronglyMeasurable (q u) volume := ((ha u).sub (ha t)).const_smul _
  have hmq u : Integrable (fun ξ ↦ w[s] ξ * ‖q u ξ‖) :=
    integrable_weighted_smul_sub s _ (ha u) (ha t) (hma u) (hma t)
  have ht := Metric.mem_ball_self (x := t) hr
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h := tendsto_backwardBesselProduct_of_dominated s hq hda hmq hmda
    (hbound.const_mul 2) (l := 𝓝[≠] t) ?_ ?_
  · refine h.congr fun u ↦ ?_
    rw [backwardBesselProduct_smul_sub s (u - t)⁻¹ (ha u) (ha t) (hma u) (hma t)]
    rfl
  · have hball : ∀ᶠ u in 𝓝[≠] t, u ∈ Metric.ball t r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hr)
    have hne : ∀ᶠ u in 𝓝[≠] t, u ≠ t := self_mem_nhdsWithin
    filter_upwards [hball, hne] with u hu hne
    filter_upwards [hdom] with ξ hξ
    have hmv := (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv ↦ (hdiff ξ v hv).hasDerivWithinAt) hξ ht hu
    have hquot : ‖q u ξ‖ ≤ bound ξ := by
      have hpos : 0 < ‖u - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      change ‖(u - t)⁻¹ • (a u ξ - a t ξ)‖ ≤ bound ξ
      rw [norm_smul, norm_inv, ← div_eq_inv_mul, div_le_iff₀ hpos]
      exact hmv
    calc
      w[s] ξ * ‖q u ξ - da t ξ‖ ≤ w[s] ξ * (bound ξ + bound ξ) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hquot (hξ t ht)))
          (weight_nonneg s ξ)
      _ = 2 * (w[s] ξ * bound ξ) := by rw [← two_mul, mul_left_comm]
  · exact .of_forall fun ξ ↦ (hdiff ξ t ht).tendsto_slope

/-- Pointwise (C^1) time dependence with locally integrable derivative envelopes gives
continuous differentiability in operator norm. -/
theorem contDiff_backwardBesselProduct (s : ℤ) {a da : ℝ → Space → ℂ}
    (ha : ∀ u, AEStronglyMeasurable (a u) volume)
    (hma : ∀ u, Integrable (fun ξ ↦ w[s] ξ * ‖a u ξ‖))
    (hda : ∀ u, AEStronglyMeasurable (da u) volume)
    (hmda : ∀ u, Integrable (fun ξ ↦ w[s] ξ * ‖da u ξ‖))
    (hdiff : ∀ ξ u, HasDerivAt (fun v ↦ a v ξ) (da u ξ) u)
    (hcont : ∀ ξ, Continuous (fun u ↦ da u ξ))
    (hlocal : ∀ t : ℝ, ∃ r > 0, ∃ bound : Space → ℝ,
      Integrable (fun ξ ↦ w[s] ξ * bound ξ) ∧
        ∀ᵐ ξ ∂(volume : Measure Space), ∀ u ∈ Metric.ball t r, ‖da u ξ‖ ≤ bound ξ) :
    ContDiff ℝ 1 (fun u ↦ backwardBesselProduct s (a u) (ha u) (hma u)) := by
  have hderiv t : HasDerivAt (fun u ↦ backwardBesselProduct s (a u) (ha u) (hma u))
      (backwardBesselProduct s (da t) (hda t) (hmda t)) t := by
    obtain ⟨r, hr, bound, hi, hb⟩ := hlocal t
    exact hasDerivAt_backwardBesselProduct s ha hma (hda t) (hmda t) hr
      (fun ξ u _ ↦ hdiff ξ u) hi hb
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  rw [show deriv (fun u ↦ backwardBesselProduct s (a u) (ha u) (hma u)) =
    (fun u ↦ backwardBesselProduct s (da u) (hda u) (hmda u)) from
      funext fun u ↦ (hderiv u).deriv]
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨r, hr, bound, hi, hb⟩ := hlocal t
  apply tendsto_backwardBesselProduct_of_dominated s hda (hda t) hmda (hmda t)
    (hi.const_mul 2) ?_ (.of_forall fun ξ ↦ (hcont ξ).continuousAt)
  have ht := Metric.mem_ball_self (x := t) hr
  filter_upwards [Metric.ball_mem_nhds t hr] with u hu
  filter_upwards [hb] with ξ hξ
  calc
    w[s] ξ * ‖da u ξ - da t ξ‖ ≤ w[s] ξ * (bound ξ + bound ξ) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hξ u hu) (hξ t ht)))
        (weight_nonneg s ξ)
    _ = 2 * (w[s] ξ * bound ξ) := by rw [← two_mul, mul_left_comm]

open scoped SchwartzMap

private noncomputable def schwartzMomentBound (s : ℤ) (f : 𝓢(Space, ℂ)) : ℝ :=
  (2 : ℝ) ^ (s.natAbs + 4) *
    (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ (s.natAbs + 4) 0 f)

private theorem continuous_schwartzMomentBound (s : ℤ) :
    Continuous (schwartzMomentBound s) :=
  ((SchwartzMap.continuous_seminorm (𝕜 := ℝ) _ _).add
    (SchwartzMap.continuous_seminorm (𝕜 := ℝ) _ _)).const_mul _

private theorem weighted_schwartz_norm_le (s : ℤ) (f : 𝓢(Space, ℂ)) (ξ : Space) :
    w[s] ξ * ‖f ξ‖ ≤ schwartzMomentBound s f * japaneseBracket ξ ^ (-4 : ℤ) := by
  have hj : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
  have hbr : japaneseBracket ξ ≤ 1 + ‖ξ‖ := by
    simpa [japaneseBracket] using japaneseBracket_add_le (0 : Space) ξ
  have h₀ := SchwartzMap.norm_le_seminorm ℝ f ξ
  have hN : ‖ξ‖ ^ (s.natAbs + 4) * ‖f ξ‖ ≤ SchwartzMap.seminorm ℝ (s.natAbs + 4) 0 f := by
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.le_seminorm ℝ (s.natAbs + 4) 0 f ξ
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hj _)]
  change japaneseBracket ξ ^ s.natAbs * ‖f ξ‖ * japaneseBracket ξ ^ (4 : ℕ) ≤ _
  rw [mul_right_comm, ← pow_add]
  unfold schwartzMomentBound
  by_cases hξ : ‖ξ‖ ≤ 1
  · have hle : japaneseBracket ξ ≤ 2 := hbr.trans (by linarith only [hξ])
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj.le hle _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left
        (h₀.trans (le_add_of_nonneg_right (apply_nonneg _ _))) (by positivity))
  · have hle : japaneseBracket ξ ≤ 2 * ‖ξ‖ := hbr.trans (by linarith only [le_of_not_ge hξ])
    calc
      _ ≤ (2 * ‖ξ‖) ^ (s.natAbs + 4) * ‖f ξ‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj.le hle _) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hN.trans (le_add_of_nonneg_left (apply_nonneg _ _))) (by positivity)

/-- Each Schwartz coefficient has a finite absolute Fourier moment at every Bessel order. -/
theorem integrable_backwardBesselMoment_of_seminorm (s : ℤ) (f : 𝓢(Space, ℂ)) :
    Integrable (fun ξ ↦ w[s] ξ * ‖f ξ‖) := by
  refine (integrable_japaneseBracket_neg_four.const_mul (schwartzMomentBound s f)).mono'
    ((weight_aestronglyMeasurable s).mul f.continuous.aestronglyMeasurable.norm)
    (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg s ξ) (norm_nonneg _))]
  exact weighted_schwartz_norm_le s f ξ

/-- A Schwartz Fourier coefficient acts by bounded multiplication in the Bessel chart. -/
noncomputable def backwardBesselProductSchwartz (s : ℤ) (f : 𝓢(Space, ℂ)) : L² →L[ℂ] L² :=
  backwardBesselProduct s f f.continuous.aestronglyMeasurable
    (integrable_backwardBesselMoment_of_seminorm s f)

private theorem schwartz_local_envelope (s : ℤ) {da : ℝ → 𝓢(Space, ℂ)}
    (hcont : Continuous da) (t : ℝ) :
    ∃ bound : Space → ℝ, Integrable (fun ξ ↦ w[s] ξ * bound ξ) ∧
      ∀ᵐ ξ ∂(volume : Measure Space), ∀ u ∈ Metric.ball t 1, ‖da u ξ‖ ≤ bound ξ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall t 1).bddAbove_image
    ((continuous_schwartzMomentBound s).comp hcont).continuousOn
  have hpos (ξ : Space) : 0 < w[s] ξ := pow_pos (japaneseBracket_pos ξ) _
  refine ⟨fun ξ ↦ M * japaneseBracket ξ ^ (-4 : ℤ) / (w[s] ξ), ?_, ?_⟩
  · refine (integrable_japaneseBracket_neg_four.const_mul M).congr (.of_forall fun ξ ↦ ?_)
    change _ = w[s] ξ * (M * japaneseBracket ξ ^ (-4 : ℤ) / w[s] ξ)
    rw [mul_comm (w[s] ξ), div_mul_cancel₀ _ (hpos ξ).ne']
  · refine .of_forall fun ξ u hu ↦ (le_div_iff₀ (hpos ξ)).mpr ?_
    rw [mul_comm ‖da u ξ‖]
    exact (weighted_schwartz_norm_le s (da u) ξ).trans
      (mul_le_mul_of_nonneg_right (hM ⟨u, Metric.ball_subset_closedBall hu, rfl⟩)
        (zpow_pos (japaneseBracket_pos ξ) _).le)

/-- A pointwise differentiable Schwartz family with a derivative continuous in the
Schwartz topology gives a continuously differentiable family of bounded operators,
with derivative given by multiplication by the differentiated coefficient. -/
theorem contDiff_backwardBesselProductSchwartz (s : ℤ) {a da : ℝ → 𝓢(Space, ℂ)}
    (hdiff : ∀ ξ u, HasDerivAt (fun v ↦ a v ξ) (da u ξ) u) (hcont : Continuous da) :
    ContDiff ℝ 1 (fun u ↦ backwardBesselProductSchwartz s (a u)) ∧
      ∀ t, HasDerivAt (fun u ↦ backwardBesselProductSchwartz s (a u))
        (backwardBesselProductSchwartz s (da t)) t := by
  have hlocal t := schwartz_local_envelope s hcont t
  have hcont_eval (ξ : Space) : Continuous (fun u ↦ da u ξ) :=
    by
      have h := (SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space ℂ).continuous.comp hcont
      simpa only [Function.comp_apply, SchwartzMap.toBoundedContinuousFunctionCLM_apply] using
        h.eval_const ξ
  unfold backwardBesselProductSchwartz
  refine ⟨contDiff_backwardBesselProduct s (fun u ↦ (a u).continuous.aestronglyMeasurable)
    (fun u ↦ integrable_backwardBesselMoment_of_seminorm s (a u))
    (fun u ↦ (da u).continuous.aestronglyMeasurable)
    (fun u ↦ integrable_backwardBesselMoment_of_seminorm s (da u)) hdiff hcont_eval
    (fun t ↦ ⟨1, zero_lt_one, hlocal t⟩), ?_⟩
  intro t
  obtain ⟨bound, hi, hb⟩ := hlocal t
  exact hasDerivAt_backwardBesselProduct s (fun u ↦ (a u).continuous.aestronglyMeasurable)
    (fun u ↦ integrable_backwardBesselMoment_of_seminorm s (a u))
    (da t).continuous.aestronglyMeasurable (integrable_backwardBesselMoment_of_seminorm s (da t))
    zero_lt_one (fun ξ u _ ↦ hdiff ξ u) hi hb

end NLW
