module

public import NLW.Scalar.RayZero
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

/-! # Averages controlled by a bounded corrected primitive

The primitive and the finite initial segment contribute only endpoint terms to the
integral estimate. The resulting liminf uses the same time average as the zero-end
ray estimates.
-/

public section

open Filter MeasureTheory Set

namespace NLW

private theorem intervalIntegrable_of_ae_abs_bound {f : ℝ → ℝ} {M : ℝ}
    (hf : AEMeasurable f volume) (hM : ∀ᵐ s, |f s| ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hf.aestronglyMeasurable
  exact ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hM)

private theorem eventually_timeAverage_le_of_ae_abs_bound {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ᵐ s, |f s| ≤ M) : ∀ᶠ t in atTop, timeAverage f t ≤ M := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := 0) (b := t) (f := f) (C := M)
    (hM.mono fun s hs _ ↦ by simpa only [Real.norm_eq_abs] using hs)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht] at h
  exact (div_le_iff₀ ht).2 ((le_abs_self _).trans h)

/-- An almost-everywhere differential lower bound on a tail gives a liminf bound
for the average starting at zero. Local absolute continuity suffices for the
primitive, and its upper bound controls the endpoint contribution. -/
theorem le_liminf_timeAverage_of_ae_tail_deriv {f E Z : ℝ → ℝ}
    {T C σ M N B L : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hf : AEMeasurable f volume) (hfBound : ∀ᵐ s, |f s| ≤ M)
    (hE : AEMeasurable E volume) (hEBound : ∀ᵐ s, 0 ≤ E s ∧ E s ≤ N)
    (hZ : ∀ t ≥ 0, AbsolutelyContinuousOnInterval Z 0 t)
    (hZBound : ∀ t ≥ T, Z t ≤ B)
    (h : ∀ᵐ s ∂volume.restrict (Ici T), -deriv Z s - C * E s - σ ≤ f s)
    (hL : limsup (timeAverage E) atTop ≤ L) :
    -C * L - σ ≤ liminf (timeAverage f) atTop := by
  have hfInt := intervalIntegrable_of_ae_abs_bound hf hfBound
  have hEAbs : ∀ᵐ s, |E s| ≤ N :=
    hEBound.mono fun _ hs ↦ (abs_of_nonneg hs.1).trans_le hs.2
  have hEInt := intervalIntegrable_of_ae_abs_bound hE hEAbs
  let g : ℝ → ℝ := fun s ↦ deriv Z s + C * E s + σ + f s
  have hg (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable g volume 0 t :=
    (((hZ t ht).intervalIntegrable_deriv.add ((hEInt 0 t).const_mul C)).add
      intervalIntegrable_const).add (hfInt 0 t)
  let K := B - Z 0 - ∫ s in 0..T, g s
  have hfinite (t : ℝ) (htT : T ≤ t) (ht : 0 < t) :
      -C * timeAverage E t - σ - K / t ≤ timeAverage f t := by
    have htail : ∀ᵐ s ∂volume.restrict (Icc T t), 0 ≤ g s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) h]
        with s hs
      dsimp only [g]
      linarith only [hs]
    have hnonneg := intervalIntegral.integral_nonneg_of_ae_restrict htT htail
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hg T hT)
      ((hg T hT).symm.trans (hg t ht.le))
    have hfull : (∫ s in 0..t, g s) =
        Z t - Z 0 + C * (∫ s in 0..t, E s) + σ * t + ∫ s in 0..t, f s := by
      dsimp only [g]
      rw [intervalIntegral.integral_add
        (((hZ t ht.le).intervalIntegrable_deriv.add ((hEInt 0 t).const_mul C)).add
          intervalIntegrable_const) (hfInt 0 t),
        intervalIntegral.integral_add
          ((hZ t ht.le).intervalIntegrable_deriv.add ((hEInt 0 t).const_mul C))
          intervalIntegrable_const,
        intervalIntegral.integral_add (hZ t ht.le).intervalIntegrable_deriv
          ((hEInt 0 t).const_mul C),
        (hZ t ht.le).integral_deriv_eq_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t σ]
    have hprefix : (∫ s in 0..T, g s) ≤ ∫ s in 0..t, g s := by
      rw [← hsplit]
      exact le_add_of_nonneg_right hnonneg
    rw [hfull] at hprefix
    have hnum : -C * (∫ s in 0..t, E s) - σ * t - K ≤ ∫ s in 0..t, f s := by
      calc
        -C * (∫ s in 0..t, E s) - σ * t - K =
            (∫ s in 0..T, g s) - (Z t - Z 0 + C * (∫ s in 0..t, E s) + σ * t) +
              (Z t - B) := by dsimp only [K]; ring
        _ ≤ (∫ s in 0..t, f s) + 0 :=
          add_le_add ((sub_le_iff_le_add).2 (by rw [add_comm]; exact hprefix))
            (sub_nonpos.mpr (hZBound t htT))
        _ = ∫ s in 0..t, f s := add_zero _
    have hdiv := div_le_div_of_nonneg_right hnum ht.le
    rw [sub_div, sub_div, mul_div_assoc, mul_div_cancel_right₀ _ ht.ne'] at hdiv
    exact hdiv
  have hUpperE := isBoundedUnder_of_eventually_le
    (eventually_timeAverage_le_of_ae_abs_bound hEAbs)
  have hUpperF := isCoboundedUnder_ge_of_eventually_le atTop
    (eventually_timeAverage_le_of_ae_abs_bound hfBound)
  apply le_of_not_gt
  intro hlt
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hlt
  let δ := (-C * L - σ - d) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hd₂)
  have hC1 : 0 < C + 1 := by linarith only [hC]
  have hError := eventually_lt_of_limsup_lt
    (hL.trans_lt (lt_add_of_pos_right L (div_pos hδ hC1))) hUpperE
  have hterm : C * (δ / (C + 1)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hC1, mul_add, mul_one, mul_comm C δ]
    exact le_add_of_nonneg_right hδ.le
  have hEventually : ∀ᶠ t in atTop, d ≤ timeAverage f t := by
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ),
      eventually_ge_atTop (K / δ), hError] with t htT ht hK hEt
    have hEnd : K / t ≤ δ := (div_le_iff₀ ht).2
      (by simpa only [mul_comm] using (div_le_iff₀ hδ).1 hK)
    have hCost := mul_le_mul_of_nonneg_left hEt.le hC
    rw [mul_add] at hCost
    linarith only [hfinite t htT ht, hEnd, hCost, hterm, show 2 * δ = -C * L - σ - d by
      dsimp only [δ]
      ring]
  exact (not_le_of_gt hd₁) (le_liminf_of_le hUpperF hEventually)

/-- For bounded measurable control and rate, the lower average of their product
is controlled by the upper error average. An extra error supported before `T`
has no effect on the bound. -/
theorem le_liminf_timeAverage_mul_of_ae_deriv_sub_initial {v e E Z initialError : ℝ → ℝ}
    {T C σ M D N B L : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hv : AEMeasurable v volume) (he : AEMeasurable e volume)
    (hvBound : ∀ᵐ s, |v s| ≤ M) (heBound : ∀ᵐ s, |e s| ≤ D)
    (hE : AEMeasurable E volume) (hEBound : ∀ᵐ s, 0 ≤ E s ∧ E s ≤ N)
    (hZ : ∀ t ≥ 0, AbsolutelyContinuousOnInterval Z 0 t)
    (hZBound : ∀ t ≥ 0, Z t ≤ B)
    (h : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)),
      -deriv Z s - C * E s - σ - (Iio T).indicator initialError s ≤ v s * e s)
    (hL : limsup (timeAverage E) atTop ≤ L) :
    -C * L - σ ≤ liminf (timeAverage (fun s ↦ v s * e s)) atTop := by
  refine le_liminf_timeAverage_of_ae_tail_deriv (M := M * D) hT hC (hv.mul he) ?_
    hE hEBound hZ (fun t ht ↦ hZBound t (hT.trans ht)) ?_ hL
  · filter_upwards [hvBound, heBound] with s hs ht
    rw [abs_mul]
    exact mul_le_mul hs ht (abs_nonneg _) ((abs_nonneg _).trans hs)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hT) h,
      ae_restrict_mem (μ := volume) (measurableSet_Ici (a := T))] with s hs hsT
    rwa [indicator_of_notMem (show s ∉ Iio T from not_lt_of_ge hsT), sub_zero] at hs

/-- For bounded measurable control and rate, a corrected inequality on the whole
forward ray bounds the lower average of their product using the upper error average. -/
theorem le_liminf_timeAverage_mul_of_ae_deriv {v e E Z : ℝ → ℝ}
    {C σ M D N B L : ℝ} (hC : 0 ≤ C)
    (hv : AEMeasurable v volume) (he : AEMeasurable e volume)
    (hvBound : ∀ᵐ s, |v s| ≤ M) (heBound : ∀ᵐ s, |e s| ≤ D)
    (hE : AEMeasurable E volume) (hEBound : ∀ᵐ s, 0 ≤ E s ∧ E s ≤ N)
    (hZ : ∀ t ≥ 0, AbsolutelyContinuousOnInterval Z 0 t)
    (hZBound : ∀ t ≥ 0, Z t ≤ B)
    (h : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), -deriv Z s - C * E s - σ ≤ v s * e s)
    (hL : limsup (timeAverage E) atTop ≤ L) :
    -C * L - σ ≤ liminf (timeAverage (fun s ↦ v s * e s)) atTop := by
  refine le_liminf_timeAverage_mul_of_ae_deriv_sub_initial
    (T := 0) (initialError := 0) le_rfl hC hv he hvBound heBound hE hEBound hZ hZBound ?_ hL
  filter_upwards [h, ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : ℝ)))]
    with s hs hs₀
  rw [indicator_of_notMem (show s ∉ Iio (0 : ℝ) from not_lt_of_ge hs₀), sub_zero]
  exact hs

/-- Combine the core rate bound and the outer phase, rate, and chain-rule estimates.
The derivative vanishes where the primitive is extended by zero. Before the control
has a fixed nonnegative sign, the bounded product and the derivative's absolute
value supply an error supported on the finite initial segment. -/
theorem ae_mul_ge_neg_deriv_of_core_outer
    {v e Z E phase phaseA radial drift rateError : ℝ → ℝ} {outer : Set ℝ}
    {T M D C σ coreLoss phaseLoss radialLoss : ℝ}
    (hC : max M 1 ≤ C)
    (hσ : M * max coreLoss (phaseLoss + radialLoss) ≤ σ)
    (hcoreLoss : 0 ≤ coreLoss) (hphaseLoss : 0 ≤ phaseLoss) (hradialLoss : 0 ≤ radialLoss)
    (hvBound : ∀ᵐ s, |v s| ≤ M) (heBound : ∀ᵐ s, |e s| ≤ D)
    (hE : ∀ᵐ s, 0 ≤ E s)
    (hvTail : ∀ᵐ s ∂volume.restrict (Ici T), 0 ≤ v s)
    (hcore : ∀ᵐ s ∂volume.restrict (Ici T),
      s ∉ outer → -coreLoss ≤ e s ∧ deriv Z s = 0)
    (houter : ∀ᵐ s ∂volume.restrict (Ici T),
      s ∈ outer → phaseA s - phaseLoss ≤ phase s ∧ |radial s| ≤ radialLoss ∧
        |e s - (phase s + radial s)| ≤ rateError s ∧
        v s * phaseA s = -deriv Z s + drift s ∧ rateError s + |drift s| ≤ E s) :
    ∀ᵐ s, -deriv Z s - C * E s - σ -
      (Iio T).indicator (fun s ↦ |deriv Z s| + M * D) s ≤ v s * e s := by
  have hMC : M ≤ C := (le_max_left _ _).trans hC
  have hOneC : 1 ≤ C := (le_max_right _ _).trans hC
  have hC₀ : 0 ≤ C := zero_le_one.trans hOneC
  rw [ae_restrict_iff' measurableSet_Ici] at hvTail hcore houter
  filter_upwards [hvBound, heBound, hE, hvTail, hcore, houter]
    with s hv he hEs hvTail hcore houter
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans hv
  have hσ₀ : 0 ≤ σ := (mul_nonneg hM₀ (hcoreLoss.trans (le_max_left _ _))).trans hσ
  have hCE₀ : 0 ≤ C * E s := mul_nonneg hC₀ hEs
  by_cases hs : T ≤ s
  · rw [indicator_of_notMem (fun hs' ↦ (not_lt_of_ge hs) hs'), sub_zero]
    have hv₀ := hvTail hs
    have hvM := (le_abs_self _).trans hv
    by_cases ho : s ∈ outer
    · obtain ⟨hp, hr, hrate, hchain, herror⟩ := houter hs ho
      have hrate₀ := (abs_nonneg _).trans hrate
      have heLower : phaseA s - (phaseLoss + radialLoss) - rateError s ≤ e s := by
        linarith only [hp, (abs_le.mp hr).1, (abs_le.mp hrate).1]
      have hweighted := mul_le_mul_of_nonneg_left heLower hv₀
      simp only [mul_sub] at hweighted
      have hconstant : v s * (phaseLoss + radialLoss) ≤ σ :=
        (mul_le_mul_of_nonneg_right hvM (add_nonneg hphaseLoss hradialLoss)).trans
          ((mul_le_mul_of_nonneg_left (le_max_right _ _) hM₀).trans hσ)
      have hrateCost := mul_le_mul_of_nonneg_right (hvM.trans hMC) hrate₀
      have hdriftCost : |drift s| ≤ C * |drift s| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hOneC (abs_nonneg (drift s))
      have herrorCost := mul_le_mul_of_nonneg_left herror hC₀
      rw [mul_add] at herrorCost
      linarith only [hweighted, hchain, hconstant, hrateCost, hdriftCost, herrorCost,
        neg_abs_le (drift s)]
    · obtain ⟨heLower, hderiv⟩ := hcore hs ho
      have hweighted := mul_le_mul_of_nonneg_left heLower hv₀
      have hconstant : v s * coreLoss ≤ σ :=
        (mul_le_mul_of_nonneg_right hvM hcoreLoss).trans
          ((mul_le_mul_of_nonneg_left (le_max_left _ _) hM₀).trans hσ)
      rw [mul_neg] at hweighted
      linarith only [hderiv, hweighted, hconstant, hCE₀]
  · rw [indicator_of_mem (not_le.mp hs : s ∈ Iio T)]
    have hproduct : |v s * e s| ≤ M * D := by
      rw [abs_mul]
      exact mul_le_mul hv he (abs_nonneg _) hM₀
    linarith only [hproduct, neg_abs_le (v s * e s), neg_abs_le (deriv Z s), hσ₀, hCE₀]

end NLW
