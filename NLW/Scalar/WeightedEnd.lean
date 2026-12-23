module

public import NLW.Scalar.ClippedAverage
public import NLW.Scalar.CorrectedAverage
import NLW.Scalar.MagnitudeDichotomy
public import NLW.Scalar.RayPositive
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! # Weighted action on an oriented ray end

The multiplicative magnitude equation controls the action when the magnitude
returns arbitrarily late above a positive threshold. On a zero-limit end the
clipped radial equation and the corrected expansion rate control the action.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private theorem intervalIntegrable_of_abs_bound {f : ℝ → ℝ} {B : ℝ}
    (hf : AEMeasurable f volume) (hB : ∀ᵐ s, |f s| ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hf.aestronglyMeasurable
    (ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hB))

private theorem eventually_timeAverage_lt_of_shifted_limsup {f : ℝ → ℝ} {a B L b : ℝ}
    (ha : 0 ≤ a) (hf : AEMeasurable f volume) (hB : ∀ᵐ s, 0 ≤ f s ∧ f s ≤ B)
    (hL : limsup (fun T ↦ (∫ s in a..a + T, f s) / T) atTop ≤ L) (hb : L < b) :
    ∀ᶠ t in atTop, timeAverage f t < b := by
  have hAbs := hB.mono fun s hs ↦ (abs_of_nonneg hs.1).trans_le hs.2
  have hInt := intervalIntegrable_of_abs_bound hf hAbs
  have hTailBound : ∀ᶠ T : ℝ in atTop, (∫ s in a..a + T, f s) / T ≤ B := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := a) (b := a + T) (f := f) (C := B)
      (hAbs.mono fun _ hs _ ↦ by simpa only [Real.norm_eq_abs] using hs)
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hT] at h
    exact (div_le_iff₀ hT).2 ((le_abs_self _).trans h)
  obtain ⟨d, hLd, hdb⟩ := exists_between hb
  have hTail := eventually_lt_of_limsup_lt (hL.trans_lt hLd)
    (isBoundedUnder_of_eventually_le hTailBound)
  have hshift : Tendsto (fun t : ℝ ↦ t - a) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
  have hprefix : Tendsto (fun t : ℝ ↦ (∫ s in 0..a, f s) / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (∫ s in 0..a, f s)
  filter_upwards [hshift.eventually hTail, hprefix.eventually_lt_const (sub_pos.mpr hdb),
    eventually_gt_atTop a] with t ht hpre hat
  rw [add_sub_cancel] at ht
  have ht₀ := ha.trans_lt hat
  have hnonneg : 0 ≤ ∫ s in a..t, f s :=
    intervalIntegral.integral_nonneg_of_ae_restrict hat.le
      (ae_restrict_of_ae (hB.mono fun _ hs ↦ hs.1))
  have hdiv : (∫ s in a..t, f s) / t ≤ (∫ s in a..t, f s) / (t - a) :=
    div_le_div_of_nonneg_left hnonneg (sub_pos.mpr hat) (sub_le_self t ha)
  rw [timeAverage, ← intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 a) (hInt a t), add_div]
  linarith only [hdiv, ht, hpre]

private theorem limsup_timeAverage_penalty_le
    {F err : ℝ → ℝ} {a G H A loss L : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hloss : 0 ≤ loss) (hFm : AEMeasurable F volume)
    (hF : ∀ᵐ s, 0 ≤ F s ∧ F s ≤ G)
    (herr : AEMeasurable err volume) (herrB : ∀ᵐ s, |err s| ≤ H)
    (herr₀ : Tendsto err atTop (𝓝 0))
    (hgap : limsup (fun T ↦ (∫ s in a..a + T, F s) / T) atTop ≤ L)
    (hsqrt : limsup (fun T ↦ (∫ s in a..a + T, √(F s)) / T) atTop ≤ √L) :
    limsup (timeAverage (fun s ↦ 2 * A * (F s + √(F s)) + loss + 2 * |err s|)) atTop
      ≤ 2 * A * (L + √L) + loss := by
  have hFInt := intervalIntegrable_of_abs_bound hFm
    (hF.mono fun s hs ↦ (abs_of_nonneg hs.1).trans_le hs.2)
  have hSqrt : ∀ᵐ s, 0 ≤ √(F s) ∧ √(F s) ≤ √G :=
    hF.mono fun s hs ↦ ⟨Real.sqrt_nonneg (F s), Real.sqrt_le_sqrt hs.2⟩
  have hSqrtInt := intervalIntegrable_of_abs_bound hFm.sqrt
    (hSqrt.mono fun s hs ↦ (abs_of_nonneg hs.1).trans_le hs.2)
  have hErrInt := intervalIntegrable_of_abs_bound herr herrB
  have hErrAvg : Tendsto (timeAverage (fun s ↦ |err s|)) atTop (𝓝 0) := by
    change Tendsto (fun t ↦ (∫ s in 0..t, |err s|) / t) atTop (𝓝 0)
    simpa only [zero_add] using
      tendsto_intervalIntegral_abs_div_atTop_zero herr herrB herr₀ 0
  let E : ℝ → ℝ := fun s ↦ 2 * A * (F s + √(F s)) + loss + 2 * |err s|
  have hE : ∀ᵐ s, 0 ≤ E s := by
    filter_upwards [hF] with s hs
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hA) (add_nonneg hs.1 (Real.sqrt_nonneg _))) hloss)
      (mul_nonneg zero_le_two (abs_nonneg _))
  have hLower : ∀ᶠ t in atTop, 0 ≤ timeAverage E t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact div_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict ht (ae_restrict_of_ae hE)) ht
  have hsplit (t : ℝ) (ht : 0 < t) :
      timeAverage E t = 2 * A * (timeAverage F t + timeAverage (fun s ↦ √(F s)) t) +
        loss + 2 * timeAverage (fun s ↦ |err s|) t := by
    simp only [timeAverage, E]
    rw [intervalIntegral.integral_add
        (((hFInt 0 t).add (hSqrtInt 0 t)).const_mul (2 * A) |>.add intervalIntegrable_const)
        ((hErrInt 0 t).abs.const_mul 2),
      intervalIntegral.integral_add (((hFInt 0 t).add (hSqrtInt 0 t)).const_mul (2 * A))
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hFInt 0 t) (hSqrtInt 0 t),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
      add_div, add_div, mul_div_assoc, add_div, mul_div_cancel_left₀ loss ht.ne', mul_div_assoc]
  change limsup (timeAverage E) atTop ≤ _
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / (8 * A + 4)
  have hden : 0 < 8 * A + 4 := by linarith only [hA]
  have hη := div_pos hε hden
  have hδ : η * (8 * A + 4) = ε := div_mul_cancel₀ _ hden.ne'
  have hg := eventually_timeAverage_lt_of_shifted_limsup ha hFm hF hgap
    (lt_add_of_pos_right L hη)
  have hs := eventually_timeAverage_lt_of_shifted_limsup ha hFm.sqrt hSqrt hsqrt
    (lt_add_of_pos_right (√L) hη)
  apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hLower)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hg, hs, hErrAvg.eventually_lt_const hη]
    with t ht hg hs he
  rw [hsplit t ht]
  have hc := mul_le_mul_of_nonneg_left (add_le_add hg.le hs.le) (mul_nonneg zero_le_two hA)
  have hAη := mul_nonneg hA hη.le
  linarith only [hc, he, hδ, hAη, hη]

/-- On an oriented end of class (ii), the signed control average and the
multiplicative magnitude equation give positive upper weighted action growth.
At zero limiting magnitude, the clipped outer motion bounds, the core and outer
rate estimates, and the correcting primitive give the required lower error
average. The explicit loss budget accounts for both rate and motion errors. -/
theorem ray_weighted_end_limsup_pos
    {k v e κ J R P err Z phase phaseA radial drift ρ : ℝ → ℝ}
    {K kMax kSmall vStar c δ M D G H κMin ε radialError A rateLoss motionLoss
      coreLoss phaseLoss radialLoss ZMax : ℝ}
    (hkNonneg : ∀ t ≥ 0, 0 ≤ k t) (hkBound : ∀ t ≥ 0, k t ≤ kMax)
    (hkAC : ∀ t ≥ 0, AbsolutelyContinuousOnInterval k 0 t)
    (hkDeriv : ∀ t ≥ 0, ∀ᵐ s ∂volume.restrict (uIcc 0 t),
      HasDerivAt k ((δ + e s) * v s * k s) s)
    (hv : AEMeasurable v volume) (he : AEMeasurable e volume)
    (hvBound : ∀ᵐ s, |v s| ≤ M) (heBound : ∀ᵐ s, |e s| ≤ D)
    (hc : 3 / 4 ≤ c) (hδ : δ < 1)
    (hcontrol : 0 < liminf (timeAverage v) atTop)
    (hSmall : 0 < kSmall) (hStar : 1 ≤ vStar)
    (hρ : ∀ η > 0, ∃ d > 0, ∀ r ∈ Ico 0 d, ρ r ≤ η)
    (hbranch : Tendsto k atTop (𝓝 0) → ∃ w, (w = vStar ∨ w = -vStar) ∧
      ∃ T, ∀ᵐ s ∂volume.restrict (Ici T), k s < kSmall → |v s - w| ≤ ρ (k s))
    (hκ : ∀ t ≥ 0, AbsolutelyContinuousOnInterval κ 0 t) (hκm : Measurable κ)
    (hκMin : ∀ t ≥ 0, κMin ≤ κ t)
    (hJ : Measurable J) (hR : Measurable R) (hP : Measurable P)
    (hgapBound : ∀ᵐ s, κ s ≤ K → 0 ≤ J s / R s ∧ J s / R s + |P s| ≤ G)
    (hG : 0 ≤ G)
    (herr : AEMeasurable err volume) (herrBound : ∀ᵐ s, |err s| ≤ H)
    (hZ : ∀ t ≥ 0, AbsolutelyContinuousOnInterval Z 0 t) (hZBound : ∀ t ≥ 0, Z t ≤ ZMax)
    (hε : 0 ≤ ε) (hradialError : 0 ≤ radialError) (hA : 0 ≤ A)
    (hrateLoss : 0 ≤ rateLoss) (hmotionLoss : 0 ≤ motionLoss)
    (hcoreLoss : 0 ≤ coreLoss) (hphaseLoss : 0 ≤ phaseLoss) (hradialLoss : 0 ≤ radialLoss)
    (hbudget : max M 1 *
        (2 * A * (4 * (2 * ε + radialError) + √(4 * (2 * ε + radialError))) +
          (rateLoss + motionLoss)) + M * max coreLoss (phaseLoss + radialLoss) < 1 / 2)
    (hregional : Tendsto k atTop (𝓝 0) → Tendsto err atTop (𝓝 0) ∧ ∃ T,
      (∀ᵐ s ∂volume.restrict (Ici T), K < κ s → -coreLoss ≤ e s ∧ deriv Z s = 0) ∧
      (∀ᵐ s ∂volume.restrict (Ici T), κ s ≤ K →
        (0 ≤ J s ∧ 0 < R s ∧ P s ≤ ε ∧
          (J s / R s) / 4 - P s - (radialError + err s) ≤ deriv κ s) ∧
        (phaseA s - phaseLoss ≤ phase s ∧ |radial s| ≤ radialLoss ∧
          |e s - (phase s + radial s)| ≤ A * (J s / R s + √(J s / R s)) + rateLoss + |err s| ∧
          v s * phaseA s = -deriv Z s + drift s ∧
          |drift s| ≤ A * (J s / R s + |P s| + √(J s / R s)) + motionLoss + |err s|))) :
    0 < limsup (timeAverage (fun s ↦ (2 * c + e s) * v s)) atTop := by
  by_cases hk : Tendsto k atTop (𝓝 0)
  · have hvInt := intervalIntegrable_of_abs_bound hv hvBound
    have heInt := intervalIntegrable_of_abs_bound he heBound
    obtain ⟨w, hw, hwTail⟩ := hbranch hk
    obtain ⟨_, hvClose, hvAvg⟩ := ray_zero_positive_branch hSmall (zero_lt_one.trans_le hStar)
      hk ((eventually_ge_atTop 0).mono hkNonneg) hρ hw hwTail (fun t _ ↦ hvInt 0 t) hcontrol
    obtain ⟨U, hU⟩ := hvClose (vStar / 2) (half_pos (zero_lt_one.trans_le hStar))
    obtain ⟨herr₀, T, hcore, houter⟩ := hregional hk
    let a := max 0 (max T U)
    have ha : 0 ≤ a := le_max_left _ _
    have hTa : T ≤ a := (le_max_left _ _).trans (le_max_right _ _)
    have hUa : U ≤ a := (le_max_right _ _).trans (le_max_right _ _)
    have hvSign : ∀ᵐ s ∂volume.restrict (Ici a), 0 ≤ v s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hUa) hU]
        with s hs
      have h := (abs_le.mp hs).1
      linarith only [h, hStar]
    have houterA := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hTa) houter
    let outer : Set ℝ := {s | κ s ≤ K}
    let F := outer.indicator (fun s ↦ J s / R s + |P s|)
    have hFm : AEMeasurable F volume :=
      (((hJ.div hR).add (continuous_abs.measurable.comp hP)).indicator
        (measurableSet_le hκm measurable_const)).aemeasurable
    have hF : ∀ᵐ s, 0 ≤ F s ∧ F s ≤ G := by
      filter_upwards [hgapBound] with s hs
      by_cases hmem : s ∈ outer
      · have h := hs hmem
        rw [show F s = _ from indicator_of_mem hmem _]
        exact ⟨add_nonneg h.1 (abs_nonneg _), h.2⟩
      · rw [show F s = 0 from indicator_of_notMem hmem _]
        exact ⟨le_rfl, hG⟩
    let L := 4 * (2 * ε + radialError)
    have hclip := limsup_clipped_outer_average_le (a := a) (L := κMin) (K := K)
      (fun b hb ↦ (hκ b (ha.trans hb)).mono (by
        rw [uIcc_of_le hb, uIcc_of_le (ha.trans hb)]
        exact Icc_subset_Icc_left ha))
      hκm (fun s hs ↦ hκMin s (ha.trans hs)) hJ hR hP herr herrBound herr₀ hε hradialError
      (houterA.mono fun _ hs hmem ↦ (hs hmem).1)
    have hgap : limsup (fun t ↦ (∫ s in a..a + t, F s) / t) atTop ≤ L := hclip.1
    have hsqrt : limsup (fun t ↦ (∫ s in a..a + t, √(F s)) / t) atTop ≤ √L := hclip.2
    let E : ℝ → ℝ := fun s ↦ 2 * A * (F s + √(F s)) + (rateLoss + motionLoss) + 2 * |err s|
    let RE : ℝ → ℝ := fun s ↦ A * (F s + √(F s)) + rateLoss + |err s|
    have hE : ∀ᵐ s, 0 ≤ E s ∧ E s ≤
        2 * A * (G + √G) + (rateLoss + motionLoss) + 2 * H := by
      have h2A := mul_nonneg zero_le_two hA
      filter_upwards [hF, herrBound] with s hs he'
      exact ⟨add_nonneg (add_nonneg (mul_nonneg h2A (add_nonneg hs.1 (Real.sqrt_nonneg _)))
          (add_nonneg hrateLoss hmotionLoss)) (mul_nonneg zero_le_two (abs_nonneg _)),
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add hs.2 (Real.sqrt_le_sqrt hs.2)) h2A) le_rfl)
          (mul_le_mul_of_nonneg_left he' zero_le_two)⟩
    have hEAvg := limsup_timeAverage_penalty_le ha hA (add_nonneg hrateLoss hmotionLoss)
      hFm hF herr herrBound herr₀ hgap hsqrt
    have hlower := ae_mul_ge_neg_deriv_of_core_outer (outer := outer) (rateError := RE)
      (C := max M 1) (σ := M * max coreLoss (phaseLoss + radialLoss))
      le_rfl le_rfl hcoreLoss hphaseLoss hradialLoss hvBound heBound (hE.mono fun _ hs ↦ hs.1)
      hvSign ((ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hTa) hcore).mono
        fun _ hs hmem ↦ hs (lt_of_not_ge hmem)) (by
          filter_upwards [houterA] with s hs
          intro hmem
          obtain ⟨hp, hr, hrate, hchain, hdrift⟩ := (hs hmem).2
          have hFeq : F s = J s / R s + |P s| := indicator_of_mem hmem _
          have hle : J s / R s ≤ F s := by rw [hFeq]; exact le_add_of_nonneg_right (abs_nonneg _)
          have hsle := Real.sqrt_le_sqrt hle
          have hrate' := mul_le_mul_of_nonneg_left (add_le_add hle hsle) hA
          have hdrift' := mul_le_mul_of_nonneg_left (add_le_add (le_refl (F s)) hsle) hA
          rw [hFeq] at hdrift'
          refine ⟨hp, hr, hrate.trans ?_, hchain, ?_⟩
          · dsimp only [RE]
            linarith only [hrate']
          · dsimp only [RE, E]
            rw [hFeq]
            linarith only [hdrift, hdrift'])
    have hEmeas : AEMeasurable E volume :=
      (((hFm.add hFm.sqrt).const_mul _).add aemeasurable_const).add
        ((continuous_abs.measurable.comp_aemeasurable herr).const_mul _)
    have herror := le_liminf_timeAverage_mul_of_ae_deriv_sub_initial ha
      (zero_le_one.trans (le_max_right M 1)) hv he hvBound heBound hEmeas hE hZ hZBound
      (ae_restrict_of_ae hlower) hEAvg
    apply ray_zero_weighted_average_pos_of_timeAverage hStar hc (fun t _ ↦ hvInt 0 t) (fun t _ ↦ heInt 0 t)
      hvBound heBound hvAvg
    have hcost : -(1 / 2 : ℝ) < -(max M 1) *
        (2 * A * (L + √L) + (rateLoss + motionLoss)) - M * max coreLoss (phaseLoss + radialLoss) := by
      dsimp only [L]
      linarith only [hbudget]
    exact hcost.trans_le herror
  · let q : ℝ → ℝ := fun s ↦ (δ + e s) * v s
    have hq : AEMeasurable q volume := (aemeasurable_const.add he).mul hv
    have hqBound : ∀ᵐ s, |q s| ≤ (|δ| + D) * M := by
      filter_upwards [hvBound, heBound] with s hvs hs
      dsimp only [q]
      rw [abs_mul]
      have hcoef : |δ + e s| ≤ |δ| + D :=
        (abs_add_le δ (e s)).trans (add_le_add le_rfl hs)
      exact mul_le_mul hcoef hvs (abs_nonneg _) ((abs_nonneg _).trans hcoef)
    have hformula (t : ℝ) (ht : 0 ≤ t) : k t = k 0 * Real.exp (∫ s in 0..t, q s) :=
      eq_mul_exp_intervalIntegral_of_ae_hasDerivAt_mul (hkAC t ht)
        (intervalIntegrable_of_abs_bound hq hqBound 0 t)
        ((ae_restrict_iff' measurableSet_uIcc).mp (hkDeriv t ht))
    have hk₀ : 0 < k 0 := by
      refine (hkNonneg 0 le_rfl).lt_of_ne ?_
      intro heq
      apply hk
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hformula t ht, ← heq, zero_mul]
    have hkPos (t : ℝ) (ht : 0 ≤ t) : 0 < k t := by
      rw [hformula t ht]
      exact mul_pos hk₀ (Real.exp_pos _)
    let v' (s : ℝ) := if |v s| ≤ M then v s else 0
    have hvEq : v =ᵐ[volume] v' :=
      hvBound.mono fun s hs ↦ (ite_eq_left hs).symm
    have hM : 0 ≤ M := by
      obtain ⟨s, hs⟩ := hvBound.exists
      exact (abs_nonneg (v s)).trans hs
    have hv'Bound (s : ℝ) : |v' s| ≤ M := by
      by_cases hs : |v s| ≤ M
      · simpa only [v', ite_eq_left hs] using hs
      · simpa only [v', ite_eq_right hs, abs_zero] using hM
    have havgEq (g : ℝ → ℝ) : timeAverage (fun s ↦ g s * v s) =
        timeAverage (fun s ↦ g s * v' s) := by
      funext t
      rw [timeAverage, timeAverage, intervalIntegral.integral_congr_ae
        (hvEq.mono fun s hs _ ↦ congrArg (g s * ·) hs)]
    have hcontrol' : 0 < liminf (timeAverage v') atTop := by
      have h := havgEq (fun _ ↦ 1)
      simp only [one_mul] at h
      rwa [← h]
    have hkDeriv' (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ s ∂volume.restrict (uIcc 0 t),
        HasDerivAt k ((δ + e s) * v' s * k s) s := by
      filter_upwards [hkDeriv t ht, ae_restrict_of_ae hvEq] with s hs hEq
      rwa [← hEq]
    rw [havgEq]
    exact ray_weighted_average_limsup_pos_of_absolutelyContinuousOnInterval
      hkPos hkBound hk (hv.congr hvEq).aestronglyMeasurable (fun s _ ↦ hv'Bound s)
      hkAC hkDeriv' hc hδ hcontrol'

end NLW
