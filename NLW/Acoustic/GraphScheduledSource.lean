module

public import NLW.Acoustic.GraphPhysicalData
public import NLW.Scalar.RegularSchedule

import NLW.Scalar.RegularSourcePhysical
import NLW.Scalar.CoefficientEstimate
import NLW.Scalar.ResidualSlices
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Positivity

/-! # Regular graph source data on a scheduled tail

The Fourier moments of the fixed spatial cutoff determine the source delays.
The time schedule then selects a common tail for the original trial and source.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)

/-- Restrict the domain of a regular graph trial to a later open cylinder. -/
@[expose] def RegularGraphTrial.restrictTail {h δ t₀ t₁ : ℝ}
    (graph : RegularGraphTrial h δ t₀) (ht : t₀ ≤ t₁) : RegularGraphTrial h δ t₁ where
  r := graph.r
  ψ := graph.ψ
  V := graph.V
  B := graph.B
  ε := graph.ε
  wMin := graph.wMin
  wMax := graph.wMax
  τ := graph.τ
  CV := graph.CV
  P := graph.P
  radius_gt_one := graph.radius_gt_one
  phase_smooth := graph.phase_smooth.mono (prod_mono (Ioi_subset_Ioi ht) Subset.rfl)
  trial_smooth := graph.trial_smooth.mono (prod_mono (Ioi_subset_Ioi ht) Subset.rfl)
  phase_bound z hz := graph.phase_bound z (prod_mono (Ioi_subset_Ioi ht) Subset.rfl hz)
  gap_pos := graph.gap_pos
  min_slope_pos := graph.min_slope_pos
  max_slope_pos := graph.max_slope_pos
  spacelike_gap z hz := graph.spacelike_gap z (prod_mono (Ioi_subset_Ioi ht) Subset.rfl hz)
  slope_bounds z hz := graph.slope_bounds z (prod_mono (Ioi_subset_Ioi ht) Subset.rfl hz)
  period_pos := graph.period_pos
  periodic := graph.periodic
  leading_pos := graph.leading_pos
  trial_error a ha := graph.trial_error a (ht.trans_lt ha)

private theorem low_slice_bound {q : Space → ℂ} {H c : ℝ}
    (hq : MemLp q 2 volume) :
    let S := coefficientLowSet japaneseBracket H c
    MemLp (S.indicator q) 2 volume ∧ lpNorm (S.indicator q) 2 volume ≤ lpNorm q 2 volume := by
  have hS : MeasurableSet (coefficientLowSet (japaneseBracket (E := Space)) H c) :=
    measurableSet_lt (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable)
      measurable_const
  refine ⟨hq.indicator hS.nullMeasurableSet, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hq.eLpNorm_ne_top (eLpNorm_indicator_le q hS.nullMeasurableSet)

private theorem ae_cutoff_slices {t₀ t₁ R : ℝ} {χ : Space → ℝ} {u : ℝ × Space → ℝ}
    (ht : t₀ ≤ t₁) (hχ : ContDiff ℝ ∞ χ) (hsub : tsupport χ ⊆ ball 0 R)
    (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) :
    ∀ᵐ a ∂μ[t₁], ContDiff ℝ ∞ (graphSourceExtend t₀ χ u a) ∧
      tsupport (graphSourceExtend t₀ χ u a) ⊆ tsupport χ := by
  have htail : ∀ᵐ a ∂μ[t₁], a ∈ Ioi t₁ := ae_restrict_mem measurableSet_Ioi
  filter_upwards [htail] with a ha
  have ha₀ : t₀ < a := ht.trans_lt ha
  constructor
  · rw [← contDiffOn_univ]
    exact (contDiffOn_graphSourceExtend hχ hsub hu).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨ha₀, hx⟩)
  · have hext : graphSourceExtend t₀ χ u a = fun x ↦ χ x * u (a, x) :=
      funext fun _ ↦ ite_eq_left ha₀
    rw [hext]
    exact tsupport_mul_subset_left

/-- The physical bounds for a common cutoff determine the Fourier moment constants
before the stage delays and tail start are chosen. The frequency subsequence is
available before the remaining schedule inputs, and the full schedule can meet
additional bounds on the active scale, transition times, and tail start. On every
tail after the selected start, the restricted original trial has regular source
data with the original cutoff extensions and the same Fourier representatives. -/
theorem exists_scheduled_regular_graph_source_data_of_physical_bounds
    {p : ℕ} {h δ C t₀ R K₁ B B₀ B₂ : ℝ} {centers : ℕ → ℝ}
    (hcenters : Tendsto centers atTop atTop)
    (hp : 1 < p) (hh : 0 < h) (hδ : 0 < δ) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (graph : RegularGraphTrial h δ t₀) (hrR : graph.r < R)
    (hψ : ContDiffOn ℝ ∞ graph.ψ (Ioi t₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ graph.V (Ioi t₀ ×ˢ ball 0 R))
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, let g := gradient (fun y ↦ graph.ψ (z.1, y)) z.2
      ‖g‖ + graph.ε ≤ 1 - inner ℝ g z.2)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, 0 < phaseGraphSlope 1 graph.ψ z)
    {J : ℕ → ℝ} {U : ℕ → ℕ → ℝ}
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hB₂ : 0 ≤ B₂)
    (hJ : ∀ j, 0 ≤ J j) (hU : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ U l j) :
    let H := sourceScheduleScale h δ
    let χ := graphSourceCutoff (zero_lt_one.trans graph.radius_gt_one) hrR
    let residual := graphSourceExtend t₀ χ (graphCorrectionTrialSource p graph.ψ h δ graph.V)
    let coeff := fun l ↦ graphSourceExtend t₀ χ (graphPhysicalBinomial p graph.ψ graph.V l)
    (∀ᵐ a ∂μ[t₀], ∀ x, ‖residual a x‖ ≤ B * H a ^ (199 : ℕ)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], ∀ x, ‖coeff l a x‖ ≤ B₀) →
    (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], ∀ x,
      ‖iteratedFDeriv ℝ 2 (coeff l a) x‖ ≤ B₂) →
    (∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x,
      ‖iteratedFDeriv ℝ j (residual a) x‖ ≤ J j * H a ^ (-2 - (j : ℝ) / 2)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x,
      ‖iteratedFDeriv ℝ j (coeff l a) x‖ ≤ U l j * H a ^ (-2 - (j : ℝ) / 2)) →
    ∃ (σ : ℕ → ℕ) (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ) (ε : ℕ → ℝ),
      StrictMono σ ∧ (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      let K := centers ∘ σ
      StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧ (∀ i, K₁ ≤ K i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
      ∀ (D E hShift b τ M εExtra : ℕ → ℝ) (γ c a₀ : ℝ),
        (∀ i, 1 ≤ E i) → 1 ≤ D 0 → (∀ i, 0 < hShift i) →
        (∀ i, 0 < τ i) → (∀ i, 0 < εExtra i) →
        (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 →
        ∃ (aₛ : ℝ) (t A : ℕ → ℝ),
          ∃ hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
          ∃ hstart : t₀ ≤ aₛ,
          max a₀ 0 ≤ aₛ ∧
          (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
          (∀ i, b i < A i / 2) ∧
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            H a < hShift i ∧ E i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
            E i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
            |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
            (a ≤ A i → E i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
              (10 ^ 6 : ℝ)⁻¹)) ∧
          let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
          let Δ := smoothStageIncrement A t δ
          (∀ a, 0 ≤ a →
            levelDelayLog h δ a ^ (-(1 / 2) : ℝ) * levelReconstructionSum D (levels a).card ≤ 1) ∧
          (∀ a, aₛ ≤ a →
            let i := (levels a).card
            let n := 365 + i
            (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
              H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
          (∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0)) ∧
          (∀ (μ : Measure ℝ) s, aₛ ≤ s →
            (∀ᵐ a ∂μ.restrict (Ioi s), H a ≤ min (ε (levels a).card) (εExtra (levels a).card)) ∧
            ∀ᵐ a ∂μ.restrict (Ioi s), ∀ i ∈ levels a,
              K₁ ≤ K i ∧ 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a ∧
              Δ i a ≤ Real.log (H a)⁻¹ / 32 ∧ K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ)) ∧
          ∀ s (hs : aₛ ≤ s),
            ∃ src : RegularGraphSourceData p h δ C s levels K Δ
                (graph.restrictTail (hstart.trans hs)),
              src.residual = residual ∧ src.coeff = coeff ∧
              src.R = graphSourceFourier residual ∧
              src.c = (fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)) ∧
              src.CR = CR ∧ src.Cc = Cc := by
  intro H χ residual coeff hrsmall huzero husecond hrderiv huderiv
  let s₁ := max t₀ (-Real.log (1 / h) / δ)
  have h₀₁ : t₀ ≤ s₁ := le_max_left _ _
  have hμ₁ : μ[s₁] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi h₀₁)
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₁ : ∀ᵐ a ∂μ[s₁], 0 < H a ∧ H a ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := s₁))] with a ha
    exact ⟨hHpos a, sourceScheduleScale_le_of_time_ge hh hδ zero_lt_one
      ((le_max_right _ _).trans (show s₁ < a from ha).le)⟩
  obtain ⟨hχ, hχc, hsub, _, _⟩ :=
    graph_source_cutoff_spec (zero_lt_one.trans graph.radius_gt_one) hrR
  obtain ⟨hr, hu⟩ := contDiffOn_graph_source_fields (isOpen_Ioi.prod isOpen_ball)
    hp hψ hV hh graph.gap_pos hgap hw
  let Rhat := graphSourceFourier residual
  let chat := fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)
  obtain ⟨BR, BC, Bsecond, CR, Cc, hBR, hBC, hBsecond, hCR, hCc, hR₂, hc₂,
      hcSecond, hRM, hcM⟩ :=
    exists_regular_source_fourier_bounds (s := Finset.Icc 2 p) (R := Rhat) (c := chat)
      hχc hB hB₀ hB₂ hJ hU hH₁ (ae_cutoff_slices h₀₁ hχ hsub hr)
      (fun l _ ↦ ae_cutoff_slices h₀₁ hχ hsub (hu l))
      (ae_mono hμ₁ hrsmall) (fun l hl ↦ ae_mono hμ₁ (huzero l hl))
      (fun l hl ↦ ae_mono hμ₁ (husecond l hl)) (fun j ↦ ae_mono hμ₁ (hrderiv j))
      (fun l hl j ↦ ae_mono hμ₁ (huderiv l hl j))
      EventuallyEq.rfl (fun _ _ ↦ EventuallyEq.rfl)
  obtain ⟨_, hRmeas, hRreal, _, hRball, hc⟩ := graph_source_cutoff_fourier (δ := δ) hp
    (zero_lt_one.trans graph.radius_gt_one) hrR hψ hV hh graph.gap_pos hgap hw
  let Msource (i : ℕ) := max (CR (365 + i)) (∑ l ∈ Finset.Icc 2 p, |Cc l (365 + i)|)
  choose ε hε hεDelay using fun i ↦ exists_scale_for_coefficient_delay i (K₁ / C) (Msource i)
  obtain ⟨σ, hσ, hKmono, hKlim, hKfirst, hKlower, hKgap, hschedule⟩ :=
    exists_regular_graph_source_schedule (K₁ := K₁) hcenters hp.le hC hK₁
  refine ⟨σ, CR, Cc, ε, hσ, hε, hKmono, hKlim, hKfirst, hKlower, hKgap, ?_⟩
  intro D E hShift b τ M εExtra γ c a₀ hE hD hShift_pos hτ hεExtra hzero
  let K := centers ∘ σ
  let εBoth (i : ℕ) := min (ε i) (εExtra i)
  have hεBoth (i : ℕ) : εBoth i ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min (hε i).1 (hεExtra i), (min_le_left _ _).trans (hε i).2⟩
  obtain ⟨aₛ, t, A, hleft, haₛ, ht, hA, hAmono, hAlim, htimegap, hb, hcap,
      hstage, hrec, hcoeff, hbounds⟩ :=
    hschedule D E hShift b τ M εBoth γ c (max a₀ s₁) hh hδ hE hD hShift_pos hτ hεBoth hzero
  have h₁s : s₁ ≤ aₛ := (le_max_right _ _).trans ((le_max_left _ _).trans haₛ)
  have h₀s := h₀₁.trans h₁s
  have ha₀ : max a₀ 0 ≤ aₛ :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans haₛ))
      ((le_max_right _ _).trans haₛ)
  let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hleft
  let Δ := smoothStageIncrement A t δ
  refine ⟨aₛ, t, A, hleft, h₀s, ha₀, ht, hA, hAmono, hAlim, htimegap, hb, hcap, hstage,
    hrec, hcoeff, measurable_smoothStageIncrement_active ht hleft δ, ?_, ?_⟩
  · intro μ s hs
    obtain ⟨hscale, hinc⟩ := hbounds μ s hs
    refine ⟨hscale, ?_⟩
    filter_upwards [hinc, ae_restrict_mem (μ := μ) (measurableSet_Ioi (a := s))] with a ha has
    intro i hi
    have haPos : 0 ≤ a := (le_max_right a₀ 0).trans (ha₀.trans (hs.trans has.le))
    obtain ⟨hnonneg, hupper⟩ :=
      smoothStageIncrement_nonneg_le (ht i) (zero_le_four.trans (hA i).le) hδ.le haPos
    exact ⟨(ha i hi).1, hnonneg, hupper, (ha i hi).2,
      (hstage i a (mem_sourceActiveLevels.mp hi)).1⟩
  · intro s hs
    have hμ : μ[s] ≤ μ[s₁] := Measure.restrict_mono_set volume (Ioi_subset_Ioi (h₁s.trans hs))
    have htail : ∀ᵐ a ∂μ[s], a ∈ Ioi s := ae_restrict_mem measurableSet_Ioi
    obtain ⟨hscale, hinc⟩ := hbounds volume s hs
    let DR := (1 + (K₁ / C) ^ 4) * BR + 1
    let DC := (1 + (K₁ / C) ^ 4) * BC + 1
    let Dsrc := max (fourierSecondMomentConstant * Bsecond) DC
    have hDR : 0 ≤ DR := by dsimp only [DR]; positivity
    have hDC : 0 ≤ DC := by dsimp only [DC]; positivity
    have hfreq : Measurable (japaneseBracket (E := Space)) :=
      lipschitzWith_japaneseBracket.continuous.measurable
    have hfreq₀ (ξ : Space) : 0 ≤ japaneseBracket ξ :=
      (norm_nonneg ξ).trans (norm_le_japaneseBracket ξ)
    have hboth (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
        ∀ᵐ a ∂μ[s],
          let u := coefficientSliceProfile (levels a) K (fun i ↦ Δ i a) (100 * δ * a) C (H a)
            japaneseBracket (fun ξ ↦ Rhat (a, ξ))
          let v := coefficientSliceProfile (levels a) K (fun i ↦ Δ i a) (100 * δ * a) C (H a)
            japaneseBracket (chat l a)
          (MemLp u 2 volume ∧ lpNorm u 2 volume ≤ DR * Real.exp (100 * δ * a) * H a ^ 180) ∧
          MemLp v 2 volume ∧ lpNorm v 2 volume ≤ DC * Real.exp (100 * δ * a) := by
      filter_upwards [hscale, hinc, ae_mono hμ hR₂, ae_mono hμ (hc₂ l hl),
        ae_mono hμ (ae_all_iff.mpr hRM), ae_mono hμ (ae_all_iff.mpr (hcM l hl))] with
        a haε haL haR hac hmaR hmac
      let i := (levels a).card
      have hd := hεDelay i (H a) (hHpos a) (haε.trans (min_le_left _ _))
      have hdMajor {m : ℝ} (hm : m ≤ Msource i) :
          let n := 365 + i
          ((K₁ / C) ^ (-(n : ℝ)) + (K₁ / C) ^ (4 - (n : ℝ))) * m *
            H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
          (add_nonneg (Real.rpow_nonneg (div_nonneg hK₁.le (zero_le_one.trans hC)) _)
            (Real.rpow_nonneg (div_nonneg hK₁.le (zero_le_one.trans hC)) _)))
          (Real.rpow_nonneg (hHpos a).le _)).trans hd
      have hCcMajor : Cc l (365 + i) ≤ Msource i :=
        (le_abs_self _).trans ((Finset.single_le_sum
          (f := fun k ↦ |Cc k (365 + i)|) (fun k _ ↦ abs_nonneg _) hl).trans (le_max_right _ _))
      obtain ⟨hLowR, hNormR⟩ := low_slice_bound (H := H a) (c := K₁ / C) haR.1
      obtain ⟨hLowC, hNormC⟩ := low_slice_bound (H := H a) (c := K₁ / C) hac.1
      have hRa : AEStronglyMeasurable (fun ξ : Space ↦ Rhat (a, ξ)) volume :=
        (hRmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hca : AEStronglyMeasurable (chat l a) volume :=
        (((hc l).2.1).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      obtain ⟨hu, hv, hnu, hnv⟩ := residual_and_coefficient_slice_bounds (i := i)
        (hHpos a) ((haε.trans (min_le_left _ _)).trans (hε i).2) hC hK₁
        (fun j hj ↦ (haL j hj).1) le_rfl (fun j hj ↦ (haL j hj).2)
        hfreq hfreq₀ hRa hca hLowR hLowC (hNormR.trans haR.2) (hNormC.trans hac.2)
        (hmaR (365 + i)).1 (hmac (365 + i)).1 (hmaR (365 + i)).2 (hmac (365 + i)).2
        (hdMajor (le_max_left _ _)) (hdMajor hCcMajor)
      rw [mul_comm (Real.exp (100 * δ * a)) DR] at hnu
      rw [mul_comm (Real.exp (100 * δ * a)) DC] at hnv
      exact ⟨⟨hu, by simpa only [Real.rpow_ofNat] using hnu⟩, hv, hnv⟩
    let src : RegularGraphSourceData p h δ C s levels K Δ (graph.restrictTail (h₀s.trans hs)) :=
      { c := chat
        R := Rhat
        residual := residual
        coeff := coeff
        D := Dsrc
        DR := DR
        CR := CR
        Cc := Cc
        coeff_bound_nonneg := hDC.trans (le_max_right _ _)
        residual_bound_nonneg := hDR
        residual_moment_constants := hCR
        coeff_moment_constants := hCc
        measurable_residual := hRmeas
        measurable_coeff := fun l _ ↦ (hc l).2.1
        residual_slice := (hboth 2 (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩)).mono fun _ ha ↦ ha.1
        coeff_slice := by
          intro l hl
          have hmass := ae_integrable_coefficient_slice_of_fourier_second_moment
            (ae_mono hμ (hcSecond l hl))
          filter_upwards [hboth l hl, hmass] with a ha haL
          exact ⟨haL.1, ha.2.1, haL.2.trans (le_max_left _ _),
            ha.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))⟩
        real_residual := EventuallyEq.of_eq hRreal
        real_coeff := fun l _ ↦ EventuallyEq.of_eq (hc l).2.2.1
        residual_on_ball := htail.mono fun a ha ↦ hRball a ((h₀s.trans hs).trans_lt ha)
        coeff_on_ball := fun l _ ↦ htail.mono fun a ha ↦ (hc l).2.2.2.2 a ((h₀s.trans hs).trans_lt ha)
        residual_moment := fun j ↦ ae_mono hμ (hRM j)
        coeff_moment := fun l hl j ↦ ae_mono hμ (hcM l hl j) }
    exact ⟨src, rfl, rfl, rfl, rfl, rfl, rfl⟩

end NLW
