module

public import NLW.Acoustic.GraphTrialUncutBounds
public import NLW.Scalar.GraphJoinThresholdSchedule

import NLW.Acoustic.GraphCutoffJets
import NLW.Scalar.RegularSourcePhysical
import NLW.Scalar.CoefficientEstimate
import NLW.Scalar.ResidualSlices
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier source data on the physical graph join schedule -/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

local notation "ST" => ℝ × Space
local notation "μ[" s "]" => (volume.restrict (Ioi s) : Measure ℝ)

private theorem low_slice_bound {q : Space → ℂ} {H c : ℝ} (hq : MemLp q 2 volume) :
    let S := coefficientLowSet japaneseBracket H c
    MemLp (S.indicator q) 2 volume ∧ lpNorm (S.indicator q) 2 volume ≤ lpNorm q 2 volume := by
  have hS : MeasurableSet (coefficientLowSet (japaneseBracket (E := Space)) H c) :=
    measurableSet_lt
      (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable) measurable_const
  refine ⟨hq.indicator hS.nullMeasurableSet, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hq.eLpNorm_ne_top (eLpNorm_indicator_le q hS.nullMeasurableSet)

/-- Fix the physical source cutoff, its Fourier moment constants, and its
active-count budgets before the activation centers are chosen. The threshold
schedule meets those budgets and the signed temporal budgets on the same
tail, including count zero. The returned source data use the original join's
inner ball and the same thresholds, centers, and widths as the inverse
inequalities. -/
theorem RegularGraphTrial.exists_joinGeometry_source_schedule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 1 < p) (rate : E) {h δ t₀ b C K₁ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (graph : RegularGraphTrial h δ t₀)
    (hscale : sourceScheduleScale h δ t₀ ≤ min 1 b)
    (Ψ : (E × ℝ) × ST → ℝ) (V : (E × ℝ × ℝ) × ST → ℝ)
    (hψeq : graph.ψ = fun z ↦ Ψ ((z.1 • rate, acousticScale h δ z.1), z))
    (hVeq : graph.V = V ∘ graphTrialClock rate h δ)
    (hV : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r,
      ContDiffAt ℝ ∞ V (graphTrialClock rate h δ z))
    (hlow : GraphTrialSpatialJets graph graph.r (fun _ ↦ 1) 100)
    (hall : GraphTrialSpatialJets graph graph.r
      (fun a ↦ sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ⊤)
    {B₀ J₀ : ℕ → ℝ} (hB₀ : ∀ j, 0 ≤ B₀ j) (hJ₀ : ∀ j, 0 ≤ J₀ j)
    {centers : ℕ → ℝ} (hcenters : Tendsto centers atTop atTop) :
    let H := sourceScheduleScale h δ
    let E₀ := graphTrialIndependentResidual p rate h δ Ψ V
    let g := graph.joinGeometry
    let inner := graph.restrictBall g.one_lt_r₀
      (g.r₀_lt_r₁.trans (g.r₁_lt_R.trans graph.joinCoefficientRadius_lt)).le
    let χ := g.χ₀
    let residual := graphSourceExtend t₀ χ (graphCorrectionTrialSource p graph.ψ h δ graph.V)
    let coeff := fun l ↦ graphSourceExtend t₀ χ (graphPhysicalBinomial p graph.ψ graph.V l)
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
      ContDiffOn ℝ ∞ (fun y ↦ E₀ ((η, s, θ), (a, y))) (ball 0 graph.r)) →
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
      ∀ j ≤ 100, ∀ x ∈ ball (0 : Space) graph.r,
        ‖iteratedFDeriv ℝ j (fun y ↦ E₀ ((η, s, θ), (a, y))) x‖ ≤ B₀ j * s ^ (201 : ℕ)) →
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
      ∀ j : ℕ, ∀ x ∈ ball (0 : Space) graph.r,
        ‖iteratedFDeriv ℝ j (fun y ↦ E₀ ((η, s, θ), (a, y))) x‖ ≤ J₀ j * s ^ (-(j : ℝ) / 2)) →
    ∃ (σ : ℕ → ℕ) (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ) (εsrc : ℕ → ℝ),
      StrictMono σ ∧ (∀ i, εsrc i ∈ Ioc (0 : ℝ) 1) ∧
      let K := centers ∘ σ
      StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧
      (∀ i, 1 ≤ K i ∧ K₁ ≤ K i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
      (∀ i j, i < j → C ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * C ^ 2 * K i ≤ K j) ∧
      ∀ (D S hShift b₁ b₂ τ M εt : ℕ → ℝ) (c a₀ : ℝ),
        (∀ i, 1 ≤ S i) → 1 ≤ D 0 → (∀ i, 0 < hShift i) →
        (∀ i, 0 < τ i) → (∀ i, 0 < εt i) →
        (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 →
        ∃ (aₛ : ℝ) (t A : ℕ → ℝ)
          (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
          (hstart : t₀ ≤ aₛ),
          max a₀ 0 ≤ aₛ ∧ (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧
          StrictMono A ∧ Tendsto A atTop atTop ∧
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
          (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
          (∀ i, b₁ i < A i / 2 ∧ b₂ i < A i / 2) ∧
          (∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
            (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) <
              levelDelayLog h δ (A i / 2)) ∧
          (∀ i, S i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            H a < hShift i ∧ H a < εsrc (i + 1) ∧ H a < εt (i + 1) ∧
            S i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
            S i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
            |deriv (deriv (smoothLevel (100 * δ) (δ / 32) A t (i + 1))) a| < τ i ∧
            (a ≤ A i → S i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
              (10 ^ 6 : ℝ)⁻¹)) ∧
          let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
          let Δ := smoothStageIncrement A t δ
          let N := delayedLevelCount A hB
          (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
            levelReconstructionSum D (N a) ≤ 1) ∧
          (∀ a, aₛ ≤ a →
            let i := N a
            let n := 365 + i
            (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
              H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
          (∀ a, aₛ ≤ a → H a < εsrc (N a) ∧ H a < εt (N a)) ∧
          (∀ a, 0 < N a → K (N a - 1) ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            H a < εsrc (N a) ∧ H a < εt (N a)) ∧
          (∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0)) ∧
          (∀ a, aₛ ≤ a → ∀ i ∈ levels a,
            K₁ ≤ K i ∧ 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a ∧
            Δ i a ≤ Real.log (H a)⁻¹ / 32 ∧ K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ)) ∧
          ∀ s (hs : aₛ ≤ s),
            ∃ src : RegularGraphSourceData p h δ C s levels K Δ
                (inner.restrictTail (hstart.trans hs)),
              src.residual = residual ∧ src.coeff = coeff ∧
              src.R = graphSourceFourier residual ∧
              src.c = (fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)) ∧
              src.CR = CR ∧ src.Cc = Cc := by
  intro H E₀ g inner χ residual coeff hEsmooth hEsmall hEjets
  have hr₁ : g.r₁ < graph.r := g.r₁_lt_R.trans graph.joinCoefficientRadius_lt
  have hr₀ : inner.r < graph.r := g.r₀_lt_r₁.trans hr₁
  have hlowInner : GraphTrialSpatialJets inner graph.r (fun _ ↦ 1) 100 :=
    ⟨hlow.phase, hlow.spatial_gradient, hlow.slope, hlow.trial⟩
  have hallInner : GraphTrialSpatialJets inner graph.r (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ :=
    ⟨hall.phase, hall.spatial_gradient, hall.slope, hall.trial⟩
  obtain ⟨B, L, J, U, hB, hL, hJ, hU, hVsmooth, hsmall, hlowC, hRjets, hCjets, _⟩ :=
    exists_graph_trial_uncut_bounds hp rate hh hδ inner hr₀ hscale Ψ V hψeq hVeq
      graph.phase_smooth hV graph.spacelike_gap graph.slope_bounds hlowInner hallInner
      hB₀ hJ₀ hEsmooth hEsmall hEjets
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₁ (a : ℝ) (ha : t₀ < a) : H a ≤ 1 := by
    refine le_trans ?_ (hscale.trans (min_le_left _ _))
    change h * Real.exp (-δ * a) ≤ h * Real.exp (-δ * t₀)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.le (neg_nonpos.mpr hδ.le))) hh.le
  have htail₀ : ∀ᵐ a ∂μ[t₀], a ∈ Ioi t₀ := ae_restrict_mem measurableSet_Ioi
  have hH : ∀ᵐ a ∂μ[t₀], 0 < H a ∧ H a ≤ 1 :=
    htail₀.mono fun a ha ↦ ⟨hHpos a, hH₁ a ha⟩
  have hsub : Ioi t₀ ×ˢ ball (0 : Space) g.r₁ ⊆ Ioi t₀ ×ˢ ball 0 graph.r :=
    prod_mono_right (ball_subset_ball hr₁.le)
  have hψ := graph.phase_smooth.mono hsub
  have hVs := hVsmooth.mono hsub
  have hgap := fun z hz ↦ graph.spacelike_gap z (hsub hz)
  have hw (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) g.r₁) :
      0 < phaseGraphSlope 1 graph.ψ z := graph.slope_pos (hsub hz)
  let d := (graph.joinCoefficientRadius - 1) / 7
  let rχ := 1 + 3 * d / 2
  have hrχ : rχ = (g.r₀ + g.r₁) / 2 := by
    change 1 + 3 * d / 2 = (1 + d + (1 + 2 * d)) / 2
    ring
  have hinnerχ : g.r₀ < rχ := hrχ ▸ g.r₀_lt_mean_radius
  have hχouter : rχ < g.r₁ := hrχ ▸ g.mean_radius_lt_r₁
  have hχpos : 0 < rχ := (zero_lt_one.trans g.one_lt_r₀).trans hinnerχ
  obtain ⟨hcompact, _, _, _, hRcompact, hCcompact, hRsmall, B₂, AR, AC,
      hB₂, hAR, hAC, hCzero, hCsecond, hRderiv, hCderiv⟩ :=
    graph_source_cutoff_physical_jets (δ := δ) hp hχpos hχouter hψ hVs hh
      graph.gap_pos hgap hw hH (hB 0) (fun j _ ↦ hL j) hJ (fun l _ ↦ hU l)
      (htail₀.mono fun a ha x hx ↦ hsmall a ha x (ball_subset_ball hr₁.le hx))
      (fun l hl ↦ htail₀.mono fun a ha j hj x hx ↦ hlowC l hl a ha j hj x (ball_subset_ball hr₁.le hx))
      (fun j ↦ htail₀.mono fun a ha x hx ↦ hRjets j a ha x (ball_subset_ball hr₁.le hx))
      (fun l hl j ↦ htail₀.mono fun a ha x hx ↦ hCjets l hl j a ha x (ball_subset_ball hr₁.le hx))
  let Rhat := graphSourceFourier residual
  let chat := fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)
  obtain ⟨BR, BC, Bsecond, CR, Cc, hBR, hBC, _, hCR, hCc, hR₂, hc₂,
      hcSecond, hRM, hcM⟩ :=
    exists_regular_source_fourier_bounds (s := Finset.Icc 2 p) (R := Rhat) (c := chat)
      hcompact (hB 0) (hL 0) hB₂ hAR hAC hH
      (Eventually.of_forall hRcompact) (fun l _ ↦ Eventually.of_forall (hCcompact l))
      hRsmall hCzero hCsecond hRderiv hCderiv EventuallyEq.rfl (fun _ _ ↦ EventuallyEq.rfl)
  obtain ⟨_, hRmeas, hRreal, _, hRball, hc⟩ :=
    graph_source_cutoff_fourier (δ := δ) hp hχpos hχouter
      hψ hVs hh graph.gap_pos hgap hw
  let Msource (i : ℕ) := max (CR (365 + i)) (∑ l ∈ Finset.Icc 2 p, |Cc l (365 + i)|)
  choose εsrc hεsrc hdelay using fun i ↦ exists_scale_for_coefficient_delay i (K₁ / C) (Msource i)
  obtain ⟨σ, hσ, hKmono, hKlim, hKfirst, hKlower, hKgap, hKsep, hschedule⟩ :=
    exists_graphJoin_threshold_schedule (K₁ := K₁) hcenters hp.le hC
  refine ⟨σ, CR, Cc, εsrc, hσ, hεsrc, hKmono, hKlim, hKfirst, hKlower, hKgap, hKsep, ?_⟩
  intro D S hShift b₁ b₂ τ M εt c a₀ hS hD hShiftpos hτ hεt hzero
  obtain ⟨aₛ, t, A, hB, haₛ, ht, hA, hAmono, hAlim, hgapA, hhalf, hb, hlog, hcost,
      hcap, hstage, hrec, hcoeff, hscaleTail, hscaleActive⟩ :=
    hschedule D S hShift b₁ b₂ τ M εsrc εt (100 * δ) c (max a₀ t₀)
      hh hδ hS hD hShiftpos hτ (fun i ↦ (hεsrc i).1) hεt hzero
  have ha₀t : max a₀ t₀ ≤ aₛ := (le_max_left _ _).trans haₛ
  have hstart : t₀ ≤ aₛ := (le_max_right _ _).trans ha₀t
  have ha₀ : max a₀ 0 ≤ aₛ := max_le ((le_max_left _ _).trans ha₀t) ((le_max_right _ _).trans haₛ)
  have hh₁ : h ≤ 1 := by
    have hlog₀ : 0 ≤ Real.log h⁻¹ := by
      simpa only [levelDelayLog_eq hh, mul_zero, zero_add] using
        (sq_nonneg (levelReconstructionSum D 0)).trans hzero
    exact (one_le_inv₀ hh).mp ((Real.log_nonneg_iff (inv_pos.mpr hh)).mp hlog₀)
  let K := centers ∘ σ
  let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
  let Δ := smoothStageIncrement A t δ
  have hbounds (a : ℝ) (ha : aₛ ≤ a) (i : ℕ) (hi : i ∈ levels a) :
      K₁ ≤ K i ∧ 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a ∧
        Δ i a ≤ Real.log (H a)⁻¹ / 32 ∧ K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) := by
    have haPos : 0 ≤ a := (le_max_right a₀ 0).trans (ha₀.trans ha)
    obtain ⟨hinc₀, hinc, hincLog⟩ :=
      smoothStageIncrement_bounds (ht i) (zero_le_four.trans (hA i).le) hh hh₁ hδ.le haPos
    exact ⟨(hKlower i).2, hinc₀, hinc, hincLog, (hstage i a (mem_sourceActiveLevels.mp hi)).1⟩
  refine ⟨aₛ, t, A, hB, hstart, ha₀, ht, hA, hAmono, hAlim, hgapA, hhalf, hb, hlog, hcost,
    hcap, hstage, hrec, hcoeff, hscaleTail, hscaleActive,
    measurable_smoothStageIncrement_active ht hB δ, hbounds, ?_⟩
  intro s hs
  have ht₀s := hstart.trans hs
  have hμ : μ[s] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ht₀s)
  have htail : ∀ᵐ a ∂μ[s], a ∈ Ioi s := ae_restrict_mem measurableSet_Ioi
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
    filter_upwards [htail, ae_mono hμ hR₂, ae_mono hμ (hc₂ l hl),
      ae_mono hμ (ae_all_iff.mpr hRM), ae_mono hμ (ae_all_iff.mpr (hcM l hl))] with
      a ha haR hac hmaR hmac
    let i := (levels a).card
    have haₛ' : aₛ ≤ a := hs.trans ha.le
    have hε : H a ≤ εsrc i := (hscaleTail a haₛ').1.le
    have hd := hdelay i (H a) (hHpos a) hε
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
      ((hc l).2.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    obtain ⟨hu, hv, hnu, hnv⟩ := residual_and_coefficient_slice_bounds (i := i)
      (hHpos a) (hε.trans (hεsrc i).2) hC hK₁
      (fun j hj ↦ (hbounds a haₛ' j hj).1) le_rfl (fun j hj ↦ (hbounds a haₛ' j hj).2.2.2.1)
      hfreq hfreq₀ hRa hca hLowR hLowC (hNormR.trans haR.2) (hNormC.trans hac.2)
      (hmaR (365 + i)).1 (hmac (365 + i)).1 (hmaR (365 + i)).2 (hmac (365 + i)).2
      (hdMajor (le_max_left _ _)) (hdMajor hCcMajor)
    rw [mul_comm (Real.exp (100 * δ * a)) DR] at hnu
    rw [mul_comm (Real.exp (100 * δ * a)) DC] at hnv
    exact ⟨⟨hu, by simpa only [Real.rpow_ofNat] using hnu⟩, hv, hnv⟩
  let src : RegularGraphSourceData p h δ C s levels K Δ (inner.restrictTail ht₀s) :=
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
      residual_on_ball := htail.mono fun a ha x hx ↦
        hRball a (ht₀s.trans_lt ha) x (ball_subset_ball hinnerχ.le hx)
      coeff_on_ball := fun l _ ↦ htail.mono fun a ha x hx ↦
        (hc l).2.2.2.2 a (ht₀s.trans_lt ha) x (ball_subset_ball hinnerχ.le hx)
      residual_moment := fun j ↦ ae_mono hμ (hRM j)
      coeff_moment := fun l hl j ↦ ae_mono hμ (hcM l hl j) }
  exact ⟨src, rfl, rfl, rfl, rfl, rfl, rfl⟩

end NLW
