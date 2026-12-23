module

public import NLW.Acoustic.GraphTrialResidual
public import NLW.Acoustic.GraphTrialCoefficientJets

import NLW.Acoustic.GraphProfileBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uncut source bounds for the clocked graph trial

The independent residual is evaluated at fixed clocks in each spatial slice.
The square root of the graph density supplies the weight of the signed source.
The unscaled binomial coefficients and the source use the same larger ball
and the same cutoff for spatial extension.
-/

public section

namespace NLW

open Filter Set Metric
open scoped ContDiff RealInnerProductSpace Topology

local notation "ST" => ℝ × Space

/-- The square root of the trial density has the spatial cost of the phase, its
gradient, and its slope. This is the degree-zero binomial factor at unit profile. -/
theorem graph_trial_sqrt_sigma_spatial_jets
    {p : ℕ} (hp : 1 < p) {h δ t₀ R : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    (graph : RegularGraphTrial h δ t₀) (hρ : ∀ a > t₀, 1 ≤ ρ a)
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      let g := gradient (fun y ↦ graph.ψ (z.1, y)) z.2
      ‖g‖ + graph.ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      graph.wMin ≤ phaseGraphSlope 1 graph.ψ z ∧ phaseGraphSlope 1 graph.ψ z ≤ graph.wMax)
    (hjets : GraphTrialSpatialJets graph R ρ N) :
    GraphSpatialJets t₀ R ρ N (fun z ↦ physicalGraphSigma p graph.ψ z ^ (1 / 2 : ℝ)) := by
  have hone : GraphSpatialJets t₀ R ρ N (fun _ ↦ (1 : ℝ)) := by
    refine ⟨fun _ _ ↦ contDiff_const.contDiffOn, ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_⟩⟩
    intro n _ a ha x _
    cases n with
    | zero => simp only [norm_iteratedFDeriv_zero, norm_one, pow_zero, mul_one, le_rfl]
    | succ n =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero, one_mul]
      exact pow_nonneg (zero_le_one.trans (hρ a ha)) _
  have heq : graphPhysicalBinomial p graph.ψ (fun _ ↦ 1) 0 =
      (fun z ↦ physicalGraphSigma p graph.ψ z ^ (1 / 2 : ℝ)) := by
    funext z
    simp only [graphPhysicalBinomial, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero,
      one_mul, one_pow, mul_one]
  rw [← heq]
  exact graph_physical_binomial_spatial_jets hp bot_le hρ graph.gap_pos graph.min_slope_pos
      graph.max_slope_pos hgap hw hjets.phase hjets.spatial_gradient hjets.slope hone 0

private theorem GraphSpatialJets.of_order_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t₀ R : ℝ} {ρ : ℝ → ℝ} {M N : WithTop ℕ} {f : ST → F}
    (hf : GraphSpatialJets t₀ R ρ N f) (hMN : M ≤ N) : GraphSpatialJets t₀ R ρ M f := by
  obtain ⟨A, hA, hAj⟩ := hf.bounds
  exact ⟨hf.smooth, ⟨A, hA, fun j hj ↦ hAj j (hj.trans hMN)⟩⟩

/-- Beyond any prescribed start, a single time threshold places the scale
below both one and the positive upper scale of the independent residual. -/
theorem exists_graph_trial_uncut_start {h δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) (t₀ : ℝ) :
    ∃ t ≥ t₀, ∀ a ≥ t, sourceScheduleScale h δ a ≤ min 1 b := by
  have hH : Tendsto (sourceScheduleScale h δ) atTop (𝓝 0) := by
    change Tendsto (fun a : ℝ ↦ h * Real.exp (-δ * a)) atTop (𝓝 0)
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul h
  obtain ⟨t, ht⟩ := eventually_atTop.mp
    (hH.eventually (gt_mem_nhds (lt_min zero_lt_one hb)))
  exact ⟨max t₀ t, le_max_left _ _, fun a ha ↦ (ht a ((le_max_right _ _).trans ha)).le⟩

/-- On a cylinder whose initial scale lies below both one and the residual
threshold, the actual clocked trial supplies all four spatial inputs of
`exists_scheduled_regular_graph_source_data_of_uncut_jets`. The small
source estimate holds through order 100. The coefficient bounds record the
sharper unscaled exponent and the signed scalar-equation exponent as well.
The same cutoff extends both fields, with their original values on the
closed inner ball. -/
theorem exists_graph_trial_uncut_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 1 < p) (rate : E) {h δ t₀ R b : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (graph : RegularGraphTrial h δ t₀) (hrR : graph.r < R)
    (hscale : sourceScheduleScale h δ t₀ ≤ min 1 b)
    (Ψ : (E × ℝ) × ST → ℝ) (V : (E × ℝ × ℝ) × ST → ℝ)
    (hψeq : graph.ψ = fun z ↦ Ψ ((z.1 • rate, acousticScale h δ z.1), z))
    (hVeq : graph.V = V ∘ graphTrialClock rate h δ)
    (hψ : ContDiffOn ℝ ∞ graph.ψ (Ioi t₀ ×ˢ ball 0 R))
    (hV : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, ContDiffAt ℝ ∞ V (graphTrialClock rate h δ z))
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      let g := gradient (fun y ↦ graph.ψ (z.1, y)) z.2
      ‖g‖ + graph.ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      graph.wMin ≤ phaseGraphSlope 1 graph.ψ z ∧ phaseGraphSlope 1 graph.ψ z ≤ graph.wMax)
    (hlow : GraphTrialSpatialJets graph R (fun _ ↦ 1) 100)
    (hall : GraphTrialSpatialJets graph R (fun a ↦ sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ⊤)
    {A D : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (hD : ∀ j, 0 ≤ D j) :
    let H := sourceScheduleScale h δ
    let E₀ := graphTrialIndependentResidual p rate h δ Ψ V
    let R₀ := graphCorrectionTrialSource p graph.ψ h δ graph.V
    let C₀ := graphPhysicalBinomial p graph.ψ graph.V
    let χ := graphSourceCutoff (zero_lt_one.trans graph.radius_gt_one) hrR
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
      ContDiffOn ℝ ∞ (fun y ↦ E₀ ((η, s, θ), (a, y))) (ball 0 R)) →
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ, ∀ j ≤ 100, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ E₀ ((η, s, θ), (a, y))) x‖ ≤ A j * s ^ (201 : ℕ)) →
    (∀ a > t₀, ∀ s ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ, ∀ j : ℕ, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ E₀ ((η, s, θ), (a, y))) x‖ ≤ D j * s ^ (-(j : ℝ) / 2)) →
    ∃ (B L J : ℕ → ℝ) (U : ℕ → ℕ → ℝ),
      (∀ j, 0 ≤ B j) ∧ (∀ j, 0 ≤ L j) ∧ (∀ j, 0 ≤ J j) ∧ (∀ l j, 0 ≤ U l j) ∧
      ContDiffOn ℝ ∞ graph.V (Ioi t₀ ×ˢ ball 0 R) ∧
      (∀ a > t₀, ∀ x ∈ ball (0 : Space) R, ‖R₀ (a, x)‖ ≤ B 0 * H a ^ (199 : ℕ)) ∧
      (∀ l ∈ Finset.Icc 2 p, ∀ a > t₀, ∀ j ≤ 2, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ L j) ∧
      (∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x‖ ≤ J j * H a ^ (-2 - (j : ℝ) / 2)) ∧
      (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ U l j * H a ^ (-2 - (j : ℝ) / 2)) ∧
      (∀ j ≤ 100, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x‖ ≤ B j * H a ^ (199 : ℕ)) ∧
      (∀ l j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ U l j * H a ^ (-(j : ℝ) / 2)) ∧
      (∀ (l : Fin (p + 1)), 2 ≤ l.val → ∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ graphScalarPower p graph.ψ h δ graph.V l (a, y)) x‖ ≤
          U l.val j * H a ^ (-2 - (j : ℝ) / 2)) ∧
      (∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
        R₀ z = -(H z.1 ^ 2)⁻¹ *
          (physicalGraphSigma p graph.ψ z ^ (1 / 2 : ℝ) * E₀ (graphTrialClock rate h δ z))) ∧
      (∀ (l : Fin (p + 1)), 2 ≤ l.val → ∀ z : ST,
        graphScalarPower p graph.ψ h δ graph.V l z = -(H z.1 ^ 2)⁻¹ * C₀ l.val z) ∧
      (∀ a > t₀, ∀ x ∈ closedBall (0 : Space) graph.r,
        graphSourceExtend t₀ χ R₀ a x = R₀ (a, x) ∧
          ∀ l, graphSourceExtend t₀ χ (C₀ l) a x = C₀ l (a, x)) := by
  intro H E₀ R₀ C₀ χ hEsmooth hEsmall hEjets
  have hpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hbound (a : ℝ) (ha : t₀ < a) : H a ≤ min 1 b := by
    refine le_trans ?_ hscale
    change h * Real.exp (-δ * a) ≤ h * Real.exp (-δ * t₀)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.le (neg_nonpos.mpr hδ.le))) hh.le
  have hH₁ (a : ℝ) (ha : t₀ < a) : H a ≤ 1 := (hbound a ha).trans (min_le_left _ _)
  have hHb (a : ℝ) (ha : t₀ < a) : H a ∈ Ioc (0 : ℝ) b :=
    ⟨hpos a, (hbound a ha).trans (min_le_right _ _)⟩
  have hwpos z hz := graph.min_slope_pos.trans_le (hw z hz).1
  have hrad z hz := (pow_pos graph.gap_pos 2).trans_le
    (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (hgap z hz))
  have hΩ : IsOpen (Ioi t₀ ×ˢ ball (0 : Space) R) := isOpen_Ioi.prod isOpen_ball
  have hsource z (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) R) :
      R₀ z = -(H z.1 ^ 2)⁻¹ *
        (physicalGraphSigma p graph.ψ z ^ (1 / 2 : ℝ) * E₀ (graphTrialClock rate h δ z)) := by
    change graphCorrectionTrialSource p graph.ψ h δ graph.V z = _
    rw [hVeq]
    exact graphCorrectionTrialSource_eq_independentResidual hp rate hh Ψ hΩ hψeq hψ hrad hwpos hV hz
  have hθ : ContDiff ℝ ∞ (acousticFastPhase h δ) := by
    change ContDiff ℝ ∞ (fun a ↦ acousticFastPhase h δ a)
    simpa only [acousticFastPhase, ite_eq_right hδ.ne', id_eq] using
      ((contDiff_const.mul contDiff_id).exp.div_const (δ * h) :
        ContDiff ℝ ∞ (fun a : ℝ ↦ Real.exp (δ * a) / (δ * h)))
  have hclock : ContDiff ℝ ∞ (graphTrialClock rate h δ) :=
    ((contDiff_fst.smul contDiff_const).prodMk
      ((contDiff_const.mul (contDiff_const.mul contDiff_fst).exp).prodMk
        (hθ.comp contDiff_fst))).prodMk contDiff_id
  have hVsmooth : ContDiffOn ℝ ∞ graph.V (Ioi t₀ ×ˢ ball 0 R) := by
    rw [hVeq]
    exact fun z hz ↦ ((hV z hz).comp z hclock.contDiffAt).contDiffWithinAt
  have hρ (a : ℝ) (ha : t₀ < a) : 1 ≤ H a ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hpos a) (hH₁ a ha) (by norm_num)
  have hσlow := graph_trial_sqrt_sigma_spatial_jets hp graph (fun _ _ ↦ le_rfl) hgap hw hlow
  have hσall := graph_trial_sqrt_sigma_spatial_jets hp graph hρ hgap hw hall
  obtain ⟨P, hP, hPlow⟩ := hσlow.bounds
  obtain ⟨Q, hQ, hQall⟩ := hσall.bounds
  let S (a : Ioi t₀) (y : Space) := physicalGraphSigma p graph.ψ (a, y) ^ (1 / 2 : ℝ)
  let Eclock (a : Ioi t₀) (y : Space) := E₀ (graphTrialClock rate h δ (a, y))
  obtain ⟨B, J, hB, hJ, hsmall, hjets⟩ := exists_spatial_trial_source_bounds
    (H := fun a : Ioi t₀ ↦ H a) (S := S) (E₀ := Eclock) isOpen_ball (fun a ↦ hpos a)
    (fun a ↦ hσall.smooth a a.property)
    (fun a ↦ hEsmooth a a.property (H a) (hHb a a.property) (a.val • rate) (acousticFastPhase h δ a))
    hP hA hQ hD
    (fun a j hj x hx ↦ by
      simpa only [one_pow, mul_one] using hPlow j (WithTop.coe_le_coe.mpr hj) a a.property x hx)
    (fun a j hj x hx ↦ hEsmall a a.property (H a) (hHb a a.property)
      (a.val • rate) (acousticFastPhase h δ a) j hj x hx)
    (fun a j x hx ↦ by
      have he : (-1 / 2 : ℝ) * (j : ℝ) = -(j : ℝ) / 2 := by ring
      have hq := hQall j le_top a a.property x hx
      rwa [← Real.rpow_mul_natCast (hpos a).le, he] at hq)
    (fun a j x hx ↦ hEjets a a.property (H a) (hHb a a.property)
      (a.val • rate) (acousticFastPhase h δ a) j x hx)
  have hslice (a : Ioi t₀) (j : ℕ) (x : Space) (hx : x ∈ ball (0 : Space) R) :
      iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x =
        iteratedFDeriv ℝ j (fun y ↦ -(H a ^ 2)⁻¹ * (S a y * Eclock a y)) x := by
    have heq : (fun y ↦ R₀ (a, y)) =ᶠ[𝓝 x]
        (fun y ↦ -(H a ^ 2)⁻¹ * (S a y * Eclock a y)) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun y hy ↦
        hsource (a, y) ⟨a.property, hy⟩
    exact (heq.iteratedFDeriv ℝ j).eq_of_nhds
  have hslow (j : ℕ) (hj : j ≤ 100) (a : ℝ) (ha : t₀ < a) (x : Space)
      (hx : x ∈ ball (0 : Space) R) :
      ‖iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x‖ ≤ B j * H a ^ (199 : ℕ) := by
    rw [hslice ⟨a, ha⟩ j x hx]
    exact hsmall ⟨a, ha⟩ j hj x hx
  have horder : (2 : WithTop ℕ) ≤ 100 := by decide
  have htwo : GraphTrialSpatialJets graph R (fun _ ↦ 1) 2 :=
    ⟨hlow.phase.of_order_le horder, hlow.spatial_gradient.of_order_le horder,
      hlow.slope.of_order_le horder, hlow.trial.of_order_le horder⟩
  obtain ⟨L, U, hL, hU, hClow, hCsharp, hCjets, hCsigned⟩ :=
    exists_regular_graph_trial_binomial_jet_bounds hp hh graph hH₁ hgap hw htwo hall
  refine ⟨B, L, J, U, hB, hL, hJ, hU, hVsmooth, ?_, hClow, ?_, hCjets, hslow, hCsharp,
    hCsigned, hsource, ?_, ?_⟩
  · intro a ha x hx
    simpa only [norm_iteratedFDeriv_zero] using hslow 0 (Nat.zero_le _) a ha x hx
  · intro j a ha x hx
    rw [hslice ⟨a, ha⟩ j x hx]
    exact hjets ⟨a, ha⟩ j x hx
  · intro l hl z
    have hl₀ : l.val ≠ 0 := by omega
    have hl₁ : l.val ≠ 1 := by omega
    simp only [graphScalarPower, ite_eq_right hl₀, ite_eq_right hl₁, neg_mul]
    rfl
  · intro a ha x hx
    have hχ : χ x = 1 := (graph_source_cutoff_spec (zero_lt_one.trans graph.radius_gt_one) hrR).2.2.2.2 x hx
    exact ⟨by simp only [graphSourceExtend, ite_eq_left ha, hχ, one_mul],
      fun l ↦ by simp only [graphSourceExtend, ite_eq_left ha, hχ, one_mul]⟩

end NLW
