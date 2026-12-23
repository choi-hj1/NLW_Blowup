module

public import NLW.Acoustic.GraphRegularSelection

/-! # Later starts for regular graph selection

The graph and Fourier source data restrict to later open cylinders. The
regular selection conditions may have different onset times, with a single
operator bound for the sufficiently late starts.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)

/-- Time volume on the open half-line decreases as the start increases. -/
theorem timeTailMeasure_antitone : Antitone (fun t : ℝ ↦ μ[t]) :=
  fun _ _ h ↦ Measure.restrict_mono_set volume (Ioi_subset_Ioi h)

/-- The joint time–frequency measure decreases as the start increases. -/
theorem sourceTailMeasure_antitone : Antitone sourceTailMeasure :=
  fun _ _ h ↦ Measure.prod_mono (timeTailMeasure_antitone h) le_rfl

/-- An almost-everywhere time estimate on one open tail holds on every later tail. -/
theorem eventually_ae_timeTailMeasure_of_ae {a : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂μ[a], P t) : ∀ᶠ b in atTop, ∀ᵐ t ∂μ[b], P t :=
  (eventually_ge_atTop a).mono fun _ hab ↦ ae_mono (timeTailMeasure_antitone hab) hP

section Rebase

variable {p : ℕ} {h δ C t₀ b : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

/-- Use the same phase, trial profile and constants on the later open cylinder. -/
@[expose] def RegularGraphTrial.rebase (graph : RegularGraphTrial h δ t₀) (hb : t₀ ≤ b) :
    RegularGraphTrial h δ b :=
  let hsub := Set.prod_mono (Ioi_subset_Ioi hb) (Subset.rfl (s := ball (0 : Space) graph.r))
  { r := graph.r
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
    phase_smooth := graph.phase_smooth.mono hsub
    trial_smooth := graph.trial_smooth.mono hsub
    phase_bound := fun z hz ↦ graph.phase_bound z (hsub hz)
    gap_pos := graph.gap_pos
    min_slope_pos := graph.min_slope_pos
    max_slope_pos := graph.max_slope_pos
    spacelike_gap := fun z hz ↦ graph.spacelike_gap z (hsub hz)
    slope_bounds := fun z hz ↦ graph.slope_bounds z (hsub hz)
    period_pos := graph.period_pos
    periodic := graph.periodic
    leading_pos := graph.leading_pos
    trial_error := fun a ha ↦ graph.trial_error a (hb.trans_lt ha) }

/-- Reuse the same Fourier and physical source functions, slice bounds, and
moment constants on a later tail with the original schedule. -/
@[expose] noncomputable def RegularGraphSourceData.rebase {graph : RegularGraphTrial h δ t₀}
    (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph) (hb : t₀ ≤ b) :
    RegularGraphSourceData p h δ C b levels K Δ (graph.rebase hb) :=
  let htime := ae_mono (timeTailMeasure_antitone hb)
  let hjoint := ae_mono (sourceTailMeasure_antitone hb)
  { c := src.c
    R := src.R
    residual := src.residual
    coeff := src.coeff
    D := src.D
    DR := src.DR
    CR := src.CR
    Cc := src.Cc
    coeff_bound_nonneg := src.coeff_bound_nonneg
    residual_bound_nonneg := src.residual_bound_nonneg
    residual_moment_constants := src.residual_moment_constants
    coeff_moment_constants := src.coeff_moment_constants
    measurable_residual := src.measurable_residual
    measurable_coeff := src.measurable_coeff
    residual_slice := htime src.residual_slice
    coeff_slice := fun l hl ↦ htime (src.coeff_slice l hl)
    real_residual := hjoint src.real_residual
    real_coeff := fun l hl ↦ hjoint (src.real_coeff l hl)
    residual_on_ball := htime src.residual_on_ball
    coeff_on_ball := fun l hl ↦ htime (src.coeff_on_ball l hl)
    residual_moment := fun j ↦ htime (src.residual_moment j)
    coeff_moment := fun l hl j ↦ htime (src.coeff_moment l hl j) }

/-- Keep the operator and both pairs of representatives at each indexed start
when raising the lower bound on allowable starts. -/
@[expose] def GraphRegularSelection.rebase
    (sel : GraphRegularSelection h δ C t₀ levels K Δ) (hb : t₀ ≤ b) :
    GraphRegularSelection h δ C b levels K Δ where
  q := sel.q
  q' := sel.q'
  Q := sel.Q
  P := sel.P
  P' := sel.P'
  Dq := sel.Dq
  measurable_q := fun t ht ↦ sel.measurable_q t (hb.trans ht)
  measurable_q' := fun t ht ↦ sel.measurable_q' t (hb.trans ht)
  weighted_rep := fun t ht ↦ sel.weighted_rep t (hb.trans ht)
  conj_reflection := fun t ht ↦ sel.conj_reflection t (hb.trans ht)
  regular_bound := fun t ht ↦ sel.regular_bound t (hb.trans ht)
  locallyIntegrable_field := fun t ht ↦ sel.locallyIntegrable_field t (hb.trans ht)
  locallyIntegrable_derivative := fun t ht ↦ sel.locallyIntegrable_derivative t (hb.trans ht)
  field_rep := fun t ht ↦ sel.field_rep t (hb.trans ht)
  derivative_rep := fun t ht ↦ sel.derivative_rep t (hb.trans ht)
  weak_derivative := fun t ht ↦ sel.weak_derivative t (hb.trans ht)

/-- At a fixed indexed tail, the same linear join works for the rebased graph
and selection. The cutoff, potential, and source on that tail are identical. -/
@[expose] noncomputable def RegularGraphJoin.rebase
    {graph : RegularGraphTrial h δ t₀} {sel : GraphRegularSelection h δ C t₀ levels K Δ}
    {γ : ℝ} {A stages : ℕ → ℝ} {a : ℝ} {F : E[a]}
    {cutoff : TerminalGraphCutoff (sourceScheduleScale h δ) a} {v : ℝ → Space → ℂ}
    (join : RegularGraphJoin p h δ C t₀ levels K Δ graph sel γ A stages a F cutoff v)
    (hb : t₀ ≤ b) :
    RegularGraphJoin p h δ C b levels K Δ (graph.rebase hb) (sel.rebase hb)
      γ A stages a F cutoff v where
  correctedSource := join.correctedSource
  w := join.w
  dw := join.dw
  z := join.z
  dz := join.dz
  comm := join.comm
  measurable_w := join.measurable_w
  measurable_dw := join.measurable_dw
  measurable_z := join.measurable_z
  measurable_dz := join.measurable_dz
  memLp_w := join.memLp_w
  high_w := join.high_w
  local_dw := join.local_dw
  weighted_z := join.weighted_z
  weighted_dz := join.weighted_dz
  commutator_decay := join.commutator_decay
  corrected_forcing := join.corrected_forcing
  backward_gain := join.backward_gain
  field_rep := join.field_rep
  derivative_rep := join.derivative_rep
  weak_graph_equation := join.weak_graph_equation

end Rebase

section Eventually

variable {h δ C : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "Wout" => (fun a (ξ : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (100 * δ * a) C (H a)
    (japaneseBracket ξ) * thresholdD4 (H a) (japaneseBracket ξ))

/-- The active increment bounds and the logarithmic threshold cap can start
on different tails. Both then hold on the time measure for every sufficiently
late start, with the original active levels and schedule parameters. -/
theorem eventually_regular_graph_schedule_bounds {aΔ aK : ℝ}
    (hΔ : ∀ᵐ a ∂μ[aΔ], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
    (hK : ∀ᵐ a ∂μ[aK], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ)) :
    ∀ᶠ b in atTop,
      (∀ᵐ a ∂μ[b], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a) ∧
      (∀ᵐ a ∂μ[b], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ)) :=
  (eventually_ae_timeTailMeasure_of_ae hΔ).and (eventually_ae_timeTailMeasure_of_ae hK)

/-- Assemble a regular selection from the actual tail-indexed operators and
representatives once each of its conditions holds at all sufficiently late
starts. A prescribed lower bound on the new base can be imposed at the same
time, and the norm bound uses the original constant. -/
theorem GraphRegularSelection.exists_of_eventually (t₀ : ℝ)
    (q q' : ∀ t, E[t] → ℝ → Space → ℂ)
    (Q : ∀ t, E[t] →L[ℝ] E[t])
    (P P' : ∀ t, E[t] → ℝ → FourierL2) (Dq : ℝ)
    (hq : ∀ᶠ t in atTop, ∀ F, Measurable (uncurry (q t F)))
    (hq' : ∀ᶠ t in atTop, ∀ F, Measurable (uncurry (q' t F)))
    (hweighted : ∀ᶠ t in atTop, ∀ F, Q t F =ᵐ[sourceTailMeasure t]
      fun z ↦ Wout z.1 z.2 • q t F z.1 z.2)
    (hconj : ∀ᶠ t in atTop, ∀ F,
      jointConjReflection (μ[t]) (Q t F) = Q t (jointConjReflection (μ[t]) F))
    (hbound : ∀ᶠ t in atTop, ∀ F,
      let d := fun z : ℝ × Space ↦
        (Wout z.1 z.2 * (japaneseBracket z.2 + (H z.1)⁻¹)⁻¹) • q' t F z.1 z.2
      MemLp d 2 (sourceTailMeasure t) ∧
        ‖Q t F‖ + lpNorm d 2 (sourceTailMeasure t) ≤ Dq * ‖F‖)
    (hP : ∀ᶠ t in atTop, ∀ F, LocallyIntegrableOn (P t F) (Ioi t))
    (hP' : ∀ᶠ t in atTop, ∀ F, LocallyIntegrableOn (P' t F) (Ioi t))
    (hfield : ∀ᶠ t in atTop, ∀ F, ∀ᵐ a ∂μ[t],
      P t F a =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • q t F a ξ)
    (hderiv : ∀ᶠ t in atTop, ∀ F, ∀ᵐ a ∂μ[t],
      P' t F a =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • q' t F a ξ)
    (hweak : ∀ᶠ t in atTop, ∀ F, ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • P t F a) = -(∫ a, φ a • P' t F a)) :
    ∃ b ≥ t₀, ∃ sel : GraphRegularSelection h δ C b levels K Δ,
      sel.q = q ∧ sel.q' = q' ∧ sel.Q = Q ∧ sel.P = P ∧ sel.P' = P' ∧ sel.Dq = Dq := by
  have hall := (eventually_ge_atTop t₀).and (hq.and (hq'.and (hweighted.and
    (hconj.and (hbound.and (hP.and (hP'.and (hfield.and (hderiv.and hweak)))))))))
  obtain ⟨b, hb⟩ := eventually_atTop.mp hall
  have hat (t : ℝ) (ht : b ≤ t) := (hb t ht).2
  let sel : GraphRegularSelection h δ C b levels K Δ :=
    { q := q
      q' := q'
      Q := Q
      P := P
      P' := P'
      Dq := Dq
      measurable_q := fun t ht ↦ (hat t ht).1
      measurable_q' := fun t ht ↦ (hat t ht).2.1
      weighted_rep := fun t ht ↦ (hat t ht).2.2.1
      conj_reflection := fun t ht ↦ (hat t ht).2.2.2.1
      regular_bound := fun t ht ↦ (hat t ht).2.2.2.2.1
      locallyIntegrable_field := fun t ht ↦ (hat t ht).2.2.2.2.2.1
      locallyIntegrable_derivative := fun t ht ↦ (hat t ht).2.2.2.2.2.2.1
      field_rep := fun t ht ↦ (hat t ht).2.2.2.2.2.2.2.1
      derivative_rep := fun t ht ↦ (hat t ht).2.2.2.2.2.2.2.2.1
      weak_derivative := fun t ht ↦ (hat t ht).2.2.2.2.2.2.2.2.2 }
  exact ⟨b, (hb b le_rfl).1, sel, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Eventually

end NLW
