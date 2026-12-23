module

public import NLW.Acoustic.GraphJoinCutoffGeometry
public import NLW.Acoustic.GraphUncutSource

import NLW.Acoustic.GraphCutoffJets
import Mathlib.Tactic.Linarith

/-! # Restriction to the inner balls of the terminal graph join -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap Topology

local notation "ST" => ℝ × Space

namespace RegularGraphTrial

/-- Change the spatial domain of the trial, keeping its phase, profile,
constants, and periodic leading value. -/
@[expose] def restrictBall {h δ t₀ r : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hr : 1 < r) (hle : r ≤ graph.r) :
    RegularGraphTrial h δ t₀ :=
  let hsub : Ioi t₀ ×ˢ ball (0 : Space) r ⊆ Ioi t₀ ×ˢ ball 0 graph.r :=
    prod_mono_right (ball_subset_ball hle)
  { graph with
    r := r
    radius_gt_one := hr
    phase_smooth := graph.phase_smooth.mono hsub
    trial_smooth := graph.trial_smooth.mono hsub
    phase_bound := fun z hz => graph.phase_bound z (hsub hz)
    spacelike_gap := fun z hz => graph.spacelike_gap z (hsub hz)
    slope_bounds := fun z hz => graph.slope_bounds z (hsub hz) }

/-- The phase graph has positive time slope throughout the trial cylinder. -/
theorem slope_pos {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀)
    {z : ST} (hz : z ∈ Ioi t₀ ×ˢ ball 0 graph.r) :
    0 < phaseGraphSlope 1 graph.ψ z :=
  graph.min_slope_pos.trans_le (graph.slope_bounds z hz).1

end RegularGraphTrial

/-- In self-similar coordinates the paper's condition `κ > -1 / 8` holds on the closed graph ball
when its radius is below the corresponding radial threshold. -/
theorem closedBall_subset_graph_phase_region {R α L : ℝ}
    (hscale : 0 < α * L) (hscale' : α * L < 8)
    (hR : R < (8 + α * L) / (8 - α * L)) :
    closedBall (0 : Space) R ⊆
      {y | -(1 / 8 : ℝ) < (1 - ‖y‖) / (α * L * (1 + ‖y‖))} := by
  intro y hy
  have hyR : ‖y‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hy
  have hrad := (lt_div_iff₀ (sub_pos.mpr hscale')).mp (hyR.trans_lt hR)
  change -(1 / 8 : ℝ) < (1 - ‖y‖) / (α * L * (1 + ‖y‖))
  apply (lt_div_iff₀ (mul_pos hscale (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg y)))).mpr
  nlinarith only [hrad]

namespace GraphJoinCutoffGeometry

variable {R : ℝ} (g : GraphJoinCutoffGeometry R)

/-- The physical unit ball is contained in the innermost graph ball. -/
theorem closed_unit_ball_subset : closedBall (0 : Space) 1 ⊆ ball 0 g.r₀ :=
  closedBall_subset_ball g.one_lt_r₀

/-- The join cutoff is identically one near the closed intermediate ball. -/
theorem outer_eq_one_nhds {x : Space} (hx : x ∈ closedBall (0 : Space) g.r₁) :
    (g.ψ : Space → ℂ) =ᶠ[𝓝 x] fun _ => 1 :=
  mem_of_superset (isOpen_interior.mem_nhds (g.outer_plateau hx)) interior_subset

/-- The nonlinear cutoff's support lies inside the join plateau and the
larger graph ball. -/
theorem source_support_subset :
    tsupport g.χ₀ ⊆ ball (0 : Space) R ∩ interior {x | g.ψ x = 1} :=
  g.source_support.trans fun _ hx =>
    ⟨ball_subset_ball g.r₁_lt_R.le hx, g.outer_plateau (ball_subset_closedBall hx)⟩

/-- The intermediate ball lies inside the outer cutoff's support, so the
input cutoff is also one near that ball. -/
theorem closedBall_subset_input_plateau :
    closedBall (0 : Space) g.r₁ ⊆ interior {x | g.χ₁ x = 1} := by
  intro x hx
  have hm : x ∈ tsupport (g.ψ : Space → ℂ) :=
    subset_closure (show g.ψ x ≠ 0 from (interior_subset (g.outer_plateau hx) : g.ψ x = 1)
      ▸ one_ne_zero)
  exact (g.input_plateau x hm) (by
    rw [mem_closedBall, dist_self]
    exact mul_nonneg (by norm_num) g.r_pos.le)

/-- Source extensions use the nonlinear support and hence lie inside
the region where the outer cutoff is one. -/
theorem sourceExtend_tsupport_subset (t₀ a : ℝ) (u : ST → ℝ) :
    tsupport (graphSourceExtend t₀ g.χ₀ u a) ⊆
      ball (0 : Space) g.r₁ ∩ interior {x | g.ψ x = 1} :=
  (tsupport_graphSourceExtend_subset t₀ g.χ₀ u a).trans fun _ hx =>
    ⟨g.source_support hx, (g.source_support_subset hx).2⟩

/-- Multiplying a localized nonlinear source by the outer cutoff is exact. -/
theorem outer_mul_sourceExtend (t₀ a : ℝ) (u : ST → ℝ) (x : Space) :
    g.ψ x * (graphSourceExtend t₀ g.χ₀ u a x : ℂ) =
      (graphSourceExtend t₀ g.χ₀ u a x : ℂ) := by
  by_cases hx : x ∈ tsupport (graphSourceExtend t₀ g.χ₀ u a)
  · rw [show g.ψ x = 1 from interior_subset (g.sourceExtend_tsupport_subset t₀ a u hx).2,
      one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero]

/-- The nonlinear cutoff leaves the source unchanged on the
closed innermost ball at times in the original tail. -/
theorem sourceExtend_on_innerBall {t₀ a : ℝ} (ha : t₀ < a)
    (u : ST → ℝ) {x : Space} (hx : x ∈ closedBall (0 : Space) g.r₀) :
    graphSourceExtend t₀ g.χ₀ u a x = u (a, x) := by
  have hχ : g.χ₀ x = 1 := interior_subset (g.source_plateau hx)
  simp only [graphSourceExtend, ite_eq_left ha, hχ, one_mul]

/-- A test supported in the intermediate cylinder is unchanged by the
outer cutoff, with its support in the original graph cylinder. -/
theorem outer_mul_eq_self_of_tsupport_subset {b : ℝ} {φ : ST → ℂ}
    (hφ : tsupport φ ⊆ Ioi b ×ˢ ball (0 : Space) g.r₁) :
    (fun z : ST => g.ψ z.2 * φ z) = φ ∧
      tsupport φ ⊆ Ioi b ×ˢ ball (0 : Space) R := by
  refine ⟨funext fun z => ?_, hφ.trans (prod_mono_right (ball_subset_ball g.r₁_lt_R.le))⟩
  by_cases hz : z ∈ tsupport φ
  · rw [show g.ψ z.2 = 1 from interior_subset (g.outer_plateau (ball_subset_closedBall
      (hφ hz).2)), one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- There is room between the inner and intermediate radii for the closed
plateau of the bump used by the source scheduler. -/
theorem r₀_lt_mean_radius : g.r₀ < (g.r₀ + g.r₁) / 2 := by
  linarith only [g.r₀_lt_r₁]

/-- The plateau radius of the scheduled bump is inside the intermediate ball. -/
theorem mean_radius_lt_r₁ : (g.r₀ + g.r₁) / 2 < g.r₁ := by
  linarith only [g.r₀_lt_r₁]

/-- Fix the scheduler's nonlinear bump while keeping the radii, the outer
cutoff, the input cutoff, and the kernel of the original geometry. -/
@[expose] noncomputable def withScheduledSource : GraphJoinCutoffGeometry R := by
  have hm : 0 < (g.r₀ + g.r₁) / 2 :=
    (zero_lt_one.trans g.one_lt_r₀).trans g.r₀_lt_mean_radius
  let χ := graphSourceCutoff hm g.mean_radius_lt_r₁
  have hχ := graph_source_cutoff_spec hm g.mean_radius_lt_r₁
  refine { g with
    χ₀ := χ
    source_smooth := hχ.1
    source_compact := hχ.2.1
    source_support := hχ.2.2.1
    source_plateau := ?_ }
  exact (closedBall_subset_ball g.r₀_lt_mean_radius).trans
    (interior_maximal (fun x hx => hχ.2.2.2.2 x (ball_subset_closedBall hx)) isOpen_ball)

/-- Fourier inversion on the inner ball recovers the original physical
fields when the nonlinear cutoff is the one supplied by the geometry. -/
theorem fourierInv_source_on_innerBall {p : ℕ} (hp : 1 < p)
    {h δ t₀ : ℝ} (hh : 0 < h) (graph : RegularGraphTrial h δ t₀)
    (hR : R ≤ graph.r) {a : ℝ} (ha : t₀ < a)
    {x : Space} (hx : x ∈ closedBall (0 : Space) g.r₀) :
    let residual := graphCorrectionTrialSource p graph.ψ h δ graph.V
    let coeff := graphPhysicalBinomial p graph.ψ graph.V
    let recover := fun u : ST → ℝ =>
      (𝓕⁻ (fun ξ => graphSourceFourier (graphSourceExtend t₀ g.χ₀ u) (a, ξ)) x).re
    recover residual = residual (a, x) ∧ ∀ l, recover (coeff l) = coeff l (a, x) := by
  have hsub : Ioi t₀ ×ˢ ball (0 : Space) R ⊆ Ioi t₀ ×ˢ ball 0 graph.r :=
    prod_mono_right (ball_subset_ball hR)
  obtain ⟨hres, hcoeff⟩ := contDiffOn_graph_source_fields (isOpen_Ioi.prod isOpen_ball)
    hp (graph.phase_smooth.mono hsub) (graph.trial_smooth.mono hsub) hh graph.gap_pos
    (fun z hz => graph.spacelike_gap z (hsub hz)) (fun z hz => graph.slope_pos (hsub hz))
  have hinv {u : ST → ℝ} (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) :=
    fourierInv_graphSourceExtend_re g.source_smooth g.source_compact
      (fun _ hx => (g.source_support_subset hx).1) hu ha (interior_subset (g.source_plateau hx))
  exact ⟨hinv hres, fun l => hinv (hcoeff l)⟩

end GraphJoinCutoffGeometry

namespace RegularGraphSourceData

/-- Restrict the spatial inversion identities, keeping the same global
extensions, Fourier representatives, and all their estimates. -/
@[expose] def restrictBall
    {p : ℕ} {h δ C t₀ r : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    {graph : RegularGraphTrial h δ t₀}
    (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph)
    (hr : 1 < r) (hle : r ≤ graph.r) :
    RegularGraphSourceData p h δ C t₀ levels K Δ (graph.restrictBall hr hle) :=
  { src with
    residual_on_ball := src.residual_on_ball.mono fun _ ha _ hx =>
      ha _ (ball_subset_ball hle hx)
    coeff_on_ball := fun l hl => (src.coeff_on_ball l hl).mono fun _ ha _ hx =>
      ha _ (ball_subset_ball hle hx) }

end RegularGraphSourceData

namespace RegularGraphJoin

/-- Restrict the spatial test domain of the linear graph equation while
keeping the selected field, corrected forcing, and backward estimates. -/
@[expose] def restrictBall
    {p : ℕ} {h δ C t₀ r γ b : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ}
    {Δ : ℕ → ℝ → ℝ} {A stages : ℕ → ℝ} {graph : RegularGraphTrial h δ t₀}
    {sel : GraphRegularSelection h δ C t₀ levels K Δ}
    {F : Lp ℂ 2 (sourceTailMeasure b)}
    {cutoff : TerminalGraphCutoff (sourceScheduleScale h δ) b} {v : ℝ → Space → ℂ}
    (join : RegularGraphJoin p h δ C t₀ levels K Δ graph sel γ A stages b F cutoff v)
    (hr : 1 < r) (hle : r ≤ graph.r) :
    RegularGraphJoin p h δ C t₀ levels K Δ (graph.restrictBall hr hle)
      sel γ A stages b F cutoff v :=
  { join with
    weak_graph_equation := fun φ hφ hc hs =>
      join.weak_graph_equation φ hφ hc (hs.trans (prod_mono_right (ball_subset_ball hle))) }

end RegularGraphJoin

/-- Schedule the original physical residual and binomial coefficients on
the inner graph. The given estimates are on the larger trial ball.
The scheduler uses the nonlinear bump of `g.withScheduledSource`, supported
in the intermediate ball where the outer cutoff is one. Restriction to the
innermost ball carries all Fourier data and bounds to the same late tails. -/
theorem exists_scheduled_regular_graph_source_data_on_innerBall
    {p : ℕ} {h δ C t₀ K₁ B : ℝ} {centers : ℕ → ℝ}
    (hcenters : Tendsto centers atTop atTop)
    (hp : 1 < p) (hh : 0 < h) (hδ : 0 < δ) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (graph : RegularGraphTrial h δ t₀) (g : GraphJoinCutoffGeometry graph.r)
    {L J : ℕ → ℝ} {U : ℕ → ℕ → ℝ}
    (hB : 0 ≤ B) (hL : ∀ j ≤ 2, 0 ≤ L j)
    (hJ : ∀ j, 0 ≤ J j) (hU : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ U l j) :
    let H := sourceScheduleScale h δ
    let χ := g.withScheduledSource.χ₀
    let R₀ := graphCorrectionTrialSource p graph.ψ h δ graph.V
    let C₀ := graphPhysicalBinomial p graph.ψ graph.V
    let residual := graphSourceExtend t₀ χ R₀
    let coeff := fun l ↦ graphSourceExtend t₀ χ (C₀ l)
    (∀ a > t₀, ∀ x ∈ ball (0 : Space) graph.r, ‖R₀ (a, x)‖ ≤ B * H a ^ (199 : ℕ)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ a > t₀, ∀ j ≤ 2, ∀ x ∈ ball (0 : Space) graph.r,
      ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ L j) →
    (∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) graph.r,
      ‖iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x‖ ≤ J j * H a ^ (-2 - (j : ℝ) / 2)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) graph.r,
      ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ U l j * H a ^ (-2 - (j : ℝ) / 2)) →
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
                ((graph.restrictBall g.one_lt_r₀
                  ((g.r₀_lt_r₁.trans g.r₁_lt_R).le)).restrictTail (hstart.trans hs)),
              src.residual = residual ∧ src.coeff = coeff ∧
              src.R = graphSourceFourier residual ∧
              src.c = (fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)) ∧
              src.CR = CR ∧ src.Cc = Cc := by
  intro H χ R₀ C₀ residual coeff hsmall hlow hresJet hcoeffJet
  let middle := graph.restrictBall (g.one_lt_r₀.trans g.r₀_lt_mean_radius)
    ((g.mean_radius_lt_r₁.trans g.r₁_lt_R).le)
  have hsub : ball (0 : Space) g.r₁ ⊆ ball 0 graph.r := ball_subset_ball g.r₁_lt_R.le
  have hcyl : Ioi t₀ ×ˢ ball (0 : Space) g.r₁ ⊆ Ioi t₀ ×ˢ ball 0 graph.r :=
    prod_mono_right hsub
  obtain ⟨σ, CR, Cc, ε, hσ, hε, hK, hKlim, hK₀, hK₁', hsep, hschedule⟩ :=
    exists_scheduled_regular_graph_source_data_of_uncut_jets
      hcenters hp hh hδ hC hK₁ middle g.mean_radius_lt_r₁
      (graph.phase_smooth.mono hcyl) (graph.trial_smooth.mono hcyl)
      (fun z hz => graph.spacelike_gap z (hcyl hz)) (fun z hz => graph.slope_pos (hcyl hz))
      hB hL hJ hU
      (fun a ha x hx => hsmall a ha x (hsub hx))
      (fun l hl a ha j hj x hx => hlow l hl a ha j hj x (hsub hx))
      (fun j a ha x hx => hresJet j a ha x (hsub hx))
      (fun l hl j a ha x hx => hcoeffJet l hl j a ha x (hsub hx))
  refine ⟨σ, CR, Cc, ε, hσ, hε, hK, hKlim, hK₀, hK₁', hsep, ?_⟩
  intro D E hShift b τ M εExtra γ c a₀ hE hD hShiftPos hτ hExtra hlog
  obtain ⟨aₛ, t, A, hTail, hstart, h₀, ht, hA, hAm, hAlim, hstage, hb, hfreq, hcontrol,
    hreconstruction, hdecay, hmeas, hweights, hsource⟩ :=
    hschedule D E hShift b τ M εExtra γ c a₀ hE hD hShiftPos hτ hExtra hlog
  refine ⟨aₛ, t, A, hTail, hstart, h₀, ht, hA, hAm, hAlim, hstage, hb, hfreq, hcontrol,
    hreconstruction, hdecay, hmeas, hweights, ?_⟩
  intro s hs
  obtain ⟨src, hr, hc, hR, hC', hCR, hCc⟩ := hsource s hs
  exact ⟨src.restrictBall g.one_lt_r₀ g.r₀_lt_mean_radius.le, hr, hc, hR, hC', hCR, hCc⟩

end NLW
