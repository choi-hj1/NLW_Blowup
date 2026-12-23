module

public import NLW.Acoustic.GraphTrialJoinInputs
public import NLW.Acoustic.GraphCoefficientTimeExtension
public import NLW.Scalar.AdjointCoercivity

import NLW.Acoustic.GraphAdjointSlabEnergy
import NLW.Scalar.AdjointCarrierCycles
import NLW.Scalar.AdjointVariableCoercivity
import Mathlib.Tactic.Linarith

/-! # Rebasing the actual graph-join adjoint

The reflected graph and profile coefficients are kept fixed when the time
origin moves. The rapid potential follows the rebased scale, and the full
remainder is retained in the exact adjoint identity.
-/

public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Angles" => ℝ × ℝ
local notation "Clock" => (Angles × ℝ × ℝ) × ST
local notation "chart" => graphTrialProductChart.symm
local notation "H" => acousticScale

/-- The basic shift exceeds the large-shift threshold in the large-power range.
Here the smallness requirement on the power parameter is `2 / (p - 1) ≤ 1/4`. -/
theorem three_quarters_lt_graph_join_basic_shift {p : ℕ} (hp : 9 ≤ p)
    {δ : ℝ} (hδ : 0 < δ) : 3 / 4 < graphTrialDensityRate p δ + 100 * δ := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (p : ℝ) - 1 := by linarith only [hp']
  have ha : 2 / ((p : ℝ) - 1) ≤ 1 / 4 :=
    (div_le_iff₀ hd).2 (by linarith only [hp'])
  unfold graphTrialDensityRate
  nlinarith only [ha, hδ, mul_nonneg (sub_nonneg.mpr ha) hδ.le]

/-- The clock at the new origin has its translated slow angle and scale. At
elapsed time `a`, the fast angle is the inverse of the current scaled rate. -/
theorem graph_trial_clock_adjoint_rebase (rate : Angles) (h : ℝ) {δ : ℝ}
    (hδ : δ ≠ 0) (s : ℝ) (z : ST) :
    graphTrialClock rate h δ (adjointTimeRebase s z) =
      ((s • rate + z.1 • rate, H (H h δ s) δ z.1,
        1 / (δ * H (H h δ s) δ z.1)), adjointTimeRebase s z) := by
  have hH : H h δ (z.1 + s) = H (H h δ s) δ z.1 :=
    carrierScale_adjointTimeRebase h δ s z.1
  simp only [graphTrialClock, adjointTimeRebase_apply, acoustic_fast_phase_eq_inv_scale hδ,
    hH, add_smul]
  rw [add_comm (z.1 • rate) (s • rate)]

/-- The graph jets at every rebased point come from the same anchored graph,
using the translated slow angle and the current value of the rebased scale. -/
theorem graph_trial_anchored_graph_adjoint_rebase (rate : Angles) (h : ℝ) {δ : ℝ}
    (hδ : δ ≠ 0) (s : ℝ) (z : ST) (Ψ : (Angles × ℝ) × ST → ℝ) :
    graphTrialAnchoredGraph rate δ Ψ
        ((s • rate + z.1 • rate, H (H h δ s) δ z.1,
          1 / (δ * H (H h δ s) δ z.1)), adjointTimeRebase s z) =
      (fun q : ST ↦ Ψ ((q.1 • rate, H h δ q.1), q)) := by
  rw [← graph_trial_clock_adjoint_rebase rate h hδ s z, graphTrialAnchoredGraph_at_clock]

/-- Evaluating the extended coefficients after the plateau gives the physical
drift and spatial matrix of the anchored trial at the rebased clock. -/
theorem RegularGraphTrial.join_metric_at_rebased_anchor {h δ t₀ r η : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (hδ : δ ≠ 0) (rate : Angles) (s : ℝ) (x : ST)
    (Ψ : (Angles × ℝ) × ST → ℝ)
    (hψ : graph.ψ = fun z : ST ↦ Ψ ((z.1 • rate, H h δ z.1), z))
    (hx : adjointTimeRebase s x ∈ Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r) :
    let z := adjointTimeRebase s x
    let H' := H (H h δ s) δ x.1
    let g := graphTrialAnchoredGraph rate δ Ψ
      ((s • rate + x.1 • rate, H', 1 / (δ * H')), z)
    (∀ i, graphGlobalDrift t₀ η hr hrR graph.ψ z i = graphTrialDrift g i z) ∧
    (∀ i j, graphGlobalMatrix t₀ η hr hrR graph.ψ i j z =
      graphTrialSpatialMatrix g i j z) := by
  intro z H' g
  have hg : g = graph.ψ :=
    (graph_trial_anchored_graph_adjoint_rebase rate h hδ s x Ψ).trans hψ.symm
  rw [hg]
  obtain ⟨hB, hb, _⟩ := graph_global_coefficients_eqOn_inner hη hr hrR 0 graph.ψ graph.V
    (H h δ) graph.P
  exact ⟨fun i ↦ hB i hx, fun i j ↦ hb i j hx⟩

/-- Translation of the actual graph and wave in the common ball construction.
Both ball charts forget the absolute time argument, so only the two starting
angles and the starting scale enter the rebased clock. -/
theorem RegularGraphTrial.ball_profiles_adjoint_rebase {G W : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]
    {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀) (hδ : δ ≠ 0)
    (rate : Angles) (eG : G ≃L[ℝ] Angles × Space) (eW : W ≃L[ℝ] (Angles × ℝ) × Space)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    (hψ : graph.ψ = fun z : ST ↦ graphTrialIndependentSmoothedGraph
      (graphTrialBallGraphChart eG) base corr ((z.1 • rate, H h δ z.1), z))
    (hV : graph.V = graphTrialSmoothedProfile (graphTrialBallWaveChart eW) P wave ∘
      graphTrialClock rate h δ) (s : ℝ) :
    let h' := H h δ s
    let η := s • rate
    (graph.ψ ∘ adjointTimeRebase s = fun z : ST ↦ graphTrialIndependentSmoothedGraph
      (graphTrialBallGraphChart eG) base corr ((η + z.1 • rate, H h' δ z.1), z)) ∧
    (graph.V ∘ adjointTimeRebase s = fun z : ST ↦
      graphTrialSmoothedProfile (graphTrialBallWaveChart eW) P wave
        ((η + z.1 • rate, H h' δ z.1, 1 / (δ * H h' δ z.1)), z)) := by
  dsimp only
  constructor
  · funext z
    have hc := congrArg (fun q : Clock ↦ (q.1.1, q.1.2.1, q.2.2))
      (graph_trial_clock_adjoint_rebase rate h hδ s z)
    change ((z.1 + s) • rate, H h δ (z.1 + s), z.2) =
      (s • rate + z.1 • rate, H (H h δ s) δ z.1, z.2) at hc
    rw [hψ]
    exact congrArg (fun q : Angles × ℝ × Space ↦
        trialSmoothedGraph base corr q.2.1 (eG.symm (q.1, q.2.2))) hc
  · funext z
    rw [hV, Function.comp_apply, Function.comp_apply, graph_trial_clock_adjoint_rebase rate h hδ]
    rfl

/-- The actual extended remainder, including the waveform correction, expressed
in the scalar Lebesgue chart. -/
@[expose] def RegularGraphTrial.joinAdjointRemainder {h δ t₀ r : ℝ}
    (graph : RegularGraphTrial h δ t₀) (η : ℝ) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) : CT → ℝ :=
  graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V (H h δ)
    (fun a ↦ graph.P (1 / (δ * H h δ a))) ∘ chart

/-- On the retracted coefficient plateau the full remainder consists of the
geometric zeroth jet and the waveform correction. The latter uses the actual
fast phase at the rebased scale. -/
theorem RegularGraphTrial.joinAdjointRemainder_adjoint_rebase {h δ t₀ r η : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (s : ℝ) (x : CT)
    (hx : chart (adjointTimeRebase s x) ∈ Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r) :
    let z := chart (adjointTimeRebase s x)
    let H' := H (H h δ s) δ x.1
    let P := graph.P (1 / (δ * H'))
    graph.joinAdjointRemainder η hr hrR p (adjointTimeRebase s x) =
      graphWaveJetZero graph.ψ (graphTrialFullWeight graph.ψ) z /
        graphCorrectionDenominator graph.ψ (graphTrialFullWeight graph.ψ) z -
      graphTrialTransport graph.ψ (graphTrialTransport graph.ψ (fun _ ↦ 1)) z +
      (p : ℝ) * (((graph.V z - P) / H' ^ 2) *
        ∑ j ∈ Finset.range (p - 1), graph.V z ^ j * P ^ (p - 1 - 1 - j)) := by
  intro z H' P
  let lead := fun a ↦ graph.P (1 / (δ * H h δ a))
  have he := (graph_global_coefficients_eqOn_inner hη hr hrR p graph.ψ graph.V
    (H h δ) lead).2.2 hx
  change graph.joinAdjointRemainder η hr hrR p (adjointTimeRebase s x) =
    graphTrialPotential p graph.ψ graph.V (H h δ) lead z at he
  have hs : H h δ z.1 = H' := carrierScale_adjointTimeRebase h δ s x.1
  rw [he, graph_trial_potential_eq]
  simp only [lead, hs, P]

/-- The shifted adjoint of the actual graph with its fixed coefficient extension.
The oscillator potential remains spatially constant. -/
@[expose] def RegularGraphTrial.joinAdjoint {h δ t₀ r : ℝ}
    (graph : RegularGraphTrial h δ t₀) (η : ℝ) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (c : ℝ) (w : CT → ℂ) : CT → ℂ :=
  scalarShiftedOperator
    (fun i x ↦ graphGlobalDrift t₀ η hr hrR graph.ψ (chart x) i)
    (fun i j ↦ graphGlobalMatrix t₀ η hr hrR graph.ψ i j ∘ chart)
    (fun x ↦ (p : ℝ) * graph.P (1 / (δ * H h δ x.1)) ^ (p - 1) / H h δ x.1 ^ 2 +
      graph.joinAdjointRemainder η hr hrR p x) c w

/-- Exact translation of the full adjoint residual on a test supported after
the fixed time plateau and inside the spatial coefficient plateau. All graph
coefficients on the right are taken from the same original physical jets at
the translated point. -/
theorem RegularGraphTrial.joinAdjoint_adjoint_rebase {h δ t₀ r η : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (c s : ℝ) (w : CT → ℂ)
    (hw : tsupport w ⊆ chart ⁻¹' (Ioi (t₀ + 2 * η) ×ˢ ball (0 : Space) r)) :
    let e := adjointTimeRebase (X := Fin 3 → ℝ) s
    let h' := H h δ s
    let P := fun a ↦ graph.P (1 / (δ * H h δ a))
    scalarShiftedOperator
      (fun i ↦ graphTrialDrift graph.ψ i ∘ chart ∘ e)
      (fun i j ↦ graphTrialSpatialMatrix graph.ψ i j ∘ chart ∘ e)
      (fun x ↦ (p : ℝ) * graph.P (1 / (δ * H h' δ x.1)) ^ (p - 1) / H h' δ x.1 ^ 2 +
        graphTrialPotential p graph.ψ graph.V (H h δ) P (chart (e x)))
      c (w ∘ e) = graph.joinAdjoint η hr hrR p c w ∘ e := by
  intro e h' P
  obtain ⟨hB, hb, hW⟩ :=
    graph_global_coefficients_eqOn_inner hη hr hrR p graph.ψ graph.V (H h δ) P
  have heq := (scalar_adjoint_images_eq_of_eqOn_tsupport
    ((isOpen_Ioi.prod isOpen_ball).preimage graphTrialProductChart.symm.continuous) hw c
    (fun i x hx ↦ hB i hx) (fun i j x hx ↦ hb i j hx)
    (fun x hx ↦ congrArg ((p : ℝ) * P x.1 ^ (p - 1) / H h δ x.1 ^ 2 + ·) (hW hx))).2
  change graph.joinAdjoint η hr hrR p c w = _ at heq
  rw [heq, ← scalarShiftedOperator_adjointTimeRebase]
  congr 1
  funext x
  have hscale : H h δ (x.1 + s) = H h' δ x.1 :=
    carrierScale_adjointTimeRebase h δ s x.1
  simp only [Function.comp_apply, e, adjointTimeRebase_apply, P, hscale]


/-- The large-shift comparison operator keeps the actual graph drift, metric,
and rapid oscillator potential. -/
@[expose] def RegularGraphTrial.joinAdjointOscillator {h δ t₀ r : ℝ}
    (graph : RegularGraphTrial h δ t₀) (η : ℝ) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (c : ℝ) (w : CT → ℂ) : CT → ℂ :=
  scalarShiftedOperator
    (fun i x ↦ graphGlobalDrift t₀ η hr hrR graph.ψ (chart x) i)
    (fun i j ↦ graphGlobalMatrix t₀ η hr hrR graph.ψ i j ∘ chart)
    (fun x ↦ (p : ℝ) * graph.P (1 / (δ * H h δ x.1)) ^ (p - 1) / H h δ x.1 ^ 2) c w

/-- The residual difference is exactly multiplication by the full remainder. -/
theorem RegularGraphTrial.joinAdjoint_sub_oscillator {h δ t₀ r : ℝ}
    (graph : RegularGraphTrial h δ t₀) (η : ℝ) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (c : ℝ) (w : CT → ℂ) :
    graph.joinAdjoint η hr hrR p c w - graph.joinAdjointOscillator η hr hrR p c w =
      graph.joinAdjointRemainder η hr hrR p • w := by
  funext x
  simp only [RegularGraphTrial.joinAdjoint, RegularGraphTrial.joinAdjointOscillator,
    scalarShiftedOperator, Pi.sub_apply, Pi.add_apply, Pi.smul_apply', add_smul,
    ← add_assoc, add_sub_cancel_left]

private theorem contDiff_joinAdjointRemainder {h δ t₀ r η : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (hh : 0 < h) (hδ : 0 < δ) (hP : ContDiff ℝ ∞ graph.P) :
    ContDiff ℝ ∞ (graph.joinAdjointRemainder η hr hrR p) := by
  have hH : ContDiff ℝ ∞ (H h δ) := by
    unfold acousticScale
    fun_prop
  have hne (a : ℝ) : H h δ a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hp := hP.comp ((contDiff_const (c := (1 : ℝ))).div (contDiff_const.mul hH)
    (fun a ↦ mul_ne_zero hδ.ne' (hne a)))
  exact (contDiff_graph_global_potential hη hr hrR p graph.phase_smooth graph.trial_smooth
    hH.contDiffOn hp.contDiffOn (fun a _ ↦ hne a) (fun z hz ↦ graph.slope_pos hz)
    (fun z hz ↦ (pow_pos graph.gap_pos 2).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le
        (graph.spacelike_gap z hz)))).comp graphTrialProductChart.symm.contDiff

/-- A zeroth-order bound from the graph's spatial jet estimate controls the
difference of the large-shift residuals, uniformly in the shift and the time
support. The same estimate applies after any change of time origin. -/
theorem RegularGraphTrial.joinAdjoint_rebase_sub_oscillator_l2_le {h δ t₀ r η : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (hh : 0 < h) (hδ : 0 < δ) (hP : ContDiff ℝ ∞ graph.P)
    {N : WithTop ℕ} (hj : GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) N
      (graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V (H h δ)
        (fun a ↦ graph.P (1 / (δ * H h δ a))))) :
    ∃ K ≥ (0 : ℝ), ∀ (c s : ℝ) (w : CT → ℂ),
      Continuous w → HasCompactSupport w → (∀ x ∈ tsupport w, t₀ + 2 * η < x.1) →
      MemLp ((graph.joinAdjoint η hr hrR p c w -
        graph.joinAdjointOscillator η hr hrR p c w) ∘ adjointTimeRebase s) 2 volume ∧
      scalarL2Norm ((graph.joinAdjoint η hr hrR p c w -
        graph.joinAdjointOscillator η hr hrR p c w) ∘ adjointTimeRebase s) ≤
        K * scalarL2Norm w := by
  obtain ⟨C, hC, hb⟩ := hj.bounds
  refine ⟨C 0, hC 0, fun c s w hw hwc hs ↦ ?_⟩
  rw [graph.joinAdjoint_sub_oscillator]
  let W := graph.joinAdjointRemainder η hr hrR p
  have hm : Continuous (W • w) :=
    (contDiff_joinAdjointRemainder graph hη hr hrR p hh hδ hP).continuous.smul hw
  have hmLp : MemLp (W • w) 2 volume :=
    hm.memLp_of_hasCompactSupport hwc.smul_left
  have hwLp : MemLp w 2 volume := hw.memLp_of_hasCompactSupport hwc
  have hm' : MemLp ((W • w) ∘ adjointTimeRebase s) 2 volume := by
    rw [Measure.volume_eq_prod]
    apply (memLp_adjointTimeRebase_iff volume s 2 _).2
    rwa [← Measure.volume_eq_prod]
  refine ⟨hm', ?_⟩
  rw [scalarL2Norm_eq_lpNorm hm'.aestronglyMeasurable,
    scalarL2Norm_eq_lpNorm hwLp.aestronglyMeasurable, Measure.volume_eq_prod]
  rw [lpNorm_adjointTimeRebase, ← Measure.volume_eq_prod]
  have hcompare (x : CT) : ‖(W • w) x‖ ≤ C 0 * ‖w x‖ := by
    by_cases hx : w x = 0
    · simp [hx]
    have hx' := hs x (subset_tsupport w hx)
    have hw' : ‖W x‖ ≤ C 0 := by
      have hfst : (chart x).1 = x.1 := rfl
      have hz := hb 0 (by simp) (chart x).1 (hfst.symm ▸ hx') (chart x).2
      simpa only [RegularGraphTrial.joinAdjointRemainder, W, Function.comp_apply,
        norm_iteratedFDeriv_zero, pow_zero, mul_one, Prod.mk.eta] using hz
    rw [Pi.smul_apply', norm_smul]
    exact mul_le_mul_of_nonneg_right hw' (norm_nonneg _)
  have hp := lpNorm_mono_real (hwLp.norm.const_smul (C 0)) hcompare
  simpa only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (hC 0), lpNorm_norm hwLp.aestronglyMeasurable]
    using hp


/-- The sharp low cutoff on the rebased graph is the physical angular-frequency
cutoff. Its radius in oscillator units is still two, with the boundary included. -/
theorem graph_join_low_cutoff_adjoint_rebase (h δ s : ℝ) (w : CT → ℂ)
    (z : ST) :
    (if H (H h δ s) δ z.1 * japaneseBracket ((2 * Real.pi) • z.2) ≤ 2 then
      (H (H h δ s) δ z.1)⁻¹ else 0) • scalarSpatialFourier (w ∘ adjointTimeRebase s) z =
    (if H h δ (z.1 + s) * scalarBracketFrequency z.2 ≤ 2 then
      (H h δ (z.1 + s))⁻¹ else 0) • scalarSpatialFourier w (z.1 + s, z.2) := by
  have hH : H h δ (z.1 + s) = H (H h δ s) δ z.1 :=
    carrierScale_adjointTimeRebase h δ s z.1
  have hb := japaneseBracket_adjointAngularFrequency z.2
  rw [adjointAngularFrequency_apply] at hb
  change (if _ then _ else _) • adjointSpatialFourier (w ∘ adjointTimeRebase s) z = _
  rw [hb, hH, adjointSpatialFourier_adjointTimeRebase]
  rfl


/-- The physical norm is controlled by the inverse-scale norm times a scale
bound on the support. In particular, normalized large-shift tests have
vanishing physical norm as their largest support scale tends to zero. -/
theorem graph_join_test_l2_le_scale_mul_inverse {h δ q : ℝ} (hh : 0 < h) (hq : 0 ≤ q)
    {w : CT → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (hsmall : ∀ x ∈ tsupport w, H h δ x.1 ≤ q) :
    scalarL2Norm w ≤ q * adjointInverseScaleNorm (H h δ) w := by
  let v : CT → ℂ := fun x ↦ (H h δ x.1)⁻¹ • w x
  have hpos (a : ℝ) : 0 < H h δ a := mul_pos hh (Real.exp_pos _)
  have hscale : Continuous (fun x : CT ↦ H h δ x.1) := by
    unfold acousticScale
    fun_prop
  have hv : Continuous v := (hscale.inv₀ (fun x ↦ (hpos x.1).ne')).smul hw
  have hvLp : MemLp v 2 volume := hv.memLp_of_hasCompactSupport
    (hwc.smul_left (f := fun x : CT ↦ (H h δ x.1)⁻¹))
  have hp (x : CT) : ‖w x‖ ≤ q * ‖v x‖ := by
    by_cases hx : w x = 0
    · simp [hx, v]
    have hsmallx := hsmall x (subset_tsupport w hx)
    have hz : 1 ≤ q * (H h δ x.1)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hpos x.1), one_mul]
      exact hsmallx
    simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos x.1).le), ← mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hz (norm_nonneg (w x))
  change scalarL2Norm w ≤ q * scalarL2Norm v
  rw [scalarL2Norm_eq_lpNorm hw.aestronglyMeasurable,
    scalarL2Norm_eq_lpNorm hv.aestronglyMeasurable]
  have hb := lpNorm_mono_real (hvLp.norm.const_smul q) hp
  simpa only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hq,
    lpNorm_norm hv.aestronglyMeasurable] using hb

private theorem joinAdjoint_memLp {h δ t₀ r η : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (hh : 0 < h) (hδ : 0 < δ) (hP : ContDiff ℝ ∞ graph.P)
    (c : ℝ) {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    MemLp (graph.joinAdjoint η hr hrR p c w) 2 volume := by
  let e := graphTrialProductChart.symm
  have hrad (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :
      0 < physicalGraphRadicand graph.ψ z :=
    (pow_pos graph.gap_pos 2).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  obtain ⟨hB, hb⟩ :=
    contDiff_graph_global_metric hη hr hrR graph.phase_smooth (fun _ hz ↦ graph.slope_pos hz) hrad
  have hB' (i : Fin 3) : ContDiff ℝ ∞ (fun x : CT ↦ graphGlobalDrift t₀ η hr hrR graph.ψ (e x) i) :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (hB.comp e.contDiff))
  have hH : Continuous (H h δ) := by
    unfold acousticScale
    fun_prop
  have hne (t : ℝ) : H h δ t ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hfast : Continuous (fun t ↦ 1 / (δ * H h δ t)) :=
    continuous_const.div (continuous_const.mul hH) (fun t ↦ mul_ne_zero hδ.ne' (hne t))
  have hrapid : Continuous (fun x : CT ↦ (p : ℝ) *
      graph.P (1 / (δ * H h δ x.1)) ^ (p - 1) / H h δ x.1 ^ 2) :=
    (continuous_const.mul ((hP.continuous.comp (hfast.comp continuous_fst)).pow _)).div
      ((hH.comp continuous_fst).pow _) (fun x ↦ pow_ne_zero _ (hne x.1))
  have hV := hrapid.add (contDiff_joinAdjointRemainder graph hη hr hrR p hh hδ hP).continuous
  simpa only [RegularGraphTrial.joinAdjoint, scalarTimeShiftedOperator_const, Pi.add_def, e] using
    memLp_scalarTimeShiftedOperator hB' (fun i j ↦ (hb i j).comp e.contDiff) hV
      (contDiff_const (c := c)) hw hwc

/-- For the actual graph the large-shift oscillator-only residual is bounded
by the full residual plus the support scale times the inverse-scale norm.
The constant is independent of the shift and of the compact test. -/
theorem RegularGraphTrial.joinAdjoint_oscillator_l2_le {h δ t₀ r η : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (hh : 0 < h) (hδ : 0 < δ) (hP : ContDiff ℝ ∞ graph.P)
    {N : WithTop ℕ} (hj : GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) N
      (graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V (H h δ)
        (fun a ↦ graph.P (1 / (δ * H h δ a))))) :
    ∃ K ≥ (0 : ℝ), ∀ (c s q : ℝ) (w : CT → ℂ),
      ContDiff ℝ ∞ w → HasCompactSupport w → 0 ≤ q →
      (∀ x ∈ tsupport w, t₀ + 2 * η < x.1 ∧ H h δ x.1 ≤ q) →
      scalarL2Norm (graph.joinAdjointOscillator η hr hrR p c w ∘ adjointTimeRebase s) ≤
        scalarL2Norm (graph.joinAdjoint η hr hrR p c w ∘ adjointTimeRebase s) +
          K * q * adjointInverseScaleNorm (H h δ) w := by
  obtain ⟨K, hK, hdiff⟩ :=
    graph.joinAdjoint_rebase_sub_oscillator_l2_le hη hr hrR p hh hδ hP hj
  refine ⟨K, hK, fun c s q w hw hwc hq hs ↦ ?_⟩
  let F := graph.joinAdjoint η hr hrR p c w ∘ adjointTimeRebase s
  let G := graph.joinAdjointOscillator η hr hrR p c w ∘ adjointTimeRebase s
  obtain ⟨hd, hb⟩ := hdiff c s w hw.continuous hwc (fun x hx ↦ (hs x hx).1)
  change MemLp (F - G) 2 volume at hd
  change scalarL2Norm (F - G) ≤ K * scalarL2Norm w at hb
  have hf : MemLp F 2 volume := by
    have hp := joinAdjoint_memLp graph hη hr hrR p hh hδ hP c hw hwc
    rw [Measure.volume_eq_prod] at hp ⊢
    exact (memLp_adjointTimeRebase_iff volume s 2 _).2 hp
  have he : F - (F - G) = G := sub_sub_cancel _ _
  have hg : MemLp G 2 volume := he ▸ hf.sub hd
  have ht : scalarL2Norm G ≤ scalarL2Norm F + scalarL2Norm (F - G) := by
    rw [scalarL2Norm_eq_lpNorm hg.aestronglyMeasurable,
      scalarL2Norm_eq_lpNorm hf.aestronglyMeasurable,
      scalarL2Norm_eq_lpNorm hd.aestronglyMeasurable]
    simpa only [he] using lpNorm_sub_le (g := F - G) hf (by norm_num : (1 : ENNReal) ≤ 2)
  calc
    _ ≤ scalarL2Norm F + K * scalarL2Norm w := ht.trans (add_le_add le_rfl hb)
    _ ≤ _ := by
      rw [mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (graph_join_test_l2_le_scale_mul_inverse hh hq hw.continuous hwc
          (fun x hx ↦ (hs x hx).2)) hK)


/-- Along a normalized large-shift sequence, vanishing of the full residual implies
vanishing after removing the bounded remainder and rebasing. The scale bound may depend on the support of each test. -/
theorem RegularGraphTrial.tendsto_joinAdjoint_oscillator_rebase {h δ t₀ r η : ℝ}
    (graph : RegularGraphTrial h δ t₀) (hη : 0 < η) (hr : 0 < r) (hrR : r < graph.r)
    (p : ℕ) (hh : 0 < h) (hδ : 0 < δ) (hP : ContDiff ℝ ∞ graph.P)
    {N : WithTop ℕ} (hj : GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) N
      (graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V (H h δ)
        (fun a ↦ graph.P (1 / (δ * H h δ a)))))
    {c s q : ℕ → ℝ} {w : ℕ → CT → ℂ}
    (hw : ∀ j, ContDiff ℝ ∞ (w j)) (hwc : ∀ j, HasCompactSupport (w j))
    (hq : ∀ j, 0 ≤ q j) (hq₀ : Tendsto q atTop (𝓝 0))
    (hs : ∀ j, ∀ x ∈ tsupport (w j), t₀ + 2 * η < x.1 ∧ H h δ x.1 ≤ q j)
    (hn : ∀ j, adjointInverseScaleNorm (H h δ) (w j) ≤ 1)
    (hfull : Tendsto (fun j ↦ scalarL2Norm
      (graph.joinAdjoint η hr hrR p (c j) (w j) ∘ adjointTimeRebase (s j))) atTop (𝓝 0)) :
    Tendsto (fun j ↦ scalarL2Norm
      (graph.joinAdjointOscillator η hr hrR p (c j) (w j) ∘ adjointTimeRebase (s j)))
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := graph.joinAdjoint_oscillator_l2_le hη hr hrR p hh hδ hP hj
  have hlim := hfull.add (tendsto_const_nhds (x := K) |>.mul hq₀)
  rw [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j ↦ Real.sqrt_nonneg _) (fun j ↦ (hb (c j) (s j) (q j) (w j)
      (hw j) (hwc j) (hq j) (hs j)).trans ?_)
  exact add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg hK (hq j)) (hn j))


private theorem scalarL2Norm_join_rebase {X : Type*} [TopologicalSpace X]
    [MeasureSpace X] [BorelSpace X] [SFinite (volume : Measure X)]
    (s : ℝ) (f : ℝ × X → ℂ) :
    scalarL2Norm (f ∘ adjointTimeRebase s) = scalarL2Norm f := by
  unfold scalarL2Norm
  rw [Measure.volume_eq_prod]
  congr 1
  exact (measurePreserving_adjointTimeRebase volume s).integral_comp
    (adjointTimeRebase s).toMeasurableEquiv.measurableEmbedding (fun x ↦ ‖f x‖ ^ 2)

/-- The basic bracket and saturated time derivative use the physical Fourier
frequency and preserve their norms under translation of the graph clock. -/
theorem graph_join_basic_norms_rebase (h δ s : ℝ) (w : CT → ℂ) :
    let w' := w ∘ adjointTimeRebase s
    adjointBracketNorm w' = adjointBracketNorm w ∧
    adjointTruncatedTimeNorm (H (H h δ s) δ) w' = adjointTruncatedTimeNorm (H h δ) w := by
  have hf (u : CT → ℂ) :
      scalarSpatialFourier (u ∘ adjointTimeRebase s) =
        scalarSpatialFourier u ∘ adjointTimeRebase s :=
    adjointSpatialFourier_adjointTimeRebase s u
  have ht : scalarTimeDeriv (w ∘ adjointTimeRebase s) =
      scalarTimeDeriv w ∘ adjointTimeRebase s := by
    funext x
    exact congrArg (fun D : CT →L[ℝ] ℂ ↦ D (1, 0)) (fderiv_comp_adjointTimeRebase s w x)
  dsimp only [adjointBracketNorm, adjointTruncatedTimeNorm]
  rw [hf, ht, hf]
  constructor
  · exact scalarL2Norm_join_rebase s
      (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z)
  · have he :
        (fun z : ST ↦ min 1 (H (H h δ s) δ z.1 * scalarBracketFrequency z.2) •
          (scalarSpatialFourier (scalarTimeDeriv w) ∘ adjointTimeRebase s) z) =
        (fun z : ST ↦ min 1 (H h δ z.1 * scalarBracketFrequency z.2) •
          scalarSpatialFourier (scalarTimeDeriv w) z) ∘ adjointTimeRebase s := by
      funext z
      have hH : H h δ (z.1 + s) = H (H h δ s) δ z.1 :=
        carrierScale_adjointTimeRebase h δ s z.1
      simp only [Function.comp_apply, adjointTimeRebase_apply, hH]
    rw [he, scalarL2Norm_join_rebase]

end NLW
