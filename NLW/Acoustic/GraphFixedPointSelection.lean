module

public import NLW.Acoustic.GraphRegularSelection
public import NLW.Scalar.SpatialJetFamily

import NLW.Scalar.SpatialJetWeights

/-! # Spatial regularity and the terminal join at a nonlinear fixed point

The cutoff representations and backward gain give spatial regularity before
the weak graph equation is available. The forward blowup argument uses the
join at the source selected by the nonlinear contraction.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

local notation "ST" => ℝ × Space
local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "λ₀" => japaneseBracket

/-- All local spatial Sobolev orders of a Fourier profile give weak spatial
partials and locally integrable real inverse Fourier jets on the time strip. -/
theorem realSpatialJet_weak_partials_and_locallyIntegrableOn_of_sobolev
    {a : ℝ} {D : Set ST} {q : ℝ → Space → ℂ}
    (hD : D ⊆ Ioi a ×ˢ univ) (hq : Measurable (uncurry q))
    (hSobolev : ∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • q x.1 x.2) 2 ((volume.restrict J).prod volume)) :
    (∀ (i : Fin 3) w, HasWeakSpacetimePartialOn D i.succ
      (realSpatialJet q w) (realSpatialJet q (i :: w))) ∧
    (∀ w, LocallyIntegrableOn (realSpatialJet q w) D volume) :=
  realSpatialJet_weak_partials_and_locallyIntegrableOn isOpen_Ioi hD hq
    (fun n J hJ hJc ↦ integrable_fourier_moment_on_compact hq hJc n
      (hSobolev (n + 3) J hJ hJc))

section SpatialRegularity

variable {h δ γ a : ℝ} {A stages : ℕ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "Decay" => (fun n u ↦ scalarTailDecay H λ₀ n a volume u)

/-- Decay of the complementary corrected source and the backward gain give
all local Sobolev orders of the cutoff displacement and velocity. The Fourier
representations use the spatial cutoff and its low-frequency time product rule.
The result applies before the weak graph equation is established. -/
theorem graphJoin_selected_sobolev_of_projected_source
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < stages i) (hA : Tendsto A atTop atTop)
    (hlog : 0 < Real.log (H a)⁻¹) (cutoff : TerminalGraphCutoff H a)
    {w dw z dz corrected : ST → ℂ} {q dq : ℝ → Space → ℂ}
    (hw : Measurable w) (hdw : Measurable dw) (hz : Measurable z) (hdz : Measurable dz)
    (hw₂ : MemLp w 2 (sourceTailMeasure a))
    (hdwNeg : ∀ J : Set ℝ, J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • dw x) 2 ((volume.restrict J).prod volume))
    (hz₄ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A stages 0 x.1 *
      d4 (H x.1) (λ₀ x.2)) • z x) 2 (sourceTailMeasure a))
    (hdz₃ : MemLp (fun x ↦ (backwardWaveWeight h δ γ A stages 0 x.1 *
      (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x) 2 (sourceTailMeasure a))
    (hgain : ∀ n : ℕ, 4 ≤ n →
      Decay n (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • corrected x) →
      Decay (n + 1) z ∧ Decay n dz)
    (hqrep : ∀ᵐ x ∂sourceTailMeasure a, q x.1 x.2 =
      scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) w x.1 x.2 +
        scalarSpatialCutoffFourier cutoff.χ z x.1 x.2)
    (hdqrep : ∀ᵐ x ∂sourceTailMeasure a, dq x.1 x.2 =
      (scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.ps y + cutoff.es y) dw x.1 x.2 +
        scalarLocalizedMultiplier cutoff.χ (fun y ↦ cutoff.dps y + cutoff.des y) w x.1 x.2) +
        scalarSpatialCutoffFourier cutoff.χ dz x.1 x.2)
    (hsource : ∀ n : ℕ, 4 ≤ n →
      Decay n (fun x ↦ (1 - cutoff.ps x - cutoff.es x) • corrected x)) :
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • q x.1 x.2) 2 ((volume.restrict J).prod volume)) ∧
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • dq x.1 x.2) 2 ((volume.restrict J).prod volume)) := by
  have hH : Continuous H :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hp (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hj : Measurable (λ₀ : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hbase := scalar_terminal_tail_decay hh hδ ht hA hlog hj japaneseBracket_pos hz hdz hz₄ hdz₃
  have htail (n : ℕ) : Decay n z ∧ Decay (n - 1) dz := by
    by_cases hn : n ≤ 4
    · exact ⟨hbase.1.mono_order hj one_le_japaneseBracket hn,
        hbase.2.mono_order hj one_le_japaneseBracket (Nat.sub_le_sub_right hn 1)⟩
    · have hn' : 4 ≤ n - 1 := by omega
      obtain ⟨hzGain, hdzGain⟩ := hgain (n - 1) hn' (hsource (n - 1) hn')
      exact ⟨hzGain.mono_order hj one_le_japaneseBracket (by omega), hdzGain⟩
  have hsub {J : Set ℝ} (hJ : J ⊆ Ioi a) :
      (volume.restrict J).prod (volume : Measure Space) ≤ sourceTailMeasure a :=
    Measure.prod_mono (Measure.restrict_mono hJ le_rfl) le_rfl
  have hwNeg {J : Set ℝ} (hJ : J ⊆ Ioi a) :
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • w x) 2 ((volume.restrict J).prod volume) := by
    refine (hw₂.mono_measure (hsub hJ)).of_le
      ((hj.comp measurable_snd).inv.smul hw).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hx := japaneseBracket_pos x.2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hx).2 (one_le_japaneseBracket _))
  let low := scalarLocalizedMultiplier cutoff.χ (fun x ↦ cutoff.ps x + cutoff.es x) w
  let lowVelocity := scalarLocalizedMultiplier cutoff.χ (fun x ↦ cutoff.ps x + cutoff.es x) dw
  let timeCorrection := scalarLocalizedMultiplier cutoff.χ (fun x ↦ cutoff.dps x + cutoff.des x) w
  have hs := cutoff.measurable_ps.add cutoff.measurable_es
  have hst := cutoff.measurable_dps.add cutoff.measurable_des
  obtain ⟨hq, hdq⟩ := scalar_terminal_graph_sobolev hz hdz hH hp htail cutoff.χ
    (w := low) (dw := fun s ξ ↦ lowVelocity s ξ + timeCorrection s ξ)
    (fun n _ hJ hJc ↦ memLp_scalarLocalizedMultiplier hH hp cutoff.χ hs hw
      cutoff.symbol_decay hJc n (hwNeg hJ))
    (fun n J hJ hJc ↦ by
      have hlow := memLp_scalarLocalizedMultiplier hH hp cutoff.χ hs hdw
        cutoff.symbol_decay hJc n (hdwNeg J hJ hJc)
      have htime := memLp_scalarLocalizedMultiplier hH hp cutoff.χ hst hw
        cutoff.time_symbol_decay hJc n (hwNeg hJ)
      convert hlow.add htime using 1
      funext x
      exact smul_add ..)
  refine ⟨fun n J hJ hJc ↦ (hq n J hJ hJc).ae_eq ?_,
    fun n J hJ hJc ↦ (hdq n J hJ hJc).ae_eq ?_⟩
  · filter_upwards [ae_mono (hsub hJ) hqrep] with x hx
    exact congrArg (λ₀ x.2 ^ n • ·) hx.symm
  · filter_upwards [ae_mono (hsub hJ) hdqrep] with x hx
    exact congrArg (λ₀ x.2 ^ n • ·) hx.symm

end SpatialRegularity

section

variable {p : ℕ} {h δ C t₀ : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "f₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "f" => sourceFullExponent levels Δ f₀
local notation "Wsrc" => sourcePlusWeight levels K Δ f₀ H C

/-- A terminal join on each sufficiently late tail for real unit-ball solutions
of the decoded nonlinear source equation suffices for forward blowup with
smooth compactly supported data. The join uses the very source and field
produced by the contraction. -/
theorem exists_forward_blowup_of_regular_graph_fixed_point
    (hp : 1 < p) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hK : ∀ i, 0 ≤ K i)
    (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (graph : RegularGraphTrial h δ t₀)
    (src : RegularGraphSourceData p h δ C t₀ levels K Δ graph)
    (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    {γ : ℝ} {A stages : ℕ → ℝ} (hstages : ∀ i, 0 < stages i) (hA : Tendsto A atTop atTop)
    {joinStart : ℝ}
    (hjoin : ∀ b ≥ joinStart, ∀ F : E[b], ‖F‖ ≤ 1 → F ∈ jointHermitianSubspace (μ[b]) →
      (∀ᵐ z ∂sourceTailMeasure b, sourceDecode H f Wsrc F z =
        src.R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (src.c l) (sel.q b)
          (fun _ : Fin l ↦ F) z) →
      ∃ (cutoff : TerminalGraphCutoff H b) (v : ℝ → Space → ℂ),
        Measurable (uncurry v) ∧
        (∀ n : ℕ, ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ ∀ᵐ a ∂μ[b],
          Integrable (fun η ↦ λ₀ η ^ n * ‖v a η‖) ∧
          (∫ η, λ₀ η ^ n * ‖v a η‖) ≤ M * H a ^ (-L)) ∧
        Nonempty (RegularGraphJoin p h δ C t₀ levels K Δ graph sel γ A stages b F cutoff v)) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ L η : ℝ, 0 < η →
        ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, L < |u t x|) := by
  obtain ⟨T, hT₀, hfixed⟩ := exists_late_real_source_fixedPoint_of_regular_selection
    src.c src.R sel.q sel.q' sel.Q sel.P sel.P' hh hh₁ hδ ht₀ hC
    src.coeff_bound_nonneg src.residual_bound_nonneg hK hgap hactive hΔ hcap
    src.measurable_residual src.residual_slice src.measurable_coeff src.coeff_slice
    src.real_residual src.real_coeff sel.measurable_q sel.measurable_q' sel.weighted_rep
    sel.conj_reflection sel.regular_bound sel.locallyIntegrable_field sel.locallyIntegrable_derivative
    sel.field_rep sel.derivative_rep sel.weak_derivative
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_sourceScheduleScale_small_and_log_ge_one p hh hδ)
  let b := max (max T joinStart) S
  have hTb : T ≤ b := (le_max_left T joinStart).trans (le_max_left _ S)
  have hJb : joinStart ≤ b := (le_max_right T joinStart).trans (le_max_left _ S)
  have hSb : S ≤ b := le_max_right _ _
  have hb : t₀ ≤ b := hT₀.trans hTb
  obtain ⟨F, _, hFunit, hFreal, hEq, _⟩ := hfixed b hTb
  obtain ⟨cutoff, v, hvMeas, hvMoment, ⟨join⟩⟩ := hjoin b hJb F hFunit hFreal hEq
  have hμ : μ[b] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi hb)
  have htail : sourceTailMeasure b ≤ sourceTailMeasure t₀ := Measure.prod_mono hμ le_rfl
  have htime : ∀ᵐ a ∂μ[b], a ∈ Ioi b := ae_restrict_mem measurableSet_Ioi
  have hΔb : ∀ᵐ a ∂μ[b], ∀ i ∈ levels a, 0 ≤ Δ i a :=
    ae_mono hμ (hΔ.mono fun _ ha i hi ↦ (ha i hi).1)
  have hweight : ∀ᵐ z ∂sourceTailMeasure b, 1 ≤ sourceTimeWeight H z.1 * Wsrc z := by
    have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure b) μ[b] :=
      Measure.quasiMeasurePreserving_fst
    filter_upwards [hfst.ae htime, hfst.ae hΔb] with z hz hinc
    have ha : b < z.1 := hz
    exact one_le_sourceTimeWeight_mul_sourcePlusWeight z.2 hδ.le
      ((ht₀.trans hb).trans ha.le) (hS z.1 (hSb.trans ha.le)).2 hinc
  obtain ⟨hUrep, hGrep, hweak⟩ := sel.scaled_weak_derivative hb F
  obtain ⟨hqWeighted, hvWeighted⟩ := sel.weighted_memLp hb F
  exact exists_forward_blowup_of_joined_sourceDecode_nonproduct_fixedPoint
    hp graph.radius_gt_one
    (graph.phase_smooth.mono (prod_mono (Ioi_subset_Ioi hb) Subset.rfl))
    (graph.trial_smooth.mono (prod_mono (Ioi_subset_Ioi hb) Subset.rfl))
    (fun z hz ↦ graph.phase_bound z (prod_mono (Ioi_subset_Ioi hb) Subset.rfl hz))
    graph.gap_pos graph.min_slope_pos graph.max_slope_pos
    (fun z hz ↦ graph.spacelike_gap z (prod_mono (Ioi_subset_Ioi hb) Subset.rfl hz))
    (fun z hz ↦ graph.slope_bounds z (prod_mono (Ioi_subset_Ioi hb) Subset.rfl hz))
    hh hh₁ hδ (ht₀.trans hb) graph.period_pos graph.periodic graph.leading_pos
    (fun a ha ↦ graph.trial_error a (hb.trans_lt ha))
    hactive hΔb hEq src.measurable_residual (ae_mono hμ src.residual_slice) src.measurable_coeff
    (ae_mono htail src.real_residual) (fun l hl ↦ ae_mono htail (src.real_coeff l hl))
    (sel.joint_hermitian_ae hb hFreal)
    (ae_mono hμ src.residual_on_ball) (fun l hl ↦ ae_mono hμ (src.coeff_on_ball l hl))
    join.weak_graph_equation (sel.measurable_q b hb F) (sel.measurable_q' b hb F)
    hUrep hGrep hweak hqWeighted hvWeighted hstages hA (hS b hSb).1 hweight
    src.residual_moment_constants src.coeff_moment_constants
    (fun j ↦ ae_mono hμ (src.residual_moment j))
    (fun l hl j ↦ ae_mono hμ (src.coeff_moment l hl j))
    cutoff join.measurable_w join.measurable_dw join.measurable_z join.measurable_dz hvMeas
    join.memLp_w join.high_w join.local_dw join.weighted_z join.weighted_dz hvMoment
    join.commutator_decay join.corrected_forcing join.backward_gain join.field_rep join.derivative_rep

end

end NLW
