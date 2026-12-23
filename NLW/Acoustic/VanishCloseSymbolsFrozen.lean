module

public import NLW.Acoustic.VanishCloseSymbolsMetric
public import NLW.Acoustic.VanishCloseSignedSlices
public import NLW.Acoustic.GraphJoinBandGeometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The limiting symbols of the joined graph

Section 8.10, steps 2 and 3 of the proof of Proposition 8.1, and Section 8.11. The slices of the
logarithmic faces use limiting symbols `GraphJoinPlateauLimitSymbols`. This module constructs them
from the actual trial phase.

* `exists_graphHighPhaseJet_eq_slice`: at radius zero the jet of the descended phase is the jet
  of a centered slice of the base.
* `graphJoinChartMetric_zero_pos`, `exists_graphJoinChartMetric_zero_elliptic`: positivity and
  uniform ellipticity of the frozen metric from the timelike gap and the slope of the base.
* `graphJoinFrozenSymbols`: the resulting `GraphJoinPlateauLimitSymbols` on every ball.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  {eG : G ≃L[ℝ] (ℝ × ℝ) × Space} {rate : ℝ × ℝ} {L₁ L₂ δ margin q r : ℝ}
  {base : G → ℝ} {corr : ℕ → G → ℝ} {hq : 0 < q} {hqr : q < r}

/-- At radius zero, the spacetime jet of the descended phase at a torus point is the jet of a
centered slice of the base. -/
theorem exists_graphHighPhaseJet_eq_slice (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (1 : ℕ) (trialGraphCoefficient base corr i))
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
    {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    ∃ θ : ℝ × ℝ, ∀ y : Space,
      HasFDerivAt (graphTrialBallSlowSlice rate θ (base ∘ eG.symm))
        (graphHighPhaseJet (graphJoinTorusPhase eG L₁ L₂ base corr) δ
          (graphJoinTorusRate rate L₁ L₂) (0, p, y)) (0, y) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  obtain ⟨θ, hθ⟩ := graph_frozen_base_centered_orbit
    (F := graphJoinTorusPhase eG L₁ L₂ base corr) (base := base ∘ eG.symm) (rate := rate)
    (ν := (2 * Real.pi / L₁, 2 * Real.pi / L₂)) (div_ne_zero hpi hL₁) (div_ne_zero hpi hL₂)
    (fun θ x ↦ by
      rw [graphJoinTorusPhase_sin_cos hL₁ hL₂ h₁ h₂, graph_high_radius_phase_zero]
      rfl) p hp
  have hΩ : ((2 * Real.pi / L₁ * rate.1, 2 * Real.pi / L₂ * rate.2) : ℝ × ℝ) =
      graphJoinTorusRate rate L₁ L₂ := by
    unfold graphJoinTorusRate
    exact Prod.ext (by ring) (by ring)
  refine ⟨θ, fun y ↦ ?_⟩
  have hF : ContDiff ℝ 1 (graphJoinTorusPhase eG L₁ L₂ base corr) := by
    exact_mod_cast contDiff_graphJoinTorusPhase hf h₁ h₂
  have hh := hasFDerivAt_graph_high_phase_orbit (δ := δ) (ρ := fun _ ↦ 0)
    (z := ((0 : ℝ), y))
    (by simpa only [mul_zero, zero_div] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (hasDerivAt_graph_signed_torus_orbit (graphJoinTorusRate rate L₁ L₂) p 0)
    (hF.differentiable (by simp) _)
  rw [graph_signed_torus_orbit_zero] at hh
  rwa [show (fun z : ST ↦ graphJoinTorusPhase eG L₁ L₂ base corr
      (0, graphSignedTorusOrbit (graphJoinTorusRate rate L₁ L₂) p z.1, z.2)) =
      graphTrialBallSlowSlice rate θ (base ∘ eG.symm) from
    funext fun z ↦ by rw [← hΩ]; exact hθ z] at hh

/-- Corollary 6.7(iv): the timelike gap and the slope of the base on the ball of the spatial cutoff
make the frozen metric positive over the whole torus and all of space. The gap and slope are the
hypotheses of `GraphJoinBaseInputs`. -/
theorem graphJoinChartMetric_zero_pos (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {ε w₀ : ℝ}
    (hm : 0 < margin) (hε : 0 ≤ ε) (hmε : margin ≤ ε ^ 2) (hw₀ : 0 < w₀)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (1 : ℕ) (trialGraphCoefficient base corr i))
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
    (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
      (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
       ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ) ∧
      w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
    {p : TorusPhase} (hp : p ∈ torusPhaseSet) (y : Space) {ζ : Space} (hζ : ζ ≠ 0) :
    0 < ⟪graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr (0, p, y) ζ, ζ⟫_ℝ := by
  by_cases hy : y ∈ ball (0 : Space) r
  · obtain ⟨θ, hθ⟩ := exists_graphHighPhaseJet_eq_slice (rate := rate) (δ := δ)
      hL₁ hL₂ hf h₁ h₂ hp
    obtain ⟨hgap, hslope⟩ := hgeom θ y hy
    have hs : (fun x ↦ graphTrialBallSlowSlice rate θ (base ∘ eG.symm) (0, x)) =
        fun x ↦ (base ∘ eG.symm) (θ, x) := by
      funext x
      simp only [graphTrialBallSlowSlice, zero_smul, zero_add]
    have hr : ε ^ 2 ≤
        physicalGraphRadicand (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y) :=
      sq_le_physicalGraphRadicand_of_timelike_gap hε (by simpa only [hs] using hgap)
    have h := inner_graphHighJetMetric_pos
      (χ := graphSourceCutoff hq hqr) (hθ y).differentiableAt (hw₀.trans_le hslope) hm
      (hmε.trans hr) ((graph_source_cutoff_spec hq hqr).2.2.2.1 y) hζ
    rw [(hθ y).fderiv] at h
    exact h
  · have e := (graphJoinChart_eq_exterior (eG := eG) (rate := rate) (L₁ := L₁)
      (L₂ := L₂) (δ := δ) (margin := margin) (base := base) (corr := corr) (hq := hq)
      (hqr := hqr) 0 p hy).1
    rw [e, ContinuousLinearMap.id_apply]
    exact real_inner_self_pos.mpr hζ

/-- A continuous operator field which is positive over a compact set of parameters and the
identity elsewhere is uniformly elliptic. -/
private theorem exists_elliptic_of_pos {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {r : ℝ} {b : X × Space → Space →L[ℝ] Space} (hb : Continuous b)
    (hpos : ∀ p ∈ K, ∀ (y : Space) {ζ : Space}, ζ ≠ 0 → 0 < ⟪b (p, y) ζ, ζ⟫_ℝ)
    (hext : ∀ p, ∀ y ∉ ball (0 : Space) r, b (p, y) = ContinuousLinearMap.id ℝ Space) :
    ∃ κ > (0 : ℝ), ∀ p ∈ K, ∀ y ζ : Space, κ * ‖ζ‖ ^ 2 ≤ ⟪b (p, y) ζ, ζ⟫_ℝ := by
  let f (z : X × Space × Space) := ⟪b (z.1, z.2.1) z.2.2, z.2.2⟫_ℝ
  have hfc : Continuous f :=
    ((hb.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply
      continuous_snd.snd).inner continuous_snd.snd
  have hC : IsCompact (K ×ˢ closedBall (0 : Space) r ×ˢ sphere (0 : Space) 1) :=
    hK.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  obtain ⟨κ, hκ, hlow⟩ : ∃ κ > (0 : ℝ),
      ∀ z ∈ K ×ˢ closedBall (0 : Space) r ×ˢ sphere (0 : Space) 1, κ ≤ f z := by
    rcases (K ×ˢ closedBall (0 : Space) r ×ˢ sphere (0 : Space) 1).eq_empty_or_nonempty
      with he | hne
    · exact ⟨1, one_pos, fun z hz ↦ absurd (he ▸ hz) (notMem_empty z)⟩
    · obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne hfc.continuousOn
      exact ⟨f z, hpos _ hz.1 _ (ne_of_mem_sphere hz.2.2 one_ne_zero), fun x hx ↦ hmin hx⟩
  refine ⟨min κ 1, lt_min hκ one_pos, fun p hp y ζ ↦ ?_⟩
  by_cases hy : y ∈ ball (0 : Space) r
  · by_cases hζ : ζ = 0
    · simp [hζ]
    · have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
      have hu : ‖ζ‖⁻¹ • ζ ∈ sphere (0 : Space) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have hl := hlow (p, y, ‖ζ‖⁻¹ • ζ) ⟨hp, ball_subset_closedBall hy, hu⟩
      simp only [f, map_smul, real_inner_smul_left, real_inner_smul_right] at hl
      calc
        min κ 1 * ‖ζ‖ ^ 2 ≤ κ * ‖ζ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ ≤ (‖ζ‖⁻¹ * (‖ζ‖⁻¹ * ⟪b (p, y) ζ, ζ⟫_ℝ)) * ‖ζ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hl (sq_nonneg _)
        _ = ⟪b (p, y) ζ, ζ⟫_ℝ := by field_simp
  · rw [hext p y hy, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact (mul_le_mul_of_nonneg_right (min_le_right κ 1) (sq_nonneg _)).trans_eq (one_mul _)

/-- Uniform ellipticity of the frozen metric over the torus and all of space. -/
theorem exists_graphJoinChartMetric_zero_elliptic
    (hc : Continuous (graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr))
    (hpos : ∀ p ∈ torusPhaseSet, ∀ (y : Space) {ζ : Space}, ζ ≠ 0 →
      0 < ⟪graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr (0, p, y) ζ, ζ⟫_ℝ) :
    ∃ κ > (0 : ℝ), ∀ p ∈ torusPhaseSet, ∀ y ζ : Space,
      κ * ‖ζ‖ ^ 2 ≤
        ⟪graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr (0, p, y) ζ, ζ⟫_ℝ :=
  exists_elliptic_of_pos (r := r) isCompact_torusPhaseSet
    (b := fun z ↦ graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr (0, z))
    (hc.comp (continuous_const.prodMk continuous_id)) hpos
    (fun p _ hy ↦ (graphJoinChart_eq_exterior 0 p hy).1)

/-- Section 8.3: the limiting symbols of the joined graph, from the regularity and periods of the
trial coefficients and the gap and slope of the base. They are available on every ball, in
particular on the one of radius `outer + 1` used by the slices. -/
@[expose] def graphJoinFrozenSymbols (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (rate : ℝ × ℝ)
    {L₁ L₂ : ℝ} (δ : ℝ) {margin q r : ℝ} {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hq : 0 < q) (hqr : q < r) (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {ε w₀ : ℝ}
    (hm : 0 < margin) (hε : 0 ≤ ε) (hmε : margin ≤ ε ^ 2) (hw₀ : 0 < w₀)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
    (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
      (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
       ‖g‖ + ε ≤ 1 - ⟪g, y⟫_ℝ) ∧
      w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
    (R : ℝ) : GraphJoinPlateauLimitSymbols R where
  b := graphJoinChartMetric eG rate L₁ L₂ δ base corr margin hq hqr
  B := graphJoinChartDrift eG rate L₁ L₂ δ base corr margin hq hqr
  p₀ := 0
  Ω := graphJoinTorusRate rate L₁ L₂
  smooth_metric := (contDiff_graphJoinChart hm hf h₁ h₂).1
  smooth_drift := (contDiff_graphJoinChart hm hf h₁ h₂).2
  metric_pos := fun _ hθ y _ _ hζ ↦ graphJoinChartMetric_zero_pos hL₁ hL₂ hm hε hmε hw₀
    (fun i hi ↦ (hf i hi).of_le (by norm_num)) h₁ h₂ hgeom hθ y
    (ne_of_mem_sphere hζ one_ne_zero)

end NLW
