module

public import NLW.Angular.IncidentSeries
public import NLW.Angular.ProfileJets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exterior vanishing of the incident coefficients

The actual characteristic translations are controlled by the largest incident
speed, uniformly over the envelopes.
-/

public section

open Set Filter
open scoped Topology

namespace NLW

/-- The maximum norm of an incident velocity, with value zero for an empty family. -/
@[expose] noncomputable def maxIncidentSpeed (N Λ : ℕ) : ℝ :=
  ↑(Finset.univ.sup fun k : AngularIndex N ↦ ‖incidentVelocity N Λ k‖₊)

/-- The maximum incident speed is nonnegative. -/
theorem max_incident_speed_nonneg (N Λ : ℕ) : 0 ≤ maxIncidentSpeed N Λ :=
  NNReal.coe_nonneg _

/-- Each characteristic speed is bounded by the finite maximum. -/
theorem norm_incident_velocity_le_max (N Λ : ℕ) (k : AngularIndex N) :
    ‖incidentVelocity N Λ k‖ ≤ maxIncidentSpeed N Λ :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i : AngularIndex N ↦
    ‖incidentVelocity N Λ i‖₊) (Finset.mem_univ k))

/-- The incident coefficients vanish in an ambient neighborhood of an exterior
point when the maximum characteristic displacement is at most one half. -/
theorem incident_coefficients_eventually_zero_of_displacement {N Λ : ℕ}
    (A : IncidentLabels N Λ) {lam : ℝ × ℝ → ℝ} {κ : ℝ} {y : ℝ × ℝ}
    (hmove : |κ - 1| * maxIncidentSpeed N Λ ≤ 1 / 2)
    (hy : 1 / 2 < Metric.infDist y (tsupport lam)) :
    (fun x : ProfilePoint ↦ incidentCoefficients A lam x.1 x.2) =ᶠ[𝓝 (κ, y)] 0 := by
  let V : Set ProfilePoint :=
    ⋂ k : AngularIndex N, (fun x : ProfilePoint ↦
      x.2 - (x.1 - 1) • incidentVelocity N Λ k) ⁻¹' (tsupport lam)ᶜ
  have hV : IsOpen V := isOpen_iInter_of_finite fun k ↦
    (isClosed_closure : IsClosed (tsupport lam)).isOpen_compl.preimage
      (continuous_snd.sub ((continuous_fst.sub continuous_const).smul continuous_const))
  have hmem : (κ, y) ∈ V := mem_iInter.mpr fun k ↦ by
    change y - (κ - 1) • incidentVelocity N Λ k ∉ tsupport lam
    intro hk
    have hdist : dist y (y - (κ - 1) • incidentVelocity N Λ k) ≤ 1 / 2 := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_incident_velocity_le_max N Λ k)
        (abs_nonneg _)).trans hmove
    exact (hy.trans_le (Metric.infDist_le_dist_of_mem hk)).not_ge hdist
  filter_upwards [hV.mem_nhds hmem] with x hx
  exact (incident_series_eq_zero_of_envelope_eq_zero A
    (fun k ↦ image_eq_zero_of_notMem_tsupport (mem_iInter.mp hx k))).2.1

/-- On the initial slice of the half-space with base `a ≤ 1`, the incident
coefficients vanish locally when the backward displacement is at most one half. -/
theorem incident_coefficients_eventually_zero {N Λ : ℕ} (A : IncidentLabels N Λ)
    {a : ℝ} (ha : a ≤ 1) {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hmove : (1 - a) * maxIncidentSpeed N Λ ≤ 1 / 2)
    (hy : 1 / 2 < Metric.infDist y (tsupport lam)) :
    (fun x : ProfilePoint ↦ incidentCoefficients A lam x.1 x.2)
      =ᶠ[𝓝[profileDomain a] (a, y)] 0 := by
  apply (incident_coefficients_eventually_zero_of_displacement A ?_ hy).filter_mono
    nhdsWithin_le_nhds
  rwa [abs_of_nonpos (sub_nonpos.mpr ha), neg_sub]

/-- The incident coefficients vanish locally at each time in the small
window about one, within any profile half-space. -/
theorem incident_coefficients_eventually_zero_in_window {N Λ : ℕ} (A : IncidentLabels N Λ)
    {ε κ : ℝ} (a : ℝ) {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hκ : |κ - 1| ≤ ε ^ (1 / 8 : ℝ))
    (hmove : ε ^ (1 / 8 : ℝ) * maxIncidentSpeed N Λ ≤ 1 / 2)
    (hy : 1 / 2 < Metric.infDist y (tsupport lam)) :
    (fun x : ProfilePoint ↦ incidentCoefficients A lam x.1 x.2)
      =ᶠ[𝓝[profileDomain a] (κ, y)] 0 :=
  (incident_coefficients_eventually_zero_of_displacement A
    ((mul_le_mul_of_nonneg_right hκ (max_incident_speed_nonneg N Λ)).trans hmove) hy).filter_mono
    nhdsWithin_le_nhds

/-- At every exterior point in the small time window the incident coefficients
are exactly zero. -/
theorem incident_coefficients_eq_zero_in_window {N Λ : ℕ} (A : IncidentLabels N Λ)
    {ε κ : ℝ} {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hκ : |κ - 1| ≤ ε ^ (1 / 8 : ℝ))
    (hmove : ε ^ (1 / 8 : ℝ) * maxIncidentSpeed N Λ ≤ 1 / 2)
    (hy : 1 / 2 < Metric.infDist y (tsupport lam)) : incidentCoefficients A lam κ y = 0 :=
  (incident_coefficients_eventually_zero_of_displacement A
    ((mul_le_mul_of_nonneg_right hκ (max_incident_speed_nonneg N Λ)).trans hmove) hy).eq_of_nhds

private theorem incident_displacement_radius (N Λ : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * maxIncidentSpeed N Λ ≤ 1 / 2 := by
  let V := maxIncidentSpeed N Λ
  have hV : 0 ≤ V := max_incident_speed_nonneg N Λ
  have hden : 0 < 1 + V := by linarith
  let δ : ℝ := (1 / 2) / (1 + V)
  have hδ : 0 < δ := div_pos (by norm_num) hden
  refine ⟨δ, hδ, (div_le_iff₀ hden).2 ?_, ?_⟩
  · linarith
  · calc
      δ * V ≤ δ * (1 + V) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = 1 / 2 := div_mul_cancel₀ _ hden.ne'

/-- A single start threshold works for every envelope and every base between
that threshold and one. It can be taken as one minus half of `(1 + V)⁻¹`,
where `V` is the maximum incident speed. -/
theorem exists_incident_start_threshold (N Λ : ℕ) :
    ∃ a₀ ∈ Ico (0 : ℝ) 1, ∀ a ∈ Icc a₀ 1,
      (1 - a) * maxIncidentSpeed N Λ ≤ 1 / 2 := by
  obtain ⟨δ, hδ, hδ₁, hmove⟩ := incident_displacement_radius N Λ
  refine ⟨1 - δ, ⟨sub_nonneg.mpr hδ₁, sub_lt_self _ hδ⟩, ?_⟩
  intro a ha
  exact (mul_le_mul_of_nonneg_right (by linarith only [ha.1])
    (max_incident_speed_nonneg N Λ)).trans hmove

/-- A single positive smallness threshold makes the displacement estimate
hold throughout the time window, independently of the envelope. -/
theorem exists_incident_window_threshold (N Λ : ℕ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Icc 0 ε₀,
      ε ^ (1 / 8 : ℝ) * maxIncidentSpeed N Λ ≤ 1 / 2 := by
  obtain ⟨δ, hδ, _, hmove⟩ := incident_displacement_radius N Λ
  refine ⟨δ ^ (8 : ℕ), pow_pos hδ _, ?_⟩
  intro ε hε
  have hpow : (δ ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = δ := by
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.pow_rpow_inv_natCast hδ.le (n := 8) (by norm_num))
  have hle : ε ^ (1 / 8 : ℝ) ≤ δ :=
    (Real.rpow_le_rpow hε.1 hε.2 (by norm_num)).trans_eq hpow
  exact (mul_le_mul_of_nonneg_right hle (max_incident_speed_nonneg N Λ)).trans hmove

end NLW
