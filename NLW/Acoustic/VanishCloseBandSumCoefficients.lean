module

public import NLW.Acoustic.VanishCloseBandSumCalculus
public import NLW.Acoustic.VanishCloseTransportForcing

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.GraphJoinSignedMixedForcing
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseTransportForcing
import all NLW.Acoustic.VanishCloseTransportRows
import Mathlib.Tactic.Linarith

/-! # The coefficients of the failure sequence

Section 8.9: the estimates for symbols with narrow supports (Lemma B.8) use a metric and a drift
with finitely many uniform derivatives. This module collects the hypotheses on the coefficients of
the members of the failure sequence and derives from them the uniform amplitude bounds of the four
generators: the drift, the metric root and its reciprocal, the material rate, and the time
derivative of the root.

* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients`: smoothness at each scale, thirty uniform
  joint derivatives, ellipticity, the flat exterior and the energy bounds of the profiles. For the
  realized trial data the joint derivatives, through order 102, are those of
  `exists_graph_trial_uniform_metric_bounds`.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.exists_generator_bounds`: the bounds.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.exists_perturbation`: the Schwartz
  decomposition of the metric.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The hypotheses on the coefficients of the extracted members: a compact set `K` off which the
metric is flat and the drift vanishes, uniform joint jets through order thirty (thirty-one for the
metric, whose time derivative is a coefficient of the slow equations), uniform ellipticity,
smoothness at each scale, and the energy bounds of the profiles. Smoothness is used at each scale
only; the uniform constants involve finitely many derivatives. -/
structure VanishCloseBandSumCoefficients (K : Set Space) (D κ K₀ : ℝ) : Prop where
  isCompact : IsCompact K
  damping_pos : 0 < δ
  shift_nonneg : 0 ≤ c₀
  const_pos : 0 < D
  elliptic_pos : 0 < κ
  energy : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀
  metric_smooth : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j)
  metric_symm : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p
  metric_exterior : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0
  metric_elliptic : ∀ m p (ξ : Space),
    κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)
  metric_jets_succ : ∀ m i j r, r ≤ 31 → ∀ z,
    ‖iteratedFDeriv ℝ r (S.metric (S.σ m) i j) z‖ ≤ D
  drift_smooth : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))
  drift_exterior : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0
  drift_jets : ∀ m r, r ≤ 30 → ∀ z, ‖iteratedFDeriv ℝ r (S.drift (S.σ m)) z‖ ≤ D
  rapid_smooth : ∀ m, ContDiff ℝ ∞ (S.rapidPotential (S.σ m))
  slow_smooth : ∀ m, ContDiff ℝ ∞ (S.slowPotential (S.σ m))

namespace VanishCloseBandSumCoefficients

variable {S} {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

theorem metric_jets (m : ℕ) (i j : Fin 3) (r : ℕ) (hr : r ≤ 30) (z : FT) :
    ‖iteratedFDeriv ℝ r (S.metric (S.σ m) i j) z‖ ≤ D :=
  hS.metric_jets_succ m i j r (hr.trans (by norm_num)) z

/-- A point outside the common spatial support. -/
theorem exists_exterior : ∃ y₀, y₀ ∉ K := by
  by_contra h
  push Not at h
  exact noncompact_univ Space ((eq_univ_of_forall h) ▸ hS.isCompact)

/-- The spatial jets of the metric at a fixed time. -/
theorem metric_slice_jets (m : ℕ) (t : ℝ) (i j : Fin 3) (r : ℕ) (hr : r ≤ 30) (y : Space) :
    ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ D :=
  (norm_graph_join_material_slice_jet (hS.metric_smooth m i j) (hS.metric_jets m i j) t).2 r hr y

/-- The spatial jets of the drift components at a fixed time. -/
theorem drift_slice_jets (m : ℕ) (i : Fin 3) (t : ℝ) (r : ℕ) (hr : r ≤ 30) (y : Space) :
    ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ D := by
  have h := norm_graph_join_material_slice_jet (hS.drift_smooth m) (hS.drift_jets m) t
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have h₁ := P.norm_iteratedFDeriv_comp_left (x := y) h.1.contDiffAt (by simp : (r : ℕ∞ω) ≤ ∞)
  exact h₁.trans ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_graph_join_material_projection i)).trans (h.2 r hr y))

/-- The quadratic form of the metric is nonnegative. -/
theorem metric_nonneg (m : ℕ) (p : FT) (ξ : Space) :
    0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j) :=
  (mul_nonneg hS.elliptic_pos.le (sq_nonneg _)).trans (hS.metric_elliptic m p ξ)

/-- Uniform amplitude bounds of the generators: the drift, the metric root and its reciprocal, the
material rate, and the time derivative of the root. -/
theorem exists_generator_bounds : ∃ A ≥ (0 : ℝ), ∀ m t,
    (∃ W : WeylAmplitudeBounds (graphJoinCommonDriftAmplitude
      (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) t) 1,
        W.C₀ ≤ A ∧ W.C₁ ≤ A ∧ W.C₂ ≤ A) ∧
    (∃ W : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude
      (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false) 1, W.C₀ ≤ A ∧ W.C₁ ≤ A ∧ W.C₂ ≤ A) ∧
    (∃ W : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude
      (fun i j y ↦ S.metric (S.σ m) i j (t, y)) true) (-1), W.C₀ ≤ A ∧ W.C₁ ≤ A ∧ W.C₂ ≤ A) ∧
    (∃ W : WeylAmplitudeBounds (graphJoinMaterialRateAmplitude (S.metric (S.σ m))
      (S.drift (S.σ m)) t) 0, W.C₀ ≤ A ∧ W.C₁ ≤ A ∧ W.C₂ ≤ A) ∧
    ∃ W : WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (S.metric (S.σ m)) t) 1,
      W.C₀ ≤ A ∧ W.C₁ ≤ A ∧ W.C₂ ≤ A := by
  obtain ⟨y₀, hy₀⟩ := hS.exists_exterior
  obtain ⟨⟨A₁, hA₁, h₁⟩, h₂⟩ := S.exists_coefficient_amplitude_bounds hS.isCompact
    hS.metric_smooth hS.metric_exterior hS.const_pos hS.elliptic_pos hS.metric_slice_jets
    hS.metric_elliptic hS.drift_smooth hS.drift_exterior hS.const_pos.le
    (fun m i t r hr y ↦ hS.drift_slice_jets m i t r (hr.trans (by norm_num)) y)
  obtain ⟨A₂, hA₂, h₂f⟩ := h₂ false
  obtain ⟨A₃, hA₃, h₂t⟩ := h₂ true
  obtain ⟨A₄, hA₄, h₄⟩ := exists_graph_join_material_rate_amplitude_bounds
    (fun m ↦ S.metric (S.σ m)) (fun m ↦ S.drift (S.σ m)) hS.isCompact hy₀ hS.const_pos
    hS.elliptic_pos hS.metric_smooth hS.drift_smooth hS.metric_jets
    (fun m r hr ↦ hS.drift_jets m r (hr.trans (by norm_num))) hS.metric_exterior hS.drift_exterior
    hS.metric_elliptic
  obtain ⟨A₅, hA₅, h₅⟩ := exists_graph_join_metric_time_amplitude_bounds
    (fun m ↦ S.metric (S.σ m)) hS.isCompact hy₀ hS.const_pos hS.elliptic_pos hS.metric_smooth
    hS.metric_symm hS.metric_jets hS.metric_exterior hS.metric_elliptic
  let A := A₁ + A₂ + A₃ + A₄ + A₅
  have l₁ : A₁ ≤ A := by dsimp only [A]; linarith only [hA₂, hA₃, hA₄, hA₅]
  have l₂ : A₂ ≤ A := by dsimp only [A]; linarith only [hA₁, hA₃, hA₄, hA₅]
  have l₃ : A₃ ≤ A := by dsimp only [A]; linarith only [hA₁, hA₂, hA₄, hA₅]
  have l₄ : A₄ ≤ A := by dsimp only [A]; linarith only [hA₁, hA₂, hA₃, hA₅]
  have l₅ : A₅ ≤ A := by dsimp only [A]; linarith only [hA₁, hA₂, hA₃, hA₄]
  refine ⟨A, hA₁.trans l₁, fun m t ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨W, a, b, c⟩ := h₁ m t
    exact ⟨W, a.trans l₁, b.trans l₁, c.trans l₁⟩
  · obtain ⟨W, a, b, c⟩ := h₂f m t
    exact ⟨W, a.trans_le l₂, b.trans_le l₂, c.trans_le l₂⟩
  · obtain ⟨W, a, b, c⟩ := h₂t m t
    exact ⟨W, a.trans_le l₃, b.trans_le l₃, c.trans_le l₃⟩
  · obtain ⟨W, a, b, c⟩ := h₄ m t
    exact ⟨W, a.trans_le l₄, b.trans_le l₄, c.trans_le l₄⟩
  · obtain ⟨W, a, b, c⟩ := h₅ m t
    exact ⟨W, a.trans_le l₅, b.trans_le l₅, c.trans_le l₅⟩

/-- The metric is the identity plus Schwartz functions on every time slice. -/
theorem exists_perturbation : ∃ b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ), ∀ m t i j y,
    ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (S.metric (S.σ m) i j (t, y) : ℂ) := by
  let f (m : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) : ℂ :=
    (S.metric (S.σ m) i j (t, y) : ℂ) - ((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ)
  have hf (m t i j) : ContDiff ℝ ∞ (f m t i j) :=
    (Complex.ofRealCLM.contDiff.comp ((hS.metric_smooth m i j).comp
      (contDiff_const.prodMk contDiff_id))).sub contDiff_const
  have hc (m t i j) : HasCompactSupport (f m t i j) :=
    HasCompactSupport.intro hS.isCompact fun y hy ↦ by
      simp only [f, hS.metric_exterior m i j (t, y) hy, sub_self]
  refine ⟨fun m t i j ↦ (hc m t i j).toSchwartzMap (hf m t i j), fun m t i j y ↦ ?_⟩
  change _ + f m t i j y = _
  simp only [f, add_sub_cancel]

/-- Both signed modes are measurable and leave every bounded set of frequencies. -/
theorem mode_free (plus : Bool) : (∀ m, Measurable (S.bandMode m plus)) ∧
    free_of_bounded_frequencies MFT (fun m ↦ S.bandMode m plus) := by
  obtain ⟨y₀, hy₀⟩ := hS.exists_exterior
  exact S.bandMode_free_of_metric hS.isCompact hy₀ hS.damping_pos hS.shift_nonneg hS.energy
    hS.metric_smooth hS.metric_exterior hS.const_pos hS.elliptic_pos hS.metric_slice_jets
    hS.metric_elliptic plus

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
