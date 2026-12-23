module

public import NLW.Acoustic.VanishCloseLowActualBasicData
public import NLW.Acoustic.VanishCloseLowActualJetRows
public import NLW.Acoustic.VanishCloseLowActualRows
public import NLW.Acoustic.VanishCloseLowActualSymbolic

import NLW.Acoustic.VanishCloseFixedRowsTrial
import Mathlib.Tactic.Linarith

/-! # The sequence of the actual members

Lemmas 8.2 and 8.7: the displacements of the basic sequence, whose metrics and drifts are the
symbols of the frozen problem at the square root of the scale and at the rotating phases. The
assumptions are collected in one structure, which is stable under the passage to a subsequence.

* `VanishCloseLowActualMembers`: the structure.
* `VanishCloseLowActualMembers.comp`: subsequences.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "Mat" => (Space →L[ℝ] Space)

/-- The sequence of the actual members: the displacements `w k` with the coefficients `A k`, `b k`
and the angle `Θ k`, supported in the closed ball of radius `outer`. The coefficients are the symbols
`L` at the scale and the phase of the member, and have one time derivative with the same bounds. The
members may have different graphs, drifts and scales; all bounds are uniform. -/
structure VanishCloseLowActualMembers {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (outer r : ℝ)
    (K : Set Space) (y₀ : Space) (κ D δ c C₁ : ℝ) (p : ℕ) (P : ℝ → ℝ)
    (phase : ℕ → ℝ → WeylPhaseAmbient) (A A' : ℕ → ℝ → Space → Mat) (b b' : ℕ → ℝ → Space → Space)
    (h : ℕ → ℝ) (Θ : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (B : ℕ → Fin 3 → CT → ℝ)
    (G : ℕ → Fin 3 → Fin 3 → CT → ℝ) (W : ℕ → CT → ℝ) (w : ℕ → CT → ℂ) : Prop where
  displacements : VanishCloseLowActualDisplacements K y₀ κ D δ c C₁ p P A A' b b' h Θ B G W w
  symbolic : VanishCloseLowActualSymbolic L r δ phase (fun k ↦ carrierScale (h k) δ) A b
  deriv : ∀ k, VanishCloseLowActualDeriv K y₀ D (A k) (b k)
  scales : VanishCloseLowScales δ phase (fun k ↦ carrierScale (h k) δ) θ
  angle : ∀ k t, θ k t = Circle.exp (Θ k t)
  support : ∀ k, ∀ x ∈ tsupport (w k), WithLp.toLp 2 x.2 ∈ closedBall (0 : Space) outer

variable {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {outer r : ℝ} {K : Set Space} {y₀ : Space}
  {κ D δ c C₁ : ℝ} {p : ℕ} {P : ℝ → ℝ} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space} {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ}
  {θ : ℕ → ℝ → Circle} {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ}
  {w : ℕ → CT → ℂ}

/-- The displacements along a subsequence. -/
theorem VanishCloseLowActualDisplacements.comp
    (Q : VanishCloseLowActualDisplacements K y₀ κ D δ c C₁ p P A A' b b' h Θ B G W w) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) : VanishCloseLowActualDisplacements K y₀ κ D δ c C₁ p P
      (fun k ↦ A (σ k)) (fun k ↦ A' (σ k)) (fun k ↦ b (σ k)) (fun k ↦ b' (σ k)) (fun k ↦ h (σ k))
        (fun k ↦ Θ (σ k)) (fun k ↦ B (σ k)) (fun k ↦ G (σ k)) (fun k ↦ W (σ k)) fun k ↦ w (σ k) where
  geometry k := Q.geometry (σ k)
  metric_exterior k := Q.metric_exterior (σ k)
  drift_exterior k := Q.drift_exterior (σ k)
  drift_rate k := Q.drift_rate (σ k)
  hasDerivAt_drift k := Q.hasDerivAt_drift (σ k)
  drift_smooth k := Q.drift_smooth (σ k)
  drift_eq k := Q.drift_eq (σ k)
  metric_eq k := Q.metric_eq (σ k)
  symmetric k := Q.symmetric (σ k)
  potential_smooth k := Q.potential_smooth (σ k)
  potential_le k := Q.potential_le (σ k)
  potential_exterior k := Q.potential_exterior (σ k)
  scale_pos k := Q.scale_pos (σ k)
  scale_le k := Q.scale_le (σ k)
  tendsto_scale := Q.tendsto_scale.comp hσ
  smooth k := Q.smooth (σ k)
  compact k := Q.compact (σ k)
  start k := Q.start (σ k)
  bracket_le k := Q.bracket_le (σ k)
  tendsto_displacement := Q.tendsto_displacement.comp hσ
  tendsto_residual := Q.tendsto_residual.comp hσ

/-- The members along a subsequence. -/
theorem VanishCloseLowActualMembers.comp
    (M : VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P (fun k ↦ phase (σ k))
      (fun k ↦ A (σ k)) (fun k ↦ A' (σ k)) (fun k ↦ b (σ k)) (fun k ↦ b' (σ k)) (fun k ↦ h (σ k))
        (fun k ↦ Θ (σ k)) (fun k ↦ θ (σ k)) (fun k ↦ B (σ k)) (fun k ↦ G (σ k)) (fun k ↦ W (σ k))
          fun k ↦ w (σ k) where
  displacements := M.displacements.comp hσ
  symbolic := {
    frozen := M.symbolic.frozen
    smooth := M.symbolic.smooth
    exterior := M.symbolic.exterior
    metric k := M.symbolic.metric (σ k)
    drift k := M.symbolic.drift (σ k)
    phase_mem k := M.symbolic.phase_mem (σ k)
    hasDerivAt_phase k := M.symbolic.hasDerivAt_phase (σ k)
    scale_pos k := M.symbolic.scale_pos (σ k)
    hasDerivAt_scale k := M.symbolic.hasDerivAt_scale (σ k)
    scale_small e he := hσ.eventually (M.symbolic.scale_small e he) }
  deriv k := M.deriv (σ k)
  scales := {
    phase_smooth k := M.scales.phase_smooth (σ k)
    phase_mem k := M.scales.phase_mem (σ k)
    phase_deriv := M.scales.phase_deriv.imp fun _ hS ↦ ⟨hS.1, fun k ↦ hS.2 (σ k)⟩
    scale_smooth k := M.scales.scale_smooth (σ k)
    scale_pos k := M.scales.scale_pos (σ k)
    scale_deriv k := M.scales.scale_deriv (σ k)
    angle_smooth k := M.scales.angle_smooth (σ k)
    angle_deriv k := M.scales.angle_deriv (σ k) }
  angle k := M.angle (σ k)
  support k := M.support (σ k)

/-- The frozen metric is elliptic on the phase torus when the symbols are elliptic at the scale
zero. -/
theorem vanishCloseLowFrozenMetric_elliptic {c₁ : ℝ}
    (hL : ∀ θ ∈ torusPhaseSet, ∀ y v, c₁ * ‖v‖ ^ 2 ≤ ⟪v, L.b (0, (θ, y)) v⟫_ℝ) :
    ∀ q ∈ weylPhaseTorus, ∀ y v, c₁ * ‖v‖ ^ 2 ≤ ⟪v, vanishCloseLowFrozenMetric L (q, y) v⟫_ℝ :=
  fun _q hq y v ↦ hL _ (graphJoinChartPhase_mem_of_torus hq) y v

end NLW
