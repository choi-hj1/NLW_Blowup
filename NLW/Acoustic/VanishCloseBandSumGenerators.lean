module

public import NLW.Acoustic.VanishCloseBandSumTest
public import NLW.Acoustic.VanishCloseBandSumMeasure

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseLowPreHarmonic
import all NLW.Acoustic.VanishCloseSlotCovTime
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The root of the metric and the probes as factors of tests

Section 8.9: the orders of the metric root, its reciprocal and their time derivatives, and of the
probes; the size of the unscaled root, and the frequencies at which a probe vanishes when its symbol
vanishes for small compactified magnitudes.

* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.regular_root` and the similar statements.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.root_lower`: `λ ≥ √(min 1 κ) ⟨ξ⟩`.
* `GraphJoinFailureSequence.exists_probe_low`: probes vanish at low scaled frequencies.
* `GraphJoinFailureSequence.abs_bandSumProbe_le`: the size of a probe.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The common spatial set may be enlarged. -/
theorem mono {K' : Set Space} (hK' : IsCompact K') (h : K ⊆ K') :
    S.VanishCloseBandSumCoefficients K' D κ K₀ :=
  { hS with
    isCompact := hK'
    metric_exterior := fun m i j p hp ↦ hS.metric_exterior m i j p fun h' ↦ hp (h h')
    drift_exterior := fun m p hp ↦ hS.drift_exterior m p fun h' ↦ hp (h h') }

theorem regular_root : S.VanishCloseBandSumRegular 1 S.bandSumRoot := by
  obtain ⟨A, -, hA⟩ := hS.exists_symbol_jets
  exact ⟨fun m _ _ _ ↦ (hS.contDiff_root m).contDiffAt, A, fun m t _ ↦ (hA m t).1⟩

theorem regular_inv : S.VanishCloseBandSumRegular (-1) (fun m p ↦ (S.bandSumRoot m p)⁻¹) := by
  obtain ⟨A, -, hA⟩ := hS.exists_symbol_jets
  exact ⟨fun m _ _ _ ↦ ((hS.contDiff_root m).inv fun p ↦ (hS.root_pos m p).ne').contDiffAt, A,
    fun m t _ ↦ (hA m t).2.1⟩

theorem regular_root_time :
    S.VanishCloseBandSumRegular 1 (fun m ↦ vanishCloseBandSumTime (S.bandSumRoot m)) := by
  obtain ⟨A, -, hA⟩ := hS.exists_symbol_jets
  refine ⟨fun m _ _ _ ↦ (contDiff_vanishCloseBandSumTime (hS.contDiff_root m)).contDiffAt, A,
    fun m t _ ↦ ?_⟩
  have h : (fun w ↦ vanishCloseBandSumTime (S.bandSumRoot m) (t, w)) =
      fun w ↦ deriv (fun r ↦ S.bandSumRoot m (r, w)) t :=
    funext fun w ↦ vanishCloseBandSumTime_eq_deriv (hS.contDiff_root m).contDiffAt
  rw [h]
  exact (hA m t).2.2.1

/-- The time derivative of the reciprocal root has order minus one. -/
theorem regular_inv_time :
    S.VanishCloseBandSumRegular (-1) (fun m ↦ vanishCloseBandSumTime
      (fun p ↦ (S.bandSumRoot m p)⁻¹)) := by
  have h := ((hS.regular_inv.mul hS.regular_inv).mul hS.regular_root_time).const_mul (-1)
  rw [show (-1 : ℝ) + -1 + 1 = -1 by norm_num] at h
  refine h.congr fun m t _ w ↦ ?_
  have hd := ((hS.contDiff_root m).differentiable (by simp) (t, w)).hasFDerivAt
  have hi := (hasDerivAt_inv (hS.root_pos m (t, w)).ne').comp_hasFDerivAt (t, w) hd
  have he : (fun p ↦ (S.bandSumRoot m p)⁻¹) = (fun x : ℝ ↦ x⁻¹) ∘ S.bandSumRoot m := rfl
  unfold vanishCloseBandSumTime
  rw [he, hi.fderiv]
  change -(S.bandSumRoot m (t, w) ^ 2)⁻¹ * fderiv ℝ (S.bandSumRoot m) (t, w) (1, 0, 0) = _
  rw [pow_two, mul_inv]
  ring

/-- The root of the metric is at least a multiple of the bracket. -/
theorem root_lower (m : ℕ) (t : ℝ) (y ξ : Space) :
    √(min 1 κ) * J ξ ≤ S.bandSumRoot m (t, y, ξ) := by
  have hκ : 0 ≤ min 1 κ := le_min zero_le_one hS.elliptic_pos.le
  change _ ≤ graphMetricRoot (fun i j x ↦ S.metric (S.σ m) i j (t, x)) y
    ((2 * Real.pi : ℝ)⁻¹ • ξ)
  unfold japaneseBracket graphMetricRoot graphMetricQuadratic
  rw [← Real.sqrt_mul hκ]
  refine Real.sqrt_le_sqrt ?_
  have h := hS.metric_elliptic m (t, y) ((2 * Real.pi : ℝ)⁻¹ • ξ)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr Real.two_pi_pos).le, mul_pow] at h
  have hpi : (2 * Real.pi) ^ 2 * (κ * ((2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2)) = κ * ‖ξ‖ ^ 2 := by
    have := Real.two_pi_pos.ne'
    field_simp
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg (2 * Real.pi))
  rw [hpi] at h₁
  have h₂ : min 1 κ * ‖ξ‖ ^ 2 ≤ κ * ‖ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h₃ := min_le_left 1 κ
  rw [mul_add, mul_one]
  exact add_le_add h₃ (h₂.trans h₁)

end VanishCloseBandSumCoefficients

section Probe

variable (S) {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)

include hc hB hEll in
theorem regular_probe {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    S.VanishCloseBandSumRegular 0 (S.bandSumProbe q) := by
  obtain ⟨C, -, hC⟩ := S.exists_bandSumProbe_jets hc hB hEll hq
  exact ⟨fun m _ ht w ↦ S.contDiffAt_bandSumProbe hc hB hEll hq m ht w, C, fun m t _ ↦ hC m t⟩

include hc hB hEll in
theorem regular_probe_time {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    S.VanishCloseBandSumRegular 0 (fun m ↦ vanishCloseBandSumTime (S.bandSumProbe q m)) := by
  obtain ⟨C, -, hC⟩ := S.exists_bandSumProbe_time_jets hc hB hEll hq
  refine ⟨fun m t ht w ↦ ((S.contDiffAt_bandSumProbe hc hB hEll hq m ht w).fderiv_right
    (by simp)).clm_apply contDiffAt_const, C, fun m t ht ↦ ?_⟩
  have h : (fun w ↦ vanishCloseBandSumTime (S.bandSumProbe q m) (t, w)) =
      fun w ↦ deriv (fun r ↦ S.bandSumProbe q m (r, w)) t := funext fun w ↦
    vanishCloseBandSumTime_eq_deriv (S.contDiffAt_bandSumProbe hc hB hEll hq m ht w)
  rw [h]
  exact hC m t ht

/-- The time derivative of a probe vanishes for positions outside the ball of the extraction. -/
theorem bandSumProbe_time_eq_zero (q : WeylTestAmbient → ℝ) (m : ℕ) (t : ℝ) (y ξ : Space)
    (hy : y ∉ Metric.closedBall (0 : Space) (outer + 1)) :
    vanishCloseBandSumTime (S.bandSumProbe q m) (t, y, ξ) = 0 := by
  refine vanishCloseBandSumTime_eq_zero ?_
  filter_upwards [((continuous_fst.comp continuous_snd).continuousAt (x := ((t, y, ξ) : PT))).eventually
    (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy)] with p hp
  exact S.bandSumProbe_eq_zero q m p.1 p.2.1 p.2.2 hp

/-- The value of a probe is at most the supremum of its symbol on the carrier. -/
theorem abs_bandSumProbe_le {q : WeylTestAmbient → ℝ} {A : ℝ}
    (hA : ∀ x ∈ weylPolynomialTestSet (outer + 1) (Metric.closedBall (0 : Space) 1), |q x| ≤ A)
    (hA₀ : 0 ≤ A) (m : ℕ) (p : PT) : |S.bandSumProbe q m p| ≤ A := by
  obtain ⟨t, y, ξ⟩ := p
  by_cases hy : y ∈ Metric.closedBall (0 : Space) (outer + 1)
  · obtain ⟨_, _, _, hχ, _⟩ := graph_source_cutoff_spec houter (lt_add_one outer)
    obtain ⟨_, _, _, hρ, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
    have hk : 0 ≤ S.bandScale m t * Real.sqrt (1 +
        ⟪ξ, lowPreRadianMetric Bcomp ((S.bandPhase m t).1, y) ξ⟫_ℝ) :=
      mul_nonneg (S.bandScale_pos m t).le (Real.sqrt_nonneg _)
    have hN : 0 ≤ S.bandSumLog m t := zero_le_one.trans (S.one_le_bandSumLog m t)
    have hq := hA ((S.bandPhase m t).1, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates (S.bandScale m t *
      Real.sqrt (1 + ⟪ξ, lowPreRadianMetric Bcomp ((S.bandPhase m t).1, y) ξ⟫_ℝ))
        (S.bandSumLog m t))
      ⟨(graphJoinLargeRebasedPhase_flow rate L₁ L₂ (S.s (S.σ m)) t).1, hy, by
        rw [mem_closedBall_zero_iff]
        exact norm_direction_le_one ξ,
        div_one_add_mem hk, div_one_add_mem (div_nonneg hk hN)⟩
    have h₁ := hρ ((2 * Real.pi)⁻¹ • ξ)
    have h₂ := hχ y
    have h₃ : (0 : ℝ) ≤ 1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • ξ) :=
      sub_nonneg.mpr h₁.2
    rw [bandSumProbe_eq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h₃ 2), abs_of_nonneg h₂.1]
    have h₄ : (1 - graphSourceCutoff zero_lt_one one_lt_two ((2 * Real.pi)⁻¹ • ξ)) ^ 2 ≤ 1 :=
      pow_le_one₀ h₃ (sub_le_self _ h₁.1)
    exact (mul_le_of_le_one_left (mul_nonneg h₂.1 (abs_nonneg _)) h₄).trans
      ((mul_le_of_le_one_left (abs_nonneg _) h₂.2).trans hq)
  · rw [S.bandSumProbe_eq_zero q m t y ξ hy, abs_zero]
    exact hA₀

/-- The comparison metric is bounded on the carrier, so the magnitude slot is at most a multiple of
the scaled bracket. -/
theorem exists_probe_low (hB : ContDiff ℝ ∞ Bcomp) : ∃ M ≥ (1 : ℝ),
    ∀ (q : WeylTestAmbient → ℝ) (R : ℝ), 0 ≤ R →
      (∀ x : WeylTestAmbient, x.2.2.2.1 ≤ R / (1 + R) → q x = 0) → ∀ m t y ξ,
        S.bandScale m t * J ξ < R / M → S.bandSumProbe q m (t, y, ξ) = 0 := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_weylPhaseTorus.prod
    (isCompact_closedBall (0 : Space) (outer + 1))).exists_bound_of_continuousOn
      (contDiff_lowPreRadianMetric hB).continuous.continuousOn
  let M₁ := max M₀ 0
  have hM₁ : 0 ≤ M₁ := le_max_right _ _
  let M := √(1 + M₁)
  have hM : 1 ≤ M := Real.one_le_sqrt.mpr (le_add_of_nonneg_right hM₁)
  refine ⟨M, hM, fun q R hR hq m t y ξ h ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : Space) (outer + 1)
  · have hp := (graphJoinLargeRebasedPhase_flow rate L₁ L₂ (S.s (S.σ m)) t).1
    let L := lowPreRadianMetric Bcomp ((S.bandPhase m t).1, y)
    have hL : ‖L‖ ≤ M₁ := (hM₀ ((S.bandPhase m t).1, y) ⟨hp, hy⟩).trans (le_max_left _ _)
    have hin : ⟪ξ, L ξ⟫_ℝ ≤ M₁ * ‖ξ‖ ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      have h₁ := (L.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg ξ))
      exact (mul_le_mul_of_nonneg_left h₁ (norm_nonneg ξ)).trans_eq (by ring)
    have hroot : √(1 + ⟪ξ, L ξ⟫_ℝ) ≤ M * J ξ := by
      unfold M japaneseBracket
      rw [← Real.sqrt_mul (add_nonneg zero_le_one hM₁)]
      refine Real.sqrt_le_sqrt ?_
      have h₂ : (1 + M₁) * (1 + ‖ξ‖ ^ 2) = 1 + M₁ * ‖ξ‖ ^ 2 + (M₁ + ‖ξ‖ ^ 2) := by ring
      rw [h₂]
      have h₃ := add_nonneg hM₁ (sq_nonneg ‖ξ‖)
      linarith only [hin, h₃]
    have hH := S.bandScale_pos m t
    let k := S.bandScale m t * √(1 + ⟪ξ, L ξ⟫_ℝ)
    have hk₀ : 0 ≤ k := mul_nonneg hH.le (Real.sqrt_nonneg _)
    have hkR : k ≤ R := by
      have h₁ := mul_le_mul_of_nonneg_left hroot hH.le
      have h₂ := (lt_div_iff₀ (zero_lt_one.trans_le hM)).mp h
      linarith only [h₁, h₂]
    have hu : k / (1 + k) ≤ R / (1 + R) := by
      rw [div_le_div_iff₀ (by linarith only [hk₀]) (by linarith only [hR])]
      linarith only [hkR]
    have hz : q ((S.bandPhase m t).1, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates k (S.bandSumLog m t)) = 0 :=
      hq _ hu
    rw [bandSumProbe_eq]
    change _ * (_ * q ((S.bandPhase m t).1, y, ‖ξ‖⁻¹ • ξ,
      twoScaleCoordinates k (S.bandSumLog m t))) = 0
    rw [hz, mul_zero, mul_zero]
  · exact S.bandSumProbe_eq_zero q m t y ξ hy

end Probe
end GraphJoinFailureSequence
end NLW
