module

public import NLW.Acoustic.GraphTrialActualPhase

import Mathlib.Analysis.SpecificLimits.Normed

/-! # Perturbation of the right inverse on the time line

Part of the proof of Theorem 3(ii) (Section 6.5). Two pieces are recorded.

* An abstract Neumann iteration: if `L₀ : Y → X` admits solutions with
  `‖φ‖_Y ≤ C ‖F‖_X` and `‖(L - L₀) φ‖_X ≤ η ‖φ‖_Y` with `C η ≤ 1/2`, then `L`
  admits solutions with bound `2 C`. The inverse of `L₀` need not be linear.
* The shift `γ` changes the phase linearization only by an operator of order
  one: the jet difference involves the value and the first chart derivatives
  of the variation alone. Only a pointwise bound for this difference is
  proved here; no `H^{m+1} → H^m` Sobolev bound is stated or proved.

Remark (not proved here): a change of the graph `ψ` alters the principal
coefficients, so this Neumann step is not expected to apply to it directly.
No derivative-loss estimate is proved in this module.
-/

public section

open Filter
open scoped Topology

namespace NLW

/-- Neumann iteration for an operator with a bounded (possibly nonlinear) solution map. This is the
perturbation step of Theorem 3(ii) for perturbations bounded from the solution space `Y` to the
source space `X`. -/
theorem exists_bounded_solution_of_small_perturbation
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L₀ L : Y →L[ℝ] X) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hCη : C * η ≤ 1 / 2)
    (hR : ∀ F, ∃ φ, L₀ φ = F ∧ ‖φ‖ ≤ C * ‖F‖)
    (hdiff : ∀ φ, ‖L φ - L₀ φ‖ ≤ η * ‖φ‖) (F : X) :
    ∃ φ, L φ = F ∧ ‖φ‖ ≤ 2 * C * ‖F‖ := by
  choose R hRL hRb using hR
  let r : ℕ → X := fun n ↦ Nat.rec F (fun _ x ↦ x - L (R x)) n
  have hr0 : r 0 = F := rfl
  have hrs (n : ℕ) : r (n + 1) = r n - L (R (r n)) := rfl
  have hstep (x : X) : ‖x - L (R x)‖ ≤ 1 / 2 * ‖x‖ := by
    have he : x - L (R x) = -(L (R x) - L₀ (R x)) := by rw [hRL]; abel
    rw [he, norm_neg]
    calc _ ≤ η * ‖R x‖ := hdiff _
      _ ≤ η * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hRb x) hη
      _ = (C * η) * ‖x‖ := by ring
      _ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hCη (norm_nonneg _)
  have hrn (n : ℕ) : ‖r n‖ ≤ (1 / 2 : ℝ) ^ n * ‖F‖ := by
    induction n with
    | zero => simp [hr0]
    | succ n ih =>
      rw [hrs]
      calc _ ≤ 1 / 2 * ‖r n‖ := hstep _
        _ ≤ 1 / 2 * ((1 / 2 : ℝ) ^ n * ‖F‖) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring
  let φ : ℕ → Y := fun n ↦ R (r n)
  have hφ (n : ℕ) : ‖φ n‖ ≤ C * ‖F‖ * (1 / 2 : ℝ) ^ n :=
    (hRb _).trans (by
      calc C * ‖r n‖ ≤ C * ((1 / 2 : ℝ) ^ n * ‖F‖) := mul_le_mul_of_nonneg_left (hrn n) hC
        _ = _ := by ring)
  have hg : Summable (fun n : ℕ ↦ C * ‖F‖ * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left _
  have hs : Summable φ := Summable.of_norm_bounded hg hφ
  refine ⟨∑' n, φ n, ?_, ?_⟩
  · have h1 := (L.hasSum hs.hasSum).tendsto_sum_nat
    have hpart (n : ℕ) : ∑ i ∈ Finset.range n, L (φ i) = F - r n := by
      induction n with
      | zero => simp [hr0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hrs]
        abel
    have hgeo : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖F‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const ‖F‖
    have hrt : Tendsto r atTop (𝓝 0) := squeeze_zero_norm hrn hgeo
    have h2 : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, L (φ i)) atTop (𝓝 F) := by
      have h3 : Tendsto (fun n ↦ F - r n) atTop (𝓝 (F - 0)) := tendsto_const_nhds.sub hrt
      rw [sub_zero] at h3
      exact h3.congr fun n ↦ (hpart n).symm
    exact tendsto_nhds_unique h1 h2
  · calc ‖∑' n, φ n‖ ≤ ∑' n, C * ‖F‖ * (1 / 2 : ℝ) ^ n := tsum_of_norm_bounded hg.hasSum hφ
      _ = 2 * C * ‖F‖ := by rw [tsum_mul_left, tsum_geometric_two]; ring

local notation "ST" => ℝ × Space
local notation "rate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

private theorem trialDegreeField_shifted_second' (γ : ℝ) (i j : Fin 4)
    {u : ST → ℝ} {z : ST} (hu : ContDiffAt ℝ 2 u z) :
    trialDegreeField γ (rate i) (trialChartDirection i) 1
      (trialDegreeField γ (rate j) (trialChartDirection j) 1 u) z =
      acousticFieldDeriv (trialChartDirection i) (acousticFieldDeriv (trialChartDirection j) u) z -
        γ * ((rate j) * acousticFieldDeriv (trialChartDirection i) u z +
          (rate i) * acousticFieldDeriv (trialChartDirection j) u z) +
        γ ^ 2 * (rate i) * (rate j) * u z := by
  have hdu : DifferentiableAt ℝ (acousticFieldDeriv (trialChartDirection j) u) z :=
    (hu.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply (differentiableAt_const _)
  have hd := (hu.differentiableAt (by simp)).hasFDerivAt.const_mul (γ * rate j)
  have he :
      acousticFieldDeriv (trialChartDirection i)
        (fun y ↦ acousticFieldDeriv (trialChartDirection j) u y - γ * (rate j) * u y) z =
        acousticFieldDeriv (trialChartDirection i) (acousticFieldDeriv (trialChartDirection j) u) z -
          γ * (rate j) * acousticFieldDeriv (trialChartDirection i) u z := by
    change fderiv ℝ (acousticFieldDeriv (trialChartDirection j) u -
      (fun y ↦ γ * (rate j) * u y)) z (trialChartDirection i z) = _
    rw [(hdu.hasFDerivAt.sub hd).fderiv]
    rfl
  unfold trialDegreeField
  simp only [Nat.cast_one, one_mul]
  rw [he]
  ring

/-- The shift `γ` in the phase linearization (Section 6.5, proof of Theorem 3(ii)) is a first-order
perturbation: the difference from the unshifted linearization is the frozen acoustic derivative
applied to a jet built from the value and the first chart derivatives of `u` only. -/
theorem graphTrialShiftedPhaseLinearization_sub_zero_shift (α δ γ : ℝ)
    (ψ₀ : ST → ℝ) {u : ST → ℝ} {z : ST} (hu : ContDiffAt ℝ 2 u z) :
    graphTrialShiftedPhaseLinearization α δ γ ψ₀ u z -
        graphTrialShiftedPhaseLinearization α δ 0 ψ₀ u z =
      fderiv ℝ (graphTrialAcousticJetMap α δ z)
        (trialDegreeJet δ rate trialChartDirection 0 ψ₀ z)
        (0, fun i ↦ -(γ * rate i * u z), fun i j ↦
          -(γ * (rate j * acousticFieldDeriv (trialChartDirection i) u z +
            rate i * acousticFieldDeriv (trialChartDirection j) u z)) +
            γ ^ 2 * rate i * rate j * u z) := by
  unfold graphTrialShiftedPhaseLinearization
  rw [← map_sub]
  congr 1
  simp only [trialDegreeJet]
  refine Prod.ext (sub_self _) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_))
  · change trialDegreeField γ (rate i) (trialChartDirection i) 1 u z -
      trialDegreeField 0 (rate i) (trialChartDirection i) 1 u z = _
    simp only [trialDegreeField, Nat.cast_one]
    ring
  · change trialDegreeField γ (rate i) (trialChartDirection i) 1
        (trialDegreeField γ (rate j) (trialChartDirection j) 1 u) z -
      trialDegreeField 0 (rate i) (trialChartDirection i) 1
        (trialDegreeField 0 (rate j) (trialChartDirection j) 1 u) z = _
    rw [trialDegreeField_shifted_second' γ i j hu, trialDegreeField_shifted_second' 0 i j hu]
    ring

/-- Pointwise first-order bound for the shift perturbation: it is controlled
by the frozen acoustic derivative times the value and first chart
derivatives of the variation. -/
theorem norm_graphTrialShiftedPhaseLinearization_sub_zero_shift_le (α δ γ : ℝ)
    (ψ₀ : ST → ℝ) {u : ST → ℝ} {z : ST} (hu : ContDiffAt ℝ 2 u z) :
    ‖graphTrialShiftedPhaseLinearization α δ γ ψ₀ u z -
        graphTrialShiftedPhaseLinearization α δ 0 ψ₀ u z‖ ≤
      ‖fderiv ℝ (graphTrialAcousticJetMap α δ z)
        (trialDegreeJet δ rate trialChartDirection 0 ψ₀ z)‖ *
      ‖((0 : ℝ), (fun i ↦ -(γ * rate i * u z) : Fin 4 → ℝ), fun i j ↦
          -(γ * (rate j * acousticFieldDeriv (trialChartDirection i) u z +
            rate i * acousticFieldDeriv (trialChartDirection j) u z)) +
            γ ^ 2 * rate i * rate j * u z)‖ := by
  rw [graphTrialShiftedPhaseLinearization_sub_zero_shift α δ γ ψ₀ hu]
  exact ContinuousLinearMap.le_opNorm _ _

end NLW
