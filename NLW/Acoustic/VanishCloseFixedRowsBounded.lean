module

public import NLW.Acoustic.VanishCloseFixedRowsBasic

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseRowsBasic
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The covariance of the pair for tests with bounded norms

Lemmas 8.8 and 8.9. The normalization of the bracket norm is replaced by a bound, and the residual
only needs to be bounded. This is the form for the rebased failure sequence, which is normalized in
the norm with all three terms, and whose phase starts at a time shift.

* `memLp_fixedRows_basic`: the two fields of the pair are square integrable.
* `vanishClosePositiveSlotCovariance_basic_of_bounded`: the covariance.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The two fields of the basic pair are measurable and square integrable. -/
theorem memLp_fixedRows_basic {η δ h : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hh : 0 < h)
    {D : Fin 3 → CT → ℝ} (hD : ∀ i, ContDiff ℝ ∞ (D i)) {v : CT → ℂ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    (Measurable (rowsBracketField v) ∧ MemLp (rowsBracketField v) 2 MST) ∧
      Measurable (vanishClosePositiveTransport η (carrierScale h δ) D v) ∧
        MemLp (vanishClosePositiveTransport η (carrierScale h δ) D v) 2 MST := by
  refine ⟨⟨rowsMultiplier_bracket.measurable.smul
    (memLp_scalarSpatialFourier_of_continuous hv.continuous hc).1,
    (scalarBracketFrequency_plancherel hv hc).1⟩, ?_⟩
  obtain ⟨_, _, hcut⟩ := exists_rowsCutoff_bounds hη hη₁ δ
  obtain ⟨hcb, hcm⟩ := hcut hh
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have := memLp_time_mul_scalarSpatialFourier hT.1.continuous hT.2 (k := fun _ ↦ 1) continuous_const
    (m := fun z : ST ↦ rowsCutoff η δ h z.1 z.2) hcm.measurable fun z ↦ (hcb z.1 z.2).1
  simp only [one_mul] at this
  exact ⟨this.1, this.2.2⟩

/-- Lemmas 8.8 and 8.9: the covariance at positive slots of the pair `(Op(λ_b) w, Π₁ D w)` for
converging coefficients and tests with bounded bracket norm, residual and saturated velocity. The
phase may start at a time shift which depends on the sequence. -/
theorem vanishClosePositiveSlotCovariance_basic_of_bounded {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {outer κ β r : ℝ}
    {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : FixedRowsFrame outer κ β B)
    (hb : FixedRowsLimit κ r b) {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    (s : ℕ → ℝ) {δ η c Wb : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hηc : 4 * η ≤ a₀ / Real.sqrt β) (hWb : 0 ≤ Wb) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh₀ : Tendsto h atTop (𝓝 0)) {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    (hco : FixedRowsCoefficients r b (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) S D g)
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hS : ∀ n t, 0 ≤ t → t ∉ S n → ∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport (v n)) {K₀ : ℝ}
    (hbr : ∀ n, adjointBracketNorm (v n) ≤ K₀)
    {W₀ : ℕ → CT → ℝ} (hWc : ∀ n, Continuous (W₀ n)) (hW : ∀ n x, v n x ≠ 0 → |W₀ n x| ≤ Wb)
    (hres : ∀ n, scalarL2Norm (scalarShiftedOperator (D n) (g n)
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * V (1 / (δ * carrierScale (h n) δ x.1)) + W₀ n x)
      c (v n)) ≤ K₀)
    (hsat : ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ K₀) {f ρ : (Carrier outer) → ℝ}
    (hf : ∀ x : Carrier outer, f x = 2 * Real.pi *
      (Real.sqrt (vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1) /
        Real.sqrt (vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1)))
    (hρ : ∀ x : Carrier outer,
      ρ x = Real.sqrt (vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1)) :
    VanishClosePositiveSlotCovariance V hB.outer_pos B
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) (fun n ↦ carrierScale (h n) δ)
      (fun n ↦ vanishCloseGapAngle δ (h n)) (fun n ↦ rowsBracketField (v n))
      (fun n ↦ vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) f ρ a₀ := by
  obtain ⟨X, hX, hXd⟩ := exists_hasDerivAt_graphJoinLargeRebasedPhase rate L₁ L₂
  have hpm (n : ℕ) : Measurable (graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hXd (s n) t).continuousAt).measurable
  obtain ⟨C, hC, hbd⟩ := exists_rowsPair_basic_bounds hη hη₁ δ c hWb
  have hVc (n : ℕ) : Continuous fun t ↦ V (1 / (δ * carrierScale (h n) δ t)) := V.continuous.comp
    (continuous_const.div (continuous_const.mul (scale_continuous (h n) δ))
      fun t ↦ (mul_pos hδ (scale_pos (hh n) δ t)).ne')
  have hsys (n : ℕ) := hbd (hh n) (hco.drift_smooth n) (hco.metric_smooth n) (hVc n) (hWc n) (hW n)
    (hv n).1 (hv n).2.1
  choose τ hτ hτ₀ using fun n ↦ exists_rowsPair_basic_eq_zero (η := η) (δ := δ) (h := h n) (D := D n)
    (hv n).2.1 fun x hx ↦ ((hv n).2.2 x hx).1
  have hrow := vanishCloseFixedTimeRows_basic hV hB hb ha₀ hδ hη hη₁ hηc hWb hh hh₀
    (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) t) hpm hco (fun n ↦ (hv n).1)
    (fun n ↦ (hv n).2.1) hS hbr hWc hW hres hsat hf hρ τ
  have hfld (n : ℕ) := memLp_fixedRows_basic (δ := δ) hη hη₁ (hh n) (hco.drift_smooth n) (hv n).1
    (hv n).2.1
  have hsum (n : ℕ) := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hbr n) (hres n)) (hsat n)) hC
  exact vanishClosePositiveSlotCovariance_of_rows_varying_phase hV hB.outer_pos hB.pos hB.smooth
    hB.lower hX (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) t)
    (fun n t ↦ hXd (s n) t) hδ hh hh₀
    (fun n ↦ (hfld n).1.1) (fun n ↦ (hfld n).2.1) (fun n ↦ (hfld n).1.2) (fun n ↦ (hfld n).2.2) hτ
    (F := fun n ↦ rowsPair (fun _ ↦ 0) (rowsSecondForcing η δ (h n) (D n) (g n)
      (fun t ↦ V (1 / (δ * carrierScale (h n) δ t))) (W₀ n) c (v n)))
    (fun n ↦ (hsys n).1) hτ₀
    (fun n t _ ↦ hasDerivAt_rowsPair_basic hη hη₁ (hh n) (hco.drift_smooth n) (hco.metric_smooth n)
      (hVc n) (hv n).1 (hv n).2.1 t)
    (fun n ↦ (hsys n).2.2.1.restrict _) (fun n ↦ (hsys n).2.2.2.1.restrict _)
    (K := C * (K₀ + K₀ + K₀))
    (fun n ↦ ⟨(lpNorm_restrict_le (hsys n).2.1 _).trans ((hsys n).2.2.2.2.1.trans (hsum n)),
      (lpNorm_restrict_le (hsys n).2.2.2.1 _).trans ((hsys n).2.2.2.2.2.trans (hsum n))⟩) hrow

end NLW
