module

public import NLW.Acoustic.VanishCloseRowsBasic
public import NLW.Acoustic.VanishCloseFixedRowsLimit

import NLW.Acoustic.VanishCloseFixedRowsAssembly
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The covariance of the basic pair for converging coefficients

(8.1) and Lemma 8.2; Lemmas 8.8 and 8.9. For tests with bounded bracket norm, residual and saturated
velocity, the bounds of the pair and of its rate follow from the adjoint equation. With converging
coefficients the rows at fixed times are therefore available, and give the covariance at positive
slots.

* `vanishCloseFixedTimeRows_basic`: the rows at fixed times of the basic pair.
* `vanishClosePositiveSlotCovariance_basic_of_coefficients`: the covariance.
* `vanishCloseGapRatio_eq_fixedRows`: the ratios of the limiting symbols.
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

/-- The pair vanishes at a time at which the test vanishes in a neighborhood of the slice. -/
theorem rowsPair_basic_eq_zero_of_slice {η δ h t : ℝ} {D : Fin 3 → CT → ℝ} {v : CT → ℂ}
    (hout : ∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport v) :
    rowsPair (rowsBracketField v) (vanishClosePositiveTransport η (carrierScale h δ) D v) t = 0 := by
  have h₁ := scalarSpatialFourier_eq_zero_of_slice (u := v) (t := t)
    fun y ↦ image_eq_zero_of_notMem_tsupport (hout y)
  have h₂ := scalarSpatialFourier_eq_zero_of_slice (u := scalarTransport D v) (t := t)
    fun y ↦ image_eq_zero_of_notMem_tsupport fun hy ↦ hout y (tsupport_scalarTransport_subset D v hy)
  rw [rowsPair, rowsSlice_eq_zero (f := rowsBracketField v) fun x ↦ by rw [rowsBracketField, h₁, smul_zero],
    rowsSlice_eq_zero (f := vanishClosePositiveTransport η (carrierScale h δ) D v) fun x ↦ by
      rw [vanishClosePositiveTransport, h₂, smul_zero], map_zero, map_zero, add_zero]

private theorem fixedRows_lpNorm_restrict_pair_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemLp f 2 volume) (s : Set ℝ) :
    lpNorm f 2 (volume.restrict s) ≤ lpNorm f 2 volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- Lemma 8.8: the rows at fixed times of the basic pair, for converging coefficients and tests with
bounded bracket norm, residual and saturated velocity. The transition level of the cutoff `Π₁` is at
most a fixed multiple of the slot `a₀`. -/
theorem vanishCloseFixedTimeRows_basic {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {outer κ β r : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hB : FixedRowsFrame outer κ β B) (hb : FixedRowsLimit κ r b) {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1)
    {δ η c Wb : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hηc : 4 * η ≤ a₀ / Real.sqrt β)
    (hWb : 0 ≤ Wb) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    {phase : ℕ → ℝ → WeylPhaseAmbient} (hp : ∀ n t, phase n t ∈ weylPhaseTorus)
    (hpm : ∀ n, Measurable (phase n)) {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} (hco : FixedRowsCoefficients r b phase S D g)
    {v : ℕ → CT → ℂ} (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hc : ∀ n, HasCompactSupport (v n))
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
      ρ x = Real.sqrt (vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1)) (τ : ℕ → ℝ) :
    VanishCloseFixedTimeRows V hB.outer_pos B phase δ h
      (fun n ↦ rowsPair (rowsBracketField (v n))
        (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)))
      (fun n ↦ rowsPair (rowsFirstRate δ (h n) (v n)) (rowsSecondRate η δ (h n) (D n) (g n)
        (fun t ↦ V (1 / (δ * carrierScale (h n) δ t))) (v n))) τ f ρ a₀ := by
  obtain ⟨C, hC, hbd⟩ := exists_rowsPair_basic_bounds hη hη₁ δ c hWb
  have hVc (n : ℕ) : Continuous fun t ↦ V (1 / (δ * carrierScale (h n) δ t)) := V.continuous.comp
    (continuous_const.div (continuous_const.mul (continuous_scale (h n) δ))
      fun t ↦ (mul_pos hδ (scale_positive (hh n) δ t)).ne')
  have hsys (n : ℕ) := hbd (hh n) (hco.drift_smooth n) (hco.metric_smooth n) (hVc n) (hWc n) (hW n)
    (hv n) (hc n)
  have hK₀ : 0 ≤ K₀ := lpNorm_nonneg.trans (hsat 0)
  refine exists_vanishCloseFixedTimeRows (K := max (C * (K₀ + K₀ + K₀)) K₀) hV hB hb ha₀.1 ha₀.2 hη hη₁
    hηc hδ hh hh₀ hp hpm hco hv hc (fun n t ht hts ↦ rowsPair_basic_eq_zero_of_slice (hS n t ht.1 hts))
    (fun n ↦ ⟨(hsys n).2.1.restrict _, ?_⟩) (fun n ↦ (hsys n).2.2.1.restrict _)
    (fun n ↦ (hsat n).trans (le_max_right _ _)) hf hρ
  refine (fixedRows_lpNorm_restrict_pair_le (hsys n).2.1 _).trans ((hsys n).2.2.2.2.1.trans
    ((mul_le_mul_of_nonneg_left ?_ hC).trans (le_max_left _ _)))
  exact add_le_add (add_le_add (hbr n) (hres n)) (hsat n)

/-- Lemmas 8.8 and 8.9: the covariance at positive slots of the basic pair, for converging
coefficients and normalized tests whose residual tends to zero. The phase may start at a time shift
which depends on the sequence. No row is assumed. -/
theorem vanishClosePositiveSlotCovariance_basic_of_coefficients {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {outer κ β r : ℝ}
    {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : FixedRowsFrame outer κ β B)
    (hb : FixedRowsLimit κ r b) {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    (s : ℕ → ℝ) {δ η c Wb : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hηc : 4 * η ≤ a₀ / Real.sqrt β) (hWb : 0 ≤ Wb) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hh₀ : Tendsto h atTop (𝓝 0)) {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    (hco : FixedRowsCoefficients r b (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) S D g)
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    (hbr : ∀ n, adjointBracketNorm (v n) = 1)
    (hS : ∀ n t, 0 ≤ t → t ∉ S n → ∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport (v n))
    {W₀ : ℕ → CT → ℝ} (hWc : ∀ n, Continuous (W₀ n)) (hW : ∀ n x, v n x ≠ 0 → |W₀ n x| ≤ Wb)
    (hres : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator (D n) (g n)
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * V (1 / (δ * carrierScale (h n) δ x.1)) + W₀ n x)
      c (v n))) atTop (𝓝 0))
    (hsat : ∃ K, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ K) {f ρ : (Carrier outer) → ℝ}
    (hf : ∀ x : Carrier outer, f x = 2 * Real.pi *
      (Real.sqrt (vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1) /
        Real.sqrt (vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1)))
    (hρ : ∀ x : Carrier outer,
      ρ x = Real.sqrt (vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1)) :
    VanishClosePositiveSlotCovariance V hB.outer_pos B
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) (fun n ↦ carrierScale (h n) δ)
      (fun n ↦ vanishCloseGapAngle δ (h n)) (fun n ↦ rowsBracketField (v n))
      (fun n ↦ vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) f ρ a₀ := by
  obtain ⟨K₁, hK₁⟩ := hres.bddAbove_range
  obtain ⟨K₂, hK₂⟩ := hsat
  have hpm (n : ℕ) : Measurable (graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) := by
    have : Continuous (graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) := by
      unfold graphJoinLargeRebasedPhase
      fun_prop
    exact this.measurable
  refine vanishClosePositiveSlotCovariance_basic_of_adjoint hV hB.outer_pos hB.pos hB.smooth hB.lower
    rate L₁ L₂ s hδ hη hη₁ hWb hh hh₀ hv hbr hco.drift_smooth hco.metric_smooth hWc hW hres ⟨K₂, hK₂⟩
    fun τ _ ↦ ?_
  exact vanishCloseFixedTimeRows_basic (K₀ := max 1 (max K₁ K₂)) hV hB hb ha₀ hδ hη hη₁ hηc hWb hh hh₀
    (fun n t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ (s n) t) hpm hco (fun n ↦ (hv n).1)
    (fun n ↦ (hv n).2.1) hS (fun n ↦ (hbr n).le.trans (le_max_left _ _)) hWc hW
    (fun n ↦ (hK₁ (mem_range_self n)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun n ↦ (hK₂ n).trans ((le_max_right _ _).trans (le_max_right _ _))) hf hρ τ

/-- The two ratios of the limiting symbols in terms of the metric at the frozen radius. -/
theorem vanishCloseGapRatio_eq_fixedRows {outer κ β r : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : FixedRowsFrame outer κ β B)
    (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hb : FixedRowsLimit κ r fun x ↦ L.b (L.p₀, graphJoinChartPhase x.1, x.2)) (x : Carrier outer) :
    vanishCloseGapFrequencyRatio L B x = 2 * Real.pi *
        (Real.sqrt (vanishCloseQuad (L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1)) x.val.2.2.1) /
          Real.sqrt (vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1)) ∧
      vanishCloseGapMetricRatio L x =
        Real.sqrt (vanishCloseQuad (L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1)) x.val.2.2.1) := by
  refine ⟨?_, rfl⟩
  have hxp : x.val.1 ∈ weylPhaseTorus := x.property.1
  have hxd : ‖x.val.2.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property.2.2.1
  have h₁ : κ ≤ vanishCloseQuad (L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1)) x.val.2.2.1 :=
    le_vanishCloseQuad_of_le hB.le_one hxd (hb.lower _ hxp x.val.2.1 _)
  have h₂ : κ ≤ vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1 :=
    le_vanishCloseQuad_of_le hB.le_one hxd (by
      rw [real_inner_comm]
      exact hB.lower _ hxp x.val.2.1 _)
  have h₀ : 0 < vanishCloseRatio L B x.val :=
    Real.sqrt_pos.mpr (div_pos (hB.pos.trans_le h₁) (hB.pos.trans_le h₂))
  rw [vanishCloseGapFrequencyRatio, vanishCloseFactor, ite_eq_left h₀, vanishCloseRatio,
    Real.sqrt_div (hB.pos.le.trans h₁)]

end NLW
