module

public import NLW.Acoustic.VanishCloseAssembleFaceBasic
public import NLW.Acoustic.VanishCloseLowActualSymbolic
public import NLW.Acoustic.VanishCloseLowPreSymbol
public import NLW.Acoustic.VanishCloseSymbolsCompare

import NLW.Acoustic.VanishCloseAssembleFacePositive
import NLW.Acoustic.VanishCloseLowActualFiniteTest
import NLW.Acoustic.VanishCloseLowPreMetricExtraction
import Mathlib.Tactic.Linarith

/-! # Tests of the low window against the weighted measures

Section 8.8, Lemma 8.11, and Section 8.11. The position measure and the current of the ray equation
are the measures of the extraction with the weights `⟨d, B d⟩` and `⟨d, B d⟩^{1/2}`, transported to
the frozen metric. Their integrals over the finite face against the tests of the low window are
integrals of `vanishCloseLowTest` over the carrier.

* `integral_vanishCloseFiniteMeasure_weighted`: the statement for an invariant weight.
* `integral_lowActual_assemblePosition`, `integral_lowActual_assembleCurrent`: the two weights.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ}

/-- Let `T` keep the directions and the two faces, and let `ϱ ≥ 0` be a weight with `ϱ ∘ T = ϱ`. A
test of the low window against the image of `ϱ μ` on the finite face is the integral of the test times the
weight against the image of `μ`. -/
theorem integral_vanishCloseFiniteMeasure_weighted {μ : Measure (Carrier outer)}
    (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) (hface : ∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    {T : (Carrier outer) → Carrier outer} (hT : Measurable T)
    (hTd : ∀ x, (T x).val.2.2.1 = x.val.2.2.1)
    (hTf : ∀ x : Carrier outer, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 →
      (T x).val.2.2.2.2 = 0 ∨ (T x).val.2.2.2.1 = 1)
    (ϱ : C(Carrier outer, ℝ)) (h₀ : ∀ x, 0 ≤ ϱ x) (hϱ : ∀ x, ϱ (T x) = ϱ x) {f : Ray → ℝ}
    (hf : Continuous f) (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    ∫ x, f x ∂vanishCloseFiniteMeasure outer ((assembleFaceWeighted μ ϱ).map T) (fun _ ↦ 1) =
      ∫ x : Carrier outer, vanishCloseLowTest f x * ϱ x ∂μ.map T := by
  have hdir₁ : ∀ᵐ x ∂μ.map T, ‖x.val.2.2.1‖ = 1 := by
    refine (ae_map_iff hT.aemeasurable (measurableSet_eq_fun ?_ measurable_const)).2
      (hdir.mono fun x hx ↦ (congrArg norm (hTd x)).trans hx)
    exact (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable
  have hface₁ : ∀ᵐ x ∂μ.map T, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
    refine (ae_map_iff hT.aemeasurable ?_).2 (hface.mono hTf)
    exact (measurableSet_eq_fun (continuous_snd.snd.snd.snd.comp continuous_subtypeVal).measurable
      measurable_const).union (measurableSet_eq_fun
        (continuous_snd.snd.snd.fst.comp continuous_subtypeVal).measurable measurable_const)
  have hac := assembleFaceWeighted_ac (μ.map T) ϱ
  have hm : Measurable fun x : Carrier outer ↦ ENNReal.ofReal (ϱ x) :=
    ϱ.continuous.measurable.ennreal_ofReal
  rw [← assembleFaceWeighted_map μ ϱ hT hϱ, integral_vanishCloseFiniteMeasure_test (hac hdir₁)
    (hac hface₁) hf hfs, assembleFaceWeighted, integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change (ENNReal.ofReal (ϱ x)).toReal * vanishCloseLowTest f x = vanishCloseLowTest f x * ϱ x
  rw [ENNReal.toReal_ofReal (h₀ x), mul_comm]

variable (L : GraphJoinPlateauLimitSymbols (outer + 1)) {Bcomp : Metric₃}

/-- The square of the ratio of the roots at a unit direction. -/
theorem vanishCloseGapMetricRatio_sq (hL : L.p₀ = 0) {x : Carrier outer} (hx : ‖x.val.2.2.1‖ = 1) :
    vanishCloseGapMetricRatio L x = √⟪x.val.2.2.1,
        vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∧
      vanishCloseGapMetricRatio L x ^ 2 = ⟪x.val.2.2.1,
        vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ := by
  have h₁ : vanishCloseGapMetricRatio L x = √⟪x.val.2.2.1,
      vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ := by
    rw [vanishCloseGapMetricRatio, vanishCloseQuad_of_unit _ hx, real_inner_comm, hL]
    rfl
  refine ⟨h₁, ?_⟩
  rw [h₁, Real.sq_sqrt]
  exact (Real.sqrt_pos.1 (h₁ ▸ vanishCloseGapMetricRatio_pos L x)).le

private theorem ratio_rescale (x : Carrier outer) :
    vanishCloseGapMetricRatio L (vanishCloseRescale L Bcomp x) = vanishCloseGapMetricRatio L x := by
  unfold vanishCloseGapMetricRatio
  rfl

variable (hB : Continuous Bcomp) {μ : Measure (Carrier outer)}
  (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)

include hB hdir

private theorem ae_unit_map : ∀ᵐ x ∂μ.map (vanishCloseRescale L Bcomp), ‖x.val.2.2.1‖ = 1 := by
  refine (ae_map_iff (measurable_vanishCloseRescale L hB).aemeasurable
    (measurableSet_eq_fun ?_ measurable_const)).2 hdir
  exact (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable

variable (hL : L.p₀ = 0) (hface : ∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
  {f : Ray → ℝ} (hf : Continuous f)
  (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})

include hL hface hf hfs

/-- The position measure `⟨d, B d⟩ μ` against a test of the low window. -/
theorem integral_lowActual_assemblePosition :
    ∫ x, f x ∂vanishCloseFiniteMeasure outer
        ((assembleFacePosition L μ).map (vanishCloseRescale L Bcomp)) (fun _ ↦ 1) =
      ∫ x : Carrier outer, vanishCloseLowTest f x * ⟪x.val.2.2.1,
        vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ
          ∂μ.map (vanishCloseRescale L Bcomp) := by
  let ϱ : C(Carrier outer, ℝ) :=
    ⟨fun x ↦ vanishCloseGapMetricRatio L x ^ 2, (continuous_vanishCloseGapMetricRatio L).pow 2⟩
  have h₁ : ∫ x, f x ∂vanishCloseFiniteMeasure outer
      ((assembleFaceWeighted μ ϱ).map (vanishCloseRescale L Bcomp)) (fun _ ↦ 1) =
        ∫ x : Carrier outer, vanishCloseLowTest f x * ϱ x ∂μ.map (vanishCloseRescale L Bcomp) :=
    integral_vanishCloseFiniteMeasure_weighted hdir hface (measurable_vanishCloseRescale L hB)
      (vanishCloseRescale_direction L Bcomp) (fun _ hx ↦ vanishCloseRescale_faces L Bcomp hx) ϱ
      (fun _ ↦ sq_nonneg _) (fun x ↦ congrArg (· ^ 2) (ratio_rescale L x)) hf hfs
  refine Eq.trans h₁ (integral_congr_ae ?_)
  filter_upwards [ae_unit_map L hB hdir] with x hx
  exact congrArg (vanishCloseLowTest f x * ·) (vanishCloseGapMetricRatio_sq L hL hx).2

/-- The current `⟨d, B d⟩^{1/2} μ` against a test of the low window. -/
theorem integral_lowActual_assembleCurrent :
    ∫ x, f x ∂vanishCloseFiniteMeasure outer
        ((assembleFaceWeighted μ (vanishCloseGapMetricRatio L)).map (vanishCloseRescale L Bcomp))
          (fun _ ↦ 1) =
      ∫ x : Carrier outer, vanishCloseLowTest f x * √⟪x.val.2.2.1,
        vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ
          ∂μ.map (vanishCloseRescale L Bcomp) := by
  let ϱ : C(Carrier outer, ℝ) :=
    ⟨vanishCloseGapMetricRatio L, continuous_vanishCloseGapMetricRatio L⟩
  have h₁ : ∫ x, f x ∂vanishCloseFiniteMeasure outer
      ((assembleFaceWeighted μ ϱ).map (vanishCloseRescale L Bcomp)) (fun _ ↦ 1) =
        ∫ x : Carrier outer, vanishCloseLowTest f x * ϱ x ∂μ.map (vanishCloseRescale L Bcomp) :=
    integral_vanishCloseFiniteMeasure_weighted hdir hface (measurable_vanishCloseRescale L hB)
      (vanishCloseRescale_direction L Bcomp) (fun _ hx ↦ vanishCloseRescale_faces L Bcomp hx) ϱ
      (fun x ↦ (vanishCloseGapMetricRatio_pos L x).le) (ratio_rescale L) hf hfs
  refine Eq.trans h₁ (integral_congr_ae ?_)
  filter_upwards [ae_unit_map L hB hdir] with x hx
  exact congrArg (vanishCloseLowTest f x * ·) (vanishCloseGapMetricRatio_sq L hL hx).1

end NLW
