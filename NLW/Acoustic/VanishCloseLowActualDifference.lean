module

public import NLW.Acoustic.VanishCloseAssembleFaceBasic
public import NLW.Acoustic.VanishCloseLowActualSymbolic
public import NLW.Acoustic.VanishCloseLowPreSymbol
public import NLW.Acoustic.VanishCloseSymbolsCompare

import NLW.Acoustic.VanishCloseLowActualWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The current of a basic extraction on the low window

Section 8.11 and Section 8.8, Lemma 8.11. Let `p - m` be the signed part of the matrix measure of an
extraction, that is `p + (μ₀ + μ₁) / 2 = m + μ₃ / 2`. On the tests of the low window the current
with the weight `⟨d, B d⟩ ^ (1 / 2)` in the frozen metric is the combination `(μ₃
- μ₀ - μ₁) / 2` of the polarizations.

* `integral_lowActual_current_difference`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1)) {Bcomp : Metric₃}

/-- The weighted test of the low window is continuous on the carrier. -/
private theorem continuous_weight (hL : ContDiff ℝ 8 L.b) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous fun x : Carrier outer ↦ vanishCloseLowTest f x * √⟪x.val.2.2.1,
      vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ := by
  have hd : Continuous fun x : Carrier outer ↦ x.val.2.2.1 :=
    continuous_snd.snd.fst.comp continuous_subtypeVal
  have hB : Continuous fun x : Carrier outer ↦ vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) :=
    (contDiff_vanishCloseLowFrozenMetric hL).continuous.comp
      ((continuous_fst.comp continuous_subtypeVal).prodMk
        (continuous_snd.fst.comp continuous_subtypeVal))
  exact ((contDiff_vanishCloseLowTest hf).continuous.comp continuous_subtypeVal).mul
    (hd.inner (hB.clm_apply hd)).sqrt

/-- Section 8.8, Lemma 8.11. The current of the pair `p`, `m` in the normalization of the metric
root, in terms of the polarizations of the extraction. -/
theorem integral_lowActual_current_difference (hB : Continuous Bcomp) (hL₀ : L.p₀ = 0)
    (hL : ContDiff ℝ 8 L.b) {μ : Fin 4 → Measure (Carrier outer)} (hμ : ∀ j, IsFiniteMeasure (μ j))
    {p m : Measure (Carrier outer)} [IsFiniteMeasure p] [IsFiniteMeasure m]
    (hpd : ∀ᵐ x ∂p, ‖x.val.2.2.1‖ = 1) (hpf : ∀ᵐ x ∂p, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (hmd : ∀ᵐ x ∂m, ‖x.val.2.2.1‖ = 1) (hmf : ∀ᵐ x ∂m, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)
    (hdiff : p + (1 / 2 : ℝ≥0) • (μ 0 + μ 1) = m + (1 / 2 : ℝ≥0) • μ 3) {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    let I := fun j ↦ ∫ x : Carrier outer, vanishCloseLowTest f x * √⟪x.val.2.2.1,
      vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ
        ∂(μ j).map (vanishCloseRescale L Bcomp)
    (∫ x, f x ∂vanishCloseFiniteMeasure outer
        ((assembleFaceCurrent L p m true).map (vanishCloseRescale L Bcomp)) fun _ ↦ 1) -
      ∫ x, f x ∂vanishCloseFiniteMeasure outer
        ((assembleFaceCurrent L p m false).map (vanishCloseRescale L Bcomp)) (fun _ ↦ 1) =
      (I 3 - I 0 - I 1) / 2 := by
  intro I
  let R := vanishCloseRescale L Bcomp
  have hR : Measurable R := measurable_vanishCloseRescale L hB
  let g : (Carrier outer) → ℝ := fun x ↦ vanishCloseLowTest f x * √⟪x.val.2.2.1,
    vanishCloseLowFrozenMetric L (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ
  have hg : Continuous g := continuous_weight L hL hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let Γ : (Carrier outer) → ℝ := fun x ↦ g (R x)
  have hΓ (ν : Measure (Carrier outer)) [IsFiniteMeasure ν] : Integrable Γ ν :=
    .of_bound (hg.measurable.comp hR).aestronglyMeasurable C (.of_forall fun x ↦ hC _ (mem_univ _))
  have hΦ (ν : Measure (Carrier outer)) : ∫ x, g x ∂ν.map R = ∫ x, Γ x ∂ν :=
    integral_map hR.aemeasurable hg.aestronglyMeasurable
  have h₁ : ∫ x, f x ∂vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m true).map R)
      (fun _ ↦ 1) = ∫ x, Γ x ∂p :=
    (integral_lowActual_assembleCurrent L hB hpd hL₀ hpf hf.continuous hfs).trans (hΦ p)
  have h₂ : ∫ x, f x ∂vanishCloseFiniteMeasure outer ((assembleFaceCurrent L p m false).map R)
      (fun _ ↦ 1) = ∫ x, Γ x ∂m :=
    (integral_lowActual_assembleCurrent L hB hmd hL₀ hmf hf.continuous hfs).trans (hΦ m)
  have hI (j : Fin 4) : I j = ∫ x, Γ x ∂μ j := hΦ (μ j)
  have hhalf (ν : Measure (Carrier outer)) :
      ∫ x, Γ x ∂((1 / 2 : ℝ≥0) • ν) = 1 / 2 * ∫ x, Γ x ∂ν := by
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    norm_num
  have h₀ := hμ 0
  have h₀' := hμ 1
  have h₀'' := hμ 3
  have hsum : (∫ x, Γ x ∂p) + 1 / 2 * ((∫ x, Γ x ∂μ 0) + ∫ x, Γ x ∂μ 1) =
      (∫ x, Γ x ∂m) + 1 / 2 * ∫ x, Γ x ∂μ 3 := by
    have h := congrArg (fun ν : Measure (Carrier outer) ↦ ∫ x, Γ x ∂ν) hdiff
    change ∫ x, Γ x ∂(p + (1 / 2 : ℝ≥0) • (μ 0 + μ 1)) =
      ∫ x, Γ x ∂(m + (1 / 2 : ℝ≥0) • μ 3) at h
    rwa [integral_add_measure (hΓ p) (hΓ _), integral_add_measure (hΓ m) (hΓ _), hhalf, hhalf,
      integral_add_measure (hΓ (μ 0)) (hΓ (μ 1))] at h
  refine (congrArg₂ (· - ·) h₁ h₂).trans ?_
  rw [hI, hI, hI]
  linarith only [hsum]

end NLW
