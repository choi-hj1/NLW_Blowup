module

public import NLW.Acoustic.VanishCloseHighFaceCarrier
public import NLW.Acoustic.VanishCloseHighFaceReadout
public import NLW.Acoustic.VanishCloseSymbolsCompare
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed readouts on the face `k = ∞` in the frozen magnitude

Section 8.9, (8.34), and Section 8.7, (8.13) on the face `k = ∞`. The limit measures of the failure
sequence use the comparison metric in their two magnitude slots, and `vanishCloseRescale` passes to
the frozen metric. It preserves the face `k = ∞`.

* `preimage_vanishCloseRescale_infiniteFace`: the rescaling preserves the face.
* `rescaled_map_vanishCloseRescale`: weighted images of rescaled measures.
* `GraphJoinFailureSequence.signed_infinite_readout_eq_zero`: a sum of the position measure against
  one function and of the current against another vanishes if the corresponding matrix function has
  symbols as in `VanishCloseInfiniteApprox`.
* `GraphJoinFailureSequence.diagonal_measures_eq_on_infiniteFace`: equality of the two diagonal
  measures on the face.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology NNReal ENNReal

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Rescale

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- The rescaling to the frozen metric preserves the face `k = ∞`. -/
theorem preimage_vanishCloseRescale_infiniteFace :
    vanishCloseRescale L Bcomp ⁻¹' graphJoinInfiniteFrequencyFace outer =
      graphJoinInfiniteFrequencyFace outer := by
  ext x
  have hf := vanishCloseFactor_pos L Bcomp x.val
  have hd := compactScaleMul_pos_denominator x.property.2.2.2.1 hf
  change compactScaleMul x.val.2.2.2.1 (vanishCloseFactor L Bcomp x.val) = 1 ↔ x.val.2.2.2.1 = 1
  rw [compactScaleMul, div_eq_one_iff_eq hd.ne']
  constructor
  · intro h
    linarith only [h]
  · intro h
    linarith only [h]

/-- The image on the face `k = ∞` of a rescaled measure with a weight. -/
theorem rescaled_map_vanishCloseRescale (hB : Continuous Bcomp) (μ : Measure (Carrier outer))
    {Y : Type*} [MeasurableSpace Y] {e : (Carrier outer) → Y} (he : Measurable e)
    {φ : (Carrier outer) → ℝ≥0} (hφ : Measurable φ) :
    logFaceRescaledMeasure (μ.map (vanishCloseRescale L Bcomp))
        (graphJoinInfiniteFrequencyFace outer) e φ =
      logFaceRescaledMeasure μ (graphJoinInfiniteFrequencyFace outer)
        (fun x ↦ e (vanishCloseRescale L Bcomp x)) fun x ↦ φ (vanishCloseRescale L Bcomp x) := by
  have hT := measurable_vanishCloseRescale L hB
  have hs : MeasurableSet (graphJoinInfiniteFrequencyFace outer) :=
    measurableSet_graphJoinInfiniteFrequencyFace
  refine Measure.ext fun A hA ↦ ?_
  unfold logFaceRescaledMeasure
  have heT : Measurable fun x ↦ e (vanishCloseRescale L Bcomp x) := he.comp hT
  rw [Measure.map_apply he hA, Measure.map_apply heT hA, withDensity_apply _ (he hA),
    withDensity_apply _ (heT hA), Measure.restrict_map hT hs,
    preimage_vanishCloseRescale_infiniteFace,
    setLIntegral_map (he hA) hφ.coe_nnreal_ennreal hT]
  rfl

end Rescale

section Weighted

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The integral against a weighted image. -/
theorem integral_logFaceRescaledMeasure {μ : Measure X} {s : Set X} {e : X → Y}
    (he : Measurable e) {φ : X → ℝ≥0} (hφ : Measurable φ) {t : Y → ℂ}
    (ht : AEStronglyMeasurable t ((μ.restrict s).map e)) :
    ∫ y, t y ∂logFaceRescaledMeasure μ s e φ = ∫ x in s, ((φ x : ℝ) : ℂ) * t (e x) ∂μ := by
  have hac : logFaceRescaledMeasure μ s e φ ≪ (μ.restrict s).map e :=
    (withDensity_absolutelyContinuous _ _).map he
  rw [logFaceRescaledMeasure, integral_map he.aemeasurable (ht.mono_ac hac),
    integral_withDensity_eq_integral_smul hφ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change ((φ x : ℝ) • t (e x) : ℂ) = _
  rw [Complex.real_smul]

end Weighted

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- (8.34) and (8.13): for functions `f`, `r` on the image of the face `k = ∞`, the integral of `f`
against the sum of the sign measures plus that of `r` against their difference vanishes, if the
matrix function with this readout has smooth symbols with small finite-scale pairings. -/
theorem signed_infinite_readout_eq_zero {Y : Type*} [MeasurableSpace Y] {e : (Carrier outer) → Y}
    (he : Measurable e) {φ : (Carrier outer) → ℝ≥0} (hφ : Measurable φ) {f r : Y → ℝ}
    (hf : ∀ j, AEStronglyMeasurable f
      (((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).map e))
    (hr : ∀ j, AEStronglyMeasurable r
      (((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).map e))
    (hfi : Integrable f (logFaceRescaledMeasure (S.μPlus + S.μMinus)
      (graphJoinInfiniteFrequencyFace outer) e φ))
    (hri : Integrable r (logFaceRescaledMeasure (S.μPlus + S.μMinus)
      (graphJoinInfiniteFrequencyFace outer) e φ))
    (happ : S.VanishCloseInfiniteApprox fun x ↦
      ((φ x : ℝ) : ℂ) • graphJoinCurrentReadoutMatrix (f (e x)) (r (e x))) :
    (∫ y, f y ∂logFaceRescaledMeasure (S.μPlus + S.μMinus)
        (graphJoinInfiniteFrequencyFace outer) e φ) +
      ((∫ y, r y ∂logFaceRescaledMeasure S.μPlus (graphJoinInfiniteFrequencyFace outer) e φ) -
        ∫ y, r y ∂logFaceRescaledMeasure S.μMinus (graphJoinInfiniteFrequencyFace outer) e φ) =
      0 := by
  have h := S.rescaled_trace_eq_signed_readouts (graphJoinInfiniteFrequencyFace outer) he φ hfi hri
  dsimp only at h
  rw [← h]
  let t (j : Fin 4) (y : Y) := Matrix.trace (graphJoinCurrentReadoutMatrix (f y) (r y) *
    weylPolarizationMatrix (Pi.single j 1))
  have ht (j : Fin 4) : AEStronglyMeasurable (t j)
      (((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).map e) := by
    let q (y : Y) : ℝ × ℝ := (f y, r y)
    have hq : AEStronglyMeasurable q
        (((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)).map e) := (hf j).prodMk (hr j)
    have h := (continuous_trace_graphJoinCurrentReadoutMatrix_mul
      (weylPolarizationMatrix (Pi.single j 1))).comp_aestronglyMeasurable hq
    exact h
  have hsmul (j : Fin 4) (x : Carrier outer) :
      Matrix.trace ((((φ x : ℝ) : ℂ) • graphJoinCurrentReadoutMatrix (f (e x)) (r (e x))) *
        weylPolarizationMatrix (Pi.single j 1)) = ((φ x : ℝ) : ℂ) * t j (e x) := by
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  have hm (j : Fin 4) : AEStronglyMeasurable (fun x ↦
      Matrix.trace ((((φ x : ℝ) : ℂ) • graphJoinCurrentReadoutMatrix (f (e x)) (r (e x))) *
        weylPolarizationMatrix (Pi.single j 1)))
      ((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)) := by
    simp only [hsmul]
    have h₁ : AEStronglyMeasurable (fun x ↦ ((φ x : ℝ) : ℂ))
        ((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)) :=
      (Complex.measurable_ofReal.comp hφ.coe_nnreal_real).aestronglyMeasurable
    have h₂ : AEStronglyMeasurable (fun x ↦ t j (e x))
        ((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)) :=
      (ht j).comp_aemeasurable he.aemeasurable
    exact h₁.mul h₂
  have key := S.vanishCloseInfinite_readout_eq_zero hm happ
  simp only [hsmul] at key
  have hj (j : Fin 4) := integral_logFaceRescaledMeasure he hφ (ht j)
  rw [← key, Finset.sum_congr rfl fun j _ ↦ hj j]

private theorem trace_diagonal (q : ℝ) (j : Fin 4) :
    Matrix.trace (((q : ℂ) • Matrix.diagonal ![(1 : ℂ), -1]) *
      weylPolarizationMatrix (Pi.single j 1)) = ((![q, -q, 0, 0] j : ℝ) : ℂ) := by
  fin_cases j <;> simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    weylPolarizationMatrix]

/-- (8.23): the two diagonal measures agree on the face `k = ∞`, if the symbols `q diag (1, -1)`
have small finite-scale pairings. -/
theorem diagonal_measures_eq_on_infiniteFace
    (h : ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q → S.VanishCloseInfiniteApprox fun x ↦
      ((q x.val : ℝ) : ℂ) • Matrix.diagonal ![(1 : ℂ), -1]) :
    (S.μ 0).restrict (graphJoinInfiniteFrequencyFace outer) =
      (S.μ 1).restrict (graphJoinInfiniteFrequencyFace outer) := by
  have hfin : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  refine measure_eq_of_smooth_carrier_tests fun q hq ↦ ?_
  have hqc : Continuous fun x : Carrier outer ↦ q x.val := hq.continuous.comp continuous_subtypeVal
  have hm (j : Fin 4) : Continuous fun x : Carrier outer ↦
      ((![q x.val, -q x.val, 0, 0] j : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp ?_
    refine (continuous_apply j).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    exacts [hqc, hqc.neg, continuous_const, continuous_const]
  have key := S.vanishCloseInfinite_readout_eq_zero
    (fun j ↦ by simpa only [trace_diagonal] using (hm j).aestronglyMeasurable) (h q hq)
  simp only [trace_diagonal, integral_complex_ofReal] at key
  rw [← Complex.ofReal_sum, Complex.ofReal_re, Fin.sum_univ_four] at key
  change (∫ x in graphJoinInfiniteFrequencyFace outer, q x.val ∂S.μ 0) +
    (∫ x in graphJoinInfiniteFrequencyFace outer, -q x.val ∂S.μ 1) +
    (∫ _ in graphJoinInfiniteFrequencyFace outer, (0 : ℝ) ∂S.μ 2) +
    (∫ _ in graphJoinInfiniteFrequencyFace outer, (0 : ℝ) ∂S.μ 3) = 0 at key
  rw [integral_neg, integral_zero, integral_zero] at key
  linarith only [key]

/-- On the face `k = ∞` the first diagonal measure is the sum of the two sign measures, if the two
diagonal measures agree there. -/
theorem position_eq_sum_on_infiniteFace
    (h : (S.μ 0).restrict (graphJoinInfiniteFrequencyFace outer) =
      (S.μ 1).restrict (graphJoinInfiniteFrequencyFace outer)) :
    (S.μ 0).restrict (graphJoinInfiniteFrequencyFace outer) =
      (S.μPlus + S.μMinus).restrict (graphJoinInfiniteFrequencyFace outer) := by
  rw [S.plus_add_minus, Measure.restrict_smul, Measure.restrict_add, ← h]
  refine Measure.ext fun A _ ↦ ?_
  rw [smul_apply, add_apply, ← two_mul, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  norm_num
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end GraphJoinFailureSequence

end NLW
