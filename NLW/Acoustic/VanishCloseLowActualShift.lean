module

import NLW.Scalar.WeylJointExtraction
public import NLW.Acoustic.GraphJoinRealizedLarge
public import NLW.Acoustic.VanishCloseLowActualRows
public import NLW.Acoustic.VanishCloseLowLimitFast
public import NLW.Acoustic.VanishCloseRowsEvolution
public import NLW.Scalar.AdjointTimeRebase

import all NLW.Acoustic.GraphJoinRealizedLarge
import NLW.Acoustic.VanishCloseFixedRowsTrial
import NLW.Acoustic.VanishCloseSlotCovPhase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translation in time of the slow pairings, and the scales of the trial

(8.1). The pairings of a sequence with the slow symbols do not change when the fields, the phases
and the scales are translated in time. For the trial the phases, the scales and the fast angles are
smooth: the phases rotate with bounded rates, the scales satisfy `H' = -δ H`, and the fast angles
rotate with rate `1 / H`.

* `vanishCloseLowSlowPairing_shift`: the translation of the slow pairings.
* `vanishCloseLowScales_trial`: the scales of the trial.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

/-- The slow pairings do not change under a translation in time. -/
theorem vanishCloseLowSlowPairing_shift {outer : ℝ} (hO : 0 < outer) (B : Metric₃) (a : ℝ)
    (phase : ℕ → ℝ → WeylPhaseAmbient) (H : ℕ → ℝ → ℝ) (X : ℕ → FT → ℂ) (q : WeylTestAmbient → ℝ)
    (n : ℕ) :
    vanishCloseLowSlowPairing hO B (fun n t ↦ phase n (t + a)) (fun n t ↦ H n (t + a))
      (fun n ↦ X n ∘ adjointTimeRebase a) q n = vanishCloseLowSlowPairing hO B phase H X q n := by
  let f : FT → ℂ := timeWeylShiftIntegral volume (evaluatedWeylJointAmplitude B
    (graphSourceCutoff hO (lt_add_one outer)) (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x)
      q (phase n) (H n) fun a ↦ max 1 (Real.log (1 / H n a))) (X n)
  exact congrArg Complex.re
    ((measurePreserving_adjointTimeRebase (volume : Measure Space) a).integral_comp
      (adjointTimeRebase a).toMeasurableEquiv.measurableEmbedding fun x ↦ f x * conj (X n x))

/-- The field `⟨ξ⟩ ŵ` of a translated function. -/
theorem rowsBracketField_adjointTimeRebase (a : ℝ) (v : CT → ℂ) :
    rowsBracketField (v ∘ adjointTimeRebase a) = rowsBracketField v ∘ adjointTimeRebase a := rfl

/-- The translated phase. -/
theorem graphJoinLargeRebasedPhase_add (rate : ℝ × ℝ) (L₁ L₂ a t : ℝ) :
    graphJoinLargeRebasedPhase rate L₁ L₂ 0 (t + a) = graphJoinLargeRebasedPhase rate L₁ L₂ a t := by
  unfold graphJoinLargeRebasedPhase
  rw [add_zero]

private theorem contDiff_phase (x L s : ℝ) : ContDiff ℝ ∞ fun a : ℝ ↦
    Complex.exp (↑(2 * Real.pi * ((a + s) * x / L)) * Complex.I) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (((contDiff_id.add contDiff_const).mul contDiff_const).div_const L))).mul contDiff_const).cexp

/-- The phases, the scales and the angles of the trial, translated in time. -/
theorem vanishCloseLowScales_trial (rate : ℝ × ℝ) (L₁ L₂ : ℝ) (s : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) :
    VanishCloseLowScales δ (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n))
      (fun n ↦ carrierScale (h n) δ) (fun n t ↦ Circle.exp (1 / (δ * carrierScale (h n) δ t))) := by
  have hp (n : ℕ) (t : ℝ) : 0 < carrierScale (h n) δ t := mul_pos (hh n) (Real.exp_pos _)
  have hH (n : ℕ) : ContDiff ℝ ∞ (carrierScale (h n) δ) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (carrierScale (h n) δ) (-δ * carrierScale (h n) δ t) t := by
    have h₁ := (((hasDerivAt_id t).const_mul (-δ)).exp).const_mul (h n)
    refine h₁.congr_deriv ?_
    change h n * (Real.exp (-δ * t) * (-δ * 1)) = -δ * (h n * Real.exp (-δ * t))
    ring
  have hne (n : ℕ) (t : ℝ) : δ * carrierScale (h n) δ t ≠ 0 := mul_ne_zero hδ.ne' (hp n t).ne'
  have hΘ (n : ℕ) : ContDiff ℝ ∞ fun t ↦ 1 / (δ * carrierScale (h n) δ t) :=
    contDiff_const.div (contDiff_const.mul (hH n)) (hne n)
  have hΘ' (n : ℕ) (t : ℝ) :
      HasDerivAt (fun t ↦ 1 / (δ * carrierScale (h n) δ t)) (carrierScale (h n) δ t)⁻¹ t := by
    have h₁ := ((hd n t).const_mul δ).inv (hne n t)
    have h₂ : (fun t ↦ 1 / (δ * carrierScale (h n) δ t)) = fun t ↦ (δ * carrierScale (h n) δ t)⁻¹ :=
      funext fun t ↦ one_div _
    rw [h₂]
    refine h₁.congr_deriv ?_
    have hne' := (hp n t).ne'
    field_simp
  have hflow (n : ℕ) := graphJoinLargeRebasedPhase_flow rate L₁ L₂ (s n)
  exact
    { phase_smooth := fun _ ↦ (contDiff_phase _ _ _).prodMk (contDiff_phase _ _ _)
      phase_mem := fun n t ↦ (hflow n t).1
      phase_deriv := ⟨_, isCompact_weylPhaseTorus.image
        (contDiff_slotCovPhaseField (2 * Real.pi * rate.1 / L₁, 2 * Real.pi * rate.2 / L₂)).continuous,
          fun n t ↦ ⟨_, (hflow n t).1, (hflow n t).2.deriv.symm⟩⟩
      scale_smooth := hH
      scale_pos := hp
      scale_deriv := hd
      angle_smooth := fun n ↦ by
        simp only [Circle.coe_exp]
        exact ((Complex.ofRealCLM.contDiff.comp (hΘ n)).mul contDiff_const).cexp
      angle_deriv := fun n t ↦ by
        simp only [Circle.coe_exp]
        refine (((hΘ' n t).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
        ring }

end NLW
