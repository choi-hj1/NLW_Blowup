module

public import NLW.Acoustic.GraphJoinRealizedLarge

import all NLW.Acoustic.GraphJoinRealizedLarge
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # The flow of the rebased phase

Lemma 8.9. The slow phase of the basic and of the failure sequences is an integral curve of a linear
vector field on the phase torus. This is the hypothesis on the phase in the uniform slow time
derivatives of the quantized tests.
-/

public section

noncomputable section

open scoped ContDiff

namespace NLW

/-- The vector field rotating the two phases with angular velocities `c.1` and `c.2`. -/
@[expose] def slotCovPhaseField (c : ℝ × ℝ) (z : WeylPhaseAmbient) : WeylPhaseAmbient :=
  ((c.1 * Complex.I : ℂ) * z.1, (c.2 * Complex.I : ℂ) * z.2)

theorem contDiff_slotCovPhaseField (c : ℝ × ℝ) : ContDiff ℝ ∞ (slotCovPhaseField c) :=
  (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)

private theorem hasDerivAt_slotCov_phase (s x L t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ Complex.exp (↑(2 * Real.pi * ((a + s) * x / L)) * Complex.I))
      ((↑(2 * Real.pi * x / L) * Complex.I) *
        Complex.exp (↑(2 * Real.pi * ((t + s) * x / L)) * Complex.I)) t := by
  have h₁ : HasDerivAt (fun a : ℝ ↦ 2 * Real.pi * ((a + s) * x / L)) (2 * Real.pi * x / L) t := by
    refine ((((hasDerivAt_id t).add_const s).mul_const x).div_const L
      |>.const_mul (2 * Real.pi)).congr_deriv ?_
    ring
  refine ((h₁.ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
  exact mul_comm _ _

/-- The rebased phase curve lies in the phase torus and follows a smooth vector field. -/
theorem graphJoinLargeRebasedPhase_flow (rate : ℝ × ℝ) (L₁ L₂ s t : ℝ) :
    graphJoinLargeRebasedPhase rate L₁ L₂ s t ∈ weylPhaseTorus ∧
      HasDerivAt (graphJoinLargeRebasedPhase rate L₁ L₂ s)
        (slotCovPhaseField (2 * Real.pi * rate.1 / L₁, 2 * Real.pi * rate.2 / L₂)
          (graphJoinLargeRebasedPhase rate L₁ L₂ s t)) t :=
  ⟨graph_join_large_rebased_phase_mem rate L₁ L₂ s t,
    (hasDerivAt_slotCov_phase s rate.1 L₁ t).prodMk (hasDerivAt_slotCov_phase s rate.2 L₂ t)⟩

end NLW
