module

public import NLW.Cauchy.ConeEquation
import NLW.Cauchy.CompactFamily
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Smoothness in the tip of a compact backward cone -/

public section

open Function
open scoped BoundedContinuousFunction ContDiff

namespace NLW

open ContinuousLinearMap

private noncomputable def coneRescale (z : UnitCone) : (ℝ × Space) →L[ℝ] (ℝ × Space) :=
  StrongDual.smulRightL ℝ (ℝ × Space) (ℝ × Space) (fst ℝ ℝ Space) z.val +
    (inr ℝ ℝ Space).comp (snd ℝ ℝ Space)

private theorem continuous_coneRescale : Continuous coneRescale :=
  ((StrongDual.smulRightL ℝ (ℝ × Space) (ℝ × Space) (fst ℝ ℝ Space)).continuous.comp
    continuous_subtypeVal).add continuous_const

private theorem coneRescale_apply (z : UnitCone) (q : ℝ × Space) :
    coneRescale z q = (q.1 * z.val.1, q.2 + q.1 • z.val.2) := by
  simp [coneRescale]
  exact Prod.ext (add_zero _) (add_comm _ _)

/-- The free wave on the fixed unit cone is smooth in the tip for the
supremum norm on continuous cone functions. -/
theorem contDiff_coneFree {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hu₁ : ContDiff ℝ ∞ u₁) : ContDiff ℝ ∞ (coneFree u₀ u₁ hu₀ hu₁) := by
  have h := contDiff_compactFamily_affine (A := coneRescale)
    (B := fun _ : UnitCone ↦ (0 : ℝ × Space))
    (freeWave_smooth_wave_data hu₀ hu₁).1 continuous_coneRescale continuous_const
  convert h using 1
  funext q
  ext z
  simp only [coneFree_apply, ContinuousMap.coe_mk, zero_add, coneRescale_apply, uncurry_apply_pair]

/-- Evaluation of a cone pullback at the tip returns the original field. -/
@[simp] theorem conePull_apply_coneTip (u : (ℝ × Space) →ᵇ ℝ) (q : ℝ × Space) :
    conePull u q coneTip = u q := by
  rw [conePull_apply]
  suffices h : (q.1 * (1 : ℝ), q.2 + q.1 • (0 : Space)) = q by exact congrArg u h
  exact Prod.ext (mul_one _) (by simp)

/-- Smoothness of the family of cone pullbacks implies smoothness of the
original field, by continuous linear evaluation at the cone tip. -/
theorem contDiffOn_of_conePull {u : (ℝ × Space) →ᵇ ℝ}
    {s : Set (ℝ × Space)} {n : ℕ∞ω} (hu : ContDiffOn ℝ n (conePull u) s) :
    ContDiffOn ℝ n (u : (ℝ × Space) → ℝ) s := by
  have heval := (ContinuousMap.evalCLM ℝ (M := ℝ) coneTip).contDiff (n := n)
  simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, conePull_apply_coneTip] using
    heval.comp_contDiffOn hu

end NLW
