module

public import NLW.Angular.InwardSelectedCoreMean
import all NLW.Angular.OutgoingMixedResidual
import NLW.Angular.OutgoingMixedResidual
import NLW.Angular.Mean
import NLW.Angular.TiltStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The mean over two angles of period one

Sections 4.2 and 4.5. On the lifted section the two angles have period one, in the charts of the
layer they have period `2 π` and are translated by the chart position. The mean over the angles of
period one is the mean over the angles of period `2 π` of the rescaled function. It is smooth in
parameters, and it is not changed by the translation.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ

/-- The mean over the two angles of period one. -/
@[expose] def outerSlowStartMean (f : Angles → ℝ) : ℝ := angularMean fun α ↦ f ((2 * Real.pi)⁻¹ • α)

/-- The mean of a smooth function is smooth in the parameter. -/
theorem contDiff_outerSlowStartMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Angles × E → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x ↦ outerSlowStartMean fun θ ↦ f (θ, x) :=
  contDiff_outgoing_angularMean (f := fun p : E × Angles ↦ f ((2 * Real.pi)⁻¹ • p.2, p.1))
    (hf.comp ((contDiff_snd.const_smul _).prodMk contDiff_fst))

/-- The mean of a function which is read from a function of period `2 π` in the translated angles. -/
theorem outerSlowStartMean_eq {f g : Angles → ℝ} (h₁ : ∀ t, Function.Periodic (fun s ↦ g (s, t)) (2 * Real.pi))
    (h₂ : ∀ s, Function.Periodic (fun t ↦ g (s, t)) (2 * Real.pi)) {c : Angles}
    (h : ∀ θ, f θ = g ((2 * Real.pi) • θ + c)) : outerSlowStartMean f = angularMean g := by
  have h₀ : 2 * Real.pi ≠ 0 := by positivity
  rw [← angularMean_phase_translate h₁ h₂ c]
  unfold outerSlowStartMean
  refine congrArg angularMean (funext fun α ↦ ?_)
  rw [h, smul_inv_smul₀ h₀]

theorem outerSlowStartMean_const_mul (c : ℝ) (f : Angles → ℝ) :
    outerSlowStartMean (fun θ ↦ c * f θ) = c * outerSlowStartMean f := angularMean_const_mul _ _

end NLW
