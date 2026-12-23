module

public import NLW.Angular.GraphChain
public import NLW.Angular.SlowDerivative
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Second directional derivatives of angular means -/

public section

namespace NLW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A fixed directional derivative inherits every translation period of the original function. -/
theorem periodic_fderiv_apply {f : E → F} {p : E} (hf : Function.Periodic f p) (z : E) :
    Function.Periodic (fun x => fderiv ℝ f x z) p := by
  intro x
  change fderiv ℝ f (x + p) z = fderiv ℝ f x z
  rw [← fderiv_comp_add_right p, show (fun y => f (y + p)) = f from funext hf]

/-- The second directional derivative is homogeneous of degree two in its direction. -/
theorem graphSecond_smul (f : E → ℝ) (x w : E) (ε : ℝ) :
    graphSecond f x (ε • w) = ε ^ 2 * graphSecond f x w := by
  have hscale : (fun y => fderiv ℝ f y (ε • w)) = ε • (fun y => fderiv ℝ f y w) := by
    funext y
    exact map_smul (fderiv ℝ f y) ε w
  rw [graphSecond, hscale, fderiv_const_smul_field]
  change ε • fderiv ℝ (fun y => fderiv ℝ f y w) x (ε • w) = _
  simp only [map_smul, smul_eq_mul, graphSecond, pow_two, mul_assoc]

/-- Averaging a second derivative in a fixed mixed direction leaves the second derivative
of the angular mean in the slow direction, with the square of the slow scaling factor. -/
theorem angularMean_graphSecond_eq {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hf₁ : ∀ (a b : ℝ) (y : ℝ × ℝ), f ((a + 2 * Real.pi, b), y) = f ((a, b), y))
    (hf₂ : ∀ (a b : ℝ) (y : ℝ × ℝ), f ((a, b + 2 * Real.pi), y) = f ((a, b), y))
    (x v w : ℝ × ℝ) (ε : ℝ) :
    angularMean (fun θ => graphSecond f (θ, x) (v, ε • w)) =
      ε ^ 2 * graphSecond (fun y => angularMean (fun θ => f (θ, y))) x w := by
  let g := fun p => fderiv ℝ f p (v, ε • w)
  have hg : ContDiff ℝ 1 g :=
    (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hp₁ : Function.Periodic f ((2 * Real.pi, 0), 0) := by
    rintro ⟨⟨a, b⟩, y⟩
    simpa only [Prod.mk_add_mk, add_zero] using hf₁ a b y
  have hp₂ : Function.Periodic f ((0, 2 * Real.pi), 0) := by
    rintro ⟨⟨a, b⟩, y⟩
    simpa only [Prod.mk_add_mk, add_zero] using hf₂ a b y
  have hg₁ (a b : ℝ) (y : ℝ × ℝ) : g ((a + 2 * Real.pi, b), y) = g ((a, b), y) := by
    simpa only [Prod.mk_add_mk, add_zero] using periodic_fderiv_apply hp₁ (v, ε • w) ((a, b), y)
  have hg₂ (a b : ℝ) (y : ℝ × ℝ) : g ((a, b + 2 * Real.pi), y) = g ((a, b), y) := by
    simpa only [Prod.mk_add_mk, add_zero] using periodic_fderiv_apply hp₂ (v, ε • w) ((a, b), y)
  have hmean : (fun y => angularMean (fun θ => g (θ, y))) =
      fun y => fderiv ℝ (fun z => angularMean (fun θ => f (θ, z))) y (ε • w) :=
    funext fun y => angularMean_fderiv_eq_fderiv_angularMean (hf.of_le (by simp)) hf₁ hf₂ y v (ε • w)
  change angularMean (fun θ => fderiv ℝ g (θ, x) (v, ε • w)) = _
  rw [angularMean_fderiv_eq_fderiv_angularMean hg hg₁ hg₂, hmean]
  exact graphSecond_smul _ x w ε

end NLW
