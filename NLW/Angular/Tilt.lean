module

public import NLW.Angular.Determinant
import Mathlib.Tactic.Ring

/-!
# Pointwise graph trace of the flat angular residual

The real arguments are values at a graph point. Here `U = R(B)` and
`U1 = Rκ(B)`. Arguments ending in `AtB` are derivatives at fixed κ evaluated
at κ = B, and the graph trace formulas give the corresponding total derivatives.
-/

public section

namespace NLW

/-- The tilt coefficient `E` of the graph, the normal coefficient of (3.18). -/
@[expose] noncomputable def graphTilt (ε B U d0B : ℝ) (yB : ℝ × ℝ) : ℝ :=
  B - 1 / U - d0B / ε + planarNormSq yB / (4 * ε ^ 2)

/-- The chain-rule value of `D₀U` on the graph. -/
@[expose] def graphTraceD0U (d0RAtB U1 d0B : ℝ) : ℝ :=
  d0RAtB + U1 * d0B

/-- The two chain-rule components of `ε ∇_ω U` on the graph. -/
@[expose] def graphTraceYU (yRAtB : ℝ × ℝ) (U1 : ℝ) (yB : ℝ × ℝ) : ℝ × ℝ :=
  (yRAtB.1 + U1 * yB.1, yRAtB.2 + U1 * yB.2)

/-- The chain-rule value of `ε² Δ_ω (G(B))`, using `R = 2 Gκ` for the mixed and radial terms. -/
@[expose] noncomputable def graphTraceY2G (y2GAtB U U1 : ℝ)
    (yRAtB yB : ℝ × ℝ) (y2B : ℝ) : ℝ :=
  y2GAtB + planarDot yRAtB yB + U1 / 2 * planarNormSq yB + U / 2 * y2B

/-- The flat residual evaluated at `κ = B`, with its derivatives taken at fixed `κ`. -/
@[expose] noncomputable def flatGraphResidual (ε B U U1 L d0RAtB y2GAtB : ℝ) : ℝ :=
  d0RAtB / ε + (B - 1 / U) * U1 + 2 * L + y2GAtB / (2 * ε ^ 2)

/-- The exact graph trace identity (3.19), including the two negative angular terms.
-/
theorem flat_graph_residual_eq_tilt (ε B U U1 L d0RAtB d0B y2GAtB y2B : ℝ)
    (yRAtB yB : ℝ × ℝ) :
    flatGraphResidual ε B U U1 L d0RAtB y2GAtB =
      graphTilt ε B U d0B yB * U1 + graphTraceD0U d0RAtB U1 d0B / ε + 2 * L +
        graphTraceY2G y2GAtB U U1 yRAtB yB y2B / (2 * ε ^ 2) -
        U * y2B / (4 * ε ^ 2) - planarDot yB (graphTraceYU yRAtB U1 yB) / (2 * ε ^ 2) := by
  unfold flatGraphResidual graphTilt graphTraceD0U graphTraceY2G graphTraceYU
    planarDot planarNormSq
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The product-rule value of `ε² div_ω (U ∇_ω B)`, where `yU` is the total graph derivative. -/
@[expose] def graphTraceDivUYB (U : ℝ) (yU yB : ℝ × ℝ) (y2B : ℝ) : ℝ :=
  planarDot yU yB + U * y2B

/-- The angular product-rule rearrangement before averaging. -/
theorem graph_trace_angular_terms_eq_div (ε U y2B : ℝ) (yU yB : ℝ × ℝ) :
    -(U * y2B / (4 * ε ^ 2)) - planarDot yB yU / (2 * ε ^ 2) =
      U * y2B / (4 * ε ^ 2) - graphTraceDivUYB U yU yB y2B / (2 * ε ^ 2) := by
  unfold graphTraceDivUYB planarDot
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The residual in divergence form, ready for the periodic mean in (3.20). -/
theorem flat_graph_residual_eq_tilt_div (ε B U U1 L d0RAtB d0B y2GAtB y2B : ℝ)
    (yRAtB yB : ℝ × ℝ) :
    flatGraphResidual ε B U U1 L d0RAtB y2GAtB =
      graphTilt ε B U d0B yB * U1 + graphTraceD0U d0RAtB U1 d0B / ε + 2 * L +
        graphTraceY2G y2GAtB U U1 yRAtB yB y2B / (2 * ε ^ 2) +
        U * y2B / (4 * ε ^ 2) -
        graphTraceDivUYB U (graphTraceYU yRAtB U1 yB) yB y2B / (2 * ε ^ 2) := by
  rw [flat_graph_residual_eq_tilt ε B U U1 L d0RAtB d0B y2GAtB y2B yRAtB yB]
  have hdiv := graph_trace_angular_terms_eq_div ε U y2B (graphTraceYU yRAtB U1 yB) yB
  simp only [sub_eq_add_neg, add_assoc] at hdiv ⊢
  rw [hdiv]

end NLW
