module

public import NLW.Angular.GraphChain
public import NLW.Angular.Tilt

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # The pointwise graph identity (3.19)

The graph is `κ = B x`. The directions `D0`, `Y1`, and `Y2` act at fixed
`κ` on the flat residual and as total derivatives on functions of `x`.
-/

public section

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The flat residual on `κ = B x), expressed using total derivatives
of the graph traces `U = R(B)` and `G(B)`. -/
theorem flat_graph_identity {G R : ℝ × E → ℝ} {B : E → ℝ}
    (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R) (hB : ContDiff ℝ 2 B)
    (hGR : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (ε L : ℝ) (_hε : ε ≠ 0) (x D0 Y1 Y2 : E) :
    let U := R ∘ fun y => (B y, y)
    let U1 := fderiv ℝ R (B x, x) (1, 0)
    let yB := (fderiv ℝ B x Y1, fderiv ℝ B x Y2)
    let y2B := graphSecond B x Y1 + graphSecond B x Y2
    flatGraphResidual ε (B x) (U x) U1 L (fderiv ℝ R (B x, x) (0, D0))
      (graphSecond G (B x, x) (0, Y1) + graphSecond G (B x, x) (0, Y2)) =
      graphTilt ε (B x) (U x) (fderiv ℝ B x D0) yB * U1 +
        fderiv ℝ U x D0 / ε + 2 * L +
        (graphSecond (G ∘ fun y => (B y, y)) x Y1 +
          graphSecond (G ∘ fun y => (B y, y)) x Y2) / (2 * ε ^ 2) -
        U x * y2B / (4 * ε ^ 2) -
        planarDot yB (fderiv ℝ U x Y1, fderiv ℝ U x Y2) / (2 * ε ^ 2) := by
  dsimp only
  have hfirst (z : E) := fderiv_graph_apply (R := R) (B := B) (x := x) z
    (hR.differentiable (by simp) _) (hB.differentiable (by simp) _)
  have hvertical (p : ℝ × E) : fderiv ℝ G p (1, 0) = R p / 2 := by
    rw [hGR]
    ring
  rw [hfirst D0, hfirst Y1, hfirst Y2, graphSecond_comp_graph hG hB hvertical x Y1,
    graphSecond_comp_graph hG hB hvertical x Y2]
  simp only [Function.comp_apply]
  rw [flat_graph_residual_eq_tilt ε (B x) (R (B x, x))
    (fderiv ℝ R (B x, x) (1, 0)) L (fderiv ℝ R (B x, x) (0, D0))
    (fderiv ℝ B x D0) _ (graphSecond B x Y1 + graphSecond B x Y2)
    (fderiv ℝ R (B x, x) (0, Y1), fderiv ℝ R (B x, x) (0, Y2))
    (fderiv ℝ B x Y1, fderiv ℝ B x Y2)]
  simp only [graphTraceD0U, graphTraceYU, graphTraceY2G, planarDot, planarNormSq]
  ring

private theorem graph_trace_div_eq {U B : E → ℝ} {x : E} (Y1 Y2 : E)
    (hU : DifferentiableAt ℝ U x) (hB : ContDiffAt ℝ 2 B x) :
    fderiv ℝ (fun y => U y * fderiv ℝ B y Y1) x Y1 +
        fderiv ℝ (fun y => U y * fderiv ℝ B y Y2) x Y2 =
      graphTraceDivUYB (U x) (fderiv ℝ U x Y1, fderiv ℝ U x Y2)
        (fderiv ℝ B x Y1, fderiv ℝ B x Y2) (graphSecond B x Y1 + graphSecond B x Y2) := by
  have hdiff (z : E) : DifferentiableAt ℝ (fun y => fderiv ℝ B y z) x :=
    (hB.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
      (differentiableAt_const z)
  have hproduct (z : E) :
      fderiv ℝ (fun y => U y * fderiv ℝ B y z) x z =
        U x * graphSecond B x z + fderiv ℝ B x z * fderiv ℝ U x z := by
    rw [fderiv_fun_mul hU (hdiff z)]
    rfl
  rw [hproduct Y1, hproduct Y2]
  simp only [graphTraceDivUYB, planarDot]
  ring

/-- The same pointwise residual written with the directional divergence of `U ε ∇_ω B`, given by the
sum of the two derivatives of products. -/
theorem flat_graph_identity_div {G R : ℝ × E → ℝ} {B : E → ℝ}
    (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R) (hB : ContDiff ℝ 2 B)
    (hGR : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (ε L : ℝ) (hε : ε ≠ 0) (x D0 Y1 Y2 : E) :
    let U := R ∘ fun y => (B y, y)
    let U1 := fderiv ℝ R (B x, x) (1, 0)
    let yB := (fderiv ℝ B x Y1, fderiv ℝ B x Y2)
    let y2B := graphSecond B x Y1 + graphSecond B x Y2
    flatGraphResidual ε (B x) (U x) U1 L (fderiv ℝ R (B x, x) (0, D0))
      (graphSecond G (B x, x) (0, Y1) + graphSecond G (B x, x) (0, Y2)) =
      graphTilt ε (B x) (U x) (fderiv ℝ B x D0) yB * U1 +
        fderiv ℝ U x D0 / ε + 2 * L +
        (graphSecond (G ∘ fun y => (B y, y)) x Y1 +
          graphSecond (G ∘ fun y => (B y, y)) x Y2) / (2 * ε ^ 2) +
        U x * y2B / (4 * ε ^ 2) -
        (fderiv ℝ (fun y => U y * fderiv ℝ B y Y1) x Y1 +
          fderiv ℝ (fun y => U y * fderiv ℝ B y Y2) x Y2) / (2 * ε ^ 2) := by
  let U := R ∘ fun y => (B y, y)
  have hU : DifferentiableAt ℝ U x :=
    (hR.differentiable (by simp) (B x, x)).comp (f := fun y => (B y, y)) x
      ((hB.differentiable (by simp) x).prodMk differentiableAt_id)
  dsimp only
  rw [flat_graph_identity hG hR hB hGR ε L hε x D0 Y1 Y2,
    graph_trace_div_eq Y1 Y2 hU hB.contDiffAt]
  have hdiv := graph_trace_angular_terms_eq_div ε (U x)
    (graphSecond B x Y1 + graphSecond B x Y2)
    (fderiv ℝ U x Y1, fderiv ℝ U x Y2) (fderiv ℝ B x Y1, fderiv ℝ B x Y2)
  simp only [sub_eq_add_neg, add_assoc] at hdiv ⊢
  rw [hdiv]

end NLW
