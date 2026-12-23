module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring

/-! # Directional derivatives along a graph -/

public section

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate twice along the same fixed direction. -/
@[expose] noncomputable def graphSecond (f : E → ℝ) (x z : E) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y z) x z

private theorem map_graph_direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × E →L[ℝ] F) (b : ℝ) (z : E) :
    L (b, z) = L (0, z) + b • L (1, 0) := by
  have h : (b, z) = (0, z) + b • ((1, 0) : ℝ × E) := by
    ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul]

/-- The first directional derivative of a function restricted to the graph of `B`. -/
theorem fderiv_graph_apply {R : ℝ × E → ℝ} {B : E → ℝ} {x : E} (z : E)
    (hR : DifferentiableAt ℝ R (B x, x)) (hB : DifferentiableAt ℝ B x) :
    fderiv ℝ (R ∘ fun y => (B y, y)) x z =
      fderiv ℝ R (B x, x) (0, z) +
        fderiv ℝ R (B x, x) (1, 0) * fderiv ℝ B x z := by
  rw [(hR.hasFDerivAt.comp (f := fun y => (B y, y)) x
    (hB.hasFDerivAt.prodMk (hasFDerivAt_id x))).fderiv]
  change fderiv ℝ R (B x, x) (fderiv ℝ B x z, z) = _
  rw [map_graph_direction, smul_eq_mul, mul_comm (fderiv ℝ B x z)]

private theorem hasFDerivAt_fderiv_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {x : F} (w : F) (h : DifferentiableAt ℝ (fderiv ℝ f) x) :
    HasFDerivAt (fun y => fderiv ℝ f y w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
  (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x h.hasFDerivAt

/-- The second directional derivative is the horizontal second derivative plus the
mixed, vertical, and graph curvature terms, expressed using twice the vertical
derivative `R`. -/
theorem graphSecond_comp_graph {G R : ℝ × E → ℝ} {B : E → ℝ}
    (hG : ContDiff ℝ 2 G) (hB : ContDiff ℝ 2 B)
    (hGR : ∀ p, fderiv ℝ G p (1, 0) = R p / 2) (x z : E) :
    graphSecond (G ∘ fun y => (B y, y)) x z =
      graphSecond G (B x, x) (0, z) +
        fderiv ℝ R (B x, x) (0, z) * fderiv ℝ B x z +
        (fderiv ℝ R (B x, x) (1, 0) / 2) * (fderiv ℝ B x z) ^ 2 +
        (R (B x, x) / 2) * graphSecond B x z := by
  let u := fun y : E => (B y, y)
  let p := u x
  let e : ℝ × E := (1, 0)
  let w : ℝ × E := (0, z)
  let H := fderiv ℝ (fderiv ℝ G) p
  have hG' : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt_one
  have hB' : DifferentiableAt ℝ (fderiv ℝ B) x :=
    (hB.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt_one
  have hRform : R = fun q => 2 * fderiv ℝ G q e := by
    funext q
    change R q = 2 * fderiv ℝ G q (1, 0)
    rw [hGR]
    ring
  have hRderiv (v : ℝ × E) : fderiv ℝ R p v = 2 * H v e := by
    rw [hRform, ((hasFDerivAt_fderiv_eval e hG').const_mul 2).fderiv]
    rfl
  have hu := ((hB.differentiable (by simp) x).hasFDerivAt).prodMk (hasFDerivAt_id x)
  have hGu := hG'.hasFDerivAt.comp (f := u) x hu
  change HasFDerivAt (fun y => fderiv ℝ G (u y)) _ x at hGu
  have hv := (hasFDerivAt_fderiv_eval z hB').prodMk (hasFDerivAt_const z x)
  have hfirst : (fun y => fderiv ℝ (G ∘ u) y z) =
      fun y => fderiv ℝ G (u y) (fderiv ℝ B y z, z) := by
    funext y
    rw [((hG.differentiable (by simp) (u y)).hasFDerivAt.comp (f := u) y
      ((hB.differentiable (by simp) y).hasFDerivAt.prodMk (hasFDerivAt_id y))).fderiv]
    rfl
  have hsymm : H e w = H w e :=
    (hG.contDiffAt.isSymmSndFDerivAt (x := p) (by simp)).eq e w
  have hhorizontal : graphSecond G p w = H w w := by
    rw [graphSecond, (hasFDerivAt_fderiv_eval w hG').fderiv]
    rfl
  change graphSecond (G ∘ u) x z =
    graphSecond G p w + fderiv ℝ R p w * fderiv ℝ B x z +
      (fderiv ℝ R p e / 2) * (fderiv ℝ B x z) ^ 2 + (R p / 2) * graphSecond B x z
  rw [graphSecond, hfirst, (hGu.clm_apply hv).fderiv, hhorizontal, hRderiv, hRderiv]
  change fderiv ℝ G p (fderiv ℝ (fderiv ℝ B) x z z, 0) +
    H (fderiv ℝ B x z, z) (fderiv ℝ B x z, z) = _
  have hvertical (b : ℝ) : (b, 0) = b • e := by
    ext <;> simp [e]
  rw [hvertical, map_smul, map_graph_direction H]
  change fderiv ℝ (fderiv ℝ B) x z z * fderiv ℝ G p e +
    (H w (fderiv ℝ B x z, z) + fderiv ℝ B x z * H e (fderiv ℝ B x z, z)) = _
  rw [map_graph_direction (H w), map_graph_direction (H e), hsymm]
  simp only [smul_eq_mul]
  rw [show fderiv ℝ G p e = R p / 2 from hGR p, graphSecond,
    (hasFDerivAt_fderiv_eval z hB').fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  ring

end NLW
