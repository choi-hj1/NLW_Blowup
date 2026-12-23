module

public import NLW.Angular.GraphMean

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The averaged flat residual on an angular graph -/

public section

namespace NLW

/-- The mean flat residual on `κ = B(θ, x)` in (3.20). The derivatives on the left are at fixed `κ`.
The slow derivatives on the right act on the angular means of the graph trace of `G` and the two
flux components. -/
theorem angularMean_flat_graph_residual
    {G R : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ} {B : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R) (hB : ContDiff ℝ 2 B)
    (hGR : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (hRnz : ∀ y, R (B y, y) ≠ 0)
    (hG₁ : ∀ (κ a b : ℝ) (y : ℝ × ℝ), G (κ, ((a + 2 * Real.pi, b), y)) = G (κ, ((a, b), y)))
    (hG₂ : ∀ (κ a b : ℝ) (y : ℝ × ℝ), G (κ, ((a, b + 2 * Real.pi), y)) = G (κ, ((a, b), y)))
    (hR₁ : ∀ (κ a b : ℝ) (y : ℝ × ℝ), R (κ, ((a + 2 * Real.pi, b), y)) = R (κ, ((a, b), y)))
    (hR₂ : ∀ (κ a b : ℝ) (y : ℝ × ℝ), R (κ, ((a, b + 2 * Real.pi), y)) = R (κ, ((a, b), y)))
    (hB₁ : ∀ (a b : ℝ) (y : ℝ × ℝ), B ((a + 2 * Real.pi, b), y) = B ((a, b), y))
    (hB₂ : ∀ (a b : ℝ) (y : ℝ × ℝ), B ((a, b + 2 * Real.pi), y) = B ((a, b), y))
    (ε L : ℝ) (hε : ε ≠ 0) (x v₀ v₁ v₂ w₁ w₂ : ℝ × ℝ) :
    let D₀ := (v₀, (0 : ℝ × ℝ))
    let Y₁ := (v₁, ε • w₁)
    let Y₂ := (v₂, ε • w₂)
    let graph := fun y : (ℝ × ℝ) × (ℝ × ℝ) => (B y, y)
    let U := R ∘ graph
    let U₁ := fun y => fderiv ℝ R (graph y) (1, 0)
    let H := G ∘ graph
    let P := fun y => graphTilt ε (B y) (U y) (fderiv ℝ B y D₀)
      (fderiv ℝ B y Y₁, fderiv ℝ B y Y₂) * U₁ y
    let V₁ := fun y => U y * fderiv ℝ B y Y₁
    let V₂ := fun y => U y * fderiv ℝ B y Y₂
    angularMean (fun θ =>
      flatGraphResidual ε (B (θ, x)) (U (θ, x)) (U₁ (θ, x)) L
        (fderiv ℝ R (graph (θ, x)) (0, D₀))
        (graphSecond G (graph (θ, x)) (0, Y₁) + graphSecond G (graph (θ, x)) (0, Y₂))) =
      angularMean (fun θ => P (θ, x)) + 2 * L +
        angularMean (fun θ => U (θ, x) * (graphSecond B (θ, x) Y₁ + graphSecond B (θ, x) Y₂)) /
          (4 * ε ^ 2) +
        (graphSecond (fun y => angularMean (fun θ => H (θ, y))) x w₁ +
          graphSecond (fun y => angularMean (fun θ => H (θ, y))) x w₂) / 2 -
        (fderiv ℝ (fun y => angularMean (fun θ => V₁ (θ, y))) x w₁ +
          fderiv ℝ (fun y => angularMean (fun θ => V₂ (θ, y))) x w₂) / (2 * ε) := by
  intro D₀ Y₁ Y₂ graph U U₁ H P V₁ V₂
  have hgraph : ContDiff ℝ 2 graph := hB.prodMk contDiff_id
  have hH : ContDiff ℝ 2 H := hG.comp hgraph
  have hU : ContDiff ℝ 1 U := hR.comp (hgraph.of_le (by simp))
  have hU₁ : Continuous U₁ :=
    ((hR.continuous_fderiv one_ne_zero).comp hgraph.continuous).clm_apply continuous_const
  have hBdir (z : (ℝ × ℝ) × (ℝ × ℝ)) : Continuous (fun y => fderiv ℝ B y z) :=
    (hB.continuous_fderiv (by simp)).clm_apply continuous_const
  have hinv : Continuous (fun y => 1 / U y) := continuous_const.div hU.continuous hRnz
  have hnorm : Continuous (fun y => planarNormSq (fderiv ℝ B y Y₁, fderiv ℝ B y Y₂)) :=
    ((hBdir Y₁).pow 2).add ((hBdir Y₂).pow 2)
  have hP : Continuous P :=
    (((hB.continuous.sub hinv).sub ((hBdir D₀).div_const ε)).add
      (hnorm.div_const (4 * ε ^ 2))).mul hU₁
  have hUperiod₁ (a b : ℝ) (y : ℝ × ℝ) : U ((a + 2 * Real.pi, b), y) = U ((a, b), y) := by
    dsimp only [U, graph, Function.comp_apply]
    rw [hB₁, hR₁]
  have hUperiod₂ (a b : ℝ) (y : ℝ × ℝ) : U ((a, b + 2 * Real.pi), y) = U ((a, b), y) := by
    dsimp only [U, graph, Function.comp_apply]
    rw [hB₂, hR₂]
  have hHperiod₁ (a b : ℝ) (y : ℝ × ℝ) : H ((a + 2 * Real.pi, b), y) = H ((a, b), y) := by
    dsimp only [H, graph, Function.comp_apply]
    rw [hB₁, hG₁]
  have hHperiod₂ (a b : ℝ) (y : ℝ × ℝ) : H ((a, b + 2 * Real.pi), y) = H ((a, b), y) := by
    dsimp only [H, graph, Function.comp_apply]
    rw [hB₂, hG₂]
  refine (congrArg angularMean ?_).trans
    (angularMean_flat_graph_identity_div_rhs hP hU hH hB hUperiod₁ hUperiod₂
      hHperiod₁ hHperiod₂ hB₁ hB₂ ε L hε x v₀ v₁ v₂ w₁ w₂)
  funext θ
  exact flat_graph_identity_div hG hR hB hGR ε L hε (θ, x) D₀ Y₁ Y₂

end NLW
