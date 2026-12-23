module

public import NLW.Acoustic.PhaseGraphInverse
import Mathlib.Tactic.Ring

/-! # The Hessian of the inverse phase graph -/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lift a direction in the `(s, z)` chart to the `(a, z)` chart by solving the
linearized graph equation at the indicated graph point. -/
@[expose] noncomputable def phaseGraphLift (α : ℝ) (G : ℝ × E → ℝ)
    (p v : ℝ × E) : ℝ × E :=
  ((v.1 - α * fderiv ℝ G p (0, v.2)) / phaseGraphSlope α G p, v.2)

/-- The explicit lift is the differential of the inverse phase paired with the
unchanged parameter direction. -/
theorem phaseGraphLift_eq {α : ℝ} {G a : ℝ × E → ℝ} {x : ℝ × E}
    (ha : DifferentiableAt ℝ a x) (hG : DifferentiableAt ℝ G (a x, x.2))
    (hw : phaseGraphSlope α G (a x, x.2) ≠ 0)
    (hgraph : ∀ᶠ y in 𝓝 x, a y + α * G (a y, y.2) = y.1) (v : ℝ × E) :
    phaseGraphLift α G (a x, x.2) v = (fderiv ℝ a x v, v.2) := by
  rw [phaseGraphLift, fderiv_phase_graph_inverse_apply ha hG hw hgraph v]

/-- The Hessian of a local inverse phase is `-α / w` times the Hessian of the graph
profile on two independently lifted directions, where `w` is the graph slope. -/
theorem iteratedFDeriv_two_phase_graph_inverse_apply {α : ℝ} {G a : ℝ × E → ℝ}
    {x : ℝ × E} (ha : ContDiffAt ℝ 2 a x) (hG : ContDiffAt ℝ 2 G (a x, x.2))
    (hw : phaseGraphSlope α G (a x, x.2) ≠ 0)
    (hgraph : ∀ᶠ y in 𝓝 x, a y + α * G (a y, y.2) = y.1) (u v : ℝ × E) :
    iteratedFDeriv ℝ 2 a x ![u, v] =
      (-α / phaseGraphSlope α G (a x, x.2)) *
        iteratedFDeriv ℝ 2 G (a x, x.2)
          ![phaseGraphLift α G (a x, x.2) u, phaseGraphLift α G (a x, x.2) v] := by
  let p : ℝ × E → ℝ × E := fun y => (a y, y.2)
  let q : ℝ × E → ℝ × E := fun y => (fderiv ℝ a y v, v.2)
  have ha₁ := ha.differentiableAt (by simp)
  have hG₁ := hG.differentiableAt (by simp)
  have hp := ha₁.hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have hGnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G (p y) :=
    hp.continuousAt.eventually (hG.eventually (by simp))
  have hfirst :
      (fun y => fderiv ℝ a y v + α * fderiv ℝ G (p y) (q y)) =ᶠ[𝓝 x]
        fun _ => v.1 := by
    filter_upwards [ha.eventually (by simp), hGnear,
      eventually_eventually_nhds.mpr hgraph] with y hay hGy hgraphy
    have hay₁ := (hay.differentiableAt (by simp)).hasFDerivAt
    have hpy := hay₁.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
    have hcomp := (hGy.differentiableAt (by simp)).hasFDerivAt.comp y hpy
    have heq := (hay₁.add (hcomp.const_mul α)).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm hgraphy)
    exact DFunLike.congr_fun (heq.unique hasFDerivAt_fst) v
  have hDa : DifferentiableAt ℝ (fderiv ℝ a) x :=
    (ha.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hDG : DifferentiableAt ℝ (fderiv ℝ G) (p x) :=
    (hG.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hEval := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hDa.hasFDerivAt
  have hq := hEval.prodMk (hasFDerivAt_const (𝕜 := ℝ) v.2 x)
  have hGcomp := hDG.hasFDerivAt.comp x hp
  have hdiff := hEval.add ((hGcomp.clm_apply hq).const_mul α)
  have hzero := (hdiff.congr_of_eventuallyEq hfirst.symm).unique
    (hasFDerivAt_const (𝕜 := ℝ) v.1 x)
  have huv := DFunLike.congr_fun hzero u
  change fderiv ℝ (fderiv ℝ a) x u v + α *
    (fderiv ℝ G (p x) (fderiv ℝ (fderiv ℝ a) x u v, 0) +
      fderiv ℝ (fderiv ℝ G) (p x) (fderiv ℝ a x u, u.2) (q x)) = 0 at huv
  have hscale : (fderiv ℝ (fderiv ℝ a) x u v, (0 : E)) =
      fderiv ℝ (fderiv ℝ a) x u v • ((1, 0) : ℝ × E) := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  rw [hscale, map_smul, smul_eq_mul] at huv
  rw [phaseGraphLift_eq ha₁ hG₁ hw hgraph u, phaseGraphLift_eq ha₁ hG₁ hw hgraph v]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hw).2
  change fderiv ℝ (fderiv ℝ a) x u v * (1 + α * fderiv ℝ G (p x) (1, 0)) =
    -α * fderiv ℝ (fderiv ℝ G) (p x) (fderiv ℝ a x u, u.2) (q x)
  calc
    _ = (fderiv ℝ (fderiv ℝ a) x u v + α *
        (fderiv ℝ (fderiv ℝ a) x u v * fderiv ℝ G (p x) (1, 0) +
          fderiv ℝ (fderiv ℝ G) (p x) (fderiv ℝ a x u, u.2) (q x))) -
        α * fderiv ℝ (fderiv ℝ G) (p x) (fderiv ℝ a x u, u.2) (q x) := by ring
    _ = _ := by rw [huv, zero_sub, neg_mul]

/-- At a graph point of positive slope, a local `C²` inverse exists and satisfies
the Hessian formula with all profile quantities evaluated at the original graph point. -/
theorem exists_phase_graph_inverse_at_with_hessian [CompleteSpace E]
    {α s₀ a₀ : ℝ} {z₀ : E} {G : ℝ × E → ℝ}
    (hG : ContDiffAt ℝ 2 G (a₀, z₀)) (hbase : a₀ + α * G (a₀, z₀) = s₀)
    (hw : 0 < phaseGraphSlope α G (a₀, z₀)) :
    ∃ a : ℝ × E → ℝ, a (s₀, z₀) = a₀ ∧ ContDiffAt ℝ 2 a (s₀, z₀) ∧
      (∀ᶠ y in 𝓝 (s₀, z₀), a y + α * G (a y, y.2) = y.1) ∧
      ∀ u v : ℝ × E, iteratedFDeriv ℝ 2 a (s₀, z₀) ![u, v] =
        (-α / phaseGraphSlope α G (a₀, z₀)) *
          iteratedFDeriv ℝ 2 G (a₀, z₀)
            ![phaseGraphLift α G (a₀, z₀) u, phaseGraphLift α G (a₀, z₀) v] := by
  obtain ⟨a, ha₀, ha, hgraph, _⟩ := exists_phase_graph_inverse_at (by simp) hG hbase hw.ne'
  refine ⟨a, ha₀, ha, hgraph, fun u v => ?_⟩
  have hpoint : (a (s₀, z₀), (s₀, z₀).2) = (a₀, z₀) := by rw [ha₀]
  have h := iteratedFDeriv_two_phase_graph_inverse_apply ha (hpoint.symm ▸ hG)
    (hpoint.symm ▸ hw.ne') hgraph u v
  simpa only [hpoint] using h

end NLW
