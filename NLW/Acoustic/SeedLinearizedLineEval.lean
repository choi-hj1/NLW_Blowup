module

public import NLW.Acoustic.SeedLinearizedHop
public import NLW.Acoustic.SeedLinearizedLineChart
import NLW.Acoustic.JoinedLinearShiftedClosure
import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The coefficients of the joined operator in the physical representation

Section 6.5. In an exact chart, at the physical points with `κ > 1 - ε ^ (1/8) / 2`, the operator
with the coefficients `LineChart.physical` of the joined operator of the seed is the linearization
at the seed in the hyperboloidal coordinates, for the periodic smooth functions.
-/

public section

open Finset Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

section Perturb

variable {q : JoinedParams} (c : LineChart q)

/-- The coefficients which vanish. -/
private noncomputable def noCoefficients : LineCoefficients (Fin 4) Ball := ⟨fun _ _ => 0, fun _ => 0, 0⟩

private theorem lineAdd_perturb_zero (E : JoinedSmallOperator) : E.lineAdd (c.perturb noCoefficients) = E := by
  have hb : linePerturbBall q noCoefficients = ⟨fun _ _ => 0, fun _ => 0, 0⟩ := by
    simp only [linePerturbBall, noCoefficients, LineCoefficients.map, LineCoefficients.push, map_zero, zero_mul,
      sum_const_zero, add_zero]
  have ho : c.perturbOuter noCoefficients = ⟨fun _ _ => 0, fun _ => 0, 0⟩ := by
    simp only [LineChart.perturbOuter, noCoefficients, LineCoefficients.map, LineCoefficients.push,
      LineCoefficients.conj, LineCoefficients.scale, LineCoefficients.apply, map_zero, zero_mul, mul_zero,
      sum_const_zero, add_zero]
  have h₀ : c.perturb noCoefficients = ⟨fun _ _ => 0, fun _ => 0, 0, fun _ _ => 0, fun _ => 0, 0⟩ := by
    simp only [LineChart.perturb, hb, ho]
  rw [h₀]
  simp only [JoinedSmallOperator.lineAdd, add_zero]

private theorem noCoefficients_apply (g : Ball) : noCoefficients.apply q.linePhys g = 0 := by
  simp only [LineCoefficients.apply, noCoefficients, zero_mul, sum_const_zero, add_zero]

/-- The operator with the physical coefficients on the physical function of a joined field. -/
private theorem lineEval_readField {E : JoinedSmallOperator} (hE : E.LineTransition q) (P₁ : Smooth)
    (z : q.fieldSpace) (p : Cell) : lineEval q (c.physical P₁ E) (c.readField z) p =
      c.readSource (q.smoothOperator P₁ E 0 0 z) p := by
  have h := c.lineEval_readField hE P₁ (D := noCoefficients) (ρ := c.rad (-(1 / 2) / q.ε)) le_rfl
    ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩ z p
  rw [noCoefficients_apply, lineAdd_perturb_zero] at h
  exact (add_zero _).symm.trans h

/-- An operator at a point depends only on the germ of the function. -/
theorem seedLinearized_lineEval_congr (e : LineCoefficients (Fin 4) (Cell → ℝ)) {g g' : Ball} {p : Cell}
    (h : (g : Cell → ℝ) =ᶠ[𝓝 p] g') : lineEval q e g p = lineEval q e g' p := by
  have h₁ (k : Fin 4) := joinedLinearDerivation_congr (q.linePhys k) h
  have h₂ (k l : Fin 4) := (joinedLinearDerivation_congr (q.linePhys k) (h₁ l)).self_of_nhds
  simp only [lineEval, h₂, (h₁ _).self_of_nhds, h.self_of_nhds]

end Perturb

/-- Section 6.5: at a physical point `p` with `|p| < a` and `κ > 1 - ε ^ (1/8) / 2`, in a chart
which is exact for `|y| ≤ a`, where `κ ≥ 1/2` for `|y| ≤ a`, the operator with the physical
coefficients of the joined operator of the seed, without damping and shift, on a periodic smooth
function `g`, is the linearization at the seed on the pullback of `g` to the ball. -/
theorem SeedLinearizedHopData.lineEval_eq {m a₀ M : ℕ} {q : JoinedParams} {g₀ : ℝ → ℝ} {A P₁ : Smooth}
    {u : q.fieldSpace} (H : SeedLinearizedHopData m a₀ M q g₀ A P₁ 0 0 (u : Ball × Smooth)) {c : LineChart q}
    {a : ℝ} (hc : c.SeedLinearizedExact a) (ha : a < 1) (ha' : a ≤ q.lineRadiusOf (1 / 2))
    (hinv : ∀ r, 0 ≤ r → r ≤ a → c.inv r = q.lineOuterOf r) {p : Cell} (hp : ‖p.2‖ < a)
    (hκ : 1 - q.ε ^ (1 / 8 : ℝ) / 2 < q.ballKappa (lineBallInverse p).2) {graph : Cell → ℝ}
    (hgraph : ∀ᶠ y' in 𝓝 (lineBallInverse p), graph y' = hyperboloidReferenceHeight g₀ y'.2 +
      q.α * (q.outerPull A : Cell → ℝ) y' + q.α * q.ε / 2 * q.readField (u : Ball × Smooth) y')
    {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
    lineEval q (c.physical P₁ (seedLinearizedOperator q g₀ A P₁ 0 0 (u : Ball × Smooth))) g p =
      shiftedInteriorChartOperator q.α 0 0 (q.ε⁻¹ • q.Ω) stdBasis
        (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph) (lineBallPull g) (lineBallInverse p) := by
  have hper : lineBallPull g ∈ joinedLinearBallPeriodic := fun i y => by
    rw [lineBallPull_apply, lineBallPull_apply]
    have h : lineBallPoint (y + joinedLinearTorusUnit i) = lineBallPoint y + joinedLinearTorusUnit i := by
      have h₁ : (y + joinedLinearTorusUnit i).2 = y.2 := add_zero _
      refine Prod.ext rfl ?_
      change (joinedHyperboloidTime (y + joinedLinearTorusUnit i).2)⁻¹ • (y + joinedLinearTorusUnit i).2 = _ + 0
      rw [h₁, add_zero]
      rfl
    rw [h]
    exact hg i _
  obtain ⟨z, hz⟩ := exists_seedLinearized_readField q hper
  have hκ' {p : Cell} (hp : ‖p.2‖ ≤ a) : 1 / 2 ≤ q.ballKappa (lineBallInverse p).2 :=
    seedLinearized_le_ballKappa q one_half_pos ha' hp (hp.trans_lt ha)
  -- the physical function near the point
  have hnear : (g : Cell → ℝ) =ᶠ[𝓝 p] (c.readField z : Cell → ℝ) := by
    have hcn : ContinuousAt (fun p : Cell => ‖p.2‖) p := by fun_prop
    filter_upwards [hcn.eventually (gt_mem_nhds hp)] with p' hp'
    rw [hc.readField_eq ha hinv z hp'.le, hz _ (hκ' hp'.le), lineBallPull_apply,
      lineBallPoint_inverse (hp'.trans ha)]
  rw [seedLinearized_lineEval_congr _ hnear, lineEval_readField c
    (seedLinearizedOperator_transition H.spread H.wave) P₁ z p, hc.readSource_eq ha hinv _ hp.le,
    H.readSource_eq hκ z hgraph]
  refine shiftedInteriorChartOperator_congr ?_
  have hlow : 1 / 2 < q.ballKappa (lineBallInverse p).2 := by linarith only [hκ, H.edge]
  have hcκ : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) (lineBallInverse p) :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  exact (hcκ.eventually (lt_mem_nhds hlow)).mono fun y' hy' => hz y' hy'.le

end NLW
