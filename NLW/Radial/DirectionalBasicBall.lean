module

public import NLW.Radial.DirectionalLinearOperator
public import NLW.Radial.SmallProductBallWeight

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator inside the ball with the directional average

Section 5.4. The directional average on the ball is the average along `Ω` followed by the average
over a small hyperbolic ball. Both are kernel averages whose laws are invariant under the rotations,
so the directional average commutes with the letters and is bounded in the weighted norms of all
orders, uniformly in the width. The part of the small operator inside the ball with the directional
averages has, for `|τ| ≤ 1/100` and under the hypothesis `SmallBallOperator`, the bounds which it
has with the averages in all directions of the torus.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

/-- Section 5.4: the directional average on the ball commutes with the letters and is bounded in the
weighted norms of order at most `m`. The constant depends only on `m`, on the number of torus
directions of the derivatives and on the comparison constant of the weight. It is uniform for `|τ| ≤
1`, including `τ = 0`, and in the direction of the average. -/
theorem exists_smallBallAverage_directional (T : Type*) [Fintype T] (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : T → ℝ × ℝ) (Ω Ω' : ℝ × ℝ) (S : ℝ) {w : Space → ℝ} (_ : Continuous w) (_ : ∀ x, 0 ≤ w x)
      {W : ℝ} (_ : 1 ≤ W) (_ : ∀ x x', hyperbolicChartDist x x' ≤ 1 → w x ≤ W * w x') {τ : ℝ}
      (_ : |τ| ≤ 1), SmallBallAverage t Ω S w m |τ| (C * W ^ 2) (directionalBallAverage Ω' τ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallBallAverage T joinedKernelMeasure m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallBallAverage T joinedLinearKernel m
  refine ⟨C₁ * C₂, by positivity, fun t Ω Ω' S {w} hw hw₀ {W} hW₁ hW {τ} hτ => ?_⟩
  have ht := h₁ t Ω S hw hw₀ hW₁ hW (smallBallKernel_torus Ω' τ) zero_le_one
    (smallKernelAverage_torus Ω' τ)
  have hb := h₂ t Ω S hw hw₀ hW₁ hW (smallBallKernel_boost τ) hτ (smallKernelAverage_boost τ)
  have h := ht.comp hb
  rw [zero_add, show C₁ * W * (C₂ * W) = C₁ * C₂ * W ^ 2 by ring] at h
  exact h

/-- The directional average increases the radius of the support by at most `|τ|`. -/
theorem directionalBasic_ballAverage_eq_zero (Ω : ℝ × ℝ) (τ : ℝ) {R : ℝ} {F : Ball}
    (hF : ∀ z : Cell, R < hyperbolicChartDist z.2 0 → (F : Cell → ℝ) z = 0) (z : Cell)
    (hz : R + |τ| < hyperbolicChartDist z.2 0) :
    (directionalBallAverage Ω τ F : Cell → ℝ) z = 0 := by
  have h₁ := kernelAverage_eq_zero (smallBallKernel_boost τ) (smallKernelAverage_boost τ) hF
  have h₂ := kernelAverage_eq_zero (smallBallKernel_torus Ω τ) (smallKernelAverage_torus Ω τ) h₁
  exact h₂ z (by rwa [add_zero])

namespace JoinedParams

variable (q : JoinedParams)

theorem directionalBasic_ballPart_eq (E : JoinedSmallOperator) (τ : ℝ) (g : Ball) :
    q.directionalBallPart E τ g =
      directionalBallAverage q.Ω τ (q.smallBallCut E (directionalBallAverage q.Ω τ g)) := rfl

/-- For `|τ| ≤ 1/100` the part of the small operator averaged on the ball vanishes near the
interface and beyond. -/
theorem directionalBasic_ballPart_eq_zero (E : JoinedSmallOperator) {τ : ℝ} (hτ : |τ| ≤ 1 / 100)
    (g : Ball) (z : Cell) (hz : q.xiCut - 1 / 100 ≤ hyperbolicChartDist z.2 0) :
    (q.directionalBallPart E τ g : Cell → ℝ) z = 0 := by
  rw [directionalBasic_ballPart_eq]
  refine directionalBasic_ballAverage_eq_zero q.Ω τ (q.smallBallCut_support E _) z ?_
  linarith [q.radialXi_add_lt_xiCut]

/-- Section 5.4, inside the ball: the commutators of the small operator with the directional
averages with the words of order at most `m` in the letters, and its derivatives of order at most `m
- 1`, in the norm with the weight `1` or `ρ` over the ball `κ ≥ K`, are at most `C η` times the
square root of the energy of order `m` of the field in the directions `t` and in space. This assumes
`SmallBallOperator` with the bound `η` for the cut operator, `S ≥ 1` and a periodic field. The
constant depends only on `m`, on the number of torus directions and on `Ω₀`. It is uniform for `|τ|
≤ 1/100`, including `τ = 0`. -/
theorem exists_directionalBasic_ballPart_le (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams), 1 ≤ q.S → ∀ {t : T → ℝ × ℝ}, SmallDirections t q.Ω Ω₀ →
      ∀ {E : JoinedSmallOperator} {η : ℝ}, SmallBallOperator t q.Ω m (1 / 100)
          (radialXi q.α q.L (11 / 10 * q.K)) η (q.smallBallCut E) →
        ∀ {τ : ℝ}, |τ| ≤ 1 / 100 → ∀ (i : Option UnitSphere) {g : Ball}, g ∈ smallBallPeriodic →
          (∀ b : List (T ⊕ Fin 3), b.length ≤ m →
            smallBallSq (q.ballWeight i) q.xiCut (fun p x => ENNReal.ofReal
              (((derivationWord (smallBallLetter t q.S) b (q.directionalBallPart E τ g) -
                q.directionalBallPart E τ (derivationWord (smallBallLetter t q.S) b g) : Ball) :
                  Cell → ℝ) (p, x) ^ 2)) ≤
            ENNReal.ofReal ((C * η) ^ 2) * smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g) ∧
          ∀ n, n + 1 ≤ m → smallBallSq (q.ballWeight i) q.xiCut
              (fun p x => smallJetSq t n (smallChart x (q.directionalBallPart E τ g)) (p, 0)) ≤
            ENNReal.ofReal ((C * η) ^ 2) * smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallBallAverage_directional T m
  obtain ⟨C, hC, h⟩ := exists_smallBallAveraged_le (T := T) m hΩ₀ (C₁ * ballWeightFactor ^ 2)
  have hW := one_le_ballWeightFactor
  have hW₀ : 0 ≤ ballWeightFactor := zero_le_one.trans hW
  refine ⟨C * ballWeightFactor, by positivity,
    fun q hS {t} ht {E η} hE {τ} hτ i {g} hg => ?_⟩
  have hA := h₁ t q.Ω q.Ω q.S (q.continuous_ballWeight i) (fun x => (q.ballWeight_pos i x).le) hW
    (q.ballWeight_le_mul i) (hτ.trans (by norm_num))
  exact h ht hS q.sinh_radialXi_le_S (by norm_num) (by norm_num)
    (by linarith [q.radialXi_add_lt_xiCut]) hW₀ (q.ballWeight_le_mul i) hE hA hg

end JoinedParams

end NLW
