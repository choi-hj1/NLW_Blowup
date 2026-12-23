module

public import NLW.Radial.JoinedLinearDefsOperator
public import NLW.Radial.SmallProductBallCoefficient
public import NLW.Radial.SmallProductBallPull
public import NLW.Radial.SmallProductLocal
public import NLW.Radial.WavePacketActualAtlas

/-! # The hypotheses on the coefficients of the joined operator

Section 5.1, (5.6), (5.7) and (5.8). This file states these bounds as hypotheses; it does not prove
that any coefficient satisfies them. `IsWave` assumes that `P₁` is periodic; that `P₁` has the
radial support `1/2 ≤ κ ≤ K/2` and scaled derivatives through order `m + 1` bounded by `C₁ ε` on the
domain of the outer measure (`JoinedLargeCoefficient`); and that `|∂_x P₁ - ε W| ≤ w.rest * ε ^
(3/2)` at all `x` and `Θ` with `y` on the unit sphere, where `W` is the sum of the incident waves
over finitely many charts. `JoinedSmallOperator.Small` assumes a symmetric principal part,
periodicity, vanishing of the outer coefficients for `κ < 1/4`, the change of representation near
the interface, and bounds of the coefficients by `η` in the uniformly local norms of order `m`. The
chart radius is defined from `ε`. No estimate is proved in this file.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The constants of an angular construction with `N` directions. All of them are fixed
before `ε`. -/
structure JoinedWaveClass (N : ℕ) where
  /-- The scale of the wave vectors. -/
  Λ : ℝ
  /-- The bound of the amplitudes and, with the factor `ε ^ (7/8)`, of their derivatives. -/
  D : ℝ
  /-- The bound of the derivatives of the cutoffs of the charts. -/
  G : ℝ
  /-- The bound of the scaled derivatives of `ε⁻¹ P₁`. -/
  C₁ : ℝ
  /-- The bound of the error `ε⁻¹ ∂ₓ P₁ - W` relative to `ε ^ (1/2)`. -/
  rest : ℝ
  Λ_pos : 0 < Λ
  D_nonneg : 0 ≤ D
  one_le_G : 1 ≤ G
  C₁_nonneg : 0 ≤ C₁
  rest_nonneg : 0 ≤ rest

namespace JoinedParams

variable (q : JoinedParams)

/-- The radial interval `1/4 < κ < 3K/4` of the cutoffs of the charts. -/
@[expose] noncomputable def waveInterval : Set ℝ :=
  Ioo (-(3 / 4) / q.ε) ((3 / 4 * q.K - 1) / q.ε)

theorem isOpen_waveInterval : IsOpen q.waveInterval := isOpen_Ioo

/-- The number `D / ε` with `D = ε ^ (-1/256)` (`d₁` in the paper): in the scaled coordinates of the
sphere the waves of a chart are supported in the ball of radius `4 D / ε`, and the balls of radius
`6 D / ε` about the centers are disjoint (Section 3.3, and step 4 of the proof of Lemma 5.5). It
grows as `ε → 0`, so it is not one of the constants fixed before `ε`. -/
@[expose] noncomputable def chartRadius : ℝ := q.ε ^ (-(257 / 256) : ℝ)

/-- Section 5.1: the bounds on the large coefficient `P₁` which are used from (5.7), for the class
`w` of an angular construction with `N` directions. The constant `cW` of the bound `‖W_i‖ ≤ cW / N`
is numerical. The velocity of the torus is the one of the construction.

Three facts are encoded: `P₁` is periodic; `large` bounds the scaled derivatives of `P₁` through
order `m + 1` by `C₁ ε` and gives its radial support; `waves` compares the undifferentiated function
`∂ₓ P₁` with `ε W` in supremum. The structure contains neither the expansion of `P₁` itself in (5.7)
nor an estimate for the derivatives of `∂ₓ P₁ - ε W`. In the commuted equations the terms with
further derivatives on `P₁` are bounded through `large` only (step 3 of the proof of Proposition
5.8). -/
structure IsWave {N : ℕ} (m : ℕ) (cW : ℝ) (w : JoinedWaveClass N) (P₁ : Smooth) : Prop where
  /-- The torus has period one, so the velocity is the angular time divided by `2 π`. -/
  velocity : q.Ω = (2 * Real.pi)⁻¹ • angularTime N
  periodic : P₁ ∈ smallPeriodic
  large : JoinedLargeCoefficient m w.C₁ q.ε q.S (q.outerMeasure none) P₁
  /-- The waves are carried by charts of radius `6 D / ε` over disjoint regions of the sphere. -/
  waves : ∃ (n : ℕ) (X : WavePacketAtlas (Fin n) N w.Λ w.D cW w.G (q.ε ^ (7 / 8 : ℝ))
      q.chartRadius q.S q.waveInterval), ∀ (x : ℝ) (Θ : ℝ × ℝ) (y : UnitSphere),
      |(joinedSmoothRadial P₁ : Outer → ℝ) (x, Θ, y) -
        q.ε * X.wave (x, ((↑Θ.1, ↑Θ.2), y))| ≤ w.rest * q.ε ^ (3 / 2 : ℝ)

/-- The interval `0.95 K < κ < 1.4 K` on which both representations of the small operator
are given. It contains the transition region of the partition of unity and the interface. -/
@[expose] noncomputable def innerOverlap : Set ℝ :=
  Ioo ((19 / 20 * q.K - 1) / q.ε) ((7 / 5 * q.K - 1) / q.ε)

theorem innerOverlap_subset : q.innerOverlap ⊆ q.overlap := by
  have hK := q.K_pos
  have hε := q.eps_pos
  exact Ioo_subset_Ioo
    (div_le_div_of_nonneg_right (sub_le_sub_right (by linarith) 1) hε.le)
    (div_le_div_of_nonneg_right (sub_le_sub_right (by linarith) 1) hε.le)

end JoinedParams

/-- The uniformly local `H^m` bound on the ball: in the hyperbolic chart centered at any point,
the square integral over the unit ball of the chart and the unit cell of the torus of the
derivatives of order at most `m` is at most `η ^ 2`. -/
@[expose] def JoinedLinearBallLocalBound (m : ℕ) (η : ℝ) (e : Ball) : Prop :=
  ∀ c : Space, ∫⁻ z, smallJetSq smallCoordinates m (smallChart c e) z ∂smallChartMeasure 1 ≤
    ENNReal.ofReal (η ^ 2)

namespace JoinedSmallOperator

/-- A property of all the coefficients on the outer interval. -/
@[expose] def OuterForall (E : JoinedSmallOperator) (p : Smooth → Prop) : Prop :=
  (∀ k n, p (E.outer₂ k n)) ∧ (∀ k, p (E.outer₁ k)) ∧ p E.outer₀

/-- A property of all the coefficients on the ball. -/
@[expose] def BallForall (E : JoinedSmallOperator) (p : Ball → Prop) : Prop :=
  (∀ k n, p (E.ball₂ k n)) ∧ (∀ k, p (E.ball₁ k)) ∧ p E.ball₀

/-- Section 5.1: the hypotheses on the small operator `E` with the bound `η` of the coefficients in
the uniformly local norms of order `m`. The coefficients are smooth, but only the norm of order `m`
is bounded. -/
structure Small (E : JoinedSmallOperator) (q : JoinedParams) (m : ℕ) (η : ℝ) : Prop where
  outer_symm : ∀ k n, E.outer₂ k n = E.outer₂ n k
  ball_symm : ∀ k n, E.ball₂ k n = E.ball₂ n k
  outer_periodic : E.OuterForall (· ∈ smallPeriodic)
  ball_periodic : E.BallForall (· ∈ joinedLinearBallPeriodic)
  /-- The coefficients vanish for `κ < 1/4`. -/
  support : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0
  /-- The operator respects the change of representation near the interface. -/
  transition : ∀ (f : Ball) (z : Outer), z.1 ∈ q.innerOverlap → ‖z.2.2‖ = 1 →
    (q.smallOuter E (q.transition f) : Outer → ℝ) z =
      (q.sourceTransition (q.smallBall E f) : Outer → ℝ) z
  outer_bound : E.OuterForall (SmallLocalBound q.S m η)
  ball_bound : E.BallForall (JoinedLinearBallLocalBound m η)

end JoinedSmallOperator

end NLW
