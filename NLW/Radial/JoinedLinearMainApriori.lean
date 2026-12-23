module

public import NLW.Radial.JoinedLinearMainEstimate
public import NLW.Radial.JoinedLinearOrderCommuted
import NLW.Radial.JoinedLinearOrderFinal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The a priori estimate from the basic estimate

Proposition 5.3, (5.12), from (5.40). The a priori estimate of the orders zero and `32 ≤ j ≤ m` on
smooth joined fields, uniform for the coefficients `s P₁`, `s E`, `0 ≤ s ≤ 1`, follows from the
basic estimate with the same uniformity. The coefficients `s P₁`, `s E` satisfy the bounds of `P₁`
and `E`, and the velocity of the torus is at most one for every number of directions, so the
exponents do not depend on this number. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Scale

variable {s : ℝ} (hs : |s| ≤ 1)

include hs in
private theorem JoinedLargeCoefficient.const_smul {m : ℕ} {C ε S : ℝ} {M : Measure Outer}
    {P₁ : Smooth}
    (h : JoinedLargeCoefficient m C ε S M P₁) : JoinedLargeCoefficient m C ε S M (s • P₁) where
  support z hz := by
    change s * (P₁ : Outer → ℝ) z = 0
    rw [h.support z hz, mul_zero]
  bound a i hi := (h.bound a i hi).mono fun z hz => by
    rw [map_smul, map_smul]
    change |s * _| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hz

end Scale

/-- Smallness with a larger number. -/
private theorem JoinedSmallOperator.Small.mono_size {E : JoinedSmallOperator} {q : JoinedParams}
    {m : ℕ} {η η' : ℝ} (h : E.Small q m η) (hη : 0 ≤ η) (hη' : η ≤ η') : E.Small q m η' where
  outer_symm := h.outer_symm
  ball_symm := h.ball_symm
  outer_periodic := h.outer_periodic
  ball_periodic := h.ball_periodic
  support := h.support
  transition := h.transition
  outer_bound := by
    have key {e : Smooth} (he : SmallLocalBound q.S m η e) : SmallLocalBound q.S m η' e :=
      fun i b hb a y hy => (he i b hb a y hy).trans
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hη') (by norm_num))
    exact ⟨fun k n => key (h.outer_bound.1 k n), fun k => key (h.outer_bound.2.1 k),
      key h.outer_bound.2.2⟩
  ball_bound := by
    have key {e : Ball} (he : JoinedLinearBallLocalBound m η e) :
        JoinedLinearBallLocalBound m η' e :=
      fun c => (he c).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hη hη' 2))
    exact ⟨fun k n => key (h.ball_bound.1 k n), fun k => key (h.ball_bound.2.1 k),
      key h.ball_bound.2.2⟩

/-- The velocity of the torus is at most one for every number of directions. -/
private theorem velocity_le (N : ℕ) : |((2 * Real.pi)⁻¹ • angularTime N).1| +
    |((2 * Real.pi)⁻¹ • angularTime N).2| ≤ 1 := by
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hpi₁ : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have h₂ : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hN : (1 : ℝ) / (10 * N) ≤ 1 / 10 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · norm_num
    · have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hN₀ : (0 : ℝ) ≤ 1 / (10 * N) := by positivity
  have h₃ : √2 / (10 * N) = √2 * (1 / (10 * N)) := by ring
  change |(2 * Real.pi)⁻¹ * (1 / (10 * (N : ℝ)))| + |(2 * Real.pi)⁻¹ * (√2 / (10 * (N : ℝ)))| ≤ 1
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← mul_add, h₃]
  have h₄ : √2 * (1 / (10 * (N : ℝ))) ≤ 2 * (1 / 10) :=
    mul_le_mul h₂ hN hN₀ (by norm_num)
  calc
    _ ≤ 1 * (1 / (10 * (N : ℝ)) + √2 * (1 / (10 * N))) :=
      mul_le_mul_of_nonneg_right hpi₁ (by positivity)
    _ ≤ 1 := by linarith

/-- Proposition 5.7, (5.40), as a statement: the basic estimate for the regularized joined operator,
uniformly for the coefficients `s P₁`, `s E` with `0 ≤ s ≤ 1`. The width `τ₀` is chosen after the
operator `E` but before `s`. It is proved from the hypothesis `BasicBallPart` in
`NLW.Radial.JoinedLinearMainBasic`. -/
@[expose] def JoinedLinearBasicUniform (m : ℕ) (cW : ℝ) : Prop :=
  ∃ c₀ B N₀min Nmin : ℕ, ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∃ C₀ ≥ (0 : ℝ),
    ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : JoinedSmallOperator, E.Small q m (q.ε ^ B) →
          ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Icc 0 τ₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Option UnitSphere,
            JoinedLinearOrderBasic q (s • P₁) (s • E) τ m 49 i C₀ (q.ε⁻¹ ^ c₀)

/-- Proposition 5.3, (5.12), on smooth joined fields. The basic estimate, uniform for the
coefficients `s P₁`, `s E`, gives the a priori estimate of the orders zero and `32 ≤ j ≤ m` with the
same uniformity. -/
theorem JoinedLinearBasicUniform.apriori {m : ℕ} {cW : ℝ} (h : JoinedLinearBasicUniform m cW) :
    JoinedLinearApriori m cW := by
  obtain ⟨c₀, B₀, N₀min, Nmin, h⟩ := h
  obtain ⟨c, B, hall⟩ := exists_eventually_joinedLinearOrder_all m (zero_le_one' ℝ) c₀
  refine ⟨c, B₀ + B, N₀min, Nmin, fun N₀ hN₀ N hN w ℓ hℓ => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h N₀ hN₀ N hN w
  filter_upwards [h ℓ hℓ, hall hℓ hC₀ w.C₁_nonneg] with ε hbasic hall
  rintro p hp hpr q rfl hqℓ hα hqN P₁ hP E hE
  have hsmall {B' : ℕ} (hB : B' ≤ B₀ + B) : E.Small q m (q.ε ^ B') := by
    have hpow : q.ε ^ (B₀ + B) ≤ q.ε ^ B' := pow_le_pow_of_le_one q.eps_pos.le q.eps_lt_one.le hB
    have h₀ : 0 ≤ q.ε ^ (B₀ + B) := pow_nonneg q.eps_pos.le _
    exact hE.mono_size h₀ hpow
  obtain ⟨τ₀, hτ₀, hbasic⟩ := hbasic p hp hpr q rfl hqℓ hα hqN P₁ hP E
    (hsmall (Nat.le_add_right _ _))
  refine ⟨min τ₀ (1 / 100), lt_min hτ₀ (by norm_num), fun τ hτ s hs i₀ i j hj hjm z => ?_⟩
  have hs₁ : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have hΩ : |q.Ω.1| + |q.Ω.2| ≤ 1 := by
    rw [hP.velocity]
    exact velocity_le N
  exact hall p hp hpr q rfl hqℓ hα hΩ i₀ i (Subalgebra.smul_mem _ hP.periodic s)
    (hP.large.const_smul hs₁) (JoinedSmallOperator.Small.smul hs₁ (hsmall (Nat.le_add_left _ _)))
    (by rw [abs_of_nonneg hτ.1]; exact hτ.2.trans (min_le_right _ _))
    (hbasic τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ s hs i) j hjm (hj.imp_right fun h => by omega) z

end NLW
