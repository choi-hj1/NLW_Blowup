module

public import NLW.Radial.JoinedLinearBaseInverse
public import NLW.Radial.JoinedLinearBridgeZero
public import NLW.Radial.JoinedLinearDefsSolve
public import NLW.Radial.JoinedLinearDefsWave

import NLW.Radial.JoinedLinearDefsOuterField

/-! # The base case of the inverse of the joined operator

Section 5.6. For `N₀ ≥ 5`, all small `ε` and all parameters with a rounded odd exponent the estimate
of order zero of the unperturbed operator is proved. Hence its sources on smooth joined fields are
dense in the joined sources of every order `j`, without further assumption, and the inverse of order
zero is bounded with the loss `ε ^ (-55)`. If in addition the a priori estimates of the orders `32 ≤
j ≤ m` hold on smooth joined fields with a loss `ε ^ (-c)`, `c ≥ 55`, one obtains `JoinedLinear`,
the statements of Proposition 5.3, for `P₁ = 0` and `E = 0`. -/

public section

open Filter Set
open scoped Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

/-- Every regularized operator with `P₁ = 0` and with zero coefficients of `E` is the unperturbed
operator, for all widths `τ` and all `j₀`. -/
theorem smoothOperator_eq_baseOperator (q : JoinedParams) {E : JoinedSmallOperator}
    (hE : E.OuterForall (· = 0)) (hE' : E.BallForall (· = 0)) (τ : ℝ) (j₀ : ℕ) :
    q.smoothOperator 0 E τ j₀ = q.baseOperator := by
  have h₁ : q.smallOuter E = 0 := LinearMap.ext fun F => by
    simp [smallOuter, hE.1, hE.2.1, hE.2.2]
  have h₂ : q.smallBall E = 0 := LinearMap.ext fun F => by
    simp [smallBall, hE'.1, hE'.2.1, hE'.2.2]
  have h₃ : q.averagedOuter E τ = 0 := by
    rw [averagedOuter, h₁]
    simp
  have h₄ : q.averagedBall E τ = 0 := by
    rw [averagedBall, h₂]
    simp
  refine LinearMap.ext fun z => ?_
  rw [baseOperator_apply]
  refine Prod.ext ?_ ?_
  · rw [smoothOperator_fst, h₃, h₄]
    simp
  · rw [smoothOperator_snd, h₃, h₄]
    have h₅ : (q.calculus 0 τ).T j₀ z.2 = 0 := by
      have h₆ : (q.calculus 0 τ).P₁ = 0 := rfl
      simp only [JoinedOuterCalculus.T, h₆, zero_mul, map_zero, smul_zero, add_zero]
    rw [h₅, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, add_zero, add_zero]
    exact (q.outerOperator_eq 0 τ z.2).trans (q.outerOperator_eq 0 0 z.2).symm

theorem BaseEstimate.mono {q : JoinedParams} {j : ℕ} {i₀ : Option UnitSphere} {C C' : ℝ}
    (h : q.BaseEstimate j i₀ C) (hC : C ≤ C') : q.BaseEstimate j i₀ C' := fun i z =>
  (h i z).trans (mul_le_mul_of_nonneg_right hC (q.slotNorm_nonneg i _))

/-- Section 5.2, Proposition 5.4: the estimate of order zero of the unperturbed operator, with the
loss `ε ^ (-55)`. -/
theorem eventually_baseEstimate_zero {N₀ : ℕ} (hN₀ : 5 ≤ N₀) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        ∀ i₀ : Option UnitSphere, q.BaseEstimate 0 i₀ (q.ε⁻¹ ^ 55) := by
  filter_upwards [eventually_joinedLinear_zero hN₀ hℓ] with ε h
  intro p hp hpε q hqε hqℓ hqα hqN i₀ i z
  have h₁ := h p hp hpε q hqε hqℓ hqα hqN i₀ i 0 0 z
  change _ ≤ _ * q.sourceNorm i (q.sourceJet 0 i₀ (q.baseOperator z))
  rw [baseOperator_apply]
  exact h₁

/-- Section 5.6: for all small `ε` the sources of the smooth joined fields for the unperturbed
operator are dense in the joined sources of every order. -/
theorem eventually_dense_baseSource {N₀ : ℕ} (hN₀ : 5 ≤ N₀) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        ∀ (j : ℕ) (i₀ : Option UnitSphere), Dense {h : q.Source j i₀ | ∃ z ∈ q.fieldSpace,
          (h : q.SourceSlots j i₀) =
            q.sourceJet j i₀ (q.smoothOperator 0 joinedLinearBaseSmall 0 0 z)} := by
  filter_upwards [eventually_baseEstimate_zero hN₀ hℓ] with ε h
  intro p hp hpε q hqε hqℓ hqα hqN j i₀
  exact dense_baseSource j i₀ (h p hp hpε q hqε hqℓ hqα hqN none).injective

/-- Proposition 5.3 for `P₁ = 0` and `E = 0`, at fixed parameters: the a priori estimates of order
zero and of the orders `32 ≤ j ≤ m` on smooth joined fields give the inverse with all its
properties. The inverse of order `j` is `baseInverse j i₀`. -/
@[expose] noncomputable def joinedLinearBase {q : JoinedParams} {m c : ℕ} {i₀ : Option UnitSphere}
    (hm : 32 ≤ m) (h₀ : q.BaseEstimate 0 i₀ (q.ε⁻¹ ^ c))
    (h : ∀ j : ℕ, 32 ≤ j → j ≤ m → q.BaseEstimate j i₀ (q.ε⁻¹ ^ c)) :
    JoinedLinear q 0 joinedLinearBaseSmall m c i₀ where
  le_order := hm
  solve j := q.baseInverse j i₀
  solve_le j hj hjm i g := by
    rcases hj with rfl | hj
    · exact fieldNorm_baseInverse_le h₀.injective h₀ i g
    · exact fieldNorm_baseInverse_le h₀.injective (h j hj hjm) i g
  solve_eq j hj hjm g := operator_baseInverse (le_trans (by norm_num) hj) h₀.injective (h j hj hjm)
      g
  solve_lower j hj hjm g := lowerField_baseInverse (Nat.zero_le j) h₀.injective (h j hj hjm) h₀ g
  apriori _ hj _ u i := fieldNorm_lowerField_le hj h₀ u i

/-- Proposition 5.3, the base case `P₁ = 0` and `E = 0`, for every loss `c ≥ 55`. The order-zero
estimate and the density of the sources are proved for all small `ε`. The a priori estimates of the
orders `32 ≤ j ≤ m` on smooth joined fields are assumed. -/
theorem eventually_joinedLinear_base {N₀ : ℕ} (hN₀ : 5 ≤ N₀) {m c : ℕ} (hm : 32 ≤ m) (hc : 55 ≤ c)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        ∀ i₀ : Option UnitSphere,
          (∀ j : ℕ, 32 ≤ j → j ≤ m → q.BaseEstimate j i₀ (q.ε⁻¹ ^ c)) →
            Nonempty (JoinedLinear q 0 joinedLinearBaseSmall m c i₀) := by
  filter_upwards [eventually_baseEstimate_zero hN₀ hℓ] with ε h
  intro p hp hpε q hqε hqℓ hqα hqN i₀ hj
  have he : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  exact ⟨joinedLinearBase hm ((h p hp hpε q hqε hqℓ hqα hqN i₀).mono
    (pow_le_pow_right₀ he hc)) hj⟩

end JoinedParams

end NLW
