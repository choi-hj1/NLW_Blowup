module

public import NLW.Radial.JoinedLinearBallPairing
public import NLW.Radial.JoinedLinearBridgeEnergy
public import NLW.Radial.JoinedLinearBridgeLoad
import NLW.Radial.BasicBCloseConnectBase
import NLW.Radial.OuterCoefficientExtension
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The basic estimate of the joined problem without perturbation

Propositions 5.4 and 5.7, (5.40) with `P₁ = 0` and `E = 0`. With `𝔅² = ∫ ((7/30) F_x² + (λ/(5K))
(∂_Ω F)² + (λ/8) |∇_* F|²) + ε⁻¹ ℐ_b`, every smooth joined field satisfies `ε 𝔅 ≤ 4 ‖L_x F‖ + ε ^
(-28) ‖L_b f‖` in the weighted norms of the joined problem, for every weight. This holds for every
`N₀ ≥ 5` and `ℓ > 0`, all small `ε`, and every odd `p` within one of the exponent parameter, with `α
= 2 / (p - 1)`. The constant of the outer source does not depend on `ε`. -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
  (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)

/-- (5.19): the square root `𝔅` (`𝓔` in the paper) of the outer energy plus `ε⁻¹` times the ball
bulk, for the weight of a center. -/
@[expose] noncomputable def basicEnergy (i : Option UnitSphere) (z : Ball × Smooth) : ℝ :=
  Real.sqrt ((∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i) +
    q.ε⁻¹ * ballBulk H i z.1)

theorem integral_outerDensity_nonneg (q : JoinedParams) (i : Option UnitSphere) (F : Smooth) :
    0 ≤ ∫ w, (q.outerDensity F : Outer → ℝ) w ∂q.outerMeasure i := by
  have hl := q.lam_pos
  have hK := q.K_pos
  rw [q.integral_outerDensity i F]
  exact add_nonneg (add_nonneg (by positivity) (by positivity))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem basic_scalar {ε X I M h B s A : ℝ} (hε : 0 < ε) (hX : 0 ≤ X) (hI : 0 ≤ I)
    (hh : 0 ≤ h) (hB : 0 ≤ B) (hM₁ : M ^ 2 ≤ 16 * X) (hs : |s| ≤ M * h)
    (hA : |A| ≤ B * √(ε⁻¹ * I)) (hmain : s - A ≤ -I - ε * X) :
    ε * √(X + ε⁻¹ * I) ≤ 4 * h + B := by
  have hi : 0 ≤ ε⁻¹ * I := mul_nonneg (inv_nonneg.2 hε.le) hI
  have hT : 0 ≤ X + ε⁻¹ * I := add_nonneg hX hi
  have h₁ : √(ε⁻¹ * I) ≤ √(X + ε⁻¹ * I) := Real.sqrt_le_sqrt (le_add_of_nonneg_left hX)
  have h₂ : M ≤ 4 * √(X + ε⁻¹ * I) := by
    refine le_trans (Real.le_sqrt_of_sq_le (hM₁.trans ?_))
      ((Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16) _).trans_le ?_) (b := √(16 * (X + ε⁻¹ * I)))
    · linarith
    · rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set T := √(X + ε⁻¹ * I) with hTdef
  have hT₀ : 0 ≤ T := Real.sqrt_nonneg _
  have hT₂ : ε * T ^ 2 = ε * X + I := by
    rw [hTdef, Real.sq_sqrt hT, mul_add, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  have h₃ : ε * T ^ 2 ≤ (4 * h + B) * T := by
    have h₄ := (abs_le.1 hs).1
    have h₅ := (abs_le.1 hA).2
    have h₆ : M * h ≤ 4 * T * h := mul_le_mul_of_nonneg_right h₂ hh
    have h₇ : B * √(ε⁻¹ * I) ≤ B * T := mul_le_mul_of_nonneg_left h₁ hB
    rw [hT₂]
    linarith
  rcases hT₀.eq_or_lt with h₀ | h₀
  · rw [← h₀, mul_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ h₀
    calc
      ε * T * T = ε * T ^ 2 := by ring
      _ ≤ _ := h₃

/-- Propositions 5.4 and 5.7, (5.40) with `P₁ = 0` and `E = 0`, in the order of the parameters of
Proposition 5.3. For every localization exponent `N₀ ≥ 5`, every `ℓ > 0`, all small `ε`, every odd
`p` within one of the exponent parameter and all parameters `q` with these data, the clock of the
ball exists, and for every weight and every smooth joined field `z = (f, F)` one has `ℐ_b ≥ 0`, `ε ^
49` times the ball energy at most `ℐ_b`, and `ε 𝔅 ≤ 4 ‖L_x F‖ + ε ^ (-28) ‖L_b f‖`. The norms are
the weighted `L²` seminorms of the slots of order zero of the sources. -/
theorem exists_eventually_joinedLinear_basic :
    ∃ Cρ : ℝ, 0 < Cρ ∧ ∀ N₀ : ℕ, 5 ≤ N₀ → ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
      ∃ (rc : ℝ) (ξ ϱ : ℝ → ℝ)
        (H : IsActualRadialClock q.ε q.ℓ q.α (Real.exp (-2) * q.ℓ) Cρ q.v ξ ϱ rc),
        ∀ (i : Option UnitSphere) (P₁ : Smooth) (τ : ℝ), ∀ z ∈ q.fieldSpace,
          0 ≤ ballBulk H i z.1 ∧
          q.ε ^ 49 * (∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i) ≤ ballBulk H i z.1 ∧
          q.ε * basicEnergy H i z ≤
            4 * joinedWeightedSeminorm (q.outerMeasure_memLp i) ((q.calculus P₁ τ).L z.2) +
              q.ε⁻¹ ^ 28 * joinedWeightedSeminorm (q.ballMeasure_memLp i) (q.ballOperator z.1) := by
  obtain ⟨Cρ, hCρ, hgreen⟩ := exists_eventually_joinedLinear_green
  refine ⟨Cρ, hCρ, fun N₀ hN₀ ℓ hℓ => ?_⟩
  have ha₀ : 0 < Real.exp (-2) * ℓ := mul_pos (Real.exp_pos _) hℓ
  filter_upwards [eventually_roundedOddExponent_le_pow_div_hundred hℓ 5, hgreen N₀ hN₀ ℓ hℓ,
    eventually_joinedLinear_ball_terms hℓ ha₀ hCρ, eventually_abs_ballPairing_le hℓ ha₀ hCρ,
    eventually_radialOuterCoefficients hℓ] with ε hsmall hgreen hterms hload hcoef
  intro p hp hpε q hqε hqℓ hqα hqN
  obtain ⟨rc, ξ, ϱ, H, hH⟩ := hgreen p hp hpε q hqε hqℓ hqα hqN
  have hα : q.α ≤ q.ε ^ 5 / 100 := by
    rw [hqα, hqε]
    exact hsmall p hp hpε
  have hround : |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 := by
    rw [hqα, hqε, hqℓ]
    exact abs_one_div_sub_scale_le_half hpε
  subst hqε hqℓ
  obtain ⟨-, -, -, -, hlK, -⟩ := hcoef q.α q.alpha_pos q.alpha_lt hround
    (abs_log_rounded_radial_scale_sub_inv_le q.alpha_pos q.alpha_lt q.L_pos hround) q.v
      q.slope.smooth q.slope.equation q.slope.compare
  refine ⟨rc, ξ, ϱ, H, fun i P₁ τ z hz => ?_⟩
  obtain ⟨hIb, hmain⟩ := hH i P₁ τ z hz
  obtain ⟨-, henergy, -⟩ := hterms q rfl rfl hα hround (by omega) H i z.1 hz.1
  have h₁ := hload q rfl rfl hα hround (by omega) H i z.1 hz.1
  rw [← joinedWeightedSeminorm_sq (q.ballMeasure_memLp i), Real.sqrt_sq (apply_nonneg _ _)] at h₁
  refine ⟨hIb, henergy, basic_scalar q.eps_pos (q.integral_outerDensity_nonneg i z.2) hIb
    (apply_nonneg _ _) ?_ (seminorm_outerMultiplier_sq_le hlK hz.2.2.1)
      (abs_integral_mul_le_joinedWeightedSeminorm (q.outerMeasure_memLp i) _ _) h₁ hmain⟩
  exact mul_nonneg (pow_nonneg (inv_nonneg.2 q.eps_pos.le) _) (apply_nonneg _ _)

end JoinedParams

end NLW
