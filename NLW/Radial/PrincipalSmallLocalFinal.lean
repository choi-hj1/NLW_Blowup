module

public import NLW.Radial.PrincipalSmallActualBound
public import NLW.Radial.PrincipalSmallEnergyTotal
public import NLW.Radial.JoinedLinearDefsPeriodic

import all NLW.Radial.Asymptotic
import NLW.Radial.BallRadialCutoff
import NLW.Radial.BasicBCloseConnectBase
import NLW.Radial.OuterWeightGradient
import NLW.Scalar.RoundedExponentPowerBounds
import NLW.Scalar.SmoothRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator on the outer interval against the local multipliers

Lemma 5.6, (5.38), for the local multipliers and the part `Π_τ χ E Π_τ` of the small operator on the
outer interval. For coefficients of size `η` the difference of the pairings on the outer interval
and on the ball is at most `ε ^ (-c) η 𝔅²`, where `𝔅²` is the outer energy plus `ε⁻¹` times the ball
bulk. The exponent `c` is numerical. The bound holds for every weight of the joined norms and for
all widths `|τ| ≤ 1`, zero included.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The hyperbolic radius of the interface is at least three. -/
theorem JoinedLinearOrderRange.small_three_le_xiCut {q : JoinedParams} (hq : JoinedLinearOrderRange q)
    (hε : q.ε ≤ 1 / 16) : 3 ≤ q.xiCut := by
  have hε₀ := q.eps_pos
  have hK := q.K_pos
  have hp := mul_pos q.alpha_pos q.L_pos
  have ht : 16 ≤ 1 / q.ε := by
    rw [le_div_iff₀ hε₀]
    linarith
  have h₁ := (abs_le.1 hq.log_le).1
  have h₂ : Real.log q.K ≤ 1 / 32 * (1 / q.ε) := by
    have h₃ : Real.log q.K = 1 / 32 * Real.log (1 / q.ε) := by
      rw [JoinedParams.K, radialCut, Real.log_rpow hε₀, one_div q.ε, Real.log_inv]
      ring
    have h₄ := Real.log_le_sub_one_of_pos (show 0 < 1 / q.ε by positivity)
    rw [h₃]
    linarith
  have h₃ : q.xiCut = (Real.log (1 / (q.α * q.L)) - Real.log q.K) / 2 := by
    rw [JoinedParams.xiCut, radialXi, ← Real.log_div (by positivity) hK.ne', div_div]
  have h₄ : Real.log (1 / (q.α * q.L)) = Real.log (1 / (q.α * (q.ε ^ 2 * q.ℓ))) := rfl
  rw [h₃, h₄]
  linarith [q.alpha_lt]

namespace JoinedParams

private theorem half_mono {Ω : ℝ × ℝ} {Ω₀ : ℝ} (h : |Ω.1| + |Ω.2| ≤ Ω₀) :
    smallHalfConstant Ω ≤ smallHalfConstant (Ω₀, 0) := by
  have h₀ : 0 ≤ Ω₀ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h
  have h₁ : 1 ≤ smallUnitConstant smallShellProfile Ω := one_le_smallUnitConstant _ _
  have h₂ : smallUnitConstant smallShellProfile Ω ≤ smallUnitConstant smallShellProfile (Ω₀, 0) := by
    have h₃ : 0 < 1 + |Ω.1| + |Ω.2| := by positivity
    unfold smallUnitConstant at h₁ ⊢
    refine mul_le_mul_of_nonneg_right ?_ (pos_of_mul_pos_right (zero_lt_one.trans_le h₁) h₃.le).le
    change 1 + |Ω.1| + |Ω.2| ≤ 1 + |Ω₀| + |(0 : ℝ)|
    rw [abs_of_nonneg h₀, abs_zero]
    linarith
  have h₄ : 0 ≤ smallUnitConstant smallShellProfile Ω := zero_le_one.trans h₁
  have h₅ := h₄.trans h₂
  unfold smallHalfConstant smallRegularConstant
  gcongr

private theorem half_nonneg (Ω : ℝ × ℝ) : 0 ≤ smallHalfConstant Ω :=
  mul_nonneg (by norm_num) (smallRegularConstant_nonneg _ (by norm_num) le_rfl
    (zero_le_one.trans (one_le_smallUnitConstant _ _)) le_rfl)

private theorem absorb_scalar {t A S η δ T Y N₁ B C₀ : ℝ} {c : ℕ} (ht : 1 ≤ t) (hη : 0 ≤ η)
    (hA : 0 ≤ A) (hA' : A ≤ S) (hT : 0 ≤ T) (hB : 0 ≤ B) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ C₀ * η)
    (hN : N₁ ^ 2 = Y * t ^ c * B) (hY : 0 ≤ Y) (hsmall : S * C₀ * T * Y ≤ t) :
    A * (δ * (T * t ^ 4) * N₁ ^ 2) ≤ t ^ (c + 5) * η * B := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hS : 0 ≤ S := hA.trans hA'
  rw [hN]
  calc
    _ ≤ S * (C₀ * η * (T * t ^ 4) * (Y * t ^ c * B)) := by gcongr
    _ = S * C₀ * T * Y * (t ^ (c + 4) * η * B) := by ring
    _ ≤ t * (t ^ (c + 4) * η * B) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by ring

/-- Lemma 5.6, (5.38), for the local multipliers and the part `Π_τ χ E Π_τ` of the small operator on
the outer interval, in the order of the parameters of Proposition 5.3. There is a numerical exponent
`c` such that the following holds for every localization exponent `N₀ ≥ 5`, every bound `Ω₀` of
`|Ω₁| + |Ω₂|`, every `ℓ > 0`, all constants `a₀, Cρ > 0` of the clock, all small `ε`, every odd `p`
within one of the exponent parameter, all parameters `q` with these data and every actual radial
clock.

Let the coefficients of `E` satisfy `E.Small q m η` with `m ≥ 6` and `η ≥ 0`, let `|τ| ≤ 1`, and let
`(f, F)` be a joined field. Put `h = Π_τ χ E Π_τ F`. For every weight of the joined norms the
pairing of `h` with `F_x + η_b ∂_Ω F + ε λ F` on the outer interval, minus the pairing of the
representation of `h` on the ball with the ball multiplier of `f`, is at most `ε ^ (-c) η 𝔅²` in
absolute value. Here `𝔅²` is the outer energy of `F` plus `ε⁻¹` times the ball bulk of `f`. The
exponent does not depend on `m, N₀, Ω₀, ℓ`. The bound is uniform in the width, with `τ = 0`
included. -/
theorem exists_eventually_principalSmall_local :
    ∃ c : ℕ, ∀ N₀ : ℕ, 5 ≤ N₀ → ∀ Ω₀ : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ∀ a₀ Cρ : ℝ, 0 < a₀ → 0 < Cρ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
      ∀ {rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
        {m : ℕ}, 6 ≤ m → ∀ {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator}, E.Small q m η →
        ∀ {τ : ℝ}, |τ| ≤ 1 → ∀ (i : Option UnitSphere), ∀ z ∈ q.fieldSpace,
          |(∫ w, (q.outerMultiplier z.2 : Outer → ℝ) w * (q.averagedOuter E τ z.2 : Outer → ℝ) w
              ∂q.outerMeasure i) -
            ballLoad H i z.1 (q.sourceToBall (q.averagedOuter E τ z.2) : Cell → ℝ)| ≤
              q.ε⁻¹ ^ c * η * basicEnergy H i z ^ 2 := by
  obtain ⟨M, hM₀, hM⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨D, hD₀, hD⟩ := exists_abs_iteratedDeriv_ballRadialCutoff_le 1
  obtain ⟨c, C, hC, henergy⟩ := exists_small_component_energy_le
  refine ⟨c + 49 + 5, fun N₀ hN₀ Ω₀ ℓ hℓ a₀ Cρ ha₀ hCρ => ?_⟩
  let C₀ := 84360 * (1 + 5 * M) * (1 + |Ω₀|)
  let T := 20 + 10 / a₀ + (5 + D) / a₀ ^ 2
  filter_upwards [eventually_roundedOddExponent_le_pow_div_hundred hℓ 5,
    eventually_joinedLinear_ball_terms hℓ ha₀ hCρ, eventually_joinedLinearOrderRange hℓ,
    eventually_joinedLinearOrderGood 1 hℓ, eventually_norm_outerLogWeightGradient_radialOuterRho_le hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop
      (smallHalfConstant (Ω₀, 0) * C₀ * T * (2 * C)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)]
    with ε hsmall hterms hrange hgood hgrad habsorb hε₁
  intro p hp hpε q hqε hqℓ hqα hqN hΩ rc ξ ϱ H m hm η hη E hE τ hτ i z hz
  have hround : |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 := by
    rw [hqα, hqε, hqℓ]
    exact abs_one_div_sub_scale_le_half hpε
  have hα : q.α ≤ q.ε ^ 5 / 100 := by
    rw [hqα, hqε]
    exact hsmall p hp hpε
  have hq := hrange p hp hpε q hqε hqℓ hqα
  have hg := hgood p hp hpε q hqε hqℓ hqα
  subst hqε hqℓ
  have hε₁₆ : q.ε ≤ 1 / 16 := hε₁.2.le
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  have hξ : 3 ≤ ξ rc := H.seam.symm ▸ hq.small_three_le_xiCut hε₁₆
  -- the cutoff and the weight
  have hDε (s : ℝ) : |_root_.deriv (ballRadialCutoff q.ε) s| ≤ D := by
    have h₁ := hD q.ε s
    rw [iteratedDeriv_one, pow_one] at h₁
    refine h₁.trans (mul_le_of_le_one_right hD₀ (inv_le_one_of_one_le₀ (one_le_pow₀ ?_)))
    rw [Real.le_log_iff_exp_le (inv_pos.2 q.eps_pos)]
    have h₂ : 16 ≤ q.ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) q.eps_pos, ← one_div]
      exact hε₁₆
    refine le_trans ?_ h₂
    have h₃ : Real.exp (1 / 2) ≤ 2 := by
      have h₄ := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h₄
      have h₅ := Real.exp_pos (1 / 2)
      have h₆ := mul_le_mul_of_nonneg_left h₄ h₅.le
      rw [mul_inv_cancel₀ h₅.ne'] at h₆
      linarith
    have h₄ : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h₄]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h₃ 2).trans (by norm_num)
  have hΛ (ystar y : UnitSphere) :
      ‖outerLogWeightGradient q.S (radialOuterRho q.ε q.ℓ q.α q.N₀ ystar) y‖ ≤ 1 / 3 := by
    refine (hgrad q.α q.alpha_pos q.alpha_lt hq.log_le q.N₀ (by omega) ystar y).trans ?_
    have h₁ := pow_le_one₀ (n := 4) q.eps_pos.le q.eps_lt_one.le
    linarith
  -- the source on the ball
  have hA := q.averagedOuter_periodic hE.outer_periodic τ hz.2.1
  obtain ⟨hIb, hball, hload⟩ := hterms q rfl rfl hα hround (by omega) H i z.1 hz.1
  have hb := (hload (h := (q.sourceToBall (q.averagedOuter E τ z.2) : Cell → ℝ))
    (joinedSmoothAlgebra_contDiff _).continuous.measurable
    (joinedLinearBallPeriodic_eq_of_mk_eq (q.sourceToBall_periodic hA))
    (q.ballMeasure_memLp i _).integrable_sq).1
  -- the first-order norm
  have hX := q.integral_outerDensity_nonneg i z.2
  have hsq : basicEnergy H i z ^ 2 = (∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i) +
      q.ε⁻¹ * ballBulk H i z.1 := Real.sq_sqrt (add_nonneg hX (mul_nonneg ht₀ hIb))
  set 𝔅 := basicEnergy H i z ^ 2 with h𝔅
  have h𝔅₀ : 0 ≤ 𝔅 := sq_nonneg _
  have hN (a : Option SmallDirection) : ∫ w, q.smallWeight i w.2.2 *
      smallLineFun (q.smallComponent a (q.smallPlateau * z.2)) w ^ 2 ∂smallLineMeasure q.S ≤
        √(2 * C * q.ε⁻¹ ^ (c + 49) * 𝔅) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    refine (henergy H hg i hz a).trans ?_
    have h₁ : ∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i ≤ q.ε⁻¹ ^ 49 * 𝔅 := by
      have h₂ : ballBulk H i z.1 ≤ 𝔅 := by
        rw [hsq]
        have h₃ := mul_le_mul_of_nonneg_right ht hIb
        linarith
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos q.eps_pos 49), mul_comm]
      exact hball.trans h₂
    have h₂ : ∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i ≤ q.ε⁻¹ ^ 49 * 𝔅 := by
      refine le_trans ?_ (le_mul_of_one_le_left h𝔅₀ (one_le_pow₀ ht))
      rw [hsq]
      exact le_add_of_nonneg_right (mul_nonneg ht₀ hIb)
    calc
      _ ≤ C * q.ε⁻¹ ^ c * (q.ε⁻¹ ^ 49 * 𝔅 + q.ε⁻¹ ^ 49 * 𝔅) :=
        mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity)
      _ = _ := by ring
  have hδ := hE.smallOuterBound (hq.small_four_le_S hε₁₆) hη hm hM
  have hδ₀ : 0 ≤ q.smallActualConstant M * η := by
    unfold smallActualConstant
    positivity
  have hmain := hδ.abs_pairing_le H hδ₀ hE.outer_symm hE.outer_periodic hE.support hε₁₆ hτ ha₀ hξ hDε
    hΛ i hz (Real.sqrt_nonneg _) hN hb
  refine hmain.trans ?_
  have hδ₁ : q.smallActualConstant M * η ≤ C₀ * η := by
    refine mul_le_mul_of_nonneg_right ?_ hη
    change 84360 * (1 + 5 * M) * (1 + |q.Ω.1| + |q.Ω.2|) ≤ 84360 * (1 + 5 * M) * (1 + |Ω₀|)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [le_abs_self Ω₀]
  exact absorb_scalar (T := T) (Y := 2 * C) ht hη (half_nonneg _) (half_mono hΩ) (by positivity) h𝔅₀
    hδ₀ hδ₁ (Real.sq_sqrt (by positivity)) (by positivity) habsorb

end JoinedParams

end NLW
