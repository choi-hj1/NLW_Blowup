module

public import NLW.Radial.JoinedLinearBasicEstimate

import NLW.Radial.BasicBCloseConnectBase
import NLW.Radial.JoinedLinearBridgeEnergy
import NLW.Radial.PrincipalSmallBallLimit
import NLW.Radial.PrincipalSmallBallLoad
import NLW.Radial.PrincipalSmallBallOperator
import NLW.Radial.PrincipalSmallBallStrip
import NLW.Radial.SmallProductBallWeight
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator on the ball against the ball multiplier

Proposition 5.7, step 4 of the proof (the part of the small operator averaged on the ball). For the
actual radial clock the pairing of the ball multiplier of `f` with `Π_τ χ' E Π_τ f` is at most `ε⁻¹
^ 56 η 𝔅²`, where `𝔅` is the energy in (5.40), for all widths `|τ| ≤ 1/100` including `τ = 0`. The
width does not depend on the small operator, and the bound is linear in its size `η`. This gives the
hypothesis `BasicBallPart` of the basic estimate with the exponent `56`. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

private theorem smallTimeFactor_le (q : JoinedParams) {Ω₀ : ℝ} (hΩ : |q.Ω.1| + |q.Ω.2| ≤ Ω₀) :
    q.smallTimeFactor ≤ (1 + |Ω₀|) * q.ε⁻¹ := by
  have hi : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  rw [smallTimeFactor]
  have h := mul_le_mul_of_nonneg_left (hΩ.trans (le_abs_self Ω₀)) (zero_le_one.trans hi)
  linarith

private theorem gain_constant_le (q : JoinedParams) (a₀ : ℝ) :
    1 + (a₀ * q.ε ^ 2)⁻¹ ≤ (1 + a₀⁻¹) * q.ε⁻¹ ^ 2 := by
  have hi : 1 ≤ q.ε⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le)
  rw [mul_inv, inv_pow, add_mul, one_mul, ← inv_pow]
  linarith

/-- The powers of `ε` in the bound of the ball pairing. -/
private theorem power_le {ε C₁ C₂ Cρ a M F Ω η N I B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hCρ : 0 ≤ Cρ) (ha : 0 ≤ a) (hM : M ≤ C₂ * Cρ * (a * ε⁻¹ ^ 2))
    (hF₀ : 0 ≤ F) (hF : F ≤ Ω * ε⁻¹) (hη : 0 ≤ η) (hN : ε ^ 49 * N ≤ I) (hI : 0 ≤ I)
    (hIB : ε⁻¹ * I ≤ B ^ 2) (hD : C₁ * C₂ * Cρ * a * Ω ^ 2 ≤ ε⁻¹) (hN₀ : 0 ≤ N) :
    C₁ * M * F ^ 2 * ε⁻¹ ^ 2 * η * N ≤ ε⁻¹ ^ 56 * η * B ^ 2 := by
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hi₀ : 0 < ε⁻¹ := inv_pos.2 hε
  have hNB : N ≤ ε⁻¹ ^ 49 * B ^ 2 := by
    calc
      N = ε⁻¹ ^ 49 * (ε ^ 49 * N) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]
      _ ≤ ε⁻¹ ^ 49 * I := mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hI hi).trans hIB) (by positivity)
  have hF₂ : F ^ 2 ≤ (Ω * ε⁻¹) ^ 2 := pow_le_pow_left₀ hF₀ hF 2
  calc
    _ ≤ C₁ * (C₂ * Cρ * (a * ε⁻¹ ^ 2)) * (Ω * ε⁻¹) ^ 2 * ε⁻¹ ^ 2 * η * (ε⁻¹ ^ 49 * B ^ 2) := by
      gcongr
    _ = C₁ * C₂ * Cρ * a * Ω ^ 2 * (ε⁻¹ ^ 55 * η * B ^ 2) := by ring
    _ ≤ ε⁻¹ * (ε⁻¹ ^ 55 * η * B ^ 2) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by ring

/-- Proposition 5.7, step 4 of the proof (the part of the small operator averaged on the ball), with
an explicit width. For every `N₀ ≥ 5`, every bound `Ω₀` of `|Ω₁| + |Ω₂|`, every scale `ℓ > 0`, all
constants `a₀, C_ρ > 0` and all small `ε`, for every odd `p` within one of the exponent parameter,
every actual radial clock with the constants `a₀, C_ρ`, every small operator of size `η ≥ 0` in the
uniformly local norms of order `m ≥ 32`, all widths `|τ| ≤ 1/100` including `τ = 0`, every weight
and every field of the joined space, the pairing of the ball multiplier with the averaged small
operator on the ball is at most `ε⁻¹ ^ 56 η` times the square of the basic energy. -/
theorem eventually_abs_ballLoad_averagedBall_le (N₀ : ℕ) (hN₀ : 5 ≤ N₀) (Ω₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₀ Cρ : ℝ} (ha₀ : 0 < a₀) (hCρ : 0 < Cρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
    ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
      |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
    ∀ {rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
      {m : ℕ}, 32 ≤ m → ∀ {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator}, E.Small q m η →
      ∀ {τ : ℝ}, |τ| ≤ 1 / 100 → ∀ (i : Option UnitSphere), ∀ z ∈ q.fieldSpace,
        |ballLoad H i z.1 (q.averagedBall E τ z.1 : Cell → ℝ)| ≤
          q.ε⁻¹ ^ 56 * η * basicEnergy H i z ^ 2 := by
  obtain ⟨C₁, hC₁, hpair⟩ := exists_abs_smallBallPair_averagedBall_le
  obtain ⟨C₂, hC₂, hgain⟩ := exists_smallBallTest_gain
  filter_upwards [eventually_joinedLinear_ball_terms hℓ ha₀ hCρ, eventually_smallBall_strip_le hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 5,
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop (C₁ * C₂ * Cρ * (1 + a₀⁻¹) * (1 + |Ω₀|) ^ 2)]
    with ε hterms hstrip hround hD
  rintro p hp hpε q rfl rfl hα hqN hΩ rc ξ ϱ H m hm η hη E hE τ hτ i z hz
  have hε := q.eps_pos
  have hα₅ : q.α ≤ q.ε ^ 5 / 100 := by
    rw [hα]
    exact hround p hp hpε
  have hscale : |1 / q.α - q.ε ^ 2 * q.ℓ * Real.exp (1 / q.ε)| ≤ 1 / 2 := by
    rw [hα]
    exact abs_one_div_sub_scale_le_half hpε
  have hα₄ : q.α ≤ 1 / 4 := by
    have := pow_le_one₀ (n := 5) hε.le q.eps_lt_one.le
    linarith
  have hS := hstrip q rfl rfl hα₅ hscale H
  have htest := hgain H ha₀ hCρ hα₄
  have hG : Continuous (q.smallBallGainAt rc ξ ϱ) := by
    have h := (htest none).continuous
    have h₁ : (fun Y => q.ballWeight none Y * q.smallBallGainAt rc ξ ϱ Y) =
        q.smallBallGainAt rc ξ ϱ := funext fun Y => one_mul _
    rwa [h₁] at h
  obtain ⟨hI, hN, hload⟩ := hterms q rfl rfl hα₅ hscale (hqN ▸ hN₀) H i z.1 hz.1
  have hX := q.integral_outerDensity_nonneg i z.2
  have hB : basicEnergy H i z ^ 2 = (∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i) +
      q.ε⁻¹ * ballBulk H i z.1 :=
    Real.sq_sqrt (add_nonneg hX (mul_nonneg (inv_nonneg.2 hε.le) hI))
  have hmain (σ : ℝ) (hσ : σ ≠ 0) (hσ₁ : |σ| ≤ 1 / 100) :
      |ballLoad H i z.1 (q.averagedBall E σ z.1 : Cell → ℝ)| ≤
        q.ε⁻¹ ^ 56 * η * basicEnergy H i z ^ 2 := by
    rw [ballLoad_eq_smallBallPair H hS hG i (q.continuous_ballWeight i) hz.1
      (q.averagedBall_periodic hE.ball_periodic σ hz.1) (q.averagedBall_eq_zero E hσ₁ z.1)]
    have hM₀ : 0 ≤ C₂ * Cρ * (1 + (a₀ * q.ε ^ 2)⁻¹) := by positivity
    refine (hpair q i (by omega) hη hE (htest i) hM₀ hz.1 hσ hσ₁).trans ?_
    refine power_le hε q.eps_lt_one.le hC₁ hC₂ hCρ.le (by positivity)
      (mul_le_mul_of_nonneg_left (q.gain_constant_le a₀) (by positivity))
      (zero_le_one.trans q.one_le_smallTimeFactor) (q.smallTimeFactor_le hΩ) hη hN hI
      (by rw [hB]; linarith) hD (integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases eq_or_ne τ 0 with rfl | hτ₀
  · refine abs_ballLoad_averagedBall_zero_le H i hE.ball_periodic hz
      (L := q.ε⁻¹ ^ 28 * √(q.ε⁻¹ * ballBulk H i z.1)) (by positivity) (fun h hh => ?_) hmain
    have h₁ := hload (h := (h : Cell → ℝ)) (joinedSmoothAlgebra_contDiff h).continuous.measurable
      (joinedLinearBallPeriodic_eq_of_mk_eq hh) (integrable_joinedSmooth_sq (q.ballMeasure_memLp i) h)
    exact ⟨h₁.1, h₁.2.trans_eq (mul_right_comm _ _ _)⟩
  · exact hmain τ hτ₀ hτ

/-- Proposition 5.7, step 4 of the proof (the part of the small operator averaged on the ball): the
hypothesis `BasicBallPart` of the basic estimate holds with the exponent `56`. -/
theorem basicBallPart : BasicBallPart 56 := by
  intro N₀ hN₀ Ω₀ ℓ hℓ a₀ Cρ ha₀ hCρ
  filter_upwards [eventually_abs_ballLoad_averagedBall_le N₀ hN₀ Ω₀ hℓ ha₀ hCρ] with ε h
  intro p hp hpε q hqε hqℓ hα hqN hΩ rc ξ ϱ H m hm η hη E hE
  exact ⟨1 / 100, by norm_num, h p hp hpε q hqε hqℓ hα hqN hΩ H hm hη hE⟩

end JoinedParams

end NLW
