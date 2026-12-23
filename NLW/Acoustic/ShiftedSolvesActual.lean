module

public import NLW.Acoustic.ShiftedSolvesActualBase
public import NLW.Radial.JoinedLinearBasicEstimate
import NLW.Acoustic.TorusTube
import NLW.Radial.JoinedLinearMainExists
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Shifted solves for the actual base family

Theorem 3(i), for the family of seeds with the dampings `δ` of Proposition 6.1, in the order of the
parameters of Proposition 5.3: the exponents and the thresholds for the weight and for the number
`N` of the angular construction, then `N₀`, `N`, the wave class, `ℓ`, all small `ε`, every rounded
odd exponent, and last the damping.

Proposition `linear` enters through `exists_joinedLinearAt`, hence under the hypothesis
`BasicBallPart`. The other hypotheses are Input 1 of `GraphJoinFourInputs` (the `C⁴⁸` limit and the
base inputs of the family), the facts `ShiftedSolvesBaseData` on its profiles, and the identities
`ShiftedOperatorIdentity` for the trial fields. -/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Cover" => Angles × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

/-- For small `ε` the rounded odd exponents are above the threshold of the blowup theorem. -/
private theorem eventually_threshold_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      1 < p → conditionalBlowupThreshold ≤ p := by
  have hT : 0 < 1 / ((conditionalBlowupThreshold : ℝ) + 1) := by positivity
  filter_upwards [eventually_roundedOddExponent_le_pow_div_hundred hℓ 1,
    nhdsWithin_le_nhds (Iio_mem_nhds hT)] with ε h hε p hp hpr hp₁
  have h₁ := h p hp hpr
  have h₂ : (1 : ℝ) < p := by exact_mod_cast hp₁
  have hε' : ε < 1 / ((conditionalBlowupThreshold : ℝ) + 1) := hε
  rw [pow_one, div_le_iff₀ (by linarith)] at h₁
  rw [lt_div_iff₀ (by positivity)] at hε'
  have h₃ : (conditionalBlowupThreshold : ℝ) ≤ p := by
    by_contra hn
    rw [not_le] at hn
    have h₄ : 0 < ε := by
      by_contra hε₀
      rw [not_lt] at hε₀
      nlinarith
    nlinarith
  exact_mod_cast h₃

/-- The rate of the clock of an angular construction has an irrational slope. -/
private theorem rate_irrational {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) {Ω : Angles}
    (hΩ : Ω = (2 * Real.pi)⁻¹ • angularTime N) :
    (ε⁻¹ • Ω).1 ≠ 0 ∧ Irrational ((ε⁻¹ • Ω).2 / (ε⁻¹ • Ω).1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ : (angularTime N).1 ≠ 0 := by
    change (1 : ℝ) / (10 * N) ≠ 0
    positivity
  have h₂ : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  subst hΩ
  constructor
  · change ε⁻¹ * ((2 * Real.pi)⁻¹ * (angularTime N).1) ≠ 0
    exact mul_ne_zero (inv_ne_zero hε.ne') (mul_ne_zero h₂ h₁)
  · change Irrational (ε⁻¹ * ((2 * Real.pi)⁻¹ * (angularTime N).2) /
      (ε⁻¹ * ((2 * Real.pi)⁻¹ * (angularTime N).1)))
    rw [mul_div_mul_left _ _ (inv_ne_zero hε.ne'), mul_div_mul_left _ _ h₂]
    exact irrational_angular_time_ratio hN

/-- Theorem 3(i): the shifted solves of the orders `3 ≤ n ≤ 200` for the actual base family, for all
small `ε`, every rounded odd exponent and all small damping.

The order `M` is at least `trialPhaseBallOrder 2 + 14`; it is fixed first, with the numerical
constant `cW` of the wave class. The exponent `B` and the thresholds `N₀min`, `Nmin` depend on `M`,
`cW` and `cb` only. Then `N₀`, `N`, the wave class `w` and `ℓ > 0` are chosen, `ε` is small and `p`
is a rounded odd exponent. For the parameters `q` and a large coefficient `P₁` of the wave class
assume

* the `C⁴⁸` limit and the base inputs of the family `seedDampingBase … fb Gc`, conclusions of
  `eventually_seedCore_baseInputs_of_comparison`;
* the facts `ShiftedSolvesBaseData` for a set `Trial` of ball fields and a height `low > 0`;
* for all small damping, all fields of `Trial` and all orders `n`, the identity
  `ShiftedOperatorIdentity` of the shifted operator of the trial graph with a joined operator whose
  small part has size `ε ^ B`, at the points of null height above `low`.

Then the shifted solves hold for all small `δ`. The hypothesis `BasicBallPart cb` is the one of
`exists_joinedLinearAt`. No bound uniform in `δ` or in the shift is claimed. -/
theorem exists_eventually_graphJoinShiftedSolves {cb : ℕ} (hball : JoinedParams.BasicBallPart cb)
    {M : ℕ} (hM : trialPhaseBallOrder 2 + 14 ≤ M) {cW : ℝ} (hcW : 0 ≤ cW) :
    ∃ B N₀min Nmin : ℕ, ∀ N₀ ≥ N₀min, ∀ N ≥ Nmin, ∀ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
          ∀ P₁ : Smooth, q.IsWave M cW w P₁ → ∀ (low : ℝ) (g : ℝ → ℝ) (P : Cover → ℝ)
            (fb : ℝ → Slow → ℝ) (Gc : ℝ → Cover → ℝ) (Trial : Set (Slow → ℝ))
            (e : OrthonormalBasis (Fin 3) ℝ Space), 0 < low →
            GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω)
              (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
              (seedDampingBase q.α q.L q.K q.ε g fb Gc) →
            (∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
              GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ (fullConeSimilarityRadius q.α q.L) η
                (seedDampingBase q.α q.L q.K q.ε g fb Gc δ)) →
            ShiftedSolvesBaseData q.ε q.α q.L q.K low q.Ω g P fb Gc Trial →
            (∃ cap > (0 : ℝ), ∀ δ ∈ Ioc 0 cap, ∀ f ∈ Trial, ∀ n : Order,
              q.ShiftedOperatorIdentity P₁ M (trialPhaseBallOrder (n.val - 1) + 14) (q.ε ^ B)
                (hyperboloidRadiusOf (levelRadius (q.α * q.L) low)) q.α δ
                  (((n.val - 1 : ℕ) : ℝ) * δ) e
                    (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f))) →
            ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂, GraphJoinShiftedSolves p (q.ε⁻¹ • q.Ω) 1 1 δ
              (fullConeSimilarityRadius q.α q.L) (seedDampingBase q.α q.L q.K q.ε g fb Gc δ) := by
  have hM₃₂ : 32 ≤ M := by
    refine le_trans ?_ hM
    unfold trialPhaseBallOrder trialWaveBallOrder
    omega
  obtain ⟨c, B, N₀min, Nmin, h⟩ := exists_joinedLinearAt hball M hM₃₂ hcW
  refine ⟨B, N₀min, max Nmin 1, fun N₀ hN₀ N hN w ℓ hℓ => ?_⟩
  filter_upwards [h N₀ hN₀ N ((le_max_left _ _).trans hN) w ℓ hℓ, eventually_threshold_le hℓ]
    with ε hε hthr
  rintro p hp hpr q rfl rfl hα hqN P₁ hP low g P fb Gc Trial e hlow hlim hbase hdata hid
  have hp₁ : 1 < p := by
    have h₁ : 0 < 2 / ((p : ℝ) - 1) := hα ▸ q.alpha_pos
    have h₂ : 0 < (p : ℝ) - 1 := (div_pos_iff_of_pos_left two_pos).1 h₁
    exact_mod_cast sub_pos.1 h₂
  obtain ⟨hrate, hirr⟩ := rate_irrational (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN))
    q.eps_pos hP.velocity
  have hsupp : JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) P₁ :=
    hP.large.support
  refine JoinedParams.exists_graphJoinShiftedSolves_of_baseData (hthr p hp hpr hp₁) hα hrate hirr
    hlow e hlim hbase hdata hP.periodic (fun y hy => hsupp y fun hmem => ?_) hM hid fun E hE A hA =>
      hε p hp hpr q rfl rfl hα hqN P₁ hP E hE none A hA
  have h₁ := (le_div_iff₀ q.eps_pos).1 hmem.2
  linarith only [h₁, hy, mul_comm y.1 q.ε]

end NLW
