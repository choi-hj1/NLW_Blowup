module

public import NLW.Acoustic.JoinedLinearSeedRead
import NLW.Acoustic.JoinedLinearSeedLocalEnergy
import NLW.Radial.SmallProductBallEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local bounds of the physical correction

Lemma 5.2(i) and Section 6.1. In the hyperbolic charts of radius `1 / 60` with centers `κ ≥ 0.88`
the square integrals of the derivatives of order at most `N` of the function of a joined field are
bounded by its localized norm of order `m ≥ N`, with a loss which is polynomial in `ε⁻¹` and
independent of the center. This holds for all small `ε`, rounded exponents and `|Ω₁| + |Ω₂| ≤ Ω₀`.
It proves `SeedLocalBounds`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The radius of the ball `κ ≥ 0.88` in the coordinates `Y = sinh ξ ω`. -/
@[expose] def JoinedParams.seedCoreRadius (q : JoinedParams) : ℝ :=
  Real.sinh (radialXi q.α q.L (22 / 25))

/-- In a chart of radius `1 / 60` with center in the ball `κ ≥ 0.88` one has `κ > 0.85`. -/
private theorem lt_ballKappa (q : JoinedParams) {a x : Space} (ha : ‖a‖ ≤ q.seedCoreRadius)
    (hx : x ∈ hyperbolicChartClosedBall a (1 / 60)) : 17 / 20 < q.ballKappa x := by
  have hαL := mul_pos q.alpha_pos q.L_pos
  have h₁ : Real.arsinh ‖a‖ ≤ radialXi q.α q.L (22 / 25) := by
    rw [← Real.arsinh_sinh (radialXi q.α q.L (22 / 25))]
    exact Real.arsinh_le_arsinh.2 ha
  have h₂ : Real.arsinh ‖x‖ ≤ radialXi q.α q.L (22 / 25) + 1 / 60 := by
    have h := hyperbolicChartDist_triangle x a 0
    rw [hyperbolicChartDist_zero, hyperbolicChartDist_zero] at h
    have h₃ : hyperbolicChartDist x a ≤ 1 / 60 := hx
    linarith only [h, h₁, h₃]
  have h₃ : radialKappa q.α q.L (radialXi q.α q.L (22 / 25)) = 22 / 25 :=
    radialKappa_radialXi q.alpha_pos q.L_pos (by norm_num)
  have h₄ : (22 / 25 : ℝ) * Real.exp (-(1 / 30)) ≤ q.ballKappa x := by
    rw [← h₃, JoinedParams.ballKappa, radialKappa, radialKappa, div_mul_eq_mul_div, ← Real.exp_add,
      div_le_div_iff_of_pos_right hαL, Real.exp_le_exp]
    linarith only [h₂]
  have h₅ := Real.add_one_le_exp (-(1 / 30) : ℝ)
  linarith only [h₄, h₅]

/-- The conditions of the change of variables hold for all small `ε`. -/
private theorem eventually_seedPullGood (N : ℕ) (Ω₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        SeedPullGood N q ∧ q.α * q.L * q.K ≤ 1 / 2 := by
  filter_upwards [eventually_seedTrialOpFar (N + 1) hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop Ω₀] with ε hε hΩε
  rintro p hp hpr q rfl hqℓ hα hΩ
  have h := hε p hp hpr q rfl hqℓ hα
  have hK := q.one_le_K
  have h₀ := h 0 (by norm_num) (by linarith only [hK])
  refine ⟨⟨h₀.range, hΩ.trans hΩε, h⟩, ?_⟩
  have h₁ := h₀.scale
  have h₂ : 0 < q.α * q.L * q.K := mul_pos (mul_pos q.alpha_pos q.L_pos) q.K_pos
  linarith only [h₁, h₂]

/-- Lemma 5.2(i): for every order `N` there is an exponent `c` such that for all small `ε`, at every
center `a` with `κ ≥ 0.88`, the square integral over the chart of radius `1 / 60` of the derivatives
of order at most `N` of the function of a joined field is at most the square of `ε ^ (-c)` times the
localized norm of order `m ≥ N` of one center `y`. The threshold depends on `N`, the bound `Ω₀` of
the velocity and `ℓ`. -/
theorem exists_eventually_seedLocalJetEnergy_le (N : ℕ) : ∃ c : ℕ, ∀ (Ω₀ : ℝ) {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ (y₀ : UnitSphere) (θ : Angles) (a : Space), ‖a‖ ≤ q.seedCoreRadius → ∃ y : UnitSphere,
          ∀ {m : ℕ}, N ≤ m → ∀ z : q.fieldSpace,
            seedLocalJetEnergy N (q.readBall z.1 : Slow → ℝ) θ a (1 / 60) ≤ ENNReal.ofReal
              ((q.ε⁻¹ ^ c * q.fieldNorm (some y) (q.fieldJet m (some y₀) z)) ^ 2) := by
  obtain ⟨C, hC, c, h⟩ := exists_seedLocalJetEnergy_le_fieldNorm N
  refine ⟨c + 1, fun Ω₀ ℓ hℓ => ?_⟩
  filter_upwards [eventually_seedPullGood N Ω₀ hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop C] with ε hε hCε
  rintro p hp hpr q rfl hqℓ hα hΩ y₀ θ a ha
  obtain ⟨hq, hK⟩ := hε p hp hpr q rfl hqℓ hα hΩ
  refine ⟨seedPole y₀ a, fun {m} hm z => ?_⟩
  refine (h q hq hK y₀ θ a (by norm_num) (fun x hx => lt_ballKappa q ha hx) hm z).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set X := q.ε⁻¹ ^ c * q.fieldNorm (some (seedPole y₀ a)) (q.fieldJet m (some y₀) z) with hX
  have h₁ : C ≤ q.ε⁻¹ ^ 2 := hCε.trans (le_self_pow₀ (hC.trans hCε) two_ne_zero)
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg X)).trans_eq ?_
  rw [hX, pow_succ]
  ring

/-- Section 6.1: the local bounds of the physical correction of smooth joined fields hold in the
charts of radius `1 / 60` with centers in the ball `κ ≥ 0.88`. The exponent `c₄` of the loss for
four derivatives is numerical. The bound of `k + 3` derivatives holds with some constant, which may
depend on all parameters, for the norm of any order `mid ≥ k + 3`. -/
theorem exists_eventually_seedLocalBounds : ∃ c₄ : ℕ, ∀ (k : ℕ) (Ω₀ : ℝ) {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ {m mid : ℕ}, 4 ≤ m → k + 3 ≤ mid → ∀ y₀ : UnitSphere,
          q.SeedLocalBounds m mid k y₀ q.seedCoreRadius (q.ε⁻¹ ^ c₄) := by
  obtain ⟨c₄, hlow⟩ := exists_eventually_seedLocalJetEnergy_le (1 + 3)
  refine ⟨c₄, fun k Ω₀ ℓ hℓ => ?_⟩
  obtain ⟨c, hhigh⟩ := exists_eventually_seedLocalJetEnergy_le (k + 3)
  filter_upwards [hlow Ω₀ hℓ, hhigh Ω₀ hℓ] with ε hlow hhigh
  rintro p hp hpr q rfl hqℓ hα hΩ m mid hm hmid y₀
  refine ⟨fun θ a ha => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hlow p hp hpr q rfl hqℓ hα hΩ y₀ θ a ha
    exact ⟨y, fun z => hy hm z⟩
  · obtain ⟨C, hC, hslot⟩ := q.exists_slotNorm_le_uniform (JoinedLinearBallIndex mid)
      (JoinedLinearOuterIndex mid) (some y₀)
    have hε₀ : 0 ≤ q.ε⁻¹ ^ c := pow_nonneg (inv_nonneg.2 q.eps_pos.le) c
    refine ⟨q.ε⁻¹ ^ c * C, mul_nonneg hε₀ hC, fun θ a ha z => ?_⟩
    obtain ⟨y, hy⟩ := hhigh p hp hpr q rfl hqℓ hα hΩ y₀ θ a ha
    refine (hy hmid z).trans (ENNReal.ofReal_le_ofReal ?_)
    have h₁ : q.fieldNorm (some y) (q.fieldJet mid (some y₀) z) ≤ C * ‖q.fieldJet mid (some y₀) z‖ :=
      hslot (some y) _
    rw [mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg hε₀ (q.slotNorm_nonneg _ _))
      (mul_le_mul_of_nonneg_left h₁ hε₀) 2

end NLW
