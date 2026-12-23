module

public import NLW.Radial.DirectionalBasicSmall
public import NLW.Radial.PrincipalSmallAdditional

import all NLW.Radial.PrincipalSmallAdditional
import NLW.Radial.PrincipalSmallEnergyTotal
import NLW.Radial.PrincipalSmallLocalFinal
import NLW.Radial.BasicBCloseConnectBase
import NLW.Radial.JoinedLinearBasicBounds
import NLW.Radial.OuterWeightGradient
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator with the directional averages against the additional test, all parameters

Section 5.4, (5.38) for the additional test (5.41), with the directional averages and the
coefficients of Proposition 5.3(ii). The pairing of `Π_τ χ E Π_τ F` with the test `Π_τ S₀ Π_τ (√ρ
F_x)` is at most `ε ^ (-c) η s 𝔅²`, where `η` is the size of the coefficients along `∂ₓ`, `∂_Ω` and
the rotations, `s` is the size of `S₀` with its commutators, and `𝔅²` is the outer energy plus `ε⁻¹`
times the ball bulk. The exponent `c` is numerical. The bound holds for `|τ| ≤ 1` and small `ε`, and
the bounds on `S₀` are a hypothesis.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams}

/-- Section 5.4, (5.38) for the additional test and the directional averages `Π_τ`, in the order of
the parameters of Proposition 5.3. There is a numerical exponent `c` such that the following holds
for every localization exponent `N₀ ≥ 5`, every bound `Ω₀` of `|Ω₁| + |Ω₂|`, every `ℓ > 0`, all
constants `a₀, Cρ > 0` of the clock, all small `ε`, every odd `p` within one of the exponent
parameter, all parameters `q` with these data and every actual radial clock.

Let the coefficients of `E` satisfy `E.LineSmall q m η` with `m ≥ 10` and `η ≥ 0`, let `|τ| ≤ 1`,
and let `(f, F)` be a joined field. Let `S₀` be any operator with the bounds
`DirectionalWaveOperator s`: this is the hypothesis on the test, and no such operator is constructed
here. For every weight `ρ` of the joined norms, the pairing of `√ρ χ₁ Π_τ χ E Π_τ F` with `Π_τ S₀
Π_τ (√ρ χ₁ F_x)` over the extended line, where `χ₁` is the cutoff `cut`, is at most `ε ^ (-c) η s
𝔅²` in absolute value. Here `𝔅²` is the outer energy of `F` plus `ε⁻¹` times the ball bulk of `f`.
The exponent does not depend on `m, N₀, Ω₀, ℓ, s`. The bound is uniform in the width, with `τ = 0`
included. -/
theorem exists_eventually_directionalBasic_additional :
    ∃ c : ℕ, ∀ N₀ : ℕ, 5 ≤ N₀ → ∀ Ω₀ : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ∀ a₀ Cρ : ℝ, 0 < a₀ → 0 < Cρ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
      ∀ {rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
        {m : ℕ}, 10 ≤ m → ∀ {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator}, E.LineSmall q m η →
        ∀ {τ : ℝ}, |τ| ≤ 1 →
        ∀ {s : ℝ} {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)},
          q.DirectionalWaveOperator s S₀ →
        ∀ (i : Option UnitSphere) (z : Ball × Smooth) (hz : z ∈ q.fieldSpace)
          (hH : SmallInside (q.cut * q.directionalOuterPart E τ z.2)),
          |⟪q.lineVec i hH, q.directionalBasicTest τ S₀ (q.cutRadial i hz.2.1)⟫_ℝ| ≤
            q.ε⁻¹ ^ c * η * s * basicEnergy H i z ^ 2 := by
  obtain ⟨D, hD₁, hD⟩ := exists_directionalBasicTame_innerCutoff
  obtain ⟨c, C, hC, henergy⟩ := exists_component_le_basicEnergy
  refine ⟨c + 1, fun N₀ hN₀ Ω₀ ℓ hℓ a₀ Cρ ha₀ hCρ => ?_⟩
  filter_upwards [eventually_roundedOddExponent_le_pow_div_hundred hℓ 5,
    eventually_joinedLinear_ball_terms hℓ ha₀ hCρ, eventually_joinedLinearOrderRange hℓ,
    eventually_joinedLinearOrderGood 1 hℓ, eventually_norm_outerLogWeightGradient_radialOuterRho_le
        hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop (additionalBound Ω₀ * D * C),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)]
    with ε hsmall hterms hrange hgood hgrad habsorb hε₁
  intro p hp hpε q hqε hqℓ hqα hqN hΩ rc ξ ϱ H m hm η hη E hE τ hτ s S₀ hS i z hz hH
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
  have hΛ (y : UnitSphere) : ‖outerLogWeightGradient q.S (q.basicRho i) y‖ ≤ 1 / 3 := by
    cases i with
    | none => exact norm_outerLogWeightGradient_one_le y
    | some ystar =>
      refine (hgrad q.α q.alpha_pos q.alpha_lt hq.log_le q.N₀ (by omega) ystar y).trans ?_
      have h₁ := pow_le_one₀ (n := 4) q.eps_pos.le q.eps_lt_one.le
      linarith
  obtain ⟨hIb, hball, -⟩ := hterms q rfl rfl hα hround (by omega) H i z.1 hz.1
  have h𝔅₀ : 0 ≤ basicEnergy H i z ^ 2 := sq_nonneg _
  have hY : 0 ≤ C * q.ε⁻¹ ^ c * basicEnergy H i z ^ 2 := by positivity
  have hcomp := henergy H hg i hz hIb hball
  have hEb : q.DirectionalBasicSmall E (D * η) := by
    have h (e : Smooth) (h₁ : ∀ (w : LineOuterWord m) (z : Outer), ‖z.2.2‖ = 1 →
        |(w.map q.outerField e : Outer → ℝ) z| ≤ η) (h₂ : e ∈ smallPeriodic) :
        q.DirectionalBasicTame (q.innerCutoff * e) (D * η) := hD hm h₂ h₁
    exact ⟨fun k n => h _ (hE.outer_bound.1 k n) (hE.outer_periodic.1 k n),
      fun k => h _ (hE.outer_bound.2.1 k) (hE.outer_periodic.2.1 k),
      h _ hE.outer_bound.2.2 hE.outer_periodic.2.2⟩
  have hN (a : Option SmallDirection) {g : Smooth} (hg : SmallInside g)
      (h : g = q.smallComponent a (q.smallPlateau * z.2)) :
      ‖q.lineVec i hg‖ ≤ √(C * q.ε⁻¹ ^ c * basicEnergy H i z ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_component_sq hg, h]
    exact hcomp a
  refine (directionalBasic_abs_small_test_le hq hε₁₆ hτ hEb hE.outer_symm hE.outer_periodic
      hE.support hS hΛ
    hz.2.1 hH (hN none _ rfl) fun l => hN (some l) _ rfl).trans ?_
  exact absorb_additional ht hη hS.nonneg basicSmallConstant_nonneg (basicSmallConstant_le hΩ)
    (zero_le_one.trans hD₁) h𝔅₀ (Real.sq_sqrt hY) hC habsorb

end JoinedParams

end NLW
