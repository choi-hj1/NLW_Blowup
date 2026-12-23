module

public import NLW.Radial.JoinedLinearBasicSmall
public import NLW.Radial.PrincipalSmallEnergyTotal
public import NLW.Radial.PrincipalSmallLocalFinal

import NLW.Radial.BasicBCloseConnectBase
import NLW.Radial.JoinedLinearBasicBounds
import NLW.Radial.OuterWeightGradient
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator against the additional test

Lemma 5.6, (5.38), for the additional test. The averaged small operator `Π_τ χ E Π_τ F` on the outer
interval is paired with the test `Π_τ S₀ Π_τ (√ρ F_x)`, cut off to the outer interval. The pairing
is at most `ε ^ (-c) η s 𝔅²`, where `η` is the size of the coefficients, `s` is the size of `S₀`
with its commutators, and `𝔅²` is the outer energy plus `ε⁻¹` times the ball bulk. The exponent `c`
is numerical and does not depend on the size of `S₀`.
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

/-- The norm of a component of the cut-off field over the extended line. -/
private theorem norm_component_sq {i : Option UnitSphere} {g : Smooth} (hg : SmallInside g) :
    ‖q.lineVec i hg‖ ^ 2 = ∫ w, q.smallWeight i w.2.2 * smallLineFun g w ^ 2
      ∂smallLineMeasure q.S := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lineVec_ae (q := q) (i := i) hg] with w hw
  have hρ : q.basicRho i w.2.2 = q.smallWeight i w.2.2 := by cases i <;> rfl
  rw [hw, hρ]
  change Real.sqrt _ * _ * (Real.sqrt _ * _) = _
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (q.smallWeight_pos i _).le, sq]

/-- The weighted norms over the extended line of the components of `χ F` are bounded by the joined
first-order norm with a polynomial loss. -/
private theorem exists_component_le_basicEnergy : ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {q : JoinedParams} {a₀ Cρ rc : ℝ} {ξ ϱ : ℝ → ℝ}
      (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc),
      (∀ x ∈ q.clampInterval, JoinedLinearOrderGood 1 q x) →
      ∀ (i : Option UnitSphere) {z : Ball × Smooth}, z ∈ q.fieldSpace → 0 ≤ ballBulk H i z.1 →
        q.ε ^ 49 * (∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i) ≤ ballBulk H i z.1 →
        ∀ a : Option SmallDirection,
          ∫ w, q.smallWeight i w.2.2 * smallLineFun (q.smallComponent a (q.smallPlateau * z.2)) w ^ 2
            ∂smallLineMeasure q.S ≤ C * q.ε⁻¹ ^ c * basicEnergy H i z ^ 2 := by
  obtain ⟨c, C, hC, h⟩ := exists_small_component_energy_le
  refine ⟨c + 49, 2 * C, by positivity, fun {q a₀ Cρ rc ξ ϱ} H hgood i z hz hIb hball a => ?_⟩
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  have hX := q.integral_outerDensity_nonneg i z.2
  have hsq : basicEnergy H i z ^ 2 = (∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i) +
      q.ε⁻¹ * ballBulk H i z.1 := Real.sq_sqrt (add_nonneg hX (mul_nonneg ht₀ hIb))
  have h𝔅₀ : 0 ≤ basicEnergy H i z ^ 2 := sq_nonneg _
  refine (h H hgood i hz a).trans ?_
  have h₁ : ∫ y, q.ballEnergyDensity z.1 y ∂q.ballMeasure i ≤ q.ε⁻¹ ^ 49 * basicEnergy H i z ^ 2 := by
    have h₂ : ballBulk H i z.1 ≤ basicEnergy H i z ^ 2 := by
      rw [hsq]
      have h₃ := mul_le_mul_of_nonneg_right ht hIb
      linarith
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos q.eps_pos 49), mul_comm]
    exact hball.trans h₂
  have h₂ : ∫ w, (q.outerDensity z.2 : Outer → ℝ) w ∂q.outerMeasure i ≤
      q.ε⁻¹ ^ 49 * basicEnergy H i z ^ 2 := by
    refine le_trans ?_ (le_mul_of_one_le_left h𝔅₀ (one_le_pow₀ ht))
    rw [hsq]
    exact le_add_of_nonneg_right (mul_nonneg ht₀ hIb)
  calc
    _ ≤ C * q.ε⁻¹ ^ c * (q.ε⁻¹ ^ 49 * basicEnergy H i z ^ 2 + q.ε⁻¹ ^ 49 * basicEnergy H i z ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity)
    _ = _ := by ring

private theorem average_mono {Ω : ℝ × ℝ} {Ω₀ : ℝ} (h : |Ω.1| + |Ω.2| ≤ Ω₀) :
    smallUnitConstant smallShellProfile Ω ≤ smallUnitConstant smallShellProfile (Ω₀, 0) := by
  have h₀ : 0 ≤ Ω₀ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h
  have h₁ : 1 ≤ smallUnitConstant smallShellProfile Ω := one_le_smallUnitConstant _ _
  have h₃ : 0 < 1 + |Ω.1| + |Ω.2| := by positivity
  unfold smallUnitConstant at h₁ ⊢
  refine mul_le_mul_of_nonneg_right ?_ (pos_of_mul_pos_right (zero_lt_one.trans_le h₁) h₃.le).le
  change 1 + |Ω.1| + |Ω.2| ≤ 1 + |Ω₀| + |(0 : ℝ)|
  rw [abs_of_nonneg h₀, abs_zero]
  linarith

/-- A bound of the constant of the additional test by the bound of the velocity of the torus. -/
private noncomputable def additionalBound (Ω₀ : ℝ) : ℝ :=
  let A := smallUnitConstant smallShellProfile (Ω₀, 0)
  smallRegularConstant (Fintype.card SmallDirection) (1 / 3) 0 A (2 * A + 3) * (3 + Ω₀)

private theorem basicSmallConstant_nonneg : 0 ≤ q.basicSmallConstant := by
  have h₁ : 0 ≤ q.averageConstant := zero_le_one.trans (one_le_smallUnitConstant _ _)
  exact mul_nonneg (smallRegularConstant_nonneg _ (by norm_num) le_rfl h₁ (by positivity))
    (zero_le_one.trans one_le_basicFlowSize)

private theorem basicSmallConstant_le {Ω₀ : ℝ} (h : |q.Ω.1| + |q.Ω.2| ≤ Ω₀) :
    q.basicSmallConstant ≤ additionalBound Ω₀ := by
  have h₁ : 0 ≤ q.averageConstant := zero_le_one.trans (one_le_smallUnitConstant _ _)
  have h₂ : q.averageConstant ≤ smallUnitConstant smallShellProfile (Ω₀, 0) := average_mono h
  have h₃ : q.basicFlowSize ≤ 3 + Ω₀ := by
    unfold basicFlowSize
    linarith
  have h₄ : 0 ≤ q.basicFlowSize := zero_le_one.trans one_le_basicFlowSize
  have h₅ := h₁.trans h₂
  refine mul_le_mul ?_ h₃ h₄ (smallRegularConstant_nonneg _ (by norm_num) le_rfl h₅ (by positivity))
  unfold smallRegularConstant
  gcongr

private theorem absorb_additional {t A S η s D Y N₁ B : ℝ} {c : ℕ} (ht : 1 ≤ t) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hA' : A ≤ S) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hN : N₁ ^ 2 = Y * t ^ c * B) (hY : 0 ≤ Y) (hsmall : S * D * Y ≤ t) :
    A * (D * η * s * N₁ ^ 2) ≤ t ^ (c + 1) * η * s * B := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hS : 0 ≤ S := hA.trans hA'
  rw [hN]
  calc
    _ ≤ S * (D * η * s * (Y * t ^ c * B)) := by gcongr
    _ = S * D * Y * (t ^ c * η * s * B) := by ring
    _ ≤ t * (t ^ c * η * s * B) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by ring

/-- Lemma 5.6, (5.38), for the additional test, in the order of the parameters of Proposition 5.3.
There is a numerical exponent `c` such that the following holds for every localization exponent `N₀
≥ 5`, every bound `Ω₀` of `|Ω₁| + |Ω₂|`, every `ℓ > 0`, all constants `a₀, Cρ > 0` of the clock, all
small `ε`, every odd `p` within one of the exponent parameter, all parameters `q` with these data
and every actual radial clock.

Let the coefficients of `E` satisfy `E.Small q m η` with `m ≥ 25` and `η ≥ 0`, let `|τ| ≤ 1`, and let
`(f, F)` be a joined field. Let `S₀` be any operator with the bounds `BasicWaveOperator s`: this is the
hypothesis on the test, and no such operator is constructed here. For every weight `ρ` of the joined
norms, the pairing of `√ρ χ₁ Π_τ χ E Π_τ F` with `Π_τ S₀ Π_τ (√ρ χ₁ F_x)` over the extended line, where
`χ₁` is the cutoff `cut`, is at most `ε ^ (-c) η s 𝔅²` in absolute value. Here `𝔅²` is the outer energy
of `F` plus `ε⁻¹` times the ball bulk of `f`. The exponent does not depend on `m, N₀, Ω₀, ℓ, s`. The
bound is uniform in the width, with `τ = 0` included. -/
theorem exists_eventually_principalSmall_additional :
    ∃ c : ℕ, ∀ N₀ : ℕ, 5 ≤ N₀ → ∀ Ω₀ : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ∀ a₀ Cρ : ℝ, 0 < a₀ → 0 < Cρ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ →
        |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
      ∀ {rc : ℝ} {ξ ϱ : ℝ → ℝ} (H : IsActualRadialClock q.ε q.ℓ q.α a₀ Cρ q.v ξ ϱ rc)
        {m : ℕ}, 25 ≤ m → ∀ {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator}, E.Small q m η →
        ∀ {τ : ℝ}, |τ| ≤ 1 →
        ∀ {s : ℝ} {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)},
          q.BasicWaveOperator s S₀ →
        ∀ (i : Option UnitSphere) (z : Ball × Smooth) (hz : z ∈ q.fieldSpace)
          (hH : SmallInside (q.cut * q.averagedOuter E τ z.2)),
          |⟪q.lineVec i hH, q.averagedTest τ S₀ (q.cutRadial i hz.2.1)⟫_ℝ| ≤
            q.ε⁻¹ ^ c * η * s * basicEnergy H i z ^ 2 := by
  obtain ⟨D, hD₁, hD⟩ := exists_basicTame_innerCutoff
  obtain ⟨c, C, hC, henergy⟩ := exists_component_le_basicEnergy
  refine ⟨c + 1, fun N₀ hN₀ Ω₀ ℓ hℓ a₀ Cρ ha₀ hCρ => ?_⟩
  filter_upwards [eventually_roundedOddExponent_le_pow_div_hundred hℓ 5,
    eventually_joinedLinear_ball_terms hℓ ha₀ hCρ, eventually_joinedLinearOrderRange hℓ,
    eventually_joinedLinearOrderGood 1 hℓ, eventually_norm_outerLogWeightGradient_radialOuterRho_le hℓ,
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
  have hEb : q.BasicSmall E (D * η) := by
    have h (e : Smooth) (h₁ : SmallLocalBound q.S m η e) (h₂ : e ∈ smallPeriodic) :
        q.BasicTame (q.innerCutoff * e) (D * η) := hD (hq.small_four_le_S hε₁₆) hη hm h₁ h₂
    exact ⟨fun k n => h _ (hE.outer_bound.1 k n) (hE.outer_periodic.1 k n),
      fun k => h _ (hE.outer_bound.2.1 k) (hE.outer_periodic.2.1 k),
      h _ hE.outer_bound.2.2 hE.outer_periodic.2.2⟩
  have hN (a : Option SmallDirection) {g : Smooth} (hg : SmallInside g)
      (h : g = q.smallComponent a (q.smallPlateau * z.2)) :
      ‖q.lineVec i hg‖ ≤ √(C * q.ε⁻¹ ^ c * basicEnergy H i z ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_component_sq hg, h]
    exact hcomp a
  refine (abs_small_averagedTest_le hq hε₁₆ hτ hEb hE.outer_symm hE.outer_periodic hE.support hS hΛ
    hz.2.1 hH (hN none _ rfl) fun l => hN (some l) _ rfl).trans ?_
  exact absorb_additional ht hη hS.nonneg basicSmallConstant_nonneg (basicSmallConstant_le hΩ)
    (zero_le_one.trans hD₁) h𝔅₀ (Real.sq_sqrt hY) hC habsorb

end JoinedParams

end NLW
