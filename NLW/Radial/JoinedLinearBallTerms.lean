module

public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.JoinedLinearBallLoad
public import NLW.Radial.JoinedLinearDefs

import NLW.Radial.BasicBCloseConnectBase
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The weighted ball terms of the basic estimate

Section 5.2, (5.20) and Section 5.4, (5.40), Proposition 5.3. The two bounds of the ball terms are
collected with the order of the parameters of Proposition 5.3: the loss exponent `c₁` and the least
localization exponent are numerical, the localization exponent `N₀` comes next, then `ℓ`, then all
small `ε` with every odd `p` within one of the exponent parameter. All centers of the weight and the
weight one are covered by the same threshold.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere

/-- Section 5.2, (5.20) and Section 5.4, (5.40), the ball terms. There are numerical exponents `c₁`
and `N₀min` such that for every localization exponent `N₀ ≥ N₀min`, every `ℓ > 0`, all small `ε`,
every odd `p` within one of the exponent parameter, every center of the weight (`none` is the weight
one) and every smooth conjugated ball field:

* `ε ^ c₁` times the physical energy with the weight `ρ` is at most the ball bulk `I_b` of the
  multipliers with the same weight;
* the pairing of the ball multiplier with a square integrable physical source is at most
  `ε⁻¹ ^ c₁` times the norm of the source with the weight `ρ` times the square root of
  `ε⁻¹ I_b`.

The clock `ξ` of the ball is an argument. It exists with `a₀ = e⁻² ℓ` and a numerical constant
`Cρ` by `exists_eventually_isActualRadialClock`. The threshold for `ε` depends on `ℓ`, `a₀` and
`Cρ` only. No smallness of `ε ^ (2 N₀) R_*²` is used. -/
theorem exists_eventually_joinedLinearBall_terms :
    ∃ c₁ N₀min : ℕ, ∀ N₀ : ℕ, N₀min ≤ N₀ → ∀ ℓ : ℝ, 0 < ℓ → ∀ a₀ Cρ : ℝ, 0 < a₀ → 0 < Cρ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ v : ℝ → ℝ, let α : ℝ := 2 / ((p : ℝ) - 1)
      IsActualRadialSlope α v →
      ∀ {rc : ℝ} {ξ q : ℝ → ℝ}, IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc →
      ∀ (i : Option UnitSphere) (Ω : ℝ × ℝ) {Fb Ub Vb : ℝ → OuterTorus → Space → ℝ},
      IsSmoothBallField rc Ω Fb Ub Vb →
      let g := fun z : Z => ballOrbitFields Ω Fb Ub Vb z.1 z.2
      let μ := joinedAngularArea (radialOuterRadius ε ℓ α) • outerTransverseMeasure
      let ν := (volume.restrict (Ioc 0 rc)).prod μ
      let w := joinedLinearBallWeights ε ℓ α v ξ rc N₀ joinedBallCutoff i
      let ρ := fun z : ℝ × Z => joinedLinearBallRho ε N₀ joinedBallCutoff ξ i z.1 z.2.2
      let Ib := ∫ r in 0..rc, ∫ z, (actualBallCoefficients α v ξ).multiplierBulk (g z) (w z.2) r 0 ∂μ
      let density := fun z : ℝ × Z => ballPhysicalDensity (radialOuterRadius ε ℓ α) (ρ z) (ξ z.1)
        (radialA α (v (ξ z.1)))
      0 ≤ Ib ∧ ε ^ c₁ * (∫ z, ρ z * actualBallEnergyDensity ε ℓ α v ξ q rc g z ∂ν) ≤ Ib ∧
      ∀ {source : ℝ × Z → ℝ}, AEMeasurable source ν →
        Integrable (fun z => density z * source z ^ 2) ν →
        Integrable (fun z => joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
            ballMultiplier (g z.2) (w z.2.2) z.1 0 * source z) ν ∧
        |∫ z, joinedRegularAmplitude rc ξ q z.1 * radialA α (v (ξ z.1)) *
            ballMultiplier (g z.2) (w z.2.2) z.1 0 * source z ∂ν| ≤
          ε⁻¹ ^ c₁ * √(∫ z, density z * source z ^ 2 ∂ν) * √(ε⁻¹ * Ib) := by
  obtain ⟨L, hψ⟩ := isControlledBallCutoff_joinedBallCutoff
  refine ⟨49, 5, fun N₀ hN₀ ℓ hℓ a₀ Cρ ha₀ hCρ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    eventually_two_div_sub_one_pos hℓ, eventually_roundedOddExponent_le_pow_div_hundred hℓ 5,
    eventually_joinedLinearBall_energy_le hℓ ha₀ hCρ hψ,
    eventually_joinedLinearBall_load_le hℓ ha₀ hCρ hψ]
    with ε hε hε₁ hpos hsmall henergy hload
  intro p hp hpε v α hv rc ξ q H i Ω Fb Ub Vb hball g μ ν w ρ Ib density
  have hε : 0 < ε := hε
  have hround := abs_one_div_sub_scale_le_half hpε
  obtain ⟨hIb, hE⟩ := henergy α (hpos p hpε) (hsmall p hp hpε) hround v hv H N₀ hN₀ i Ω hball
  refine ⟨hIb, hE, fun {source} hs hsi => ?_⟩
  obtain ⟨h₁, h₂⟩ := hload α (hpos p hpε) (hsmall p hp hpε) hround v hv H N₀ hN₀ i Ω hball hs hsi
  refine ⟨h₁, h₂.trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  exact pow_le_pow_right₀ ((one_le_inv₀ hε).2 hε₁.2.le) (by norm_num)

end NLW
