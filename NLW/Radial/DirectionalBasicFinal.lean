module

public import NLW.Radial.DirectionalBasicEstimate
public import NLW.Radial.DirectionalBasicPerturbation
public import NLW.Radial.DirectionalLinearEstimate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two directional estimates for all parameters

Proposition 5.7, in the setting of Proposition 5.3(ii). The basic estimate with weight one and its
hypotheses pass between the parameters `q` and those with `N₀ = 5`. Hence the estimate holds with
one threshold for all weight exponents. Also, for `m ≥ 1`, `|Ω₁| + |Ω₂| ≤ 1`, `|s| ≤ 1`, `|τ| ≤
1/100` and small `ε`, the small perturbation in the directional norms of order `m` is at most `ε ^
B` times the directional norm of order `m + 1` of the field, for every prescribed `B`, if the
coefficients satisfy `LineSmall` of order `m + 4` with a sufficiently large power of `ε`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

/-- The parameters with the weight exponent five. -/
@[expose] def directionalBasicWeight (q : JoinedParams) : JoinedParams := { q with N₀ := 5 }

theorem IsWave.directionalBasicWeight {q : JoinedParams} {N m : ℕ} {cW : ℝ} {w : JoinedWaveClass N}
    {P₁ : Smooth} (h : q.IsWave m cW w P₁) : q.directionalBasicWeight.IsWave m cW w P₁ :=
  ⟨h.velocity, h.periodic, h.large, h.waves⟩

theorem _root_.NLW.JoinedSmallOperator.LineSmall.directionalBasicWeight {q : JoinedParams} {m : ℕ}
    {η : ℝ}
    {E : JoinedSmallOperator} (h : E.LineSmall q m η) : E.LineSmall q.directionalBasicWeight m η :=
  ⟨h.outer_symm, h.ball_symm, h.outer_periodic, h.ball_periodic, h.support, h.transition,
    h.outer_bound, h.ball_bound⟩

theorem _root_.NLW.DirectionalLinearBasic.of_directionalBasicWeight {q : JoinedParams} {P₁ : Smooth}
    {E : JoinedSmallOperator} {τ : ℝ} {m : ℕ} {C₀ Cb : ℝ}
    (h : DirectionalLinearBasic q.directionalBasicWeight P₁ E τ m C₀ Cb) :
    DirectionalLinearBasic q P₁ E τ m C₀ Cb := h

end JoinedParams

/-- Proposition 5.7 and (5.40), in the setting of Proposition 5.3(ii), with weight one: the estimate
of `exists_eventually_directionalLinearBasic` with one threshold for `ε` for all weight exponents
`N₀` of the parameters. Here `m ≥ 19` and `cW ≥ 0` is the numerical constant of the wave class. The
exponents `c₀, B` and the threshold `Nmin` depend on `m, cW` only, and `C₀` depends on the class `w`
in addition. The hypotheses are the properties `IsWave` of `P₁` and the properties `LineSmall` of
`E`: a symmetric second order part, period one, zero for `κ < 1/4`, the same operator in the two
representations near the interface, and coefficients bounded by `ε ^ B` in supremum with their
derivatives of order at most `m` along `D_a = ε⁻¹ Ω · ∂_Θ`, `∂_Ω = Ω · ∂_Θ`, `∂_x`, the rotations
and the frame. The estimate holds for all widths `0 ≤ τ ≤ 1/100` and all `0 ≤ s ≤ 1`. -/
theorem exists_eventually_directionalLinearBasic_all {m : ℕ} (hm : 19 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) :
    ∃ c₀ B Nmin : ℕ, ∀ N : ℕ, Nmin ≤ N → ∀ w : JoinedWaveClass N, ∃ C₀ ≥ (0 : ℝ),
      ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤
          1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) →
        ∀ P₁ : Smooth, q.IsWave m cW w P₁ → ∀ E : JoinedSmallOperator, E.LineSmall q m (q.ε ^ B) →
        ∀ τ ∈ Icc (0 : ℝ) (1 / 100), ∀ s ∈ Icc (0 : ℝ) 1,
          DirectionalLinearBasic q (s • P₁) (s • E) τ m C₀ (q.ε⁻¹ ^ c₀) := by
  obtain ⟨c₀, B, Nmin, h⟩ := exists_eventually_directionalLinearBasic hm hcW
  refine ⟨c₀, B, Nmin, fun N hN w => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h 5 le_rfl N hN w
  refine ⟨C₀, hC₀, fun ℓ hℓ => ?_⟩
  filter_upwards [h ℓ hℓ] with ε h
  intro p hp hpε q hqε hqℓ hα P₁ hw E hE τ hτ s hs
  exact DirectionalLinearBasic.of_directionalBasicWeight (h p hp hpε q.directionalBasicWeight hqε
      hqℓ hα rfl
    P₁ hw.directionalBasicWeight E hE.directionalBasicWeight τ hτ s hs)

/-- The bounds of the small perturbation with a larger number. -/
theorem DirectionalLinearPerturbation.directionalBasic_mono {q : JoinedParams} {E :
    JoinedSmallOperator}
    {τ : ℝ} {m : ℕ} {z : joinedSmoothAlgebra ((ℝ × ℝ) × Space) × Smooth} {R R' : ℝ}
    (h : DirectionalLinearPerturbation q E τ m z R) (hR : 0 ≤ R) (hR' : R ≤ R') :
    DirectionalLinearPerturbation q E τ m z R' where
  outer n b hb := (h.outer n b hb).trans hR'
  outer_comm l b hb := (h.outer_comm l b hb).trans hR'
  ball := h.ball.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR hR' 2))
  ball_comm l b hb := (h.ball_comm l b hb).trans hR'

/-- (5.43) for Proposition 5.3(ii), the product estimate with directional derivatives, for small
`ε`. For `m ≥ 1` and every `B` there is an exponent `B'`, depending only on `m` and `B`, such that
for every `ℓ > 0`, all small `ε`, every odd `p` within one of the exponent parameter and all
parameters `q` with these data and `|Ω₁| + |Ω₂| ≤ 1` the following holds. Let `E` have the
properties `LineSmall`: a symmetric second order part, period one, zero for `κ < 1/4`, and the same
operator in the two representations near the interface. If the coefficients of `E` are bounded by `ε
^ B'` in supremum with their derivatives of order at most `m + 4` along `D_a`, `∂_Ω`, `∂_x`, the
rotations and the frame, then for all `|s| ≤ 1`, all widths `|τ| ≤ 1/100` and every smooth joined
field `z` the small perturbation of `z` by `s E` satisfies `DirectionalLinearPerturbation` with `ε ^
B` times the norm of the directional jet of order `m + 1` of `z`. -/
theorem exists_eventually_directionalLinearPerturbation {m : ℕ} (hm : 1 ≤ m) (B : ℕ) : ∃ B' : ℕ,
    ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ 1 →
        ∀ E : JoinedSmallOperator, E.LineSmall q (m + 4) (q.ε ^ B') → ∀ {s τ : ℝ}, |s| ≤ 1 →
          |τ| ≤ 1 / 100 → ∀ z : q.fieldSpace, DirectionalLinearPerturbation q (s • E) τ m z
            (q.ε ^ B * ‖q.lineFieldJet (m + 1) z‖) := by
  obtain ⟨c, C, hC, h⟩ := exists_directionalLinearPerturbation hm
  refine ⟨B + c + 1, fun ℓ hℓ => ?_⟩
  filter_upwards [eventually_smallTransferRange m hℓ, eventually_joinedLinearOrderRange hℓ,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop C] with ε ht hr hCε
  rintro p hp hpε q rfl hqℓ hα hΩ E hE s τ hs hτ z
  have hε := q.eps_pos
  have hi : 0 ≤ q.ε⁻¹ := (inv_pos.2 hε).le
  have hW := norm_nonneg (q.lineFieldJet (m + 1) z)
  refine (h (ht p hp hpε q rfl hqℓ hα) (hr p hp hpε q rfl hqℓ hα) hΩ (pow_nonneg hε.le _) hτ
    (hE.directionalBasic_smul hs) z).directionalBasic_mono (by positivity)
      (mul_le_mul_of_nonneg_right ?_ hW)
  calc
    C * q.ε⁻¹ ^ c * q.ε ^ (B + c + 1) ≤ q.ε⁻¹ * q.ε⁻¹ ^ c * q.ε ^ (B + c + 1) := by gcongr
    _ = q.ε ^ B * ((q.ε⁻¹ * q.ε) * (q.ε⁻¹ * q.ε) ^ c) := by
      rw [pow_add, pow_add, mul_pow, pow_one]
      ring
    _ = q.ε ^ B := by rw [inv_mul_cancel₀ hε.ne', one_pow, mul_one, mul_one]

/-- Proposition 5.3(ii): the bound of `exists_eventually_directionalLinearPerturbation` with the sum
`lineNorm` over the words in place of the norm of the directional jet, which is the form of the
hypothesis on the small perturbation in `exists_eventually_line_estimate`. The hypotheses are the
same: `m ≥ 1`, `|Ω₁| + |Ω₂| ≤ 1`, the properties `LineSmall` of `E` of order `m + 4` with the bound
`ε ^ B'`, `|s| ≤ 1` and `|τ| ≤ 1/100`. -/
theorem exists_eventually_directionalLinearPerturbation_lineNorm {m : ℕ} (hm : 1 ≤ m) (B : ℕ) :
    ∃ B' : ℕ, ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ 1 →
        ∀ E : JoinedSmallOperator, E.LineSmall q (m + 4) (q.ε ^ B') → ∀ {s τ : ℝ}, |s| ≤ 1 →
          |τ| ≤ 1 / 100 → ∀ z : q.fieldSpace, DirectionalLinearPerturbation q (s • E) τ m z
            (q.ε ^ B * q.lineNorm (m + 1) z) := by
  obtain ⟨B', h⟩ := exists_eventually_directionalLinearPerturbation hm B
  refine ⟨B', fun ℓ hℓ => ?_⟩
  filter_upwards [h ℓ hℓ] with ε h
  intro p hp hpε q hqε hqℓ hα hΩ E hE s τ hs hτ z
  have hB := pow_nonneg q.eps_pos.le B
  exact (h p hp hpε q hqε hqℓ hα hΩ E hE hs hτ z).directionalBasic_mono
    (mul_nonneg hB (norm_nonneg _)) (mul_le_mul_of_nonneg_left (q.norm_lineJet_le (m + 1) z) hB)

end NLW
