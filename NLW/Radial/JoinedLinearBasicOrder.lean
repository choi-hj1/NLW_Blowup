module

public import NLW.Radial.JoinedLinearBasicEstimate
public import NLW.Radial.JoinedLinearOrderCommuted

import NLW.Radial.JoinedLinearOrderCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The basic estimate in the form used for higher derivatives

(5.40) for the estimate of the higher derivatives in Section 5.5. The basic estimate for the
regularized joined operator gives the hypothesis `JoinedLinearOrderBasic` of the estimate of order
`m`, with the exponent `49` in the energy on the ball. The part of the small operator averaged on
the ball enters through the hypothesis `BasicBallPart`.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

local notation "Smooth" => joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space)

open JoinedParams in
/-- Proposition 5.7, (5.40), in the order of the parameters of Proposition 5.3, under the hypothesis
`BasicBallPart cb`: the hypothesis of the estimates of order `m ≥ 32` holds for the regularized
operator with the large coefficient `r P₁`, `|r| ≤ 1`, every small operator with coefficients of
size `ε ^ B`, every weight and all small widths, zero included. The constant `C₀` is fixed before
`ℓ`. -/
theorem exists_eventually_joinedLinearOrderBasic {cb : ℕ} (hball : BasicBallPart cb) {m : ℕ}
    (hm : 32 ≤ m) {cW : ℝ} (hcW : 0 ≤ cW) : ∃ c₀ B N₀min Nmin : ℕ, ∀ N₀ : ℕ, N₀min ≤ N₀ → ∀ N : ℕ,
      Nmin ≤ N → ∀ w : JoinedWaveClass N, ∃ C₀ ≥ (0 : ℝ), ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε →
        q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → q.N₀ = N₀ → ∀ P₁ : Smooth, q.IsWave m cW w P₁ →
        ∀ E : JoinedSmallOperator, E.Small q m (q.ε ^ B) → ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Icc 0 τ₀,
        ∀ r : ℝ, |r| ≤ 1 → ∀ i : Option UnitSphere,
          JoinedLinearOrderBasic q (r • P₁) E τ m 49 i C₀ (q.ε⁻¹ ^ c₀) := by
  obtain ⟨c₀, B, N₀min, Nmin, h⟩ := exists_eventually_joined_basicEstimate hball hm hcW
  refine ⟨c₀ + 1, B, N₀min, Nmin, fun N₀ hN₀ N hN w => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := h N₀ hN₀ N hN w
  refine ⟨3 * C₀, by positivity, fun ℓ hℓ => ?_⟩
  filter_upwards [h ℓ hℓ, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with ε h hε
  intro p hp hpε q hqε hqℓ hα hqN P₁ hw E hE
  obtain ⟨a₀, Cρ, rc, ξ, ϱ, H, hbulk, h⟩ := h p hp hpε q hqε hqℓ hα hqN
  obtain ⟨τ₀, hτ₀, h⟩ := h P₁ hw E hE
  refine ⟨τ₀, hτ₀, fun τ hτ r hr i j hj z hz => ?_⟩
  have h₁ := JoinedLinearOrderBasic.of_basicEnergy H (hbulk i) (h τ hτ r hr i) j hj z hz
  refine h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)))
  have hinv : 3 ≤ q.ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) q.eps_pos, hqε]
    linarith [hε.2]
  calc
    3 * q.ε⁻¹ ^ c₀ ≤ q.ε⁻¹ * q.ε⁻¹ ^ c₀ :=
      mul_le_mul_of_nonneg_right hinv (pow_nonneg (inv_nonneg.2 q.eps_pos.le) _)
    _ = _ := by ring

end NLW
