module

public import NLW.Acoustic.SeedTrialOpTransferSmall
import NLW.Radial.PrincipalSmallActualBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conditions on a small operator from bounds on the ball

Section 5.1. An operator with smooth, symmetric and periodic coefficients on the ball, completed by
its outer representation, satisfies the conditions `JoinedSmallOperator.Small` with a polynomial
loss.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

theorem JoinedLinearBallLocalBound.mono {m : ℕ} {η η' : ℝ} {e : Ball}
    (h : JoinedLinearBallLocalBound m η e) (h₀ : 0 ≤ η) (hη : η ≤ η') :
    JoinedLinearBallLocalBound m η' e :=
  fun c => (h c).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h₀ hη 2))

/-- Section 5.1: an operator of order two on the ball whose coefficients are symmetric, periodic and
have derivatives through order `m` at most `η` in the recentered charts, together with its outer
representation, is a small operator with the bound `ε^(-c) η`. The exponent depends only on `m`. -/
theorem exists_seedTrialOpJoined_small (m : ℕ) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ (b₂ : Option (Fin 3) → Option (Fin 3) → Ball) (b₁ : Option (Fin 3) → Ball) (b₀ : Ball)
          (η : ℝ), 0 ≤ η → (∀ k l, b₂ k l = b₂ l k) →
          (∀ k l, b₂ k l ∈ joinedLinearBallPeriodic) → (∀ k, b₁ k ∈ joinedLinearBallPeriodic) →
          b₀ ∈ joinedLinearBallPeriodic →
          (∀ (θ : ℝ × ℝ) (x : Space),
            (∀ k l, SeedTrialOpJet m (seedBoostField x (b₂ k l)) (θ, 0) η) ∧
              (∀ k, SeedTrialOpJet m (seedBoostField x (b₁ k)) (θ, 0) η) ∧
                SeedTrialOpJet m (seedBoostField x b₀) (θ, 0) η) →
          (seedTrialOpJoined q b₂ b₁ b₀).Small q m (ε⁻¹ ^ c * η) := by
  obtain ⟨c, hc⟩ := exists_seedTrialOpJoined_jet m
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ballLetterJet_le m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_ballLocalBound_of_jets m
  refine ⟨c + 1, fun ℓ Ω₀ hℓ => ?_⟩
  have hlim : ∀ᶠ ε : ℝ in 𝓝[>] 0, 3 * C₁ + C₂ ≤ ε⁻¹ :=
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop _
  filter_upwards [hc ℓ Ω₀ hℓ, hlim, eventually_joinedLinearOrderRange hℓ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with ε hjet hCε hrange hε₀ p hp hpε q hε hq
      hα hΩ b₂ b₁ b₀ η hη hsymm hp₂ hp₁ hp₀ hb
  have hr := hrange p hp hpε q hε hq hα
  have hS := hr.small_four_le_S (by rw [hε]; exact hε₀.2.le)
  let x : SeedTrialOpBallData m :=
    { b₂ := b₂
      b₁ := b₁
      b₀ := b₀
      η := C₁ * η
      le₂ := fun k l Y => h₁ ((hb Y.1 Y.2).1 k l)
      le₁ := fun k Y => h₁ ((hb Y.1 Y.2).2.1 k)
      le₀ := fun Y => h₁ (hb Y.1 Y.2).2.2 }
  have hx : x.η = C₁ * η := rfl
  have hj := hjet p hp hpε q hε hq hα hΩ x
  rw [hx] at hj
  have hi : 1 ≤ ε⁻¹ := hε ▸ hr.one_le_inv
  have hi₀ : 0 ≤ ε⁻¹ := zero_le_one.trans hi
  have hic : 1 ≤ ε⁻¹ ^ c := one_le_pow₀ hi
  have hA : 0 ≤ ε⁻¹ ^ (c + 1) * η := mul_nonneg (pow_nonneg hi₀ _) hη
  have hle : ε⁻¹ ^ c * (C₁ * η) ≤ ε⁻¹ ^ (c + 1) * η / 3 := by
    have h₃ : 3 * C₁ ≤ ε⁻¹ := by linarith
    have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ hη) (pow_nonneg hi₀ c)
    rw [pow_succ]
    linarith
  have hball {e : Ball} (he : ∀ (θ : ℝ × ℝ) (x : Space),
      SeedTrialOpJet m (seedBoostField x e) (θ, 0) η) :
      JoinedLinearBallLocalBound m (ε⁻¹ ^ (c + 1) * η) e := by
    refine JoinedLinearBallLocalBound.mono (h₂ hη he) (mul_nonneg hC₂ hη)
      (mul_le_mul_of_nonneg_right ?_ hη)
    rw [pow_succ]
    refine le_trans ?_ (le_mul_of_one_le_left hi₀ hic)
    linarith
  have houter {e : Smooth} (he : ∀ z : Outer, ‖z.2.2‖ = 1 →
      q.orderJet z m e ≤ ε⁻¹ ^ c * (C₁ * η)) : SmallLocalBound q.S m (ε⁻¹ ^ (c + 1) * η) e := by
    have h₃ := smallLocalBound_of_orderJet (by linarith : 2 ≤ q.S) (div_nonneg hA zero_le_three)
      fun z hz => (he z hz).trans hle
    rwa [mul_div_cancel₀ _ (three_ne_zero (α := ℝ))] at h₃
  have hK := hr.four_le_K
  obtain ⟨hz₂, hz₁, hz₀⟩ := seedTrialOpJoined_eq_zero (q := q) (b₂ := b₂) (b₁ := b₁) (b₀ := b₀)
  have hout (z : Outer) (hz : 1 + q.ε * z.1 < 1 / 4) : z.1 ∉ q.clampInterval := fun h => by
    have h₃ := (q.mem_clampInterval.1 h).1
    linarith
  exact
    { outer_symm := seedTrialOpTransferC₂_comm q b₂ hsymm
      ball_symm := hsymm
      outer_periodic := seedTrialOpJoined_periodic hp₂ hp₁ hp₀
      ball_periodic := ⟨hp₂, hp₁, hp₀⟩
      support := ⟨fun n p z hz => hz₂ n p z (hout z hz), fun p z hz => hz₁ p z (hout z hz),
        fun z hz => hz₀ z (hout z hz)⟩
      transition := fun f z hz hy => seedTrialOpJoined_transition f hz hy
      outer_bound := ⟨fun n p => houter (hj.1 n p), fun p => houter (hj.2.1 p), houter hj.2.2⟩
      ball_bound := ⟨fun k l => hball fun θ x => (hb θ x).1 k l,
        fun k => hball fun θ x => (hb θ x).2.1 k, hball fun θ x => (hb θ x).2.2⟩ }

end NLW
