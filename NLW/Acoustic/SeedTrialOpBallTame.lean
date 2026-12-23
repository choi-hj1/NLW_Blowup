module

public import NLW.Acoustic.SeedTrialOpBallPartSmall
public import NLW.Acoustic.SeedTrialOpCenter
import NLW.Acoustic.SeedTrialOpField
import NLW.Acoustic.SeedTrialOpGlobalBounds
import NLW.Acoustic.SeedTrialOpStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The operator of a trial field on the ball: bounds with one factor of high order

Proof of Lemma 6.2 in the ball. The coefficients of the operator of a trial field depend on its
first derivatives. If the derivatives of the first jet of `v` through the order `h` are at most `ε ^
2` at a point, then those of the coefficients through an order `m ≤ 2 h + 1` are at most `ε ^ (-N)`
times the derivatives of the first jet of `v` through order `m` at the same point (for the damping
term, one plus these derivatives): a product contains at most one factor of order more than `h`. No
smallness of the derivatives of order more than `h` is assumed. The difference of the coefficients
for two trial fields is bounded by the derivatives of the difference of the fields, if both have
derivatives through order `m` at most `ε ^ 2`.
-/

public section

set_option linter.concreteInstances false

open Filter
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow

open SeedTrialOpWeight (weight)

variable {q : JoinedParams} {g : ℝ → ℝ}

/-- For the zero field the coefficients of the difference operator vanish. -/
theorem SeedTrialOpProfile.ballE_zero (hg : SeedTrialOpProfile q g) :
    (∀ k l, (seedTrialOpBallE₂ q g 0 k l : Slow → ℝ) = 0) ∧
      ∀ k, (seedTrialOpBallE₁ q g 0 k : Slow → ℝ) = 0 := by
  have h₀ : ContDiff ℝ ∞ (0 : Slow → ℝ) := contDiff_const
  refine ⟨fun k l => ?_, fun k => ?_⟩
  · rw [coe_seedTrialOpBallE₂ hg h₀ hg.admissible_zero]
    funext z
    simp
  · rw [coe_seedTrialOpBallE₁ hg h₀ hg.admissible_zero]
    funext z
    simp

/-- The quantities of the trial field at a point. -/
private theorem center_mono (q : JoinedParams) (v : Ball) (y : Slow) :
    Monotone fun i => smallCenterFrameJet smallCoordinates q.Ω i v y :=
  fun _ _ h => smallCenterFrameJet_mono _ _ h v y

/-- Proof of Lemma 6.2 in the ball. Let `h ≤ m ≤ 2 h + 1`. There is an exponent `N` such that for
all small `ε`, every admissible exponent `p` and every smooth trial field `v` with nondegenerate
denominators the following holds at every point at which the derivatives through order `h` of `v`,
`Ω · ∂_Θ v` and of the chart gradient of `v` are at most `ε ^ 2` (this is required only for `κ > 0.9
K`). The derivatives through order `m` of the coefficients of `E(v)` in the chart centered at the
point are at most `ε ^ (-N)` times the corresponding derivatives of `v` through order `m`, and those
of the coefficients of the damping are at most `ε ^ (-N)` times one plus these derivatives. -/
theorem exists_seedTrialOpBallE_tame {h m : ℕ} (hhm : h ≤ m) (hm : m ≤ 2 * h + 1) : ∃ N : ℕ,
    ∀ ℓ Ω₀ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
      ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ v : Ball, SeedTrialOpBallAdmissible q g v →
        ∀ (θ : Angles) (x : Space), (9 / 10 * q.K < q.ballKappa x →
          smallCenterFrameJet smallCoordinates q.Ω h v (θ, x) ≤ ε ^ 2) →
          let J := smallCenterFrameJet smallCoordinates q.Ω m v (θ, x)
          (∀ k l, SeedTrialOpJet m (seedBoostField x (seedTrialOpBallE₂ q g v k l)) (θ, 0)
            (ε⁻¹ ^ N * J)) ∧
          (∀ k, SeedTrialOpJet m (seedBoostField x (seedTrialOpBallE₁ q g v k)) (θ, 0)
            (ε⁻¹ ^ N * J)) ∧
          ∀ k, SeedTrialOpJet m (seedBoostField x (seedTrialOpBallD₁ q g v k)) (θ, 0)
            (ε⁻¹ ^ N * (1 + J)) := by
  obtain ⟨N, hN⟩ := exists_seedTrialOpBallE_pair m
  obtain ⟨C, hC, hfirst⟩ := exists_seedTrialOpChartJets_of_center m
  refine ⟨N + 3, fun ℓ Ω₀ hℓ => ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * C * ε ≤ 1 := by
    have h₁ : Tendsto (fun ε : ℝ => 2 * C * ε) (𝓝[>] 0) (𝓝 (2 * C * 0)) :=
      ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h₁
    exact (h₁.eventually_lt_const one_pos).mono fun _ h => h.le
  filter_upwards [hN ℓ Ω₀ hℓ, hsmall, self_mem_nhdsWithin] with ε hε hCε hε₀ p hp hpε q hqε hqℓ hqα hΩ g hg
    v hv θ x hlow J
  subst hqε
  have hε₀ : 0 < q.ε := hε₀
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hε₁ : q.ε ≤ 1 := by nlinarith
  have hinv : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε₀).2 hε₁
  have hCinv : 2 * C ≤ q.ε⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hε₀, ← one_div, le_div_iff₀ (by positivity)]
    linarith
  let B : ℕ → ℝ := fun i => smallCenterFrameJet smallCoordinates q.Ω i v (θ, x)
  have hB : Monotone B := center_mono q v (θ, x)
  have hB₀ : 0 ≤ B 0 := smallCenterFrameJet_nonneg _ _ _ _ _
  have hJ : 0 ≤ J := smallCenterFrameJet_nonneg _ _ _ _ _
  have hsv : ContDiff ℝ ∞ (v : Slow → ℝ) := joinedSmoothAlgebra_contDiff v
  have hs0 : ContDiff ℝ ∞ (0 : Slow → ℝ) := contDiff_const
  have pair := fun [SeedTrialOpWeight] => hε p hp hpε q rfl hqℓ hqα hΩ g hg v 0 hsv hs0 hv hg.admissible_zero
  obtain ⟨hz₂, hz₁⟩ := hg.ballE_zero
  by_cases hx : 9 / 10 * q.K < q.ballKappa x
  · have hlow' : B h ≤ q.ε ^ 2 := hlow hx
    have hs : 0 < q.ε ^ 2 := by positivity
    have jets [SeedTrialOpWeight] (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ B h + q.ε ^ 2)
        (hi : ∀ i ≤ m, B i ≤ η * weight i) :=
      have h₁ : SeedTrialOpBallJets q m (C * q.ε⁻¹ * η) v θ x := hfirst (EuclideanSpace.basisFun (Fin 3) ℝ) hε₀ hε₁ q.Ω v θ x hi
      have h₂ : C * q.ε⁻¹ * η ≤ 1 := by
        have h₃ : C * q.ε⁻¹ * η ≤ C * q.ε⁻¹ * (2 * q.ε ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h₄ : C * q.ε⁻¹ * (2 * q.ε ^ 2) = 2 * C * q.ε := by
          field_simp
        linarith
      pair θ x (C * q.ε⁻¹ * η) (by positivity) fun _ => ⟨h₁.mono h₂, .zero m zero_le_one _ _ _ _ _,
        by rwa [sub_zero]⟩
    have hK : 0 ≤ q.ε⁻¹ ^ N * (C * q.ε⁻¹) := by positivity
    have hle : q.ε⁻¹ ^ N * (C * q.ε⁻¹) * (2 * B m) ≤ q.ε⁻¹ ^ (N + 3) * J := by
      have h₁ : q.ε⁻¹ ^ N * (C * q.ε⁻¹) * (2 * B m) = q.ε⁻¹ ^ (N + 1) * (2 * C) * J := by
        change _ = q.ε⁻¹ ^ (N + 1) * (2 * C) * B m
        ring
      rw [h₁]
      refine mul_le_mul_of_nonneg_right ?_ hJ
      calc q.ε⁻¹ ^ (N + 1) * (2 * C) ≤ q.ε⁻¹ ^ (N + 1) * q.ε⁻¹ :=
            mul_le_mul_of_nonneg_left hCinv (by positivity)
        _ = q.ε⁻¹ ^ (N + 2) := by ring
        _ ≤ q.ε⁻¹ ^ (N + 3) := pow_le_pow_right₀ hinv (by omega)
    refine ⟨fun k l => ?_, fun k => ?_, fun k => ?_⟩
    · refine (SeedTrialOpJet.of_step hB hB₀ hhm hm hK hs fun η hη hη' hi => ?_).mono hle
      have h₁ := ((jets η hη hη' hi).1 k l).diff
      refine (h₁.congr (Eventually.of_forall fun y => ?_)).mono (le_of_eq (by ring))
      have h₂ : seedBoostField x (seedTrialOpBallE₂ q g 0 k l) y = 0 := congrFun (hz₂ k l) _
      exact ((congrArg (fun t => _ - t) h₂).trans (sub_zero _)).symm
    · refine (SeedTrialOpJet.of_step hB hB₀ hhm hm hK hs fun η hη hη' hi => ?_).mono hle
      have h₁ := ((jets η hη hη' hi).2.1 k).diff
      refine (h₁.congr (Eventually.of_forall fun y => ?_)).mono (le_of_eq (by ring))
      have h₂ : seedBoostField x (seedTrialOpBallE₁ q g 0 k) y = 0 := congrFun (hz₁ k) _
      exact ((congrArg (fun t => _ - t) h₂).trans (sub_zero _)).symm
    · refine (SeedTrialOpJet.of_step_one hB hB₀ hhm hm (by positivity) hs fun η hη hη' hi =>
        ((jets η hη hη' hi).2.2 k).left).mono ?_
      have h₁ : B m / q.ε ^ 2 = q.ε⁻¹ ^ 2 * J := by
        change B m / q.ε ^ 2 = q.ε⁻¹ ^ 2 * B m
        rw [inv_pow]
        ring
      have h₂ : 1 + B m / q.ε ^ 2 ≤ q.ε⁻¹ ^ 2 * (1 + J) := by
        rw [h₁]
        have := one_le_pow₀ hinv (n := 2)
        linarith
      calc q.ε⁻¹ ^ N * (1 + B m / q.ε ^ 2) ≤ q.ε⁻¹ ^ N * (q.ε⁻¹ ^ 2 * (1 + J)) :=
            mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = q.ε⁻¹ ^ (N + 2) * (1 + J) := by ring
        _ ≤ q.ε⁻¹ ^ (N + 3) * (1 + J) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv (by omega)) (by linarith)
  · have h₀ := pair θ x 0 le_rfl fun h => absurd h hx
    have hle : q.ε⁻¹ ^ N * 0 ≤ q.ε⁻¹ ^ (N + 3) * J := by
      rw [mul_zero]
      positivity
    refine ⟨fun k l => ?_, fun k => ?_, fun k => ?_⟩
    · refine ((h₀.1 k l).diff.congr (Eventually.of_forall fun y => ?_)).mono hle
      have h₂ : seedBoostField x (seedTrialOpBallE₂ q g 0 k l) y = 0 := congrFun (hz₂ k l) _
      exact ((congrArg (fun t => _ - t) h₂).trans (sub_zero _)).symm
    · refine ((h₀.2.1 k).diff.congr (Eventually.of_forall fun y => ?_)).mono hle
      have h₂ : seedBoostField x (seedTrialOpBallE₁ q g 0 k) y = 0 := congrFun (hz₁ k) _
      exact ((congrArg (fun t => _ - t) h₂).trans (sub_zero _)).symm
    · refine ((h₀.2.2 k).left).mono ?_
      calc q.ε⁻¹ ^ N = q.ε⁻¹ ^ N * 1 := (mul_one _).symm
        _ ≤ q.ε⁻¹ ^ (N + 3) * (1 + J) := mul_le_mul (pow_le_pow_right₀ hinv (by omega)) (by linarith)
            zero_le_one (by positivity)

/-- Proof of Lemma 6.2 in the ball. The change of the coefficients with the trial field. If the
derivatives of `v` and `w` through order `m`, as in `exists_seedTrialOpBallE_tame`, are at most `ε ^
2` at a point, then the derivatives through order `m` of the change of the coefficients of `E` and
of the damping are at most `ε ^ (-N)` times those of `v - w`. -/
theorem exists_seedTrialOpBallE_sub (m : ℕ) : ∃ N : ℕ,
    ∀ ℓ Ω₀ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
      ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ v w : Ball, SeedTrialOpBallAdmissible q g v →
        SeedTrialOpBallAdmissible q g w → ∀ (θ : Angles) (x : Space), (9 / 10 * q.K < q.ballKappa x →
          smallCenterFrameJet smallCoordinates q.Ω m v (θ, x) ≤ ε ^ 2 ∧
          smallCenterFrameJet smallCoordinates q.Ω m w (θ, x) ≤ ε ^ 2) →
          let J := smallCenterFrameJet smallCoordinates q.Ω m (v - w) (θ, x)
          (∀ k l, SeedTrialOpJet m (fun y => seedBoostField x (seedTrialOpBallE₂ q g v k l) y -
            seedBoostField x (seedTrialOpBallE₂ q g w k l) y) (θ, 0) (ε⁻¹ ^ N * J)) ∧
          (∀ k, SeedTrialOpJet m (fun y => seedBoostField x (seedTrialOpBallE₁ q g v k) y -
            seedBoostField x (seedTrialOpBallE₁ q g w k) y) (θ, 0) (ε⁻¹ ^ N * J)) ∧
          ∀ k, SeedTrialOpJet m (fun y => seedBoostField x (seedTrialOpBallD₁ q g v k) y -
            seedBoostField x (seedTrialOpBallD₁ q g w k) y) (θ, 0) (ε⁻¹ ^ N * J) := by
  obtain ⟨N, hN⟩ := exists_seedTrialOpBallE_pair m
  obtain ⟨C, hC, hfirst⟩ := exists_seedTrialOpChartJets_of_center m
  refine ⟨N + 2, fun ℓ Ω₀ hℓ => ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε ≤ 1 := by
    have h₁ : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 (C * 0)) :=
      ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h₁
    exact (h₁.eventually_lt_const one_pos).mono fun _ h => h.le
  filter_upwards [hN ℓ Ω₀ hℓ, hsmall, self_mem_nhdsWithin] with ε hε hCε hε₀ p hp hpε q hqε hqℓ hqα hΩ g hg
    v w hv hw θ x hlow J
  subst hqε
  have hε₀ : 0 < q.ε := hε₀
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hε₁ : q.ε ≤ 1 := by nlinarith
  have hinv : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε₀).2 hε₁
  have hCinv : C ≤ q.ε⁻¹ := by
    rw [le_inv_comm₀ hC₀ hε₀, ← one_div, le_div_iff₀ hC₀]
    linarith
  have hJ : 0 ≤ J := smallCenterFrameJet_nonneg _ _ _ _ _
  have jets (u : Ball) : SeedTrialOpBallJets q m
      (C * q.ε⁻¹ * smallCenterFrameJet smallCoordinates q.Ω m u (θ, x)) u θ x :=
    hfirst (EuclideanSpace.basisFun (Fin 3) ℝ) hε₀ hε₁ q.Ω u θ x fun i hi => (center_mono q u (θ, x) hi).trans_eq (mul_one _).symm
  have hone (u : Ball) (hu : smallCenterFrameJet smallCoordinates q.Ω m u (θ, x) ≤ q.ε ^ 2) :
      SeedTrialOpBallJets q m 1 u θ x := by
    refine (jets u).mono ?_
    have h₃ : C * q.ε⁻¹ * smallCenterFrameJet smallCoordinates q.Ω m u (θ, x) ≤ C * q.ε⁻¹ * q.ε ^ 2 :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    have h₄ : C * q.ε⁻¹ * q.ε ^ 2 = C * q.ε := by field_simp
    linarith
  have h₀ := hε p hp hpε q rfl hqℓ hqα hΩ g hg v w (joinedSmoothAlgebra_contDiff v)
    (joinedSmoothAlgebra_contDiff w) hv hw θ x (C * q.ε⁻¹ * J) (by positivity) fun hx =>
      ⟨hone v (hlow hx).1, hone w (hlow hx).2, jets (v - w)⟩
  have hle : q.ε⁻¹ ^ N * (C * q.ε⁻¹ * J) ≤ q.ε⁻¹ ^ (N + 2) * J := by
    calc q.ε⁻¹ ^ N * (C * q.ε⁻¹ * J) = q.ε⁻¹ ^ (N + 1) * J * C := by ring
      _ ≤ q.ε⁻¹ ^ (N + 1) * J * q.ε⁻¹ := mul_le_mul_of_nonneg_left hCinv (by positivity)
      _ = q.ε⁻¹ ^ (N + 2) * J := by ring
  exact ⟨fun k l => (h₀.1 k l).diff.mono hle, fun k => (h₀.2.1 k).diff.mono hle,
    fun k => (h₀.2.2 k).diff.mono hle⟩

end NLW
