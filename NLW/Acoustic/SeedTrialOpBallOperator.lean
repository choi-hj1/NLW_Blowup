module

public import NLW.Acoustic.SeedTrialOpBallPartSmall
public import NLW.Acoustic.SeedTrialOpTransferSmall
public import NLW.Acoustic.JoinedLinearSeedOperator
public import NLW.Radial.SmallProductTransferJet
import NLW.Acoustic.SeedTrialOpBallPeriodic
import NLW.Acoustic.SeedTrialOpBallTame
import NLW.Acoustic.SeedTrialOpCenter
import NLW.Acoustic.SeedTrialOpLocalSmall
import NLW.Acoustic.SeedTrialOpLocalValue
import Mathlib.Tactic.FieldSimp
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The part of the operator of a trial field which comes from the ball

Lemma 6.2 in the ball. For a smooth joined field whose localized norms `𝒳_m` are at most `r ≤ ε ^
c`, the physical prescription, which is the operator (6.1) in the variables of the ball, minus
`L_b`, multiplied by the partition function of the ball, is given as a pair of second-order
operators on the outer interval and on the ball. This pair satisfies the conditions on a small
operator of the same order `m` with the bound `ε ^ (-c) r`. The damping term is bounded of order
`m`, and both depend on the field in a Lipschitz way in the localized norms of order `k`, `k + 5 ≤
m`. The part of the operator for `κ < 0.94 K` which comes from the outer prescription is not treated
here.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow

section Linear

variable (q : JoinedParams) (b₂ d₂ : Option (Fin 3) → Option (Fin 3) → Ball)
  (b₁ d₁ : Option (Fin 3) → Ball) (b₀ d₀ : Ball)

private theorem pull_add_smul (s : ℝ) (b d : Ball) :
    seedTrialOpPull q (b + s • d) = seedTrialOpPull q b + s • seedTrialOpPull q d := rfl

/-- The completion of an operator on the ball by its outer representation is linear in the
coefficients. -/
theorem seedTrialOpJoined_add_smul (s : ℝ) :
    seedTrialOpJoined q b₂ b₁ b₀ + s • seedTrialOpJoined q d₂ d₁ d₀ =
      seedTrialOpJoined q (b₂ + s • d₂) (b₁ + s • d₁) (b₀ + s • d₀) := by
  have h₂ : seedTrialOpTransferC₂ q (b₂ + s • d₂) =
      fun n p => seedTrialOpTransferC₂ q b₂ n p + s • seedTrialOpTransferC₂ q d₂ n p := by
    funext n p
    simp only [seedTrialOpTransferC₂, Pi.add_apply, Pi.smul_apply, pull_add_smul, add_mul,
      smul_mul_assoc, sum_add_distrib, ← smul_sum, mul_add, mul_smul_comm]
  have h₁ : seedTrialOpTransferC₁ q (b₂ + s • d₂) (b₁ + s • d₁) =
      fun p => seedTrialOpTransferC₁ q b₂ b₁ p + s • seedTrialOpTransferC₁ q d₂ d₁ p := by
    funext p
    simp only [seedTrialOpTransferC₁, Pi.add_apply, Pi.smul_apply, pull_add_smul, add_mul,
      smul_mul_assoc, sum_add_distrib, ← smul_sum, mul_add, mul_smul_comm, smul_add]
    abel
  have h₀ : seedTrialOpTransferC₀ q (b₂ + s • d₂) (b₁ + s • d₁) (b₀ + s • d₀) =
      seedTrialOpTransferC₀ q b₂ b₁ b₀ + s • seedTrialOpTransferC₀ q d₂ d₁ d₀ := by
    simp only [seedTrialOpTransferC₀, Pi.add_apply, Pi.smul_apply, pull_add_smul, add_mul,
      smul_mul_assoc, sum_add_distrib, ← smul_sum, mul_add, mul_smul_comm, smul_add]
    abel
  unfold seedTrialOpJoined
  rw [h₂, h₁, h₀]
  rfl

end Linear

variable (q : JoinedParams) (g : ℝ → ℝ) (v : Slow → ℝ)

/-- The physical prescription of a trial field `v` minus `L_b`, multiplied by the partition function
of the ball, with its outer representation. -/
@[expose] noncomputable def seedTrialOpBallPart : JoinedSmallOperator :=
  seedTrialOpJoined q (seedTrialOpBallE₂ q g v) (seedTrialOpBallE₁ q g v) 0

/-- The damping term of a trial field `v`, multiplied by the partition function of the ball, with
its outer representation. -/
@[expose] noncomputable def seedTrialOpDampingPart : JoinedSmallOperator :=
  seedTrialOpJoined q 0 (seedTrialOpBallD₁ q g v) 0

private theorem jet_zero {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (θ : Angles) (x : Space) :
    SeedTrialOpJet m (seedBoostField x ((0 : Ball) : Slow → ℝ)) (θ, 0) η :=
  .const (c := 0) (by rw [abs_zero]; exact hη)

/-- The coefficients vanish for `κ ≤ 0.91 K`. -/
theorem seedTrialOpBall_coefficients_eq_zero {q : JoinedParams} {g : ℝ → ℝ} {v : Slow → ℝ}
    (hg : SeedTrialOpProfile q g) (hv : ContDiff ℝ ∞ v) (ha : SeedTrialOpBallAdmissible q g v) (y : Slow)
    (hy : q.ballKappa y.2 ≤ 91 / 100 * q.K) :
    (∀ k l, (seedTrialOpBallE₂ q g v k l : Slow → ℝ) y = 0) ∧
      (∀ k, (seedTrialOpBallE₁ q g v k : Slow → ℝ) y = 0) ∧
        ∀ k, (seedTrialOpBallD₁ q g v k : Slow → ℝ) y = 0 := by
  have h := seedTrialOpBlend_eq_zero q.K_pos hy
  refine ⟨fun k l => ?_, fun k => ?_, fun k => ?_⟩
  · rw [coe_seedTrialOpBallE₂ hg hv ha k l]
    dsimp only
    rw [h, zero_mul]
  · rw [coe_seedTrialOpBallE₁ hg hv ha k]
    dsimp only
    rw [h, zero_mul]
  · rw [coe_seedTrialOpBallD₁ hg hv ha k]
    dsimp only
    rw [h, zero_mul]

private theorem fieldNorm_bound_nonneg {q : JoinedParams} {m : ℕ} {i₀ : Option UnitSphere}
    {z : q.fieldSpace} {r : ℝ} (hr : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) :
    0 ≤ r := by
  refine le_trans ?_ (hr ⟨smallAxis 0, mem_sphere_zero_iff_norm.2 (norm_smallAxis 0)⟩)
  rw [q.fieldNorm_eq]
  exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
    (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)

/-- Proof of Lemma 6.2 in the ball: the smooth fields of the trial ball have nondegenerate
denominators, and their derivatives of order at most `h`, `h + 5 ≤ m`, in the centered charts are at
most `ε ^ 2` at the points with `κ > 0.9 K`. -/
theorem exists_seedTrialOpBall_low {h m : ℕ} (hm : h + 5 ≤ m) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → r ≤ ε ^ c →
            SeedTrialOpBallAdmissible q g (z : Ball × Smooth).1 ∧
              ∀ y : Slow, 9 / 10 * q.K < q.ballKappa y.2 →
                smallCenterFrameJet smallCoordinates q.Ω h (z : Ball × Smooth).1 y ≤ ε ^ 2 := by
  obtain ⟨n, hn⟩ := exists_smallCenterFrameJet_value_le hm
  obtain ⟨C, hC₀, hC⟩ := exists_seedTrialOpChartJets_of_center 0
  refine ⟨n + 2, fun ℓ Ω₀ hℓ => ?_⟩
  have hlim : ∀ᶠ ε : ℝ in 𝓝[>] 0, C ≤ ε⁻¹ := tendsto_inv_nhdsGT_zero.eventually_ge_atTop _
  filter_upwards [eventually_joinedLinearOrderSmall (m + 1) (2 * Ω₀) hℓ, hlim,
    eventually_seedTrialOpBallAdmissible ℓ Ω₀ hℓ, self_mem_nhdsWithin] with ε hsm hCε hadm hε₀ p hp hpε q hε hq
      hα hΩ g hg i₀ z r hr hrε
  have hΩ' : |q.Ω.1| + |q.Ω.2| ≤ 2 * Ω₀ := by
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hsmall := hsm p hp hpε q hε hq hα hΩ'
  have hε₀ : 0 < ε := hε₀
  have low (y : Slow) (hy : 9 / 10 * q.K < q.ballKappa y.2) :
      smallCenterFrameJet smallCoordinates q.Ω h (z : Ball × Smooth).1 y ≤ ε ^ 2 := by
    refine (hn hsmall i₀ z hr y hy).trans ?_
    rw [hε]
    refine (mul_le_mul_of_nonneg_left hrε (pow_nonneg (inv_pos.2 hε₀).le n)).trans_eq ?_
    rw [inv_pow, pow_add, inv_mul_cancel_left₀ (pow_ne_zero n hε₀.ne')]
  refine ⟨hadm p hp hpε q hε hq hα hΩ g hg _ (joinedSmoothAlgebra_contDiff (z : Ball × Smooth).1) fun θ x hx => ?_, low⟩
  have hε₁ : ε ≤ 1 := hε ▸ q.eps_lt_one.le
  have hinv : 0 ≤ ε⁻¹ := (inv_pos.2 hε₀).le
  have h₁ : smallCenterFrameJet smallCoordinates q.Ω 0 (z : Ball × Smooth).1 (θ, x) ≤ ε ^ 2 :=
    (smallCenterFrameJet_mono _ _ (Nat.zero_le h) _ _).trans (low (θ, x) hx)
  subst hε
  refine (hC (EuclideanSpace.basisFun (Fin 3) ℝ) hε₀ hε₁ q.Ω (z : Ball × Smooth).1 θ x (η := q.ε ^ 2)
    fun i hi => ?_).mono ?_
  · obtain rfl := Nat.le_zero.1 hi
    exact h₁.trans_eq (mul_one _).symm
  · calc C * q.ε⁻¹ * q.ε ^ 2 ≤ q.ε⁻¹ * q.ε⁻¹ * q.ε ^ 2 := by gcongr
      _ = 1 := by field_simp

/-- Lemma 6.2, the part of the ball. For every `m ≥ 9` there is an exponent `c`, which does not
depend on `ℓ` and on the bound `Ω₀` of the velocity, such that for small `ε` the following holds for
every smooth joined field `z` whose norms `𝒳_m` with the weights of all centers are at most `r ≤ ε ^
c`. The denominators are nondegenerate, the operator `seedTrialOpBallPart` satisfies the conditions
on a small operator of the same order `m` with the bound `ε ^ (-c) r`, and the damping term with the
bound `ε ^ (-c) (1 + r)`. -/
theorem exists_seedTrialOpBallPart_small {m : ℕ} (hm : 9 ≤ m) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → r ≤ ε ^ c →
            SeedTrialOpBallAdmissible q g (z : Ball × Smooth).1 ∧
            (seedTrialOpBallPart q g (z : Ball × Smooth).1).Small q m (ε⁻¹ ^ c * r) ∧
            (seedTrialOpDampingPart q g (z : Ball × Smooth).1).Small q m (ε⁻¹ ^ c * (1 + r)) := by
  obtain ⟨n, hlow⟩ := exists_seedTrialOpBall_low (h := m - 5) (m := m) (by omega)
  obtain ⟨N, htame⟩ := exists_seedTrialOpBallE_tame (h := m - 5) (m := m) (by omega) (by omega)
  obtain ⟨c, hc⟩ := exists_seedTrialOpJoined_local m N
  refine ⟨n + c, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [hlow ℓ Ω₀ hℓ, htame ℓ Ω₀ hℓ, hc ℓ Ω₀ hℓ, self_mem_nhdsWithin] with ε hlow htame hc hε₀ p hp
    hpε q hε hq hα hΩ g hg i₀ z r hr hrε
  have hε₀ : 0 < ε := hε₀
  have hε₁ : ε ≤ 1 := hε ▸ q.eps_lt_one.le
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε₀).2 hε₁
  have hr₀ := fieldNorm_bound_nonneg hr
  obtain ⟨hadm, hsup⟩ := hlow p hp hpε q hε hq hα hΩ g hg i₀ z hr
    (hrε.trans (pow_le_pow_of_le_one hε₀.le hε₁ (by omega)))
  have ht := htame p hp hpε q hε hq hα hΩ g hg (z : Ball × Smooth).1 hadm
  have hv : ContDiff ℝ ∞ ((z : Ball × Smooth).1 : Slow → ℝ) :=
    joinedSmoothAlgebra_contDiff _
  have hvp := z.2.1
  have hzero := seedTrialOpBall_coefficients_eq_zero hg hv hadm
  have hz : (0 : Ball) ∈ joinedLinearBallPeriodic := zero_mem _
  have hN : 0 ≤ ε⁻¹ ^ N := pow_nonneg (zero_le_one.trans hinv) N
  have hJ (y : Slow) : 0 ≤ smallCenterFrameJet smallCoordinates q.Ω m (z : Ball × Smooth).1 y :=
    smallCenterFrameJet_nonneg _ _ _ _ _
  have hle {t : ℝ} (ht : 0 ≤ t) : ε⁻¹ ^ c * t ≤ ε⁻¹ ^ (n + c) * t :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv (by omega)) ht
  have hc₀ : 0 ≤ ε⁻¹ ^ c := pow_nonneg (zero_le_one.trans hinv) c
  refine ⟨hadm, ?_, ?_⟩
  · have key := hc p hp hpε q hε hq hα hΩ i₀ z hr le_rfl (seedTrialOpBallE₂ q g (z : Ball × Smooth).1)
      (seedTrialOpBallE₁ q g (z : Ball × Smooth).1) 0 (seedTrialOpBallE₂_comm q g _)
      (seedTrialOpBallE₂_mem_periodic hvp) (seedTrialOpBallE₁_mem_periodic hvp) hz
      (fun y hy => ⟨(hzero y hy).1, (hzero y hy).2.1, rfl⟩) fun θ x => by
        obtain ⟨h₂, h₁, -⟩ := ht θ x fun hx => hsup (θ, x) hx
        dsimp only
        rw [zero_add]
        exact ⟨h₂, h₁, jet_zero (mul_nonneg hN (hJ _)) θ x⟩
    rw [zero_add] at key
    exact key.of_le (mul_nonneg hc₀ hr₀) (hle hr₀)
  · have key := hc p hp hpε q hε hq hα hΩ i₀ z hr zero_le_one 0
      (seedTrialOpBallD₁ q g (z : Ball × Smooth).1) 0 (fun _ _ => rfl) (fun _ _ => hz)
      (seedTrialOpBallD₁_mem_periodic hvp) hz
      (fun y hy => ⟨fun _ _ => rfl, (hzero y hy).2.2, rfl⟩) fun θ x => by
        obtain ⟨-, -, h₁⟩ := ht θ x fun hx => hsup (θ, x) hx
        have h := mul_nonneg hN (add_nonneg zero_le_one (hJ (θ, x)))
        exact ⟨fun _ _ => jet_zero h θ x, h₁, jet_zero h θ x⟩
    have h : 0 ≤ 1 + r := add_nonneg zero_le_one hr₀
    exact key.of_le (mul_nonneg hc₀ h) (hle h)

/-- Lemma 6.2 (compare the last assertion), the change of the part of the ball with the trial field.
Let `k + 5 ≤ m`, and let `z, w` be smooth joined fields whose norms `𝒳_m` with the weights of all
centers are at most `r ≤ ε ^ c`. If the norms `𝒳_k` of `z - w` are at most `η`, then the difference
of the operators of `z` and `w` satisfies the conditions on a small operator of order `k` with the
bound `ε ^ (-c) η`, and so does the difference of the damping terms. -/
theorem exists_seedTrialOpBallPart_sub {k m : ℕ} (hkm : k + 5 ≤ m) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (i₀ : Option UnitSphere) (z w : q.fieldSpace) {r : ℝ},
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) →
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ w) ≤ r) → r ≤ ε ^ c →
            ∀ {η : ℝ}, (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet k i₀ (z - w)) ≤ η) →
              (seedTrialOpBallPart q g (z : Ball × Smooth).1 +
                (-1 : ℝ) • seedTrialOpBallPart q g (w : Ball × Smooth).1).Small q k (ε⁻¹ ^ c * η) ∧
              (seedTrialOpDampingPart q g (z : Ball × Smooth).1 +
                (-1 : ℝ) • seedTrialOpDampingPart q g (w : Ball × Smooth).1).Small q k (ε⁻¹ ^ c * η) := by
  obtain ⟨n, hlow⟩ := exists_seedTrialOpBall_low hkm
  obtain ⟨N, hsub⟩ := exists_seedTrialOpBallE_sub k
  obtain ⟨c, hc⟩ := exists_seedTrialOpJoined_local k N
  refine ⟨n + c, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [hlow ℓ Ω₀ hℓ, hsub ℓ Ω₀ hℓ, hc ℓ Ω₀ hℓ, self_mem_nhdsWithin] with ε hlow hsub hc hε₀ p hp
    hpε q hε hq hα hΩ g hg i₀ z w r hrz hrw hrε η hη
  have hε₀ : 0 < ε := hε₀
  have hε₁ : ε ≤ 1 := hε ▸ q.eps_lt_one.le
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε₀).2 hε₁
  have hη₀ := fieldNorm_bound_nonneg hη
  have hrn : r ≤ ε ^ n := hrε.trans (pow_le_pow_of_le_one hε₀.le hε₁ (by omega))
  obtain ⟨haz, hsz⟩ := hlow p hp hpε q hε hq hα hΩ g hg i₀ z hrz hrn
  obtain ⟨haw, hsw⟩ := hlow p hp hpε q hε hq hα hΩ g hg i₀ w hrw hrn
  have ht := hsub p hp hpε q hε hq hα hΩ g hg (z : Ball × Smooth).1 (w : Ball × Smooth).1 haz haw
  have hzero₁ := seedTrialOpBall_coefficients_eq_zero hg (joinedSmoothAlgebra_contDiff (z : Ball × Smooth).1) haz
  have hzero₂ := seedTrialOpBall_coefficients_eq_zero hg (joinedSmoothAlgebra_contDiff (w : Ball × Smooth).1) haw
  have hz : (0 : Ball) ∈ joinedLinearBallPeriodic := zero_mem _
  have hN : 0 ≤ ε⁻¹ ^ N := pow_nonneg (zero_le_one.trans hinv) N
  have hJ (y : Slow) : 0 ≤ smallCenterFrameJet smallCoordinates q.Ω k ((z : Ball × Smooth).1 -
      (w : Ball × Smooth).1) y := smallCenterFrameJet_nonneg _ _ _ _ _
  have hc₀ : 0 ≤ ε⁻¹ ^ c := pow_nonneg (zero_le_one.trans hinv) c
  have hle : ε⁻¹ ^ c * (0 + η) ≤ ε⁻¹ ^ (n + c) * η := by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv (by omega)) hη₀
  have hc₁ : 0 ≤ ε⁻¹ ^ c * (0 + η) := mul_nonneg hc₀ (by rwa [zero_add])
  have hzw : ((z - w : q.fieldSpace) : Ball × Smooth).1 = (z : Ball × Smooth).1 - (w : Ball × Smooth).1 := rfl
  have hval {a b : Ball} {y : Slow} (ha : (a : Slow → ℝ) y = 0) (hb : (b : Slow → ℝ) y = 0) :
      ((a + (-1 : ℝ) • b : Ball) : Slow → ℝ) y = 0 := by
    change (a : Slow → ℝ) y + (-1 : ℝ) * (b : Slow → ℝ) y = 0
    rw [ha, hb, mul_zero, add_zero]
  have hjet {a b : Ball} {θ : Angles} {x : Space} {A : ℝ} (h : SeedTrialOpJet k (fun y => seedBoostField x
      (a : Slow → ℝ) y - seedBoostField x (b : Slow → ℝ) y) (θ, 0) A) :
      SeedTrialOpJet k (seedBoostField x ((a + (-1 : ℝ) • b : Ball) : Slow → ℝ)) (θ, 0) A := by
    refine h.congr (Eventually.of_forall fun y => ?_)
    change (a : Slow → ℝ) _ + (-1 : ℝ) * (b : Slow → ℝ) _ = _
    rw [neg_one_mul, ← sub_eq_add_neg]
    rfl
  have hzero : (0 : Ball) + (-1 : ℝ) • (0 : Ball) = 0 := by rw [smul_zero, add_zero]
  constructor
  · rw [seedTrialOpBallPart, seedTrialOpBallPart, seedTrialOpJoined_add_smul, hzero]
    refine (hc p hp hpε q hε hq hα hΩ i₀ (z - w) hη le_rfl _ _ 0 (fun k l => ?_) (fun k l => ?_)
      (fun k => ?_) hz (fun y hy => ⟨fun k l => ?_, fun k => ?_, rfl⟩) fun θ x => ?_).of_le hc₁ hle
    · exact congrArg₂ (fun a b : Ball => a + (-1 : ℝ) • b) (seedTrialOpBallE₂_comm q g _ k l)
        (seedTrialOpBallE₂_comm q g _ k l)
    · exact add_mem (seedTrialOpBallE₂_mem_periodic z.2.1 k l)
        (Subalgebra.smul_mem _ (seedTrialOpBallE₂_mem_periodic w.2.1 k l) _)
    · exact add_mem (seedTrialOpBallE₁_mem_periodic z.2.1 k)
        (Subalgebra.smul_mem _ (seedTrialOpBallE₁_mem_periodic w.2.1 k) _)
    · exact hval ((hzero₁ y hy).1 k l) ((hzero₂ y hy).1 k l)
    · exact hval ((hzero₁ y hy).2.1 k) ((hzero₂ y hy).2.1 k)
    · obtain ⟨h₂, h₁, -⟩ := ht θ x fun hx => ⟨hsz (θ, x) hx, hsw (θ, x) hx⟩
      dsimp only
      rw [zero_add, hzw]
      exact ⟨fun k l => hjet (h₂ k l), fun k => hjet (h₁ k), jet_zero (mul_nonneg hN (hJ _)) θ x⟩
  · rw [seedTrialOpDampingPart, seedTrialOpDampingPart, seedTrialOpJoined_add_smul, hzero]
    refine (hc p hp hpε q hε hq hα hΩ i₀ (z - w) hη le_rfl _ _ 0 (fun k l => rfl) (fun k l => ?_)
      (fun k => ?_) hz (fun y hy => ⟨fun k l => ?_, fun k => ?_, rfl⟩) fun θ x => ?_).of_le hc₁ hle
    · exact add_mem hz (Subalgebra.smul_mem _ hz _)
    · exact add_mem (seedTrialOpBallD₁_mem_periodic z.2.1 k)
        (Subalgebra.smul_mem _ (seedTrialOpBallD₁_mem_periodic w.2.1 k) _)
    · exact hval (a := 0) (b := 0) rfl rfl
    · exact hval ((hzero₁ y hy).2.2 k) ((hzero₂ y hy).2.2 k)
    · obtain ⟨-, -, h₁⟩ := ht θ x fun hx => ⟨hsz (θ, x) hx, hsw (θ, x) hx⟩
      dsimp only
      rw [zero_add (smallCenterFrameJet _ _ _ _ _), hzw]
      have h := mul_nonneg hN (hJ (θ, x))
      refine ⟨fun k l => ?_, fun k => hjet (h₁ k), jet_zero h θ x⟩
      change SeedTrialOpJet _ (seedBoostField x (((0 : Ball) + (-1 : ℝ) • (0 : Ball) : Ball) : Slow → ℝ)) _ _
      rw [hzero]
      exact jet_zero h θ x

end NLW
