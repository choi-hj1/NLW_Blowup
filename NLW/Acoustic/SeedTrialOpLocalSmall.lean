module

public import NLW.Acoustic.SeedTrialOpTransferSmall
public import NLW.Acoustic.SeedTrialOpLocalPoint
import NLW.Acoustic.SeedTrialOpLocalBound
import NLW.Acoustic.SeedTrialOpPullPoint
import NLW.Radial.PrincipalSmallActualBound
import NLW.Radial.SmallProductBoundActual
import NLW.Radial.SmallProductTransferWeight
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A small operator from the localized norms of a field

Lemma 5.2(i) and the proof of Lemma 6.2. Let the norms `𝒳_m` of a smooth joined field with the
weights of all centers be at most `r`. An operator of order two on the ball whose coefficients are
symmetric, periodic, vanish for `κ ≤ 0.91 K`, and whose derivatives of order at most `m` in the
centered charts are at most `ε ^ (-N) (a₀ + J_m)`, with the derivatives `J_m` of order at most `m`
of the function on the ball and of its first derivatives, satisfies together with its outer
representation all conditions on a small operator of order `m`, with the bound `ε ^ (-c) (a₀ + r)`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

/-- Sections 5.1 and 6.1: the operator with coefficients bounded by the derivatives of a joined
field is small in the uniformly local norm of the same order `m`. The exponent depends only on `m`
and `N`. -/
theorem exists_seedTrialOpJoined_local (m N : ℕ) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → ∀ {a₀ : ℝ}, 0 ≤ a₀ →
          ∀ (b₂ : Option (Fin 3) → Option (Fin 3) → Ball) (b₁ : Option (Fin 3) → Ball) (b₀ : Ball),
          (∀ k l, b₂ k l = b₂ l k) →
          (∀ k l, b₂ k l ∈ joinedLinearBallPeriodic) → (∀ k, b₁ k ∈ joinedLinearBallPeriodic) →
          b₀ ∈ joinedLinearBallPeriodic →
          (∀ y : Cell, q.ballKappa y.2 ≤ 91 / 100 * q.K → (∀ k l, (b₂ k l : Cell → ℝ) y = 0) ∧
            (∀ k, (b₁ k : Cell → ℝ) y = 0) ∧ (b₀ : Cell → ℝ) y = 0) →
          (∀ (θ : Angles) (x : Space),
            let A := ε⁻¹ ^ N * (a₀ + smallCenterFrameJet smallCoordinates q.Ω m (z : Ball × Smooth).1 (θ, x))
            (∀ k l, SeedTrialOpJet m (seedBoostField x (b₂ k l : Cell → ℝ)) (θ, 0) A) ∧
              (∀ k, SeedTrialOpJet m (seedBoostField x (b₁ k : Cell → ℝ)) (θ, 0) A) ∧
                SeedTrialOpJet m (seedBoostField x (b₀ : Cell → ℝ)) (θ, 0) A) →
          (seedTrialOpJoined q b₂ b₁ b₀).Small q m (ε⁻¹ ^ c * (a₀ + r)) := by
  obtain ⟨n₁, hball⟩ := exists_ballLocalBound_of_center m
  obtain ⟨n₂, houter⟩ := exists_smallLocalBound_of_center m
  obtain ⟨n₃, htransfer⟩ := exists_orderJet_transfer_le m
  obtain ⟨C, hC₀, hletter⟩ := exists_ballLetterJet_le m
  refine ⟨n₁ + N + (n₂ + (n₃ + 1 + N)), fun ℓ Ω₀ hℓ => ?_⟩
  have hlim : ∀ᶠ ε : ℝ in 𝓝[>] 0, C ≤ ε⁻¹ := tendsto_inv_nhdsGT_zero.eventually_ge_atTop _
  filter_upwards [eventually_joinedLinearOrderSmall (m + 1) (2 * Ω₀) hℓ, eventually_smallTransferRange m hℓ,
    eventually_joinedLinearOrderGood (m + 2) hℓ, hlim] with ε hsm htr hgd hCε p hp hpε q hε hq hα hΩ i₀ z r
      hr a₀ ha₀ b₂ b₁ b₀ hsymm hp₂ hp₁ hp₀ hzero hb
  have hΩ' : |q.Ω.1| + |q.Ω.2| ≤ 2 * Ω₀ := by
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hsmall := hsm p hp hpε q hε hq hα hΩ'
  have htrans := htr p hp hpε q hε hq hα
  have hgood := hgd p hp hpε q hε hq hα
  subst hε
  have hrange := hsmall.range
  have hS : 2 ≤ q.S := by linarith [hrange.four_le_S]
  have hi : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hi₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans hi
  have hK := q.K_pos
  set f := (z : Ball × Smooth).1 with hf
  have hr₀ : 0 ≤ r := by
    refine le_trans ?_ (hr ⟨smallAxis 0, mem_sphere_zero_iff_norm.2 (norm_smallAxis 0)⟩)
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  have har : 0 ≤ a₀ + r := add_nonneg ha₀ hr₀
  have hJ (y : Cell) : 0 ≤ smallCenterFrameJet smallCoordinates q.Ω m f y := smallCenterFrameJet_nonneg _ _ _ _ _
  -- the ball
  have hballe (e : Ball) (hz : ∀ y : Cell, q.ballKappa y.2 ≤ 91 / 100 * q.K → (e : Cell → ℝ) y = 0)
      (he : ∀ (θ : Angles) (x : Space), SeedTrialOpJet m (seedBoostField x (e : Cell → ℝ)) (θ, 0)
        (q.ε⁻¹ ^ N * (a₀ + smallCenterFrameJet smallCoordinates q.Ω m f (θ, x)))) :
      JoinedLinearBallLocalBound m (q.ε⁻¹ ^ (n₁ + N + (n₂ + (n₃ + 1 + N))) * (a₀ + r)) e := by
    intro c
    refine (hball hsmall i₀ z hr ha₀ (pow_nonneg hi₀ N) e hz he c).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) ?_ 2))
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi (by omega)) har
  -- the outer interval
  let T : Set Outer := {w | w.1 ∈ Ico (q.orderPoint (181 / 200)) ((17 / 10 * q.K - 1) / q.ε)}
  let J : Outer → ℝ := T.indicator fun w => smallCenterFrameJet smallCoordinates q.Ω m f (q.outerPoint w)
  have hletters (e : Ball) (hz : ∀ y : Cell, q.ballKappa y.2 ≤ 91 / 100 * q.K → (e : Cell → ℝ) y = 0)
      (he : ∀ (θ : Angles) (x : Space), SeedTrialOpJet m (seedBoostField x (e : Cell → ℝ)) (θ, 0)
        (q.ε⁻¹ ^ N * (a₀ + smallCenterFrameJet smallCoordinates q.Ω m f (θ, x)))) (w : Outer)
      (hw : w.1 ∈ q.clampInterval) (hy : ‖w.2.2‖ = 1) :
      smallJet (joinedLinearPoint (q.outerPoint w)) joinedLinearBallLetter m e ≤
        q.ε⁻¹ ^ (1 + N) * (a₀ + J w) := by
    have key : SeedTrialOpJet m (seedBoostField (q.outerPoint w).2 (e : Cell → ℝ)) ((q.outerPoint w).1, 0)
        (q.ε⁻¹ ^ N * (a₀ + J w)) := by
      by_cases hwT : w ∈ T
      · have h : J w = smallCenterFrameJet smallCoordinates q.Ω m f (q.outerPoint w) :=
          indicator_of_mem hwT _
        rw [h]
        exact he _ _
      · have h : J w = 0 := indicator_of_notMem hwT _
        have hκ : q.ballKappa (q.outerPoint w).2 < 91 / 100 * q.K := by
          change q.ballKappa (q.radius w.1 • w.2.2) < _
          rw [q.ballKappa_radius_smul w.1 hy, JoinedParams.kappa_eq_of_mem hw]
          have h₁ : ¬ q.orderPoint (181 / 200) ≤ w.1 := fun h₁ => hwT ⟨h₁, hw.2⟩
          have h₂ := (lt_div_iff₀ q.eps_pos).1 (not_le.1 h₁)
          linarith [mul_comm w.1 q.ε]
        rw [h]
        exact (seedTrialOpJet_eq_zero (fun y hy => hz y hy.le) m _ hκ).mono (by positivity)
    refine (hletter key).trans ?_
    have hJw : 0 ≤ a₀ + J w := add_nonneg ha₀ (indicator_nonneg (fun w _ => hJ _) w)
    rw [pow_add, pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_right hCε (by positivity)
  have hcoef (w : Outer) (hw : w.1 ∈ q.clampInterval) (hy : ‖w.2.2‖ = 1) :=
    htransfer q w ⟨hgood _ hw, hsmall.omega.trans hsmall.omega_le, hy⟩ b₂ b₁ b₀ _
      (fun k l => hletters (b₂ k l) (fun y hy => (hzero y hy).1 k l) (fun θ x => (hb θ x).1 k l) w hw hy)
      (fun k => hletters (b₁ k) (fun y hy => (hzero y hy).2.1 k) (fun θ x => (hb θ x).2.1 k) w hw hy)
      (hletters b₀ (fun y hy => (hzero y hy).2.2) (fun θ x => (hb θ x).2.2) w hw hy)
  have houtere (e : Smooth) (hz : ∀ w : Outer, w.1 ∉ q.clampInterval → (e : Outer → ℝ) w = 0)
      (he : ∀ w : Outer, w.1 ∈ q.clampInterval → ‖w.2.2‖ = 1 →
        q.orderJet w m e ≤ q.ε⁻¹ ^ n₃ * (q.ε⁻¹ ^ (1 + N) * (a₀ + J w))) :
      SmallLocalBound q.S m (q.ε⁻¹ ^ (n₁ + N + (n₂ + (n₃ + 1 + N))) * (a₀ + r)) e := by
    have h := houter hsmall htrans hS i₀ z hr ha₀ (pow_nonneg hi₀ (n₃ + (1 + N))) e hz fun w hw hy =>
      (he w hw hy).trans_eq (by rw [← mul_assoc, ← pow_add])
    intro i b hib a y hy
    refine (h i b hib a y hy).trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) zero_le_two)
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi (by omega)) har
  obtain ⟨hz₂, hz₁, hz₀⟩ := seedTrialOpJoined_eq_zero (q := q) (b₂ := b₂) (b₁ := b₁) (b₀ := b₀)
  have hout (w : Outer) (hw : 1 + q.ε * w.1 < 1 / 4) : w.1 ∉ q.clampInterval := fun h => by
    have h₃ := (q.mem_clampInterval.1 h).1
    linarith [hrange.four_le_K]
  exact
    { outer_symm := seedTrialOpTransferC₂_comm q b₂ hsymm
      ball_symm := hsymm
      outer_periodic := seedTrialOpJoined_periodic hp₂ hp₁ hp₀
      ball_periodic := ⟨hp₂, hp₁, hp₀⟩
      support := ⟨fun n p w hw => hz₂ n p w (hout w hw), fun p w hw => hz₁ p w (hout w hw),
        fun w hw => hz₀ w (hout w hw)⟩
      transition := fun f w hw hy => seedTrialOpJoined_transition f hw hy
      outer_bound := ⟨fun n p => houtere _ (hz₂ n p) fun w hw hy => (hcoef w hw hy).1 n p,
        fun p => houtere _ (hz₁ p) fun w hw hy => (hcoef w hw hy).2.1 p,
        houtere _ hz₀ fun w hw hy => (hcoef w hw hy).2.2⟩
      ball_bound := ⟨fun k l => hballe _ (fun y hy => (hzero y hy).1 k l) fun θ x => (hb θ x).1 k l,
        fun k => hballe _ (fun y hy => (hzero y hy).2.1 k) fun θ x => (hb θ x).2.1 k,
        hballe _ (fun y hy => (hzero y hy).2.2) fun θ x => (hb θ x).2.2⟩ }

end NLW
