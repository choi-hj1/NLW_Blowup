module

public import NLW.Acoustic.SeedTrialOpLocalPoint
public import NLW.Radial.JoinedLinearDefsScale
public import NLW.Radial.JoinedLinearDefsWave
public import NLW.Radial.JoinedLinearOrderNorm
public import NLW.Radial.SmallProductBoundActual
import NLW.Acoustic.SeedTrialOpCenter
import NLW.Acoustic.SeedTrialOpFrameJet
import NLW.Acoustic.SeedTrialOpLocalSup
import NLW.Acoustic.SeedTrialOpLocalValue
import NLW.Acoustic.SeedTrialOpProduct
import NLW.Acoustic.SeedTrialOpRead
import NLW.Acoustic.SeedTrialOpSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The action of a small operator with pointwise bounded coefficients

Sections 5.1 and 6.1. Let `E` be a second-order operator in the two representations and let `u` be a
smooth joined field. The norm `ℋ_k` (`𝒴_k` in the paper) of `E u`, with the weight of any center, is
bounded in two ways: by the supremum of the derivatives of order `k` of the coefficients times
`𝒳_{k+2}(u)`, and, if the derivatives of the coefficients are bounded by those of a field `D`, by
`𝒳_k(D)` times the supremum of the localized norms `𝒳_m(u)`, `k + 7 ≤ m`. Each bound has a factor `ε
^ (-c)`, and the operator is assumed to satisfy `SeedTrialOpActs`. In both bounds the weights on the
two sides have the same center.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The derivatives of order at most `k` of the coefficients of a small operator are at most `Λ φ` at the
points of the outer interval and `Λ ψ` at the points of the ball with `κ ≥ K`. -/
structure SeedTrialOpCoeffLe (q : JoinedParams) (k : ℕ) (E : JoinedSmallOperator) (Λ : ℝ)
    (φ : Outer → ℝ) (ψ : Cell → ℝ) : Prop where
  outer : ∀ w : Outer, q.left ≤ w.1 → w.1 ≤ q.right → ‖w.2.2‖ = 1 →
    E.OuterForall fun e => q.orderJet w k e ≤ Λ * φ w
  ball : ∀ y : Cell, q.K ≤ q.ballKappa y.2 →
    E.BallForall fun e => smallJet (joinedLinearPoint y) joinedLinearBallLetter k e ≤ Λ * ψ y

/-- The derivatives of the coefficients are bounded by those of a pair of functions. -/
abbrev SeedTrialOpCoeffField (q : JoinedParams) (k : ℕ) (E : JoinedSmallOperator) (Λ : ℝ)
    (D : Ball × Smooth) : Prop :=
  SeedTrialOpCoeffLe q k E Λ (seedTrialOpFieldJet q k D.2) (smallCenterFrameJet smallCoordinates q.Ω k D.1)

/-- The derivatives of the coefficients are bounded by a constant. -/
abbrev SeedTrialOpCoeffSup (q : JoinedParams) (k : ℕ) (E : JoinedSmallOperator) (Λ : ℝ) : Prop :=
  SeedTrialOpCoeffLe q k E Λ (fun _ => 1) fun _ => 1

/-- The conditions which make the small operator act on joined fields: the change of representation near the
interface and the support `κ ≥ 1/4`. -/
structure SeedTrialOpActs (q : JoinedParams) (E : JoinedSmallOperator) : Prop where
  support : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0
  transition : ∀ (f : Ball) (z : Outer), z.1 ∈ q.innerOverlap → ‖z.2.2‖ = 1 →
    (q.smallOuter E (q.transition f) : Outer → ℝ) z =
      (q.sourceTransition (q.smallBall E f) : Outer → ℝ) z

theorem JoinedSmallOperator.Small.acts {q : JoinedParams} {E : JoinedSmallOperator} {m : ℕ} {η : ℝ}
    (h : E.Small q m η) : SeedTrialOpActs q E := ⟨h.support, h.transition⟩

/-- The derivatives along the torus and the frame of the ball are bounded by the derivatives in the
centered chart. -/
theorem exists_letterJet_le_centerFrame (h : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : ℝ × ℝ) (e : Ball) (y : Cell),
    smallJet (joinedLinearPoint y) joinedLinearBallLetter h e ≤
      C * smallCenterFrameJet smallCoordinates Ω h e y := by
  obtain ⟨C, hC₀, hC⟩ := exists_ballLetterJet_le h
  refine ⟨C, hC₀, fun Ω e y => (hC (θ := y.1) (x := y.2)
    (η := smallCenterJet smallCoordinates h e y) (.of_forall_le ?_ fun i hi => ?_)).trans
      (mul_le_mul_of_nonneg_left (smallCenterJet_le_frame _ _ _ _ _) hC₀)⟩
  · exact ((joinedSmoothAlgebra_contDiff (smallChart y.2 e)).of_le (by exact_mod_cast le_top)).contDiffAt
  · exact (norm_iteratedFDeriv_le_smallJet i (smallChart y.2 e) (y.1, 0)).trans
      (smallJet_mono _ _ hi _)

section Fixed

variable {q : JoinedParams} {M : ℕ} {Ω₀ : ℝ} (hq : JoinedLinearOrderSmall M Ω₀ q)

include hq

theorem JoinedLinearOrderSmall.trialOp_four_le : 4 ≤ q.ε⁻¹ :=
  (le_inv_comm₀ (by norm_num) q.eps_pos).2 (by
    have := hq.range.eps_le
    norm_num at this ⊢
    exact this)

theorem JoinedLinearOrderSmall.trialOp_natCast_le (n : ℕ) : (n : ℝ) ≤ q.ε⁻¹ ^ n := by
  have h : (n : ℝ) ≤ 4 ^ n := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  exact h.trans (pow_le_pow_left₀ (by norm_num) hq.trialOp_four_le n)

/-- A constant is absorbed by a power of `ε⁻¹`. -/
theorem JoinedLinearOrderSmall.trialOp_absorb {C : ℝ} {n a b : ℕ} (hC : C ≤ n) (h : n + a ≤ b) {X : ℝ}
    (hX : 0 ≤ X) : C * q.ε⁻¹ ^ a * X ≤ q.ε⁻¹ ^ b * X := by
  have h₁ : 1 ≤ q.ε⁻¹ := by linarith [hq.trialOp_four_le]
  refine mul_le_mul_of_nonneg_right ?_ hX
  calc C * q.ε⁻¹ ^ a ≤ q.ε⁻¹ ^ n * q.ε⁻¹ ^ a :=
        mul_le_mul_of_nonneg_right (hC.trans (hq.trialOp_natCast_le n)) (pow_nonneg (by linarith) _)
    _ = q.ε⁻¹ ^ (n + a) := (pow_add _ _ _).symm
    _ ≤ q.ε⁻¹ ^ b := pow_le_pow_right₀ h₁ h

end Fixed

/-- The norm `ℋ_k` of the action from pointwise bounds of the coefficients and of the field. -/
private theorem exists_action_le (k n : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {M : ℕ} {Ω₀ : ℝ},
    JoinedLinearOrderSmall M Ω₀ q → ∀ {E : JoinedSmallOperator}, SeedTrialOpActs q E →
      ∀ (i₀ i₁ i : Option UnitSphere) (u D : q.fieldSpace) {B : ℝ}, 0 ≤ B →
        (∀ w : Outer, q.left ≤ w.1 → w.1 ≤ q.right → ‖w.2.2‖ = 1 → ∃ A : ℝ,
          E.OuterForall (fun e => q.orderJet w k e ≤ A) ∧
            A * q.orderJet w (k + 2) (u : Ball × Smooth).2 ≤ B * seedTrialOpFieldJet q n (D : Ball × Smooth).2 w) →
        (∀ y : Cell, q.K ≤ q.ballKappa y.2 → ∃ A : ℝ,
          E.BallForall (fun e => smallJet (joinedLinearPoint y) joinedLinearBallLetter k e ≤ A) ∧
            A * smallJet (joinedLinearPoint y) joinedLinearBallLetter (k + 2) (u : Ball × Smooth).1 ≤
              B * smallCenterFrameJet smallCoordinates q.Ω n (D : Ball × Smooth).1 y) →
        q.sourceNorm i (q.sourceJet k i₀ (q.coefficientPart 0 E 0 0 (u : Ball × Smooth))) ≤
          q.ε⁻¹ ^ c * (B * q.fieldNorm i (q.fieldJet n i₁ D)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_orderJet_smallOuter_le k
  obtain ⟨C₂, hC₂, h₂⟩ := exists_ballJet_smallBall_le k
  obtain ⟨C₃, hC₃, h₃⟩ := exists_sourceNorm_le_fieldNorm k n
  obtain ⟨N, hN⟩ := exists_nat_ge (C₃ * (C₁ + C₂))
  refine ⟨N + 6, fun {q M Ω₀} hq {E} hE i₀ i₁ i u D {B} hB ho hb => ?_⟩
  have h4 := hq.trialOp_four_le
  have h2 : 2 ≤ q.ε⁻¹ := by linarith
  have h0 : 0 ≤ q.ε⁻¹ := by linarith
  have hΩ : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ := hq.omega.trans hq.omega_le
  have hP : 0 ≤ q.ε⁻¹ ^ 6 := pow_nonneg h0 6
  have hF : 0 ≤ q.fieldNorm i (q.fieldJet n i₁ D) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  refine (h₃ q i₀ i₁ i _ D (B := (C₁ + C₂) * q.ε⁻¹ ^ 6 * B) (by positivity) (fun w hw₀ hw₁ hw => ?_)
    fun y hy => ?_).trans ?_
  · obtain ⟨A, hA, hAu⟩ := ho w hw₀ hw₁ hw
    have hJ := seedTrialOpFieldJet_nonneg q n (D : Ball × Smooth).2 w
    refine (joinedLinearJet_congr _ k (seedTrialOpRead_outer q E (u : Ball × Smooth) hw₁ hw)).trans_le ?_
    refine (h₁ q hΩ h2 E w hA (u : Ball × Smooth).2).trans ?_
    refine (mul_le_mul_of_nonneg_left hAu (mul_nonneg hC₁ hP)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) hJ
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) hP
  · obtain ⟨A, hA, hAu⟩ := hb y hy
    have hJ := smallCenterFrameJet_nonneg smallCoordinates q.Ω n (D : Ball × Smooth).1 y
    have hnear : ((q.coefficientPart 0 E 0 0 (u : Ball × Smooth)).1 : Cell → ℝ) =ᶠ[𝓝 y]
        (q.smallBall E (u : Ball × Smooth).1 : Cell → ℝ) := by
      have hlt : 19 / 20 * q.K < q.ballKappa y.2 := by linarith [q.K_pos]
      filter_upwards [(q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds hlt)] with v hv
      exact seedTrialOpRead_ball q E u hE.transition hv
    refine (joinedLinearJet_congr _ k hnear).trans_le ?_
    refine (h₂ q hΩ h2 E y hA (u : Ball × Smooth).1).trans ?_
    refine (mul_le_mul_of_nonneg_left hAu (mul_nonneg hC₂ hP)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) hJ
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hP
  · refine le_trans (le_of_eq ?_) (hq.trialOp_absorb hN le_rfl (mul_nonneg hB hF))
    ring

/-- Section 5.1: the action of an operator whose coefficients have bounded derivatives. The exponent
depends only on `k`. -/
theorem exists_sourceNorm_action_le (k : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {M : ℕ} {Ω₀ : ℝ},
    JoinedLinearOrderSmall M Ω₀ q → ∀ {E : JoinedSmallOperator}, SeedTrialOpActs q E → ∀ {Λ : ℝ}, 0 ≤ Λ →
      SeedTrialOpCoeffSup q k E Λ → ∀ (i₀ i₁ i : Option UnitSphere) (u : q.fieldSpace),
        q.sourceNorm i (q.sourceJet k i₀ (q.coefficientPart 0 E 0 0 (u : Ball × Smooth))) ≤
          q.ε⁻¹ ^ c * (Λ * q.fieldNorm i (q.fieldJet (k + 2) i₁ u)) := by
  obtain ⟨c, hc⟩ := exists_action_le k (k + 2)
  obtain ⟨C, hC, hlet⟩ := exists_letterJet_le_centerFrame (k + 2)
  obtain ⟨N, hN⟩ := exists_nat_ge (C + 1)
  refine ⟨N + c, fun {q M Ω₀} hq {E} hE {Λ} hΛ h i₀ i₁ i u => ?_⟩
  have hF : 0 ≤ q.fieldNorm i (q.fieldJet (k + 2) i₁ u) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  refine (hc hq hE i₀ i₁ i u u (B := (C + 1) * Λ) (by positivity) (fun w hw₀ hw₁ hw => ⟨Λ, ?_, ?_⟩)
    fun y hy => ⟨Λ, ?_, ?_⟩).trans ?_
  · simpa only [mul_one] using h.outer w hw₀ hw₁ hw
  · have hJ := seedTrialOpFieldJet_nonneg q (k + 2) (u : Ball × Smooth).2 w
    have h₁ : q.orderJet w (k + 2) (u : Ball × Smooth).2 ≤ seedTrialOpFieldJet q (k + 2) (u : Ball × Smooth).2 w :=
      orderJet_component_le_seedTrialOpFieldJet q (k + 2) (u : Ball × Smooth).2 w none
    refine (mul_le_mul_of_nonneg_left h₁ hΛ).trans ?_
    nlinarith only [mul_nonneg hC (mul_nonneg hΛ hJ)]
  · simpa only [mul_one] using h.ball y hy
  · have hJ := smallCenterFrameJet_nonneg smallCoordinates q.Ω (k + 2) (u : Ball × Smooth).1 y
    refine (mul_le_mul_of_nonneg_left (hlet q.Ω _ y) hΛ).trans ?_
    nlinarith only [mul_nonneg hΛ hJ]
  · refine le_trans (le_of_eq ?_) (hq.trialOp_absorb hN le_rfl (mul_nonneg hΛ hF))
    ring

/-- The outer coefficients vanish near the points with `x < x_L + 1`. -/
private theorem outer_jet_eq_zero {q : JoinedParams} {E : JoinedSmallOperator} (hE : SeedTrialOpActs q E) (k : ℕ)
    {w : Outer} (hw : w.1 < q.left + 1) : E.OuterForall fun e => q.orderJet w k e = 0 := by
  have hε := q.eps_pos
  have h₁ : 1 + q.ε * w.1 < 1 / 4 := by
    have h := mul_lt_mul_of_pos_left hw hε
    have h₂ : q.ε * (q.left + 1) = -3 * q.K + q.ε := by
      rw [JoinedParams.left, mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
    linarith [q.one_le_K, q.eps_lt_one]
  have hc : Continuous fun v : Outer => 1 + q.ε * v.1 :=
    continuous_const.add (continuous_const.mul continuous_fst)
  have key {e : Smooth} (he : ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0) :
      q.orderJet w k e = 0 :=
    (joinedLinearJet_congr _ k (g := (0 : Smooth)) (by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₁)] with v hv
      exact he v hv)).trans (smallJet_zero _ _ k)
  exact ⟨fun k n => key (hE.support.1 k n), fun k => key (hE.support.2.1 k), key hE.support.2.2⟩

/-- For the contraction in the proof of Proposition 6.1: the action of an operator whose
coefficients are bounded by the derivatives of a field `D`, on a field `u` with bounded localized
norms. The norm of `D` is that of the same order `k` and of the same center as the norm of the
source. The exponent depends only on `k` and `m`. -/
theorem exists_sourceNorm_action_field_le {k m : ℕ} (hkm : k + 7 ≤ m) : ∃ c : ℕ, ∀ {q : JoinedParams}
    {Ω₀ : ℝ}, JoinedLinearOrderSmall (m + 1) Ω₀ q → ∀ {E : JoinedSmallOperator}, SeedTrialOpActs q E →
      ∀ {Λ : ℝ}, 0 ≤ Λ → ∀ {D : q.fieldSpace}, SeedTrialOpCoeffField q k E Λ (D : Ball × Smooth) →
        ∀ (i₀ i₁ i₂ i : Option UnitSphere) (u : q.fieldSpace) {ρ : ℝ}, 0 ≤ ρ →
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₂ u) ≤ ρ) →
            q.sourceNorm i (q.sourceJet k i₀ (q.coefficientPart 0 E 0 0 (u : Ball × Smooth))) ≤
              q.ε⁻¹ ^ c * (Λ * ρ * q.fieldNorm i (q.fieldJet k i₁ D)) := by
  obtain ⟨c, hc⟩ := exists_action_le k k
  obtain ⟨C, hC, hlet⟩ := exists_letterJet_le_centerFrame (k + 2)
  obtain ⟨C', hC', hsup⟩ := exists_seedTrialOpFieldJet_le (k + 2)
  obtain ⟨n, hval⟩ := exists_smallCenterFrameJet_value_le (h := k + 2) (m := m) (by omega)
  obtain ⟨N, hN⟩ := exists_nat_ge (C + C')
  refine ⟨N + (c + n), fun {q Ω₀} hq {E} hE {Λ} hΛ {D} h i₀ i₁ i₂ i u {ρ} hρ hu => ?_⟩
  have h1 : 1 ≤ q.ε⁻¹ := by linarith [hq.trialOp_four_le]
  have h0 : 0 ≤ q.ε⁻¹ := zero_le_one.trans h1
  have hn : 1 ≤ q.ε⁻¹ ^ n := one_le_pow₀ h1
  have hC'₀ : 0 ≤ C' := zero_le_one.trans hC'
  have hF : 0 ≤ q.fieldNorm i (q.fieldJet k i₁ D) := by
    rw [q.fieldNorm_eq]
    exact add_nonneg (sum_nonneg fun a _ => apply_nonneg _ _)
      (sum_nonneg fun a _ => smallJet_nonneg _ _ _ _)
  refine (hc hq hE i₀ i₁ i u D (B := (C + C') * q.ε⁻¹ ^ n * (Λ * ρ)) (by positivity)
    (fun w hw₀ hw₁ hw => ?_) fun y hy => ⟨_, h.ball y hy, ?_⟩).trans ?_
  · have hJ := seedTrialOpFieldJet_nonneg q k (D : Ball × Smooth).2 w
    have hR : 0 ≤ (C + C') * q.ε⁻¹ ^ n * (Λ * ρ) * seedTrialOpFieldJet q k (D : Ball × Smooth).2 w := by
      positivity
    by_cases hl : w.1 < q.left + 1
    · obtain ⟨h₂, h₁, h₀⟩ := outer_jet_eq_zero hE k hl
      exact ⟨0, ⟨fun a b => (h₂ a b).le, fun a => (h₁ a).le, h₀.le⟩, by rwa [zero_mul]⟩
    · refine ⟨_, h.outer w hw₀ hw₁ hw, ?_⟩
      have h₁ : q.orderJet w (k + 2) (u : Ball × Smooth).2 ≤ C' * ρ :=
        (orderJet_component_le_seedTrialOpFieldJet q (k + 2) (u : Ball × Smooth).2 w none).trans
          (hsup hq.range (by omega) i₂ u hu w (not_lt.1 hl) hw₁ hw)
      have h₂ : C' * ρ ≤ (C + C') * q.ε⁻¹ ^ n * ρ := by
        refine mul_le_mul_of_nonneg_right ?_ hρ
        nlinarith only [mul_nonneg hC'₀ (sub_nonneg.2 hn), mul_nonneg hC (zero_le_one.trans hn)]
      refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (mul_nonneg hΛ hJ)).trans_eq ?_
      ring
  · have hJ := smallCenterFrameJet_nonneg smallCoordinates q.Ω k (D : Ball × Smooth).1 y
    have h₁ : smallJet (joinedLinearPoint y) joinedLinearBallLetter (k + 2) (u : Ball × Smooth).1 ≤
        C * (q.ε⁻¹ ^ n * ρ) := (hlet q.Ω _ y).trans (mul_le_mul_of_nonneg_left
      (hval hq i₂ u hu y (by linarith [q.K_pos])) hC)
    have h₂ : C * (q.ε⁻¹ ^ n * ρ) ≤ (C + C') * q.ε⁻¹ ^ n * ρ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC'₀)
        (zero_le_one.trans hn)) hρ
    refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (mul_nonneg hΛ hJ)).trans_eq ?_
    ring
  · refine le_trans (le_of_eq ?_) (hq.trialOp_absorb hN le_rfl (mul_nonneg (mul_nonneg hΛ hρ) hF))
    rw [pow_add]
    ring

/-- Section 5.1: coefficients which are bounded by the derivatives of order `k` of a field `D` are
bounded by `ε ^ (-c)` times the localized norms of `D` of order `m ≥ k + 5`. -/
theorem exists_seedTrialOpCoeffSup_of_field {k m : ℕ} (hkm : k + 5 ≤ m) : ∃ c : ℕ, ∀ {q : JoinedParams}
    {Ω₀ : ℝ}, JoinedLinearOrderSmall (m + 1) Ω₀ q → ∀ {E : JoinedSmallOperator}, SeedTrialOpActs q E →
      ∀ {Λ : ℝ}, 0 ≤ Λ → ∀ {D : q.fieldSpace}, SeedTrialOpCoeffField q k E Λ (D : Ball × Smooth) →
        ∀ (i₂ : Option UnitSphere) {ρ : ℝ}, 0 ≤ ρ →
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₂ D) ≤ ρ) →
            SeedTrialOpCoeffSup q k E (q.ε⁻¹ ^ c * (Λ * ρ)) := by
  obtain ⟨C', hC', hsup⟩ := exists_seedTrialOpFieldJet_le k
  obtain ⟨n, hval⟩ := exists_smallCenterFrameJet_value_le (h := k) (m := m) hkm
  obtain ⟨N, hN⟩ := exists_nat_ge C'
  refine ⟨N + n, fun {q Ω₀} hq {E} hE {Λ} hΛ {D} h i₂ {ρ} hρ hD => ⟨fun w hw₀ hw₁ hw => ?_, fun y hy => ?_⟩⟩
  · have h1 : 1 ≤ q.ε⁻¹ := by linarith [hq.trialOp_four_le]
    by_cases hl : w.1 < q.left + 1
    · obtain ⟨h₂, h₁, h₀⟩ := outer_jet_eq_zero hE k hl
      have hR : 0 ≤ q.ε⁻¹ ^ (N + n) * (Λ * ρ) * 1 := by positivity
      exact ⟨fun a b => (h₂ a b).le.trans hR, fun a => (h₁ a).le.trans hR, h₀.le.trans hR⟩
    · have hb : Λ * seedTrialOpFieldJet q k (D : Ball × Smooth).2 w ≤ q.ε⁻¹ ^ (N + n) * (Λ * ρ) * 1 := by
        have h₁ := hsup hq.range hkm i₂ D hD w (not_lt.1 hl) hw₁ hw
        refine (mul_le_mul_of_nonneg_left h₁ hΛ).trans ?_
        have h₂ := hq.trialOp_absorb (a := 0) (b := N + n) hN (by omega) (mul_nonneg hΛ hρ)
        rw [pow_zero, mul_one] at h₂
        rw [mul_one]
        refine le_trans (le_of_eq ?_) h₂
        ring
      obtain ⟨h₂, h₁, h₀⟩ := h.outer w hw₀ hw₁ hw
      exact ⟨fun a b => (h₂ a b).trans hb, fun a => (h₁ a).trans hb, h₀.trans hb⟩
  · have h1 : 1 ≤ q.ε⁻¹ := by linarith [hq.trialOp_four_le]
    have hb : Λ * smallCenterFrameJet smallCoordinates q.Ω k (D : Ball × Smooth).1 y ≤
        q.ε⁻¹ ^ (N + n) * (Λ * ρ) * 1 := by
      have h₁ := hval hq i₂ D hD y (by linarith [q.K_pos])
      refine (mul_le_mul_of_nonneg_left h₁ hΛ).trans ?_
      rw [mul_one, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (mul_nonneg hΛ hρ)
    obtain ⟨h₂, h₁, h₀⟩ := h.ball y hy
    exact ⟨fun a b => (h₂ a b).trans hb, fun a => (h₁ a).trans hb, h₀.trans hb⟩

end NLW
