module

public import NLW.Acoustic.SeedTrialOpAction
public import NLW.Acoustic.JoinedLinearSeedOperator
public import NLW.Radial.JoinedLinearMainAt
import NLW.Acoustic.JoinedLinearSeedSpaces
import NLW.Acoustic.JoinedLinearSeedSup
import NLW.Radial.JoinedLinearBaseInverse
import NLW.Radial.JoinedLinearDefsSmoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families of small operators which depend on a smooth field

For the contraction in the proof of Proposition 6.1. A family `z ↦ S z` of small operators with
smooth coefficients is given on the smooth joined fields whose localized norms `𝒳_m` are at most
`r`. `SeedTrialOpFamily` assumes that its operators are small of order `m`, the derivatives of the
coefficients through an intermediate order `mid` are bounded, and the differences of the
coefficients are bounded pointwise by the derivatives of the difference of the fields. This file
contains the bounds of the values of these operators on smooth fields, at fixed parameters. The
bounds of the values have factors which are powers of `ε⁻¹`. The constants of
`exists_fieldNorm_lower_le` and `exists_norm_smallField_sub_le` may depend on the parameters.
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

/-- The smooth joined fields with all localized norms `𝒳_m` at most `r`. -/
@[expose] def SeedTrialOpInBall (q : JoinedParams) (m : ℕ) (y₀ : UnitSphere) (r : ℝ)
    (z : q.fieldSpace) : Prop :=
  ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m (some y₀) z) ≤ r

/-- The properties of a family of small operators on the smooth fields with norms at most `r`: smallness of
order `m` with the number `η`, and pointwise bounds with the number `Λ` of the coefficients through the
order `mid` and of their differences through the orders zero and `mid`. -/
structure SeedTrialOpFamily (q : JoinedParams) (m mid : ℕ) (y₀ : UnitSphere) (r η Λ : ℝ)
    (S : q.fieldSpace → JoinedSmallOperator) : Prop where
  size_nonneg : 0 ≤ η
  bound_nonneg : 0 ≤ Λ
  small : ∀ z, SeedTrialOpInBall q m y₀ r z → (S z).Small q m η
  sup : ∀ z, SeedTrialOpInBall q m y₀ r z → SeedTrialOpCoeffSup q mid (S z) Λ
  low : ∀ z w, SeedTrialOpInBall q m y₀ r z → SeedTrialOpInBall q m y₀ r w →
    SeedTrialOpCoeffField q 0 (S w + (-1 : ℝ) • S z) Λ ((w - z : q.fieldSpace) : Ball × Smooth)
  step : ∀ z w, SeedTrialOpInBall q m y₀ r z → SeedTrialOpInBall q m y₀ r w →
    SeedTrialOpCoeffField q mid (S w + (-1 : ℝ) • S z) Λ ((w - z : q.fieldSpace) : Ball × Smooth)

/-- The value of an operator on a smooth joined field, as a pair of smooth functions. -/
@[expose] noncomputable def seedTrialOpValue (q : JoinedParams) (E : JoinedSmallOperator)
    (u : q.fieldSpace) : Ball × Smooth := q.coefficientPart 0 E 0 0 (u : Ball × Smooth)

section Value

variable (q : JoinedParams)

theorem seedTrialOpValue_sub_operator (E D : JoinedSmallOperator) (u : q.fieldSpace) :
    seedTrialOpValue q (E + (-1 : ℝ) • D) u = seedTrialOpValue q E u - seedTrialOpValue q D u := by
  have h₁ := q.coefficientPart_add 0 0 E ((-1 : ℝ) • D) 0 0 (u : Ball × Smooth)
  have h₂ := q.coefficientPart_smul (-1) 0 D 0 0 (u : Ball × Smooth)
  rw [add_zero] at h₁
  rw [smul_zero] at h₂
  rw [seedTrialOpValue, h₁, h₂, neg_one_smul, ← sub_eq_add_neg]
  rfl

theorem seedTrialOpValue_sub (E : JoinedSmallOperator) (u v : q.fieldSpace) :
    seedTrialOpValue q E (u - v) = seedTrialOpValue q E u - seedTrialOpValue q E v :=
  map_sub (q.coefficientPart 0 E 0 0) (u : Ball × Smooth) (v : Ball × Smooth)

/-- The value of a small operator is a smooth joined source. -/
theorem JoinedSmallOperator.Small.value_mem {q : JoinedParams} {E : JoinedSmallOperator} {m : ℕ} {η : ℝ}
    (h : E.Small q m η) (u : q.fieldSpace) : seedTrialOpValue q E u ∈ q.sourceSpace :=
  JoinedParams.coefficientPart_mem_sourceSpace (zero_mem _) (fun _ _ => rfl) h.outer_periodic h.ball_periodic
    (τ := 0) (by rw [abs_zero]; norm_num) 0 u

/-- The operator on the fields of order `32` on a smooth field. -/
theorem smallField_eq_value (E : JoinedSmallOperator) (i₀ : Option UnitSphere) (u : q.fieldSpace) :
    q.smallField E i₀ (q.baseField 32 i₀ u) = q.sourceJet 0 i₀ (seedTrialOpValue q E u) := by
  refine JoinedParams.closedOperator_baseField ?_ u
  have h := (q.isJetBounded_smoothOperator 0 E (j := 32) (by norm_num) i₀).sub
    (q.isJetBounded_smoothOperator 0 0 (j := 32) (by norm_num) i₀)
  have h₁ : q.smoothOperator 0 E 0 0 - q.smoothOperator 0 0 0 0 = q.coefficientPart 0 E 0 0 :=
    LinearMap.ext fun z => by
      rw [LinearMap.sub_apply, q.smoothOperator_eq_add 0 E, add_sub_cancel_left]
  rwa [h₁] at h

/-- The norms of a smooth field of a lower order are bounded by the Hilbert norm of a higher order, at fixed
parameters. -/
theorem exists_fieldNorm_lower_le {k m : ℕ} (hk : k ≤ m) (i₀ : Option UnitSphere) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (i : Option UnitSphere) (u : q.fieldSpace),
      q.fieldNorm i (q.fieldJet k i₀ u) ≤ C * ‖q.fieldJet m i₀ u‖ := by
  obtain ⟨C, hC, h⟩ := q.exists_slotNorm_le_uniform (JoinedLinearBallIndex k) (JoinedLinearOuterIndex k) i₀
  refine ⟨C * ‖q.lowerFieldSlots hk i₀‖, by positivity, fun i u => (h i _).trans ?_⟩
  rw [mul_assoc, ← q.lowerFieldSlots_jet hk i₀ u]
  exact mul_le_mul_of_nonneg_left ((q.lowerFieldSlots hk i₀).le_opNorm _) hC

end Value

namespace SeedTrialOpFamily

variable {q : JoinedParams} {m mid : ℕ} {y₀ : UnitSphere} {r η Λ : ℝ}
  {S : q.fieldSpace → JoinedSmallOperator}

/-- The difference of two operators of the family is small. -/
theorem small_sub (H : SeedTrialOpFamily q m mid y₀ r η Λ S) {z w : q.fieldSpace}
    (hz : SeedTrialOpInBall q m y₀ r z) (hw : SeedTrialOpInBall q m y₀ r w) :
    (S w + (-1 : ℝ) • S z).Small q m (2 * η) :=
  (H.small w hw).add H.size_nonneg
    (JoinedSmallOperator.Small.smul (s := -1) (by rw [abs_neg, abs_one]) (H.small z hz))

variable {Ω₀ : ℝ}

/-- For the contraction in the proof of Proposition 6.1: the change of the value with the operator,
in the norm of order zero and of every center. The exponent depends only on `m` and `mid`. -/
theorem exists_sourceNorm_low_le {m : ℕ} (mid : ℕ) (hm : 7 ≤ m) : ∃ c : ℕ, ∀ {q : JoinedParams} {Ω₀ : ℝ}
    {y₀ : UnitSphere} {r η Λ : ℝ} {S : q.fieldSpace → JoinedSmallOperator},
      JoinedLinearOrderSmall (m + 1) Ω₀ q → SeedTrialOpFamily q m mid y₀ r η Λ S → 0 ≤ r →
        ∀ {z w u : q.fieldSpace}, SeedTrialOpInBall q m y₀ r z → SeedTrialOpInBall q m y₀ r w →
          SeedTrialOpInBall q m y₀ r u → ∀ i : Option UnitSphere,
            q.sourceNorm i (q.sourceJet 0 (some y₀) (seedTrialOpValue q (S w) u) -
              q.sourceJet 0 (some y₀) (seedTrialOpValue q (S z) u)) ≤
                q.ε⁻¹ ^ c * (Λ * r) * q.fieldNorm i (q.fieldJet 0 (some y₀) (w - z)) := by
  obtain ⟨c, hc⟩ := exists_sourceNorm_action_field_le (k := 0) (m := m) (by omega)
  refine ⟨c, fun {q Ω₀ y₀ r η Λ S} hq H hr {z w u} hz hw hu i => ?_⟩
  rw [← map_sub, ← seedTrialOpValue_sub_operator, mul_assoc]
  exact hc hq (H.small_sub hz hw).acts H.bound_nonneg (H.low z w hz hw) (some y₀) (some y₀) (some y₀) i u hr hu

/-- For the contraction in the proof of Proposition 6.1: the change of the value with the operator,
in the norm of the intermediate order `mid`. The exponent depends only on `m` and `mid`. -/
theorem exists_sourceNorm_step_le {m mid : ℕ} (hm : mid + 7 ≤ m) : ∃ c : ℕ, ∀ {q : JoinedParams} {Ω₀ : ℝ}
    {y₀ : UnitSphere} {r η Λ : ℝ} {S : q.fieldSpace → JoinedSmallOperator},
      JoinedLinearOrderSmall (m + 1) Ω₀ q → SeedTrialOpFamily q m mid y₀ r η Λ S → 0 ≤ r →
        ∀ {z w u : q.fieldSpace}, SeedTrialOpInBall q m y₀ r z → SeedTrialOpInBall q m y₀ r w →
          SeedTrialOpInBall q m y₀ r u → ∀ i : Option UnitSphere,
            q.sourceNorm i (q.sourceJet mid (some y₀) (seedTrialOpValue q (S w) u) -
              q.sourceJet mid (some y₀) (seedTrialOpValue q (S z) u)) ≤
                q.ε⁻¹ ^ c * (Λ * r) * q.fieldNorm i (q.fieldJet mid (some y₀) (w - z)) := by
  obtain ⟨c, hc⟩ := exists_sourceNorm_action_field_le (k := mid) (m := m) hm
  refine ⟨c, fun {q Ω₀ y₀ r η Λ S} hq H hr {z w u} hz hw hu i => ?_⟩
  rw [← map_sub, ← seedTrialOpValue_sub_operator, mul_assoc]
  exact hc hq (H.small_sub hz hw).acts H.bound_nonneg (H.step z w hz hw) (some y₀) (some y₀) (some y₀) i u hr hu

/-- (5.43): the value of an operator of the family in the norm of order `mid`. The exponent depends
only on `m` and `mid`. -/
theorem exists_sourceNorm_value_le (m mid : ℕ) : ∃ c : ℕ, ∀ {q : JoinedParams} {M : ℕ} {Ω₀ : ℝ}
    {y₀ : UnitSphere} {r η Λ : ℝ} {S : q.fieldSpace → JoinedSmallOperator},
      JoinedLinearOrderSmall M Ω₀ q → SeedTrialOpFamily q m mid y₀ r η Λ S →
        ∀ {z : q.fieldSpace}, SeedTrialOpInBall q m y₀ r z → ∀ (u : q.fieldSpace) (i : Option UnitSphere),
          q.sourceNorm i (q.sourceJet mid (some y₀) (seedTrialOpValue q (S z) u)) ≤
            q.ε⁻¹ ^ c * (Λ * q.fieldNorm i (q.fieldJet (mid + 2) (some y₀) u)) := by
  obtain ⟨c, hc⟩ := exists_sourceNorm_action_le mid
  exact ⟨c, fun {q M Ω₀ y₀ r η Λ S} hq H {z} hz u i =>
    hc hq (H.small z hz).acts H.bound_nonneg (H.sup z hz) (some y₀) (some y₀) i u⟩

/-- At fixed parameters the operators on the fields of order `32` depend on the field in a Lipschitz way in the
operator norm. The constant depends on the parameters. -/
theorem exists_norm_smallField_sub_le (H : SeedTrialOpFamily q m mid y₀ r η Λ S)
    (hq : JoinedLinearOrderSmall (m + 1) Ω₀ q) (hm : 7 ≤ m) : ∃ L : ℝ, 0 ≤ L ∧ ∀ z w : q.fieldSpace,
      SeedTrialOpInBall q m y₀ r z → SeedTrialOpInBall q m y₀ r w →
        ‖q.smallField (S w) (some y₀) - q.smallField (S z) (some y₀)‖ ≤
          L * ‖q.fieldJet m (some y₀) (w - z)‖ := by
  obtain ⟨c₁, h₁⟩ := exists_seedTrialOpCoeffSup_of_field (k := 0) (m := m) (by omega)
  obtain ⟨c₂, h₂⟩ := exists_sourceNorm_action_le 0
  obtain ⟨C₁, hC₁, hf₁⟩ := exists_fieldNorm_lower_le q (le_refl m) (some y₀)
  obtain ⟨C₂, hC₂, hf₂⟩ := exists_fieldNorm_lower_le q (show 0 + 2 ≤ 32 by norm_num) (some y₀)
  have h0 : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have hΛ := H.bound_nonneg
  refine ⟨q.ε⁻¹ ^ c₂ * (q.ε⁻¹ ^ c₁ * (Λ * C₁)) * C₂, by positivity, fun z w hz hw => ?_⟩
  have hρ : 0 ≤ C₁ * ‖q.fieldJet m (some y₀) (w - z)‖ := by positivity
  have hsup := h₁ hq (H.small_sub hz hw).acts hΛ (H.low z w hz hw) (some y₀) hρ fun y => hf₁ (some y) (w - z)
  have hsub : q.smallField (S w) (some y₀) - q.smallField (S z) (some y₀) =
      q.smallField (S w + (-1 : ℝ) • S z) (some y₀) := by
    rw [q.smallField_add_smul]
    exact (sub_eq_add_neg _ _).trans (congrArg (q.smallField (S w) (some y₀) + ·) (neg_one_smul ℝ _).symm)
  rw [hsub]
  have hN : 0 ≤ q.ε⁻¹ ^ c₁ * (Λ * (C₁ * ‖q.fieldJet m (some y₀) (w - z)‖)) := by positivity
  refine (JoinedParams.norm_closedOperator_le (C := q.ε⁻¹ ^ c₂ *
    (q.ε⁻¹ ^ c₁ * (Λ * (C₁ * ‖q.fieldJet m (some y₀) (w - z)‖))) * C₂) (by positivity) fun u => ?_).trans_eq
      (by ring)
  refine (q.norm_le_slotNorm _).trans
    ((h₂ hq (H.small_sub hz hw).acts hN hsup (some y₀) (some y₀) (some y₀) u).trans ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf₂ (some y₀) u) hN)
    (pow_nonneg h0 c₂)).trans_eq (by ring)

end SeedTrialOpFamily

end NLW
