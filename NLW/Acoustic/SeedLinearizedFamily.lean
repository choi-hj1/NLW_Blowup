module

public import NLW.Acoustic.SeedLinearizedTotal
import NLW.Acoustic.JoinedLinearSeedOperator
import NLW.Acoustic.SeedTrialOpFarOperator
import NLW.Acoustic.SeedTrialOpFarCoeff
import NLW.Acoustic.SeedTrialOpFarTame
import NLW.Radial.JoinedLinearBaseInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The size of the small part of the true linearization

Lemma 6.2 and Section 6.5. Without trial field, damping and shift the small part of the
linearization is the one of the trial operator at the base, which is small of order `ε ^ (-c) α`.
With the bound of the change this gives the size `ε ^ (-c) (α + η)` of the small part for a smooth
field, a damping and a shift of size `η`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The localized norms of the zero field vanish. -/
theorem seedLinearized_fieldNorm_zero (q : JoinedParams) (m : ℕ) (i₀ i : Option UnitSphere) :
    q.fieldNorm i (q.fieldJet m i₀ (0 : q.fieldSpace)) = 0 := by
  rw [map_zero]
  exact q.slotNorm_zero i

/-- The joined operator with the coefficients zero on the ball. -/
private theorem joined_zero (q : JoinedParams) : seedTrialOpJoined q (fun _ _ => 0) (fun _ => 0) 0 = 0 := by
  have hp : seedTrialOpPull q (0 : Ball) = 0 := by
    refine Subtype.ext (funext fun z => ?_)
    rfl
  have h₂ (k l : Option (Option (Fin 3))) : seedTrialOpTransferC₂ q (fun _ _ => 0) k l = 0 := by
    simp only [seedTrialOpTransferC₂, hp, zero_mul, mul_zero, sum_const_zero]
  have h₁ (k : Option (Option (Fin 3))) : seedTrialOpTransferC₁ q (fun _ _ => 0) (fun _ => 0) k = 0 := by
    simp only [seedTrialOpTransferC₁, hp, zero_mul, mul_zero, sum_const_zero, add_zero]
  have h₀ : seedTrialOpTransferC₀ q (fun _ _ => 0) (fun _ => 0) 0 = 0 := by
    simp only [seedTrialOpTransferC₀, hp, zero_mul, mul_zero, sum_const_zero, add_zero]
  exact seedLinearized_operator_ext h₂ h₁ h₀ (fun _ _ => rfl) (fun _ => rfl) rfl

/-- Without trial field, damping and shift the small part consists of the outer part at the base and of the
change of the large coefficient. -/
theorem seedLinearizedOperator_zero (q : JoinedParams) (g : ℝ → ℝ) (A P₁ : Smooth) :
    seedLinearizedOperator q g A P₁ 0 0 ((0 : q.fieldSpace) : Ball × Smooth) =
      seedTrialOpFarE q A 0 + seedTrialOpWaveShift q A P₁ := by
  have hC : seedLinearizedFarCorr q A 0 0 0 = 0 := by
    obtain ⟨h₂, h₁, h₀⟩ := seedLinearizedFarCorr_zero q A
    exact seedLinearized_operator_ext h₂ h₁ h₀ (fun _ _ => rfl) (fun _ => rfl) rfl
  have hB : seedLinearizedBallPart q g ((0 : Ball) : Cell → ℝ) 0 0 = 0 := by
    obtain ⟨h₂, h₁, h₀⟩ := seedLinearizedChange_zero q g
    have e₂ : (fun k l => seedTrialOpBallCut q (seedLinearizedChange₂ q g ((0 : Ball) : Cell → ℝ) k l)) =
        fun _ _ => 0 := funext fun k => funext fun l => h₂ k l
    have e₁ : (fun k => seedTrialOpBallCut q (seedLinearizedChange₁ q g ((0 : Ball) : Cell → ℝ) 0 0 k)) =
        fun _ => 0 := funext h₁
    have e₀ : seedTrialOpBallCut q (seedLinearizedChange₀ q g ((0 : Ball) : Cell → ℝ) 0 0) = 0 := h₀
    rw [seedLinearizedBallPart, e₂, e₁, e₀]
    exact joined_zero q
  change (seedTrialOpFarE q A 0 + seedLinearizedFarCorr q A 0 0 0) +
    (seedTrialOpWaveShift q A P₁ + seedLinearizedBallPart q g ((0 : Ball) : Cell → ℝ) 0 0) = _
  rw [hC, hB]
  exact seedLinearized_operator_ext (fun _ _ => congrArg₂ (· + ·) (add_zero _) (add_zero _))
    (fun _ => congrArg₂ (· + ·) (add_zero _) (add_zero _)) (congrArg₂ (· + ·) (add_zero _) (add_zero _))
    (fun _ _ => congrArg₂ (· + ·) (add_zero _) (add_zero _)) (fun _ => congrArg₂ (· + ·) (add_zero _) (add_zero _))
    (congrArg₂ (· + ·) (add_zero _) (add_zero _))

/-- Section 6.5: the small part of the shifted linearization at the seed of a smooth joined field,
whose localized norms of order `M + 8` are at most `η ≤ ε ^ c`, with a damping and a shift of size
at most `η`, is small of order `M` with the bound `ε ^ (-c) (α + η)`. The conditions on the
correction `A` of the base and on the large coefficient `P₁` are those of the trial operators, and
`A` vanishes for `κ > 0.9 K`. The orders are `M ≥ 10`, and the exponent `c` depends only on `M` and
on the exponent `a ≥ 2` in these conditions. -/
theorem exists_seedLinearizedOperator_small (M a : ℕ) (hM : 10 ≤ M) (ha : 2 ≤ a) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ A P₁ : Smooth, SeedTrialOpCorrection (M + 3) a q A →
          (∀ w : Outer, 9 / 10 * q.K < 1 + q.ε * w.1 → (A : Outer → ℝ) w = 0) →
          SeedTrialOpWaveBase (M + 2) a q A P₁ → ∀ (i₀ : Option UnitSphere) (u : q.fieldSpace)
            (δ γ η : ℝ), 0 < η → η ≤ ε ^ c →
              (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet (M + 8) i₀ u) ≤ η) → |δ| ≤ η → |γ| ≤ η →
                SeedLinearizedHopData (M + 2) a M q g A P₁ δ γ (u : Ball × Smooth) ∧
                (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth)).Small q M
                  (ε⁻¹ ^ c * (q.α + η)) := by
  obtain ⟨c₁, h₁⟩ := exists_seedLinearizedOperator_sub M a ha
  obtain ⟨c₂, h₂⟩ := exists_seedTrialOpFarE_small (a := a) hM ha
  obtain ⟨c₃, h₃⟩ := exists_seedTrialOpWaveShift_small M a
  obtain ⟨N, hN⟩ := exists_seedTrialOpFar_spreadable 0 0 a ha
  obtain ⟨c₄, hgood⟩ := exists_seedTrialOpFarGood 0 0 a N
  refine ⟨c₁ + c₂ + c₃ + c₄ + 1, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₁ ℓ Ω₀ hℓ, h₂ ℓ Ω₀ hℓ, h₃ ℓ Ω₀ hℓ, hgood ℓ Ω₀ hℓ] with ε h₁ h₂ h₃ hgood p hp hpε q hε hq hα hΩ
    g hg A P₁ hA hA₀ hP i₀ u δ γ η hη hηε hu hδ hγ
  have h₁ := h₁ p hp hpε q hε hq hα hΩ g hg A P₁ hA hA₀ hP i₀ u 0 δ 0 γ 0 η
  have h₂ := h₂ p hp hpε q hε hq hα hΩ A hA i₀ 0 (r := 0)
    (fun y => (seedLinearized_fieldNorm_zero q M i₀ (some y)).le)
  obtain ⟨-, h4, hgood⟩ := hgood p hp hpε q hε hq hα hΩ A (Nat.zero_le _) (hA.of_le (by omega))
  subst hε
  have hε := q.eps_pos
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hα₀ := q.alpha_pos
  have hone (b : ℕ) : q.ε ^ b ≤ 1 := pow_le_one₀ hε.le q.eps_lt_one.le
  have hle {b : ℕ} (hb : b ≤ c₁ + c₂ + c₃ + c₄ + 1) : η ≤ q.ε ^ b :=
    hηε.trans (pow_le_pow_of_le_one hε.le q.eps_lt_one.le hb)
  have hz (m : ℕ) (y : UnitSphere) {t : ℝ} (ht : 0 ≤ t) :
      q.fieldNorm (some y) (q.fieldJet m i₀ (0 : q.fieldSpace)) ≤ t :=
    (seedLinearized_fieldNorm_zero q m i₀ (some y)).le.trans ht
  obtain ⟨hdata, hsub, -⟩ := h₁ ⟨fun y => (hu y).trans (hle (by omega)), fun y => hz _ y (by positivity), hη,
    fun y => by rw [sub_zero]; exact hu y, hδ.trans (hηε.trans (hone _)), by rw [abs_zero]; exact zero_le_one,
    hγ.trans (hηε.trans (hone _)), by rw [abs_zero]; exact zero_le_one, by rwa [sub_zero], by rwa [sub_zero]⟩
  obtain ⟨G, -⟩ := hgood (m := 5) (by omega) i₀ 0 (fun y => hz _ y (by positivity)) le_rfl
  obtain ⟨-, -, hgap, -⟩ := hN q A _ G
  have h₃ := (h₃ p hp hpε q rfl hq hα hΩ A P₁ hA.periodic hP hgap).1
  have h₂ := h₂ (by positivity)
  rw [add_zero] at h₂
  have hpow {b b' : ℕ} (h : b ≤ b') : q.ε⁻¹ ^ b ≤ q.ε⁻¹ ^ b' := pow_le_pow_right₀ h1 h
  refine ⟨hdata, ?_⟩
  let b := c₁ + c₂ + c₃ + c₄
  have e₁ : q.ε⁻¹ ^ c₁ * η ≤ q.ε⁻¹ ^ b * η := mul_le_mul_of_nonneg_right (hpow (by omega)) hη.le
  have e₂ : q.ε⁻¹ ^ c₂ * q.α ≤ q.ε⁻¹ ^ b * q.α := mul_le_mul_of_nonneg_right (hpow (by omega)) hα₀.le
  have e₃ : q.ε⁻¹ ^ c₃ * q.α ≤ q.ε⁻¹ ^ b * q.α := mul_le_mul_of_nonneg_right (hpow (by omega)) hα₀.le
  have hzero : (seedLinearizedOperator q g A P₁ 0 0 ((0 : q.fieldSpace) : Ball × Smooth)).Small q M
      (2 * (q.ε⁻¹ ^ b * q.α)) := by
    rw [seedLinearizedOperator_zero]
    exact (h₂.of_le (by positivity) e₂).add (by positivity) (h₃.of_le (by positivity) e₃)
  rw [← seedLinearized_sub_add_self (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth))
    (seedLinearizedOperator q g A P₁ 0 0 ((0 : q.fieldSpace) : Ball × Smooth))]
  have p₁ : 0 ≤ q.ε⁻¹ ^ b * q.α := by positivity
  have p₂ : 0 ≤ q.ε⁻¹ ^ b * η := by positivity
  have hsum := (hsub.of_le (η' := 2 * (q.ε⁻¹ ^ b * (q.α + η))) (by positivity)
    (by rw [mul_add]; linarith only [e₁, p₁, p₂])).add (by positivity)
      (hzero.of_le (by positivity) (by rw [mul_add]; linarith only [p₂]))
  refine hsum.of_le (by positivity) ?_
  calc 2 * (2 * (q.ε⁻¹ ^ b * (q.α + η))) = 4 * (q.ε⁻¹ ^ b * (q.α + η)) := by ring
    _ ≤ q.ε⁻¹ * (q.ε⁻¹ ^ b * (q.α + η)) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = q.ε⁻¹ ^ (b + 1) * (q.α + η) := by ring

end NLW
