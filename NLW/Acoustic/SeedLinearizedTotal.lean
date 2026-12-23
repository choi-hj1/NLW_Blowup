module

public import NLW.Acoustic.SeedLinearizedBallField
public import NLW.Acoustic.SeedLinearizedCorrSmall
public import NLW.Acoustic.SeedLinearizedHop
public import NLW.Acoustic.SeedTrialOpFarOperator
import NLW.Acoustic.SeedTrialOpFarCoeff
import NLW.Acoustic.SeedTrialOpFarTame
import NLW.Acoustic.SeedTrialOpLocalSup
import NLW.Acoustic.SeedTrialOpLocalValue
import all NLW.Acoustic.SeedTrialOpSum
import NLW.Radial.JoinedLinearBaseInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change of the small part of the true linearization

Section 5 and Section 6.5. For two smooth joined fields whose localized norms of order `M + 8` are
at most `ε ^ c`, and for dampings and shifts in `[-1, 1]`, the change of the small part of the
shifted linearization at their seeds is a small operator of order `M` with the bound `ε ^ (-c) η`,
where `η` bounds the norms of the difference of the fields and the changes of the damping and of the
shift. Eight derivatives are lost: two in the second derivatives of the field and the others in the
Sobolev inequality.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- Two smooth joined fields with small localized norms of order `m`, two dampings and two shifts. The number
`η > 0` bounds the norms of the difference of the fields and the changes of the damping and of the shift. -/
structure SeedLinearizedFields (m c : ℕ) (q : JoinedParams) (i₀ : Option UnitSphere) (u w : q.fieldSpace)
    (δ δ' γ γ' η : ℝ) : Prop where
  left : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ u) ≤ q.ε ^ c
  right : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ w) ≤ q.ε ^ c
  pos : 0 < η
  sub : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ (u - w)) ≤ η
  delta : |δ| ≤ 1
  delta' : |δ'| ≤ 1
  gamma : |γ| ≤ 1
  gamma' : |γ'| ≤ 1
  delta_sub : |δ - δ'| ≤ η
  gamma_sub : |γ - γ'| ≤ η

section OuterPart

variable {q : JoinedParams}

/-- The norms of the zero field vanish. -/
private theorem fieldNorm_zero (i₀ i : Option UnitSphere) (m : ℕ) :
    q.fieldNorm i (q.fieldJet m i₀ (0 : q.fieldSpace)) ≤ 0 := by
  rw [map_zero]
  exact (q.slotNorm_zero i).le

/-- The change of the two parts on the outer interval for two fields. -/
private theorem exists_outer_sub (M a : ℕ) (ha : 2 ≤ a) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ A : Smooth, SeedTrialOpCorrection (M + 3) a q A → ∀ (i₀ : Option UnitSphere) (u w : q.fieldSpace)
          (δ δ' γ γ' η : ℝ), SeedLinearizedFields (M + 8) c q i₀ u w δ δ' γ γ' η →
            (SeedLinearizedSpread q A (u : Ball × Smooth).2 δ γ ∧ SeedTrialOpFarAll (M + 1) q ∧
              q.ε ^ (1 / 8 : ℝ) < 3 / 20 ∧ ∀ z, SeedTrialOpFarRegion q z →
                seedTrialOpFirstAt q A z none ≠ 0 ∧ seedTrialOpFirstAt q 0 z none ≠ 0 ∧
                1 / 2 ≤ q.ε⁻¹ ^ a * |(seedTrialOpInvOf (seedTrialOpFirstAt q
                  (seedLinearizedBase q A (u : Ball × Smooth).2) z) 0).numerator q.α q.L (1 + q.ε * z.1)| ∧
                1 / 2 ≤ |(seedTrialOpInvOf (seedTrialOpFirstAt q
                  (seedLinearizedBase q A (u : Ball × Smooth).2) z) 0).slope q.α|) ∧
            ∀ E ∈ ({seedTrialOpFarE q A (u : Ball × Smooth).2 +
                (-1 : ℝ) • seedTrialOpFarE q A (w : Ball × Smooth).2,
              seedLinearizedFarCorr q A (u : Ball × Smooth).2 δ γ +
                (-1 : ℝ) • seedLinearizedFarCorr q A (w : Ball × Smooth).2 δ' γ'} : Set JoinedSmallOperator),
              E.Small q M (ε⁻¹ ^ c * η) ∧ SeedTrialOpCoeffSup q M E (ε⁻¹ ^ c * η) := by
  obtain ⟨c₁, M₁, h₁⟩ := exists_seedTrialOpFarE_sub_point M a ha
  obtain ⟨c₂, M₂, h₂⟩ := exists_seedLinearizedFarCorr_sub_point M a
  obtain ⟨M₃, h₃⟩ := exists_seedTrialOpFar_outerOnly M M a ha
  obtain ⟨M₄, h₄⟩ := exists_seedLinearizedCorr_spreadable M a
  obtain ⟨M₅, h₅⟩ := exists_seedTrialOpFar_spreadable M M a ha
  obtain ⟨c₆, M₆, h₆⟩ := exists_seedTrialOpFar_letters M a
  let N := M₁ + M₂ + M₃ + M₄ + M₅ + M₆
  obtain ⟨c₇, h₇⟩ := exists_seedTrialOpFarGood M M a N
  obtain ⟨c₈, h₈⟩ := exists_seedTrialOpFarJet_low (M + 1) N
  obtain ⟨c₉, h₉⟩ := exists_seedTrialOpFarJet_le (M + 1)
  obtain ⟨C, hC₁, hsup⟩ := exists_seedTrialOpFieldJet_le (M + 1)
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine ⟨c₁ + c₂ + c₇ + c₈ + c₉ + n + 3, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₇ ℓ Ω₀ hℓ, eventually_seedTrialOpFar_place (M + 1) a N Ω₀ hℓ] with ε h₇ hplace p hp hpε q hε
    hq hα hΩ A hA i₀ u w δ δ' γ γ' η H
  have hA₂ : SeedTrialOpCorrection (M + 2) a q A := hA.of_le (Nat.le_succ _)
  obtain ⟨hrange, h4, hgood⟩ := h₇ p hp hpε q hε hq hα hΩ A le_rfl hA₂
  obtain ⟨-, hed, hαN, hpl⟩ := hplace p hp hpε q hε hq hα hΩ A hA
  subst hε
  have hε := q.eps_pos
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hη := H.pos
  have hpow {b b' : ℕ} (h : b ≤ b') : q.ε⁻¹ ^ b ≤ q.ε⁻¹ ^ b' := pow_le_pow_right₀ h1 h
  have hpow' {b : ℕ} (h : b ≤ c₁ + c₂ + c₇ + c₈ + c₉ + n + 3) : q.ε ^ (c₁ + c₂ + c₇ + c₈ + c₉ + n + 3) ≤ q.ε ^ b :=
    pow_le_pow_of_le_one hε.le q.eps_lt_one.le h
  have hCn : C ≤ q.ε⁻¹ ^ n := by
    have h₅ : (n : ℝ) ≤ 4 ^ n := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    exact hn.trans (h₅.trans (pow_le_pow_left₀ (by norm_num) h4 _))
  obtain ⟨Gu, -⟩ := hgood (m := M + 8) (by omega) i₀ u H.left (hpow' (by omega))
  obtain ⟨Gw, -⟩ := hgood (m := M + 8) (by omega) i₀ w H.right (hpow' (by omega))
  -- the points of the region
  have hplace' (z : Outer) (hz : SeedTrialOpFarRegion q z) : SeedTrialOpFarPlace M a q A z := Gu.place z hz
  have hbox (z : Outer) (hz : SeedTrialOpFarRegion q z) : q.left + 1 ≤ z.1 ∧ z.1 ≤ q.right := by
    constructor
    · have h₃ : q.left = -3 * q.K / q.ε := rfl
      have h₄ : q.left + 1 ≤ -(3 / 20) / q.ε := by
        rw [h₃, div_add_one hε.ne']
        refine div_le_div_of_nonneg_right ?_ hε.le
        linarith only [hrange.four_le_K, q.eps_lt_one]
      refine h₄.trans ?_
      rw [div_le_iff₀ hε, mul_comm]
      linarith only [hz.lower]
    · refine (le_div_iff₀ hε).2 ?_
      rw [mul_comm]
      linarith only [hz.upper]
  have hdiff (z : Outer) (hz : SeedTrialOpFarRegion q z) :
      seedTrialOpFieldJet q (M + 1) ((u - w : q.fieldSpace) : Ball × Smooth).2 z ≤ q.ε⁻¹ ^ n * η := by
    obtain ⟨hl, hr⟩ := hbox z hz
    exact (hsup hrange (m := M + 8) (by omega) i₀ (u - w) H.sub z hl hr hz.norm).trans
      (mul_le_mul_of_nonneg_right hCn hη.le)
  set η' := q.ε⁻¹ ^ (c₉ + n) * η with hη'
  have hle : η ≤ η' := le_mul_of_one_le_left hη.le (one_le_pow₀ h1)
  have two : SeedLinearizedTwoAll M a N q A (u : Ball × Smooth).2 (w : Ball × Smooth).2 δ δ' γ γ' η' := by
    refine ⟨hed, fun z hz => ?_⟩
    have hs := (hplace' z hz).spot
    have hf : SeedTrialOpFarIn (M + 1 + 2) q z.1 := (hpl z hz).far
    refine ⟨hplace' z hz, Gu.alpha_le, ?_, ?_, hη.le.trans hle, ?_, H.delta, H.delta', H.gamma, H.gamma',
      H.delta_sub.trans hle, H.gamma_sub.trans hle⟩
    · exact h₈ hrange (m := M + 8) (by omega) i₀ u H.left (hpow' (by omega)) z hz hs hf
    · exact h₈ hrange (m := M + 8) (by omega) i₀ w H.right (hpow' (by omega)) z hz hs hf
    · refine (h₉ q ((u - w : q.fieldSpace) : Ball × Smooth).2 z hs hf).trans ?_
      rw [hη', pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdiff z hz) (pow_nonneg h0 _)
  have two' {N' : ℕ} (hN : N' ≤ N) :
      SeedLinearizedTwoAll M a N' q A (u : Ball × Smooth).2 (w : Ball × Smooth).2 δ δ' γ γ' η' :=
    ⟨hed, fun z hz => (two.point z hz).of_le hN⟩
  have two'' {N' : ℕ} (hN : N' ≤ N) :
      SeedLinearizedTwoAll M a N' q A (w : Ball × Smooth).2 (w : Ball × Smooth).2 δ' δ' γ' γ' η' :=
    ⟨hed, fun z hz => ((two.point z hz).of_le hN).self_right⟩
  obtain ⟨s₁, s₀⟩ := h₄ _ _ _ _ _ _ _ _ _ (two' (by omega))
  obtain ⟨t₁, t₀⟩ := h₄ _ _ _ _ _ _ _ _ _ (two'' (by omega))
  obtain ⟨r₂, r₁, rW, rR⟩ := h₅ q A _ (Gu.of_le (by omega))
  refine ⟨⟨⟨r₂, r₁, rW, rR, s₁, s₀⟩, ?_, hed, fun z hz => ?_⟩, ?_⟩
  · -- the radial background
    have hz : SeedTrialOpFarRegion q ((0 : ℝ), ((0 : ℝ), (0 : ℝ)), smallAxis 0) := by
      refine ⟨norm_smallAxis 0, ?_, ?_⟩
      · change 17 / 20 ≤ 1 + q.ε * 0
        norm_num
      · change 1 + q.ε * 0 ≤ q.K
        linarith only [hrange.four_le_K]
    exact fun x hx₁ hx₂ => ((hplace' _ hz).far.all x hx₁ hx₂).of_le (Nat.le_succ _)
  · have hs := hplace' z hz
    have hlow {B : Smooth} (hB : SeedTrialOpFarPlace M a q B z) : seedTrialOpFirstAt q B z none ≠ 0 := by
      intro h
      have := hB.low
      rw [h, mul_zero, mul_zero] at this
      linarith only [this]
    have hα' : 0 ≤ q.α ∧ q.α ≤ q.α := ⟨q.alpha_pos.le, le_rfl⟩
    have hL := h₆ q A _ _ q.α q.α 1 z ((Gu.of_le (M' := M₆) (by omega)).two (Gu.of_le (by omega)) hz hα' hα'
      (by simp) (by rw [sub_self, seedTrialOpFarJet_zero]; exact zero_le_one))
    have hg := hL.gap 0 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul, ← seedLinearizedBase_firstAt] at hg
    exact ⟨hlow hs, hlow (hs.zero ha), hg.numerator, hg.slope⟩
  · -- the two differences
    have hfinal {b : ℕ} (hb : b ≤ c₁ + c₂ + c₉ + n) {t : ℝ} (ht : t ≤ q.ε⁻¹ ^ b * η) :
        t ≤ q.ε⁻¹ ^ (c₁ + c₂ + c₉ + n) * η := ht.trans (mul_le_mul_of_nonneg_right (hpow hb) hη.le)
    have key {E : JoinedSmallOperator} (hE : SeedTrialOpOuterOnly q E)
        (hjet : ∀ z, SeedTrialOpFarRegion q z → E.OuterForall fun e =>
          q.orderJet z M e ≤ q.ε⁻¹ ^ (c₁ + c₂ + c₉ + n) * η) :
        E.Small q M (q.ε⁻¹ ^ (c₁ + c₂ + c₇ + c₈ + c₉ + n + 3) * η) ∧
          SeedTrialOpCoeffSup q M E (q.ε⁻¹ ^ (c₁ + c₂ + c₇ + c₈ + c₉ + n + 3) * η) := by
      have hlast : q.ε⁻¹ ^ (c₁ + c₂ + c₉ + n) * η ≤ q.ε⁻¹ ^ (c₁ + c₂ + c₇ + c₈ + c₉ + n + 3) * η :=
        mul_le_mul_of_nonneg_right (hpow (by omega)) hη.le
      refine ⟨?_, hE.coeffSup (by positivity) fun z hz h₁ h₂ => ?_⟩
      · refine (hE.small hrange h4 (z := 0) (i₀ := i₀) (r := 0) (fun y => fieldNorm_zero i₀ (some y) M) le_rfl
          hη.le (c := c₁ + c₂ + c₉ + n) fun z hz h₁ h₂ => ?_).of_le (by positivity) ?_
        · obtain ⟨e₂, e₁, e₀⟩ := hjet z ⟨hz, h₁, h₂⟩
          have h₃ : q.ε⁻¹ ^ (c₁ + c₂ + c₉ + n) * η ≤ q.ε⁻¹ ^ (c₁ + c₂ + c₉ + n) *
              (η + seedTrialOpFieldJet q M ((0 : q.fieldSpace) : Ball × Smooth).2 z) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (seedTrialOpFieldJet_nonneg _ _ _ _))
              (pow_nonneg h0 _)
          exact ⟨fun k n => (e₂ k n).trans h₃, fun k => (e₁ k).trans h₃, e₀.trans h₃⟩
        · rw [add_zero]
          exact mul_le_mul_of_nonneg_right (hpow (by omega)) hη.le
      · obtain ⟨e₂, e₁, e₀⟩ := hjet z ⟨hz, h₁, h₂⟩
        exact ⟨fun k n => (e₂ k n).trans hlast, fun k => (e₁ k).trans hlast, e₀.trans hlast⟩
    intro E hE
    rcases hE with rfl | hE
    · refine key ((h₃ q A _ (Gu.of_le (by omega)) hA.periodic u.2.2.1).1.sub
        (h₃ q A _ (Gw.of_le (by omega)) hA.periodic w.2.2.1).1) fun z hz => ?_
      obtain ⟨e₂, e₁, e₀⟩ := h₁ q A _ _ (Gu.of_le (by omega)) (Gw.of_le (by omega)) z hz
      have h₅ : q.ε⁻¹ ^ c₁ * seedTrialOpFieldJet q M ((u : Ball × Smooth).2 - (w : Ball × Smooth).2) z ≤
          q.ε⁻¹ ^ (c₁ + c₂ + c₉ + n) * η := by
        refine hfinal (b := c₁ + n) (by omega) ?_
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((seedTrialOpFieldJet_mono q (Nat.le_succ M) _ z).trans (hdiff z hz))
          (pow_nonneg h0 _)
      exact ⟨fun k n => (e₂ k n).trans h₅, fun k => (e₁ k).trans h₅, e₀.trans h₅⟩
    · rw [mem_singleton_iff] at hE
      subst hE
      refine key ((seedLinearizedFarCorr_outerOnly hed hA.periodic u.2.2.1 s₁ s₀).sub
        (seedLinearizedFarCorr_outerOnly hed hA.periodic w.2.2.1 t₁ t₀)) fun z hz => ?_
      obtain ⟨e₂, e₁, e₀⟩ := h₂ q A _ _ _ _ _ _ _ (two' (by omega)) z hz
      have h₅ : q.ε⁻¹ ^ c₂ * η' ≤ q.ε⁻¹ ^ (c₁ + c₂ + c₉ + n) * η := by
        refine hfinal (b := c₂ + (c₉ + n)) (by omega) (le_of_eq ?_)
        rw [hη']
        ring
      exact ⟨fun k n => (e₂ k n).trans h₅, fun k => (e₁ k).trans h₅, e₀.trans h₅⟩

end OuterPart

section Total

/-- Two operators with the same coefficients are equal. -/
theorem seedLinearized_operator_ext {E D : JoinedSmallOperator} (h₂ : ∀ k n, E.outer₂ k n = D.outer₂ k n)
    (h₁ : ∀ k, E.outer₁ k = D.outer₁ k) (h₀ : E.outer₀ = D.outer₀) (b₂ : ∀ k n, E.ball₂ k n = D.ball₂ k n)
    (b₁ : ∀ k, E.ball₁ k = D.ball₁ k) (b₀ : E.ball₀ = D.ball₀) : E = D := by
  obtain ⟨e₂, e₁, e₀, f₂, f₁, f₀⟩ := E
  obtain ⟨e₂', e₁', e₀', f₂', f₁', f₀'⟩ := D
  rw [JoinedSmallOperator.mk.injEq]
  exact ⟨funext fun k => funext fun n => h₂ k n, funext h₁, h₀, funext fun k => funext fun n => b₂ k n,
    funext b₁, b₀⟩

/-- The change of the four parts. The part which does not depend on the field drops out. -/
private theorem total_sub (a b w d a' b' d' : JoinedSmallOperator) :
    ((a + b) + (w + d)) + (-1 : ℝ) • ((a' + b') + (w + d')) =
      ((a + (-1 : ℝ) • a') + (b + (-1 : ℝ) • b')) + (d + (-1 : ℝ) • d') := by
  have h {V : Type} [AddCommGroup V] [Module ℝ V] (a b w d a' b' d' : V) :
      ((a + b) + (w + d)) + (-1 : ℝ) • ((a' + b') + (w + d')) =
        ((a + (-1 : ℝ) • a') + (b + (-1 : ℝ) • b')) + (d + (-1 : ℝ) • d') := by
    simp only [neg_one_smul]
    abel
  exact seedLinearized_operator_ext
    (fun k n => h (a.outer₂ k n) (b.outer₂ k n) (w.outer₂ k n) (d.outer₂ k n) (a'.outer₂ k n) (b'.outer₂ k n)
      (d'.outer₂ k n))
    (fun k => h (a.outer₁ k) (b.outer₁ k) (w.outer₁ k) (d.outer₁ k) (a'.outer₁ k) (b'.outer₁ k) (d'.outer₁ k))
    (h a.outer₀ b.outer₀ w.outer₀ d.outer₀ a'.outer₀ b'.outer₀ d'.outer₀)
    (fun k n => h (a.ball₂ k n) (b.ball₂ k n) (w.ball₂ k n) (d.ball₂ k n) (a'.ball₂ k n) (b'.ball₂ k n)
      (d'.ball₂ k n))
    (fun k => h (a.ball₁ k) (b.ball₁ k) (w.ball₁ k) (d.ball₁ k) (a'.ball₁ k) (b'.ball₁ k) (d'.ball₁ k))
    (h a.ball₀ b.ball₀ w.ball₀ d.ball₀ a'.ball₀ b'.ball₀ d'.ball₀)

/-- An operator as the change plus the second operator. -/
theorem seedLinearized_sub_add_self (E D : JoinedSmallOperator) : (E + (-1 : ℝ) • D) + D = E := by
  have h {V : Type} [AddCommGroup V] [Module ℝ V] (a b : V) : (a + (-1 : ℝ) • b) + b = a := by
    rw [neg_one_smul]
    abel
  exact seedLinearized_operator_ext (fun k n => h (E.outer₂ k n) (D.outer₂ k n))
    (fun k => h (E.outer₁ k) (D.outer₁ k)) (h E.outer₀ D.outer₀) (fun k n => h (E.ball₂ k n) (D.ball₂ k n))
    (fun k => h (E.ball₁ k) (D.ball₁ k)) (h E.ball₀ D.ball₀)

/-- Section 6.5: the small part of the shifted linearization for two smooth joined fields of small
localized norms of order `M + 8`, two dampings and two shifts. For the first field the conditions of
the identity with the shifted operator hold. The change of the small part is small of order `M` with
the bound `ε ^ (-c) η`, and the derivatives of its coefficients are bounded by the same number. Here
`A` is the outer representation of the correction of the base, zero for `κ > 0.9 K`, and `P₁` is the
large coefficient, which is related to `A` by `SeedTrialOpWaveBase`. The exponent `c` depends only
on `M` and on the exponent `a ≥ 2` in the conditions on the base. -/
theorem exists_seedLinearizedOperator_sub (M a : ℕ) (ha : 2 ≤ a) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ A P₁ : Smooth, SeedTrialOpCorrection (M + 3) a q A →
          (∀ w : Outer, 9 / 10 * q.K < 1 + q.ε * w.1 → (A : Outer → ℝ) w = 0) →
          SeedTrialOpWaveBase (M + 2) a q A P₁ → ∀ (i₀ : Option UnitSphere) (u w : q.fieldSpace)
            (δ δ' γ γ' η : ℝ), SeedLinearizedFields (M + 8) c q i₀ u w δ δ' γ γ' η →
              SeedLinearizedHopData (M + 2) a M q g A P₁ δ γ (u : Ball × Smooth) ∧
              (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth) +
                (-1 : ℝ) • seedLinearizedOperator q g A P₁ δ' γ' (w : Ball × Smooth)).Small q M
                  (ε⁻¹ ^ c * η) ∧
              SeedTrialOpCoeffSup q M (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth) +
                (-1 : ℝ) • seedLinearizedOperator q g A P₁ δ' γ' (w : Ball × Smooth)) (ε⁻¹ ^ c * η) := by
  obtain ⟨c₁, h₁⟩ := exists_outer_sub M a ha
  obtain ⟨c₂, h₂⟩ := exists_seedLinearizedBallPart_sub M
  obtain ⟨n, h₃⟩ := exists_smallCenterFrameJet_value_le (h := M + 2) (m := M + 8) (by omega)
  refine ⟨c₁ + c₂ + n + 2, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₁ ℓ Ω₀ hℓ, h₂ ℓ Ω₀ hℓ, eventually_joinedLinearOrderSmall (M + 8 + 1) (2 * Ω₀) hℓ]
    with ε h₁ h₂ hsm p hp hpε q hε hq hα hΩ g hg A P₁ hA hA₀ hP i₀ u w δ δ' γ γ' η H
  have hΩ₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
  have hΩ₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
  have hs := hsm p hp hpε q hε hq hα (by linarith)
  have h₁ := h₁ p hp hpε q hε hq hα hΩ A hA i₀ u w δ δ' γ γ' η
  have h₂ := h₂ p hp hpε q hε hq hα hΩ g hg (u : Ball × Smooth).1 (w : Ball × Smooth).1 δ δ' γ γ'
    (q.ε⁻¹ ^ n * η)
  subst hε
  have hε := q.eps_pos
  have h4 := hs.trialOp_four_le
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hη := H.pos
  have hpow {b b' : ℕ} (h : b ≤ b') : q.ε⁻¹ ^ b ≤ q.ε⁻¹ ^ b' := pow_le_pow_right₀ h1 h
  have hle {x : ℝ} {b : ℕ} (hx : x ≤ q.ε ^ (c₁ + c₂ + n + 2)) (hb : b ≤ c₁ + c₂ + n + 2) : x ≤ q.ε ^ b :=
    hx.trans (pow_le_pow_of_le_one hε.le q.eps_lt_one.le hb)
  obtain ⟨⟨hspread, hfar, hed, hreg⟩, hE⟩ := h₁ ⟨fun y => hle (H.left y) (by omega),
    fun y => hle (H.right y) (by omega), hη, H.sub, H.delta, H.delta', H.gamma, H.gamma', H.delta_sub,
    H.gamma_sub⟩
  have hball {z : q.fieldSpace} (hz : ∀ y : UnitSphere,
      q.fieldNorm (some y) (q.fieldJet (M + 8) i₀ z) ≤ q.ε ^ (c₁ + c₂ + n + 2)) (y : Cell)
      (hy : 9 / 10 * q.K < q.ballKappa y.2) :
      smallCenterFrameJet smallCoordinates q.Ω (M + 2) (z : Ball × Smooth).1 y ≤ q.ε ^ c₂ := by
    refine (h₃ hs i₀ z hz y hy).trans ?_
    calc q.ε⁻¹ ^ n * q.ε ^ (c₁ + c₂ + n + 2) = (q.ε⁻¹ * q.ε) ^ n * q.ε ^ (c₁ + c₂ + 2) := by ring
      _ = q.ε ^ (c₁ + c₂ + 2) := by rw [inv_mul_cancel₀ hε.ne', one_pow, one_mul]
      _ ≤ _ := pow_le_pow_of_le_one hε.le q.eps_lt_one.le (by omega)
  have hle' : η ≤ q.ε⁻¹ ^ n * η := le_mul_of_one_le_left hη.le (one_le_pow₀ h1)
  obtain ⟨hadm, hB₁, hB₂⟩ := h₂ ⟨u.2.1, w.2.1, hball H.left, hball H.right, by positivity,
    fun y hy => h₃ hs i₀ (u - w) H.sub y hy, H.delta, H.delta', H.gamma, H.gamma', H.delta_sub.trans hle',
    H.gamma_sub.trans hle'⟩
  obtain ⟨hF₁, hF₂⟩ := hE _ (Set.mem_insert _ _)
  obtain ⟨hC₁, hC₂⟩ := hE _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let b := c₁ + c₂ + n
  have hb₁ : q.ε⁻¹ ^ c₁ * η ≤ q.ε⁻¹ ^ b * η := mul_le_mul_of_nonneg_right (hpow (by omega)) hη.le
  have hb₂ : q.ε⁻¹ ^ c₂ * (q.ε⁻¹ ^ n * η) ≤ q.ε⁻¹ ^ b * η := by
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (hpow (by omega)) hη.le
  have hp₁ : 0 ≤ q.ε⁻¹ ^ c₁ * η := by positivity
  have hp₂ : 0 ≤ q.ε⁻¹ ^ c₂ * (q.ε⁻¹ ^ n * η) := by positivity
  have hp₀ : 0 ≤ q.ε⁻¹ ^ b * η := by positivity
  have hlast : 4 * (q.ε⁻¹ ^ b * η) ≤ q.ε⁻¹ ^ (c₁ + c₂ + n + 2) * η := by
    calc 4 * (q.ε⁻¹ ^ b * η) ≤ q.ε⁻¹ * (q.ε⁻¹ ^ b * η) := mul_le_mul_of_nonneg_right h4 hp₀
      _ = q.ε⁻¹ ^ (b + 1) * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpow (by omega)) hη.le
  refine ⟨⟨hg, hfar, hed, hspread, hP, hA₀, hadm, fun z hz => (hreg z hz).1, fun z hz => (hreg z hz).2.1,
    fun z hz => (hreg z hz).2.2.1, fun z hz => (hreg z hz).2.2.2⟩, ?_, ?_⟩
  · rw [seedLinearizedOperator, seedLinearizedOperator, total_sub]
    have h₅ := ((hF₁.of_le hp₁ hb₁).add hp₀ (hC₁.of_le hp₁ hb₁)).add (by positivity)
      (hB₁.of_le hp₂ (hb₂.trans (le_mul_of_one_le_left hp₀ one_le_two)))
    exact h₅.of_le (by positivity) (le_trans (le_of_eq (by ring)) hlast)
  · rw [seedLinearizedOperator, seedLinearizedOperator, total_sub]
    refine ((hF₂.add hC₂).add hB₂).mono ?_ (fun _ => zero_le_one) fun _ => zero_le_one
    linarith only [hb₁, hb₂, hp₀, hlast]

end Total

end NLW
