module

public import NLW.Acoustic.JoinedLinearLineDefs
public import NLW.Radial.DirectionalBasicWave
public import NLW.Radial.PrincipalSmallActualBound

import NLW.Radial.JoinedLinearBasicBounds
import NLW.Radial.JoinedLinearBasicTame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients which are small in the direction of time and in space

Proposition 5.3(ii). The coefficients of the small operator are assumed bounded in supremum with
their derivatives along `∂ₓ`, `∂_Ω = Ω · ∂_Θ` and the scaled rotations. With the cutoff of the outer
interval they satisfy the pointwise bounds which are used in the pairings with the multipliers.
Nothing is assumed on the size of the derivatives transverse to `Ω`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams} {e : Smooth} {η : ℝ} {m : ℕ}

/-- The bounds of the words of a coefficient, for words given as lists. -/
theorem directionalBasic_word_le
    (h : ∀ (w : LineOuterWord m) (z : Outer), ‖z.2.2‖ = 1 → |(w.map q.outerField e : Outer → ℝ) z|
        ≤ η)
    {b : List SmallDirection} (hb : b.length ≤ m) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |(derivationWord q.outerField b e : Outer → ℝ) z| ≤ η := by
  have h₁ := h ⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩ z hz
  change |(derivationWord q.outerField (List.ofFn b.get) e : Outer → ℝ) z| ≤ η at h₁
  rwa [List.ofFn_get] at h₁

/-- An ordered derivative along `∂ₓ` and the rotations is a word in the fields. -/
private theorem ordered_eq_word (q : JoinedParams) (n : ℕ) (a : List (Fin 3)) (u : Smooth) :
    derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) (a.map Sum.inr)
        u) =
      derivationWord q.outerField
        (List.replicate n none ++ a.map fun k => (some (some k) : SmallDirection)) u := by
  induction n with
  | zero =>
    induction a with
    | nil => rfl
    | cons k a ih => exact congrArg (joinedSmoothLetter q.S (Sum.inr k)) ih
  | succ n ih => exact congrArg joinedSmoothRadial ih

/-- The product of a coefficient with a radial function whose derivatives are bounded by `D`. -/
theorem DirectionalBasicTame.radial_mul {b D : ℝ} {c : Smooth} (h : q.DirectionalBasicTame c b)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hD : ∀ x, ∀ i ≤ 10, |iteratedDeriv i g x| ≤ D) :
    q.DirectionalBasicTame (joinedSmoothRadialFunction g hg * c) (2 ^ 10 * (D * b)) := by
  have hb := h.nonneg
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0 0 (Nat.zero_le _))
  refine ⟨mul_mem (radialFunction_mem_smallPeriodic hg) h.periodic, fun a n hn z hz => ?_,
    fun z hz => ?_⟩
  · rw [derivationWord_const_mul (fun j => joinedSmoothLetter_radialFunction q.S j g hg),
      derivationPower_mul]
    have hsum (s : Finset (ℕ × ℕ)) (u : ℕ × ℕ → Smooth) :
        ((∑ i ∈ s, u i : Smooth) : Outer → ℝ) z = ∑ i ∈ s, (u i : Outer → ℝ) z := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rw [hsum]
    have hterm : ∀ i ∈ Finset.antidiagonal n, |((n.choose i.1 • (derivationPower joinedSmoothRadial
        i.1
        (joinedSmoothRadialFunction g hg) * derivationPower joinedSmoothRadial i.2
          (derivationWord (joinedSmoothLetter q.S) (a.map Sum.inr) c)) : Smooth) : Outer → ℝ) z| ≤
            n.choose i.1 * (D * b) := fun i hi => by
      have hin := Finset.mem_antidiagonal.1 hi
      rw [AddSubmonoidClass.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      change |(derivationPower joinedSmoothRadial i.1 (joinedSmoothRadialFunction g hg) :
        Outer → ℝ) z * _| ≤ _
      rw [abs_mul, derivationPower_radialFunction_apply]
      exact mul_le_mul (hD _ _ (by omega)) (h.space a i.2 (by omega) z hz) (abs_nonneg _) hD₀
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h₁ : ∑ k ∈ Finset.range n.succ, ((n.choose k : ℕ) : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [h₁]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (mul_nonneg hD₀ hb)
  · have h₀ : q.outerField (some none) (joinedSmoothRadialFunction g hg) = 0 := by
      change q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) _ +
        q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) _ = 0
      rw [joinedSmoothLetter_radialFunction, joinedSmoothLetter_radialFunction, smul_zero,
          smul_zero,
        add_zero]
    have h₁ : |g z.1| ≤ D := by
      have := hD z.1 0 (Nat.zero_le _)
      rwa [iteratedDeriv_zero] at this
    rw [Derivation.leibniz, h₀, smul_zero, add_zero]
    change |g z.1 * _| ≤ _
    rw [abs_mul]
    refine (mul_le_mul h₁ (h.time z hz) (abs_nonneg _) hD₀).trans ?_
    exact le_mul_of_one_le_left (mul_nonneg hD₀ hb) (by norm_num)

/-- Proposition 5.3(ii): the coefficients of the small operator with the cutoff of the outer
interval have their derivatives of order at most ten along `∂ₓ` and the rotations, and the
derivative along `∂_Ω`, bounded by a numerical multiple of the bound `η` of their derivatives of
order at most `m ≥ 10` along `∂ₓ`, `∂_Ω` and the rotations. -/
theorem exists_directionalBasicTame_innerCutoff : ∃ D : ℝ, 1 ≤ D ∧ ∀ {q : JoinedParams} {e : Smooth}
    {m : ℕ} {η : ℝ}, 10 ≤ m → e ∈ smallPeriodic →
      (∀ (w : LineOuterWord m) (z : Outer), ‖z.2.2‖ = 1 → |(w.map q.outerField e : Outer → ℝ) z| ≤
          η) →
        q.DirectionalBasicTame (q.innerCutoff * e) (D * η) := by
  obtain ⟨D, hD₁, hD⟩ := exists_joinedShellErrorCutoff_jetLe
  refine ⟨2 ^ 10 * D, one_le_mul_of_one_le_of_one_le (by norm_num) hD₁,
    fun {q e m η} hm hper he => ?_⟩
  have h : q.DirectionalBasicTame e η := ⟨hper, fun a n hn z hz => by
      rw [ordered_eq_word]
      refine directionalBasic_word_le he ?_ hz
      rw [List.length_append, List.length_replicate, List.length_map]
      omega,
    fun z hz => directionalBasic_word_le he (b := [some none]) (by simp; omega) hz⟩
  have h₁ := h.radial_mul (D := D) ((contDiff_joinedShellErrorCutoff q.K).comp (contDiff_const.add
    (contDiff_const.mul contDiff_id))) fun x i hi =>
      (hD q.ε q.K x q.eps_pos.le (q.eps_lt_one.le.trans q.one_le_K)).le i (by omega)
  rw [← mul_assoc] at h₁
  exact h₁

/-- Proposition 5.3(ii): the coefficients which are bounded by `η` with their derivatives of order
at most `m ≥ 1` along `∂ₓ`, `∂_Ω` and the rotations satisfy the pointwise bounds of
`SmallOuterBound`. The number `M` bounds the derivative of the smooth transition. -/
theorem _root_.NLW.JoinedSmallOperator.LineSmall.directionalBasic_outerBound
    {E : JoinedSmallOperator} {M : ℝ} (h : E.LineSmall q m η) (hη : 0 ≤ η) (hm : 1 ≤ m)
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) :
    q.SmallOuterBound E (q.smallActualConstant M * η) := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hC : (1 + 5 * M) * η ≤ q.smallActualConstant M * η := by
    refine mul_le_mul_of_nonneg_right ?_ hη
    unfold smallActualConstant
    have h₁ : 0 ≤ 1 + 5 * M := by positivity
    have h₂ : 1 ≤ 1 + |q.Ω.1| + |q.Ω.2| := by linarith [abs_nonneg q.Ω.1, abs_nonneg q.Ω.2]
    calc
      1 + 5 * M ≤ 84360 * (1 + 5 * M) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hval {e : Smooth}
      (he : ∀ (w : LineOuterWord m) (z : Outer), ‖z.2.2‖ = 1 → |(w.map q.outerField e : Outer → ℝ)
          z| ≤ η)
      (z : Outer) (hz : ‖z.2.2‖ = 1) :
      |(q.innerCutoff * e : Outer → ℝ) z| ≤ q.smallActualConstant M * η := by
    refine le_trans ?_ hC
    change |(q.innerCutoff : Outer → ℝ) z * (e : Outer → ℝ) z| ≤ _
    rw [abs_mul]
    refine (mul_le_mul (small_abs_innerCutoff_le z) (directionalBasic_word_le he (b := []) (by
        simp) hz)
      (abs_nonneg _) zero_le_one).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hη
  refine ⟨fun i j => hval (h.outer_bound.1 i j), fun k i j z hz => ?_,
    fun i => hval (h.outer_bound.2.1 i), hval h.outer_bound.2.2⟩
  refine le_trans ?_ hC
  have h₁ : |(E.outer₂ i j : Outer → ℝ) z| ≤ η :=
    directionalBasic_word_le (h.outer_bound.1 i j) (b := []) (by simp) hz
  have h₂ : |(q.outerField k (E.outer₂ i j) : Outer → ℝ) z| ≤ η :=
    directionalBasic_word_le (h.outer_bound.1 i j) (b := [k]) (by simpa using hm) hz
  have h₃ := small_abs_outerField_innerCutoff_le (q := q) hM k z
  have h₄ : (q.outerField k (q.innerCutoff * E.outer₂ i j) : Outer → ℝ) z =
      (q.innerCutoff : Outer → ℝ) z * (q.outerField k (E.outer₂ i j) : Outer → ℝ) z +
        (E.outer₂ i j : Outer → ℝ) z * (q.outerField k q.innerCutoff : Outer → ℝ) z := by
    rw [Derivation.leibniz]
    rfl
  rw [h₄]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₅ := mul_le_mul (small_abs_innerCutoff_le (q := q) z) h₂ (abs_nonneg _) zero_le_one
  have h₆ := mul_le_mul h₁ h₃ (abs_nonneg _) hη
  linarith

/-- The coefficients of the small operator with the cutoff of the outer interval are bounded by `b`
with their derivatives along `∂ₓ`, `∂_Ω` and the rotations. -/
@[expose] def DirectionalBasicSmall (q : JoinedParams) (E : JoinedSmallOperator) (b : ℝ) : Prop :=
  E.OuterForall fun e => q.DirectionalBasicTame (q.innerCutoff * e) b

theorem DirectionalBasicSmall.smallOuterBound {E : JoinedSmallOperator} {b : ℝ}
    (h : q.DirectionalBasicSmall E b) : q.SmallOuterBound E (q.basicFlowSize * b) := by
  have hb := (h.2.2).nonneg
  have h₁ : b ≤ q.basicFlowSize * b := le_mul_of_one_le_left hb one_le_basicFlowSize
  exact ⟨fun i j z hz => ((h.1 i j).value hz).trans h₁, fun k i j z hz =>
    ((h.1 i j).outerField k hz).trans h₁, fun i z hz => ((h.2.1 i).value hz).trans h₁,
      fun z hz => (h.2.2.value hz).trans h₁⟩

end JoinedParams

end NLW
