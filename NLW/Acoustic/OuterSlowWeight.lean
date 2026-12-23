module

public import NLW.Acoustic.OuterSlowChain
public import NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.ShiftedProjectedWordEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted words of products and reciprocals at a point

Section 6.3, (6.9). The weight of a word is multiplicative, so weighted word bounds at a point pass
to products and to reciprocals. The words of positive order of a reciprocal `1 / u` are bounded by
those of `u`, with the same small factor `a ≤ 1`, if `u ≥ 1 / 2` at the point.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

variable {J : ℝ}

/-- The product rule for words near a point where both factors are smooth. -/
theorem outerSlowWord_mul {u v : ℝ × E → ℝ} {q : ℝ × E}
    (h₀ : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ v z) (w : List MixedLetter) :
    dampingAmbientWord J (fun z ↦ u z * v z) w q = ((graphWordSplits w).map fun p ↦
      dampingAmbientWord J u p.1 q * dampingAmbientWord J v p.2 q).sum := by
  suffices h : ∀ w : List MixedLetter, dampingAmbientWord J (fun z ↦ u z * v z) w =ᶠ[𝓝 q]
      fun z ↦ ((graphWordSplits w).map fun p ↦
        dampingAmbientWord J u p.1 z * dampingAmbientWord J v p.2 z).sum from (h w).eq_of_nhds
  intro w
  induction w with
  | nil => exact Eventually.of_forall fun z ↦ by simp [graphWordSplits, dampingAmbientWord]
  | cons j w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ), h₀] with z hz h₁
    have hd (p : List MixedLetter × List MixedLetter) :=
      (((contDiffAt_outerSlowWord (J := J) h₁.1 p.1).differentiableAt (by simp)).hasFDerivAt).fun_mul
        ((contDiffAt_outerSlowWord (J := J) h₁.2 p.2).differentiableAt (by simp)).hasFDerivAt
    simp only [dampingAmbientWord, hz]
    rw [(hasFDerivAt_list_sum (graphWordSplits w) fun p _ ↦ hd p).fderiv, list_sum_apply]
    simp only [graphWordSplits, List.map_append, List.sum_append, List.map_map]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, dampingAmbientWord]
    ring

/-- Weighted word bounds of a product, for weights `lam`, `tau` in `(0, 1]`. -/
theorem outerSlowWord_mul_le {u v : ℝ × E → ℝ} {q : ℝ × E}
    (h₀ : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ v z) {lam tau : ℝ} (hl : 0 < lam)
    (ht : 0 < tau) {M : ℕ} {a b : ℝ}
    (hu : ∀ w, w.length ≤ M → ω lam tau w * |dampingAmbientWord J u w q| ≤ a)
    (hv : ∀ w, w.length ≤ M → ω lam tau w * |dampingAmbientWord J v w q| ≤ b)
    (w : List MixedLetter) (hw : w.length ≤ M) :
    ω lam tau w * |dampingAmbientWord J (fun z ↦ u z * v z) w q| ≤ 2 ^ M * (a * b) := by
  have ha : 0 ≤ a := (mul_nonneg (mixedWordWeight_pos hl ht []).le (abs_nonneg _)).trans
    (hu [] (Nat.zero_le _))
  have hb : 0 ≤ b := (mul_nonneg (mixedWordWeight_pos hl ht []).le (abs_nonneg _)).trans
    (hv [] (Nat.zero_le _))
  have hω := (mixedWordWeight_pos hl ht w)
  rw [outerSlowWord_mul h₀, ← abs_of_pos hω, ← abs_mul, ← List.sum_map_mul_left,
    ← Real.norm_eq_abs]
  refine (outerExact_norm_sum_le _ _ (K := a * b) fun p hp ↦ ?_).trans ?_
  · have h := graphWordSplits_length hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hω, ← mixedWordWeight_splits lam tau hp, abs_mul,
      mul_mul_mul_comm]
    exact mul_le_mul (hu p.1 (by omega)) (hv p.2 (by omega))
      (mul_nonneg (mixedWordWeight_pos hl ht _).le (abs_nonneg _)) ha
  · rw [outerExact_splits_card]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) (by positivity)

private theorem splits_sum (f : List MixedLetter × List MixedLetter → ℝ) (w : List MixedLetter) :
    ((graphWordSplits w).map f).sum = f ([], w) + ((graphWordCoefficientSplits w).map f).sum := by
  induction w generalizing f with
  | nil => simp [graphWordSplits, graphWordCoefficientSplits]
  | cons j w ih =>
    simp only [graphWordSplits, graphWordCoefficientSplits, List.map_append, List.sum_append,
      List.map_map]
    rw [ih (f ∘ fun p ↦ (p.1, j :: p.2))]
    simp only [Function.comp_apply]
    ring

private theorem word_one {q : ℝ × E} {w : List MixedLetter} (hw : w ≠ []) :
    dampingAmbientWord J (fun _ ↦ (1 : ℝ)) w q = 0 := by
  have h := outerSlowWord_affine (J := J) (A := fun _ ↦ (0 : ℝ)) (q := q)
    (Eventually.of_forall fun _ ↦ contDiffAt_const) (1 : ℝ) (0 : ℝ) w
  simpa [hw] using h

private def invConstant : ℕ → ℝ
  | 0 => 2
  | n + 1 => invConstant n + 2 * 2 ^ (n + 1) * invConstant n

private theorem one_le_invConstant (n : ℕ) : 1 ≤ invConstant n := by
  induction n with
  | zero => norm_num [invConstant]
  | succ n ih =>
    have h : 0 ≤ 2 * 2 ^ (n + 1) * invConstant n := by
      have := zero_le_one.trans ih
      positivity
    rw [invConstant]
    linarith only [ih, h]

/-- Weighted word bounds of a reciprocal. If `u` is smooth near `q`, `1 / 2 ≤ u q` and the weighted
words of `u` of positive order through `M` are at most `a ≤ 1`, those of `1 / u` are at most
`C a`, with `C` depending only on `M`. -/
theorem exists_outerSlowWord_inv_le (M : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {J : ℝ} {u : ℝ × E → ℝ} {q : ℝ × E}
    {lam tau a : ℝ}, 0 < lam → 0 < tau → a ≤ 1 → (∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ u z) →
    1 / 2 ≤ u q → (∀ w, 0 < w.length → w.length ≤ M → ω lam tau w * |dampingAmbientWord J u w q| ≤ a) →
    ∀ w, 0 < w.length → w.length ≤ M →
      ω lam tau w * |dampingAmbientWord J (fun z ↦ (u z)⁻¹) w q| ≤ C * a := by
  refine ⟨invConstant M, one_le_invConstant M, ?_⟩
  intro J u q lam tau a hl ht ha hus hu₀ hu
  let V := fun w ↦ ω lam tau w * |dampingAmbientWord J (fun z ↦ (u z)⁻¹) w q|
  have hω (w : List MixedLetter) : 0 < ω lam tau w := mixedWordWeight_pos hl ht w
  have hu₁ : 0 < u q := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hu₀
  have hne : ∀ᶠ z in 𝓝 q, u z ≠ 0 := hus.self_of_nhds.continuousAt.eventually_ne hu₁.ne'
  suffices h : ∀ n, ∀ w : List MixedLetter, w.length ≤ n → w.length ≤ M →
      V w ≤ invConstant n ∧ (0 < w.length → V w ≤ invConstant n * a) from
    fun w hw₀ hw ↦ (h M w hw hw).2 hw₀
  intro n
  induction n with
  | zero =>
    intro w hw _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    refine ⟨?_, fun h ↦ absurd h (lt_irrefl _)⟩
    change 1 * |(u q)⁻¹| ≤ 2
    rw [one_mul, abs_of_pos (inv_pos.mpr hu₁), inv_le_comm₀ hu₁ zero_lt_two]
    simpa using hu₀
  | succ n ih =>
    intro w hw hwM
    have hc := one_le_invConstant n
    have hc₀ := zero_le_one.trans hc
    have hcc : invConstant n ≤ invConstant (n + 1) := by
      rw [invConstant]
      have : 0 ≤ 2 * 2 ^ (n + 1) * invConstant n := by positivity
      linarith only [this]
    by_cases hwn : w.length ≤ n
    · obtain ⟨h₁, h₂⟩ := ih w hwn hwM
      by_cases hw₀ : 0 < w.length
      · have ha₀ : 0 ≤ a := (mul_nonneg (hω w).le (abs_nonneg _)).trans (hu w hw₀ hwM)
        exact ⟨h₁.trans hcc, fun _ ↦ (h₂ hw₀).trans (mul_le_mul_of_nonneg_right hcc ha₀)⟩
      · exact ⟨h₁.trans hcc, fun h ↦ absurd h hw₀⟩
    · have hlen : w.length = n + 1 := by omega
      have hw₀ : 0 < w.length := by omega
      have ha₀ : 0 ≤ a := (mul_nonneg (hω w).le (abs_nonneg _)).trans (hu w hw₀ hwM)
      have hprod := outerSlowWord_mul (J := J) (u := u) (v := fun z ↦ (u z)⁻¹) (q := q)
        ((hus.and hne).mono fun z hz ↦ ⟨hz.1, hz.1.inv hz.2⟩) w
      have hone : (fun z ↦ u z * (u z)⁻¹) =ᶠ[𝓝 q] fun _ ↦ 1 := hne.mono fun z hz ↦ mul_inv_cancel₀ hz
      rw [(outerExactWord_congr hone w).eq_of_nhds, word_one (List.ne_nil_of_length_pos hw₀),
        splits_sum] at hprod
      set S := ((graphWordCoefficientSplits w).map fun p ↦ dampingAmbientWord J u p.1 q *
        dampingAmbientWord J (fun z ↦ (u z)⁻¹) p.2 q).sum with hS
      change 0 = u q * dampingAmbientWord J (fun z ↦ (u z)⁻¹) w q + S at hprod
      have hSle : ω lam tau w * |S| ≤ 2 ^ (n + 1) * (a * invConstant n) := by
        rw [← abs_of_pos (hω w), ← abs_mul, hS, ← List.sum_map_mul_left, ← Real.norm_eq_abs]
        refine (outerExact_norm_sum_le _ _ (K := a * invConstant n) fun p hp ↦ ?_).trans ?_
        · have h := graphWordCoefficientSplits_lengths hp
          have h' := graphWordSplits_length (mem_splits_of_mem_tail hp)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hω w),
            ← mixedWordWeight_splits lam tau (mem_splits_of_mem_tail hp), abs_mul,
            mul_mul_mul_comm]
          exact mul_le_mul (hu p.1 (by omega) (by omega)) (ih p.2 (by omega) (by omega)).1
            (mul_nonneg (hω _).le (abs_nonneg _)) ha₀
        · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := length_graphWordCoefficientSplits_le w
          rw [hlen] at this
          exact_mod_cast this
      have hmain : V w ≤ 2 * 2 ^ (n + 1) * invConstant n * a := by
        have h₁ : |dampingAmbientWord J (fun z ↦ (u z)⁻¹) w q| ≤ 2 * |S| := by
          have h₂ : u q * |dampingAmbientWord J (fun z ↦ (u z)⁻¹) w q| = |S| := by
            have h₃ : u q * dampingAmbientWord J (fun z ↦ (u z)⁻¹) w q = -S := by
              linarith only [hprod]
            rw [← abs_neg S, ← h₃, abs_mul, abs_of_pos hu₁]
          have := mul_le_mul_of_nonneg_right hu₀
            (abs_nonneg (dampingAmbientWord J (fun z ↦ (u z)⁻¹) w q))
          linarith only [this, h₂]
        calc V w ≤ ω lam tau w * (2 * |S|) := mul_le_mul_of_nonneg_left h₁ (hω w).le
          _ = 2 * (ω lam tau w * |S|) := by ring
          _ ≤ 2 * (2 ^ (n + 1) * (a * invConstant n)) := by linarith only [hSle]
          _ = _ := by ring
      have h₂ : 2 * 2 ^ (n + 1) * invConstant n * a ≤ invConstant (n + 1) * a := by
        refine mul_le_mul_of_nonneg_right ?_ ha₀
        rw [invConstant]
        linarith only [hc₀]
      refine ⟨(hmain.trans h₂).trans ?_, fun _ ↦ hmain.trans h₂⟩
      exact mul_le_of_le_one_right (hc₀.trans hcc) ha

end NLW
