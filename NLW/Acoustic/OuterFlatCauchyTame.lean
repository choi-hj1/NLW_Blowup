module

public import NLW.Acoustic.OuterChartDataBridge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions whose radial derivatives gain a factor at one point

Section 6.3, (6.9): a tool for the chart derivatives `∂` and `ε² ∂ₛ`. The predicate `IsTameAt`
assumes bounds of the derivative words of a function at one point, with a further factor `δ` for
words with at least one radial letter. It is closed under sums, products and reciprocals, with
constants depending only on the number of letters and on the given bounds.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- The words of length at most `n` in `ε² ∂ₛ`, `∂` of `f` at `z` are at most `C`, and at most
`C δ` if they contain the letter `ε² ∂ₛ`. -/
@[expose] def IsTameAt (n : ℕ) (ε δ C : ℝ) (f : OuterChartPoint → ℝ) (z : OuterChartPoint) : Prop :=
  ∀ u : List (Option BootLetter), u.length ≤ n → |outerChartWord (outerChartLetter ε) u f z| ≤ C ∧
    (none ∈ u → |outerChartWord (outerChartLetter ε) u f z| ≤ C * δ)

variable {n : ℕ} {ε δ C D : ℝ} {f g : OuterChartPoint → ℝ} {z : OuterChartPoint}

theorem IsTameAt.nonneg (h : IsTameAt n ε δ C f z) : 0 ≤ C :=
  (abs_nonneg _).trans (h [] (Nat.zero_le _)).1

theorem IsTameAt.mono (h : IsTameAt n ε δ C f z) (hδ : 0 ≤ δ) (hC : C ≤ D) : IsTameAt n ε δ D f z :=
  fun u hu ↦ ⟨(h u hu).1.trans hC, fun hn ↦ ((h u hu).2 hn).trans (mul_le_mul_of_nonneg_right hC hδ)⟩

theorem IsTameAt.weaken {δ' : ℝ} (h : IsTameAt n ε δ C f z) (hδ : δ ≤ δ') : IsTameAt n ε δ' C f z :=
  fun u hu ↦ ⟨(h u hu).1, fun hn ↦ ((h u hu).2 hn).trans (mul_le_mul_of_nonneg_left hδ h.nonneg)⟩

theorem IsTameAt.add (hf : IsTameAt n ε δ C f z) (hg : IsTameAt n ε δ D g z) (hfs : ContDiff ℝ ∞ f)
    (hgs : ContDiff ℝ ∞ g) : IsTameAt n ε δ (C + D) (fun q ↦ f q + g q) z := by
  intro u hu
  rw [outerChartWord_add hfs hgs]
  refine ⟨(abs_add_le _ _).trans (add_le_add (hf u hu).1 (hg u hu).1), fun hn ↦ ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((hf u hu).2 hn) ((hg u hu).2 hn))

/-- One term of the product rule. -/
private theorem term_le (hδ : 0 ≤ δ) (hC : 0 ≤ C) {u a b : List (Option BootLetter)}
    (hp : (a ++ b).Perm u)
    (ha : |outerChartWord (outerChartLetter ε) a f z| ≤ C ∧
      (none ∈ a → |outerChartWord (outerChartLetter ε) a f z| ≤ C * δ))
    (hb : |outerChartWord (outerChartLetter ε) b g z| ≤ D ∧
      (none ∈ b → |outerChartWord (outerChartLetter ε) b g z| ≤ D * δ)) :
    |outerChartWord (outerChartLetter ε) a f z * outerChartWord (outerChartLetter ε) b g z| ≤ C * D ∧
      (none ∈ u → |outerChartWord (outerChartLetter ε) a f z *
        outerChartWord (outerChartLetter ε) b g z| ≤ C * D * δ) := by
  rw [abs_mul]
  refine ⟨mul_le_mul ha.1 hb.1 (abs_nonneg _) hC, fun hn ↦ ?_⟩
  rcases List.mem_append.mp (hp.mem_iff.mpr hn) with h | h
  · exact (mul_le_mul (ha.2 h) hb.1 (abs_nonneg _) (mul_nonneg hC hδ)).trans_eq (by ring)
  · exact (mul_le_mul ha.1 (hb.2 h) (abs_nonneg _) hC).trans_eq (by ring)

/-- Products. -/
theorem IsTameAt.mul (hf : IsTameAt n ε δ C f z) (hg : IsTameAt n ε δ D g z) (hfs : ContDiff ℝ ∞ f)
    (hgs : ContDiff ℝ ∞ g) (hδ : 0 ≤ δ) :
    IsTameAt n ε δ (2 ^ n * (C * D)) (fun q ↦ f q * g q) z := by
  have hC := hf.nonneg
  have hD := hg.nonneg
  intro u hu
  have hsplit (q : List (Option BootLetter) × List (Option BootLetter)) (hq : q ∈ outerChartSplits u) := by
    have hl := (outerChartSplits_perm hq).1.length_eq
    rw [List.length_append] at hl
    exact term_le (ε := ε) (f := f) (g := g) (z := z) hδ hC (outerChartSplits_perm hq).1
      (hf q.1 (by omega)) (hg q.2 (by omega))
  have hfirst := term_le (ε := ε) (f := f) (g := g) (z := z) hδ hC
    (u := u) (a := []) (b := u) (by simp) (hf [] (Nat.zero_le _)) (hg u hu)
  have hlen : ((outerChartSplits u).length : ℝ) + 1 ≤ 2 ^ n := by
    have h₁ : ((outerChartSplits u).length : ℝ) + 1 = 2 ^ u.length := by
      rw [← Nat.cast_one, ← Nat.cast_add, outerChartSplits_length, Nat.cast_pow, Nat.cast_two]
    rw [h₁]
    exact pow_le_pow_right₀ one_le_two hu
  rw [outerChartWord_mul hfs hgs]
  constructor
  · have h₁ := abs_list_sum_le (outerChartSplits u) fun q hq ↦ (hsplit q hq).1
    refine (abs_add_le _ _).trans ((add_le_add hfirst.1 h₁).trans ?_)
    have h₂ := mul_le_mul_of_nonneg_right hlen (mul_nonneg hC hD)
    linarith only [h₂]
  · intro hn
    have h₁ := abs_list_sum_le (outerChartSplits u) fun q hq ↦ (hsplit q hq).2 hn
    refine (abs_add_le _ _).trans ((add_le_add (hfirst.2 hn) h₁).trans ?_)
    have h₂ := mul_le_mul_of_nonneg_right hlen (mul_nonneg (mul_nonneg hC hD) hδ)
    linarith only [h₂]

/-- The constant for the reciprocal. -/
@[expose] noncomputable def tameInverse (c C : ℝ) : ℕ → ℝ
  | 0 => c⁻¹
  | n + 1 => tameInverse c C n + c⁻¹ * (2 ^ (n + 1) * (C * tameInverse c C n))

theorem tameInverse_nonneg {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (n : ℕ) : 0 ≤ tameInverse c C n := by
  induction n with
  | zero => exact (inv_pos.mpr hc).le
  | succ n ih =>
    unfold tameInverse
    positivity

/-- Reciprocals. -/
theorem IsTameAt.inv {c : ℝ} (hc : 0 < c) (hf : IsTameAt n ε δ C f z) (hfs : ContDiff ℝ ∞ f)
    (h₀ : ∀ q, f q ≠ 0) (hz : c ≤ |f z|) (hδ : 0 ≤ δ) :
    IsTameAt n ε δ (tameInverse c C n) (fun q ↦ (f q)⁻¹) z := by
  have hgs : ContDiff ℝ ∞ fun q ↦ (f q)⁻¹ := hfs.inv h₀
  have hC := hf.nonneg
  have hzpos : 0 < |f z| := hc.trans_le hz
  have hinv : |(f z)⁻¹| ≤ c⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hc hz
  induction n with
  | zero =>
    intro u hu
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hu)
    exact ⟨hinv, fun h ↦ absurd h List.not_mem_nil⟩
  | succ n ih =>
    have hK := tameInverse_nonneg hc hC n
    have ih' := ih fun u hu ↦ hf u (hu.trans (Nat.le_succ n))
    intro u hu
    have hci := inv_pos.mpr hc
    rcases Nat.lt_or_ge u.length (n + 1) with hlt | hge
    · obtain ⟨h₁, h₂⟩ := ih' u (Nat.lt_succ_iff.mp hlt)
      have hle : tameInverse c C n ≤ tameInverse c C (n + 1) :=
        le_add_of_nonneg_right (by positivity)
      exact ⟨h₁.trans hle, fun hn ↦ (h₂ hn).trans (mul_le_mul_of_nonneg_right hle hδ)⟩
    · -- The product with the function is constant.
      have hu₀ : u ≠ [] := by
        rintro rfl
        simp at hge
      have hone : (fun q ↦ f q * (f q)⁻¹) = fun _ ↦ 1 := funext fun q ↦ mul_inv_cancel₀ (h₀ q)
      have h₁ := congrFun (outerChartWord_mul (δ := outerChartLetter ε) hfs hgs u) z
      rw [hone, outerChartWord_const 1 hu₀] at h₁
      dsimp only at h₁
      have hsplit (q : List (Option BootLetter) × List (Option BootLetter))
          (hq : q ∈ outerChartSplits u) := by
        obtain ⟨hp, hq₁⟩ := outerChartSplits_perm hq
        have hl := hp.length_eq
        rw [List.length_append] at hl
        have hpos := List.length_pos_iff.mpr hq₁
        exact term_le (ε := ε) (f := f) (g := fun q ↦ (f q)⁻¹) (z := z) hδ hC hp
          (hf q.1 (by omega)) (ih' q.2 (by omega))
      have hlen : ((outerChartSplits u).length : ℝ) ≤ 2 ^ (n + 1) := by
        have h₂ : ((outerChartSplits u).length : ℝ) + 1 = 2 ^ u.length := by
          rw [← Nat.cast_one, ← Nat.cast_add, outerChartSplits_length, Nat.cast_pow, Nat.cast_two]
        have h₃ : (2 : ℝ) ^ u.length ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two hu
        linarith only [h₂, h₃]
      set T := ((outerChartSplits u).map fun q ↦ outerChartWord (outerChartLetter ε) q.1 f z *
        outerChartWord (outerChartLetter ε) q.2 (fun q ↦ (f q)⁻¹) z).sum
      have h₂ : outerChartWord (outerChartLetter ε) u (fun q ↦ (f q)⁻¹) z = -((f z)⁻¹ * T) := by
        have h₃ : f z * outerChartWord (outerChartLetter ε) u (fun q ↦ (f q)⁻¹) z = -T := by
          linear_combination -h₁
        rw [← mul_neg, ← h₃, inv_mul_cancel_left₀ (h₀ z)]
      have hfin {B : ℝ} (hB : 0 ≤ B) (hs : |T| ≤ (outerChartSplits u).length * B) :
          |outerChartWord (outerChartLetter ε) u (fun q ↦ (f q)⁻¹) z| ≤ c⁻¹ * (2 ^ (n + 1) * B) := by
        rw [h₂, abs_neg, abs_mul]
        exact mul_le_mul hinv (hs.trans (mul_le_mul_of_nonneg_right hlen hB)) (abs_nonneg _) hci.le
      constructor
      · refine (hfin (mul_nonneg hC hK) (abs_list_sum_le (outerChartSplits u)
          fun q hq ↦ (hsplit q hq).1)).trans (le_add_of_nonneg_left hK)
      · intro hn
        refine (hfin (mul_nonneg (mul_nonneg hC hK) hδ) (abs_list_sum_le (outerChartSplits u)
          fun q hq ↦ (hsplit q hq).2 hn)).trans ?_
        have h₃ := mul_nonneg hK hδ
        change _ ≤ (tameInverse c C n + c⁻¹ * (2 ^ (n + 1) * (C * tameInverse c C n))) * δ
        linarith only [h₃]

/-- A function with bounded derivatives in `ε ∂ₛ`, `∂` is tame with `δ = ε`: words with at least
one radial letter gain one factor `ε`. -/
theorem isTameAt_of_scaled (hf : ContDiff ℝ ∞ f) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (h : ∀ u : List (Option BootLetter), u.length ≤ n →
      |outerChartWord (outerScaledLetter ε) u f z| ≤ C) : IsTameAt n ε ε C f z := by
  intro u hu
  rw [outerChartWord_letter_eq ε hf, abs_mul, abs_of_nonneg (pow_nonneg hε _)]
  refine ⟨(mul_le_mul (pow_le_one₀ hε hε₁) (h u hu) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul C), fun hn ↦ ?_⟩
  have h₁ : chartRadial (u : Multiset ChartMixed) ≠ 0 := by
    unfold chartRadial
    exact Multiset.count_ne_zero.mpr hn
  have h₂ : ε ^ chartRadial (u : Multiset ChartMixed) ≤ ε := by
    calc ε ^ chartRadial (u : Multiset ChartMixed) ≤ ε ^ 1 :=
          pow_le_pow_of_le_one hε hε₁ (Nat.one_le_iff_ne_zero.mpr h₁)
      _ = ε := pow_one ε
  exact (mul_le_mul h₂ (h u hu) (abs_nonneg _) hε).trans_eq (mul_comm _ _)

end NLW
