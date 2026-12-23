module

public import NLW.Acoustic.OuterChartBootJet

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The leading terms of a differentiated product on the outgoing charts

Section 4.4, (4.29): when a product is differentiated, the terms without derivatives and with one
derivative on the coefficient are separated from those with at least two derivatives on it. The
first ones give the transport, `m A_s` and `Y_l`, the others are sources.
-/

public section

namespace NLW

open Multiset

section Split

variable {α : Type*} [DecidableEq α]

private theorem filter_card_zero_antidiagonal (s : Multiset α) :
    (antidiagonal s).filter (fun p ↦ card p.1 = 0) = {(0, s)} := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    rw [antidiagonal_cons, filter_add, filter_map, filter_map]
    have h₁ : (antidiagonal s).filter ((fun p ↦ card p.1 = 0) ∘ Prod.map id (cons c)) =
        {(0, s)} := by simpa only [Function.comp_def, Prod.map_fst, id_eq] using ih
    have h₂ : (antidiagonal s).filter ((fun p ↦ card p.1 = 0) ∘ Prod.map (cons c) id) = 0 :=
      filter_eq_nil.mpr fun p _ ↦ by simp
    rw [h₁, h₂]
    simp

private theorem filter_card_one_antidiagonal (s : Multiset α) :
    (antidiagonal s).filter (fun p ↦ card p.1 = 1) = s.map fun x ↦ ({x}, s.erase x) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    rw [antidiagonal_cons, filter_add, filter_map, filter_map]
    have h₁ : (antidiagonal s).filter ((fun p ↦ card p.1 = 1) ∘ Prod.map id (cons c)) =
        s.map fun x ↦ ({x}, s.erase x) := by
      simpa only [Function.comp_def, Prod.map_fst, id_eq] using ih
    have h₂ : (antidiagonal s).filter ((fun p ↦ card p.1 = 1) ∘ Prod.map (cons c) id) =
        {(0, s)} := by
      rw [← filter_card_zero_antidiagonal s]
      exact filter_congr fun p _ ↦ by simp
    rw [h₁, h₂, map_cons, erase_cons_head, Multiset.map_map, add_comm]
    have h₃ : (s.map fun x ↦ (({x} : Multiset α), (c ::ₘ s).erase x)) =
        s.map (Prod.map id (cons c) ∘ fun x ↦ ({x}, s.erase x)) :=
      map_congr rfl fun x hx ↦ by simp [erase_cons_tail_of_mem hx]
    rw [h₃]
    simp

/-- The splittings of a multiset, by the size of the first part. -/
theorem antidiagonal_eq_split (s : Multiset α) :
    antidiagonal s = (0, s) ::ₘ ((s.map fun x ↦ ({x}, s.erase x)) +
      (antidiagonal s).filter fun p ↦ 2 ≤ card p.1) := by
  have h₁ := filter_add_not (fun p : Multiset α × Multiset α ↦ card p.1 = 0) (antidiagonal s)
  have h₂ := filter_add_not (fun p : Multiset α × Multiset α ↦ card p.1 = 1)
    ((antidiagonal s).filter fun p ↦ ¬card p.1 = 0)
  have h₃ : ((antidiagonal s).filter fun p ↦ ¬card p.1 = 0).filter (fun p ↦ card p.1 = 1) =
      (antidiagonal s).filter fun p ↦ card p.1 = 1 := by
    rw [filter_filter]
    exact filter_congr fun p _ ↦ by omega
  have h₄ : ((antidiagonal s).filter fun p ↦ ¬card p.1 = 0).filter (fun p ↦ ¬card p.1 = 1) =
      (antidiagonal s).filter fun p ↦ 2 ≤ card p.1 := by
    rw [filter_filter]
    exact filter_congr fun p _ ↦ by omega
  rw [h₃, h₄, filter_card_one_antidiagonal] at h₂
  rw [filter_card_zero_antidiagonal, ← h₂] at h₁
  rw [← singleton_add]
  exact h₁.symm

end Split

/-- The number of scaled radial derivatives. -/
@[expose] def chartRadial (s : Multiset ChartMixed) : ℕ := count none s

/-- The number of spatial derivatives. -/
@[expose] def chartSpatial (s : Multiset ChartMixed) : ℕ := countP (fun c ↦ c ≠ none) s

theorem chartRadial_add (s t : Multiset ChartMixed) :
    chartRadial (s + t) = chartRadial s + chartRadial t := count_add _ _ _

theorem chartSpatial_add (s t : Multiset ChartMixed) :
    chartSpatial (s + t) = chartSpatial s + chartSpatial t := countP_add _ _ _

theorem chartRadial_add_spatial (s : Multiset ChartMixed) :
    chartRadial s + chartSpatial s = card s := by
  have h := card_eq_countP_add_countP (fun c : ChartMixed ↦ c = none) s
  rw [h]
  congr 1
  unfold chartRadial
  rw [count]
  exact countP_congr rfl fun c _ ↦ by simp [eq_comm]

@[simp] theorem chartRadial_none (s : Multiset ChartMixed) :
    chartRadial (none ::ₘ s) = chartRadial s + 1 := count_cons_self _ _

@[simp] theorem chartRadial_some (j : BootLetter) (s : Multiset ChartMixed) :
    chartRadial (some j ::ₘ s) = chartRadial s := count_cons_of_ne (by simp) _

@[simp] theorem chartSpatial_none (s : Multiset ChartMixed) :
    chartSpatial (none ::ₘ s) = chartSpatial s := countP_cons_of_neg _ (by simp)

@[simp] theorem chartSpatial_some (j : BootLetter) (s : Multiset ChartMixed) :
    chartSpatial (some j ::ₘ s) = chartSpatial s + 1 := countP_cons_of_pos _ (by simp)

/-- The word with `m` scaled radial letters and the spatial letters `σ`. -/
@[expose] def chartWord (m : ℕ) (σ : Multiset BootLetter) : Multiset ChartMixed :=
  replicate m none + σ.map some

@[simp] theorem chartRadial_word (m : ℕ) (σ : Multiset BootLetter) :
    chartRadial (chartWord m σ) = m := by
  unfold chartWord
  rw [chartRadial_add]
  have h : chartRadial (σ.map some) = 0 :=
    count_eq_zero.mpr (by simp)
  rw [h, chartRadial, count_replicate_self, add_zero]

@[simp] theorem chartSpatial_word (m : ℕ) (σ : Multiset BootLetter) :
    chartSpatial (chartWord m σ) = card σ := by
  have h := chartRadial_add_spatial (chartWord m σ)
  rw [chartRadial_word, chartWord, card_add, card_replicate, card_map] at h
  unfold chartWord
  omega

/-- Every multiset of letters is a word. -/
theorem exists_eq_chartWord (s : Multiset ChartMixed) :
    ∃ σ : Multiset BootLetter, s = chartWord (chartRadial s) σ ∧ card σ = chartSpatial s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp [chartWord, chartRadial], by simp [chartSpatial]⟩
  | cons c s ih =>
    obtain ⟨σ, hs, hσ⟩ := ih
    rcases c with _ | j
    · refine ⟨σ, ?_, by rw [chartSpatial_none, hσ]⟩
      rw [chartRadial_none, chartWord, replicate_succ, cons_add]
      exact congrArg _ hs
    · refine ⟨j ::ₘ σ, ?_, by rw [chartSpatial_some, card_cons, hσ]⟩
      rw [chartRadial_some, chartWord, map_cons, add_cons]
      exact congrArg _ hs

theorem cons_none_chartWord (m : ℕ) (σ : Multiset BootLetter) :
    none ::ₘ chartWord m σ = chartWord (m + 1) σ := by
  rw [chartWord, chartWord, replicate_succ, cons_add]

theorem cons_some_chartWord (m : ℕ) (j : BootLetter) (σ : Multiset BootLetter) :
    some j ::ₘ chartWord m σ = chartWord m (j ::ₘ σ) := by
  rw [chartWord, chartWord, map_cons, add_cons]

theorem erase_some_chartWord (m : ℕ) {i : BootLetter} {σ : Multiset BootLetter} (hi : i ∈ σ) :
    (chartWord m σ).erase (some i) = chartWord m (σ.erase i) := by
  obtain ⟨τ, rfl⟩ := exists_cons_of_mem hi
  rw [← cons_some_chartWord, erase_cons_head, erase_cons_head]

namespace ChartJet

/-- The terms of a differentiated product with at least two derivatives on
the first factor. -/
@[expose] noncomputable def tail (u v : ChartJet) : ChartJet := fun s t x ↦
  (((antidiagonal s).filter fun p ↦ 2 ≤ card p.1).map fun p ↦ u p.1 t x * v p.2 t x).sum

/-- The product rule with the first two groups of terms separated. The word
has `m` radial letters and the spatial letters `σ`. -/
theorem mul_word (u v : ChartJet) (m : ℕ) (σ : Multiset BootLetter) (t : ℝ) (x : BootPlane) :
    mul u v (chartWord m σ) t x = u 0 t x * v (chartWord m σ) t x +
      m * (u {none} t x * v (chartWord (m - 1) σ) t x) +
      (σ.map fun i ↦ u {some i} t x * v (chartWord m (σ.erase i)) t x).sum +
      tail u v (chartWord m σ) t x := by
  unfold mul tail
  conv_lhs => rw [antidiagonal_eq_split]
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  have h₁ : ((chartWord m σ).map ((fun p : Multiset ChartMixed × Multiset ChartMixed ↦
      u p.1 t x * v p.2 t x) ∘ fun c ↦ ({c}, (chartWord m σ).erase c))).sum =
      m * (u {none} t x * v (chartWord (m - 1) σ) t x) +
        (σ.map fun i ↦ u {some i} t x * v (chartWord m (σ.erase i)) t x).sum := by
    conv_lhs => enter [1, 2]; rw [chartWord]
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, map_replicate, sum_replicate,
      nsmul_eq_mul]
    congr 1
    · rcases m with _ | m
      · simp
      · simp only [Function.comp_apply]
        rw [← cons_none_chartWord, erase_cons_head, Nat.add_sub_cancel]
    · refine congrArg Multiset.sum (map_congr rfl fun i hi ↦ ?_)
      simp only [Function.comp_apply]
      rw [erase_some_chartWord m hi]
  rw [h₁]
  ring

end ChartJet

end NLW
