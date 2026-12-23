module

public import NLW.Acoustic.OuterChartDataSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families with bounded scaled derivatives

Section 4.4, after (4.20): the class of families with bounded derivatives in `∂` and `ε ∂_s`, used
there for the known coefficients. The families here are indexed by all parameters, including `ε` and
`R₀`, so that a single constant serves all of them. Sums, products, reciprocals of functions bounded
away from zero and derivatives (with the loss of one order) stay in the class.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- The letters `ε ∂_s` and the four coordinate derivatives of the chart. -/
@[expose] noncomputable def outerScaledLetter (ε : ℝ) : Option BootLetter → OuterChartPoint
  | none => (ε, 0)
  | some j => (0, outerChartDirection j)

/-- A family of smooth functions whose derivatives in `ε ∂_s` and `∂` through
order `n` have a common bound on the regions `Ω i`. -/
@[expose] def OuterBounded {P : Type*} (n : ℕ) (ε : P → ℝ) (Ω : P → Set OuterChartPoint)
    (f : P → OuterChartPoint → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∃ C, ∀ w : List (Option BootLetter), w.length ≤ n →
    ∀ i, ∀ z ∈ Ω i, |outerChartWord (outerScaledLetter (ε i)) w (f i) z| ≤ C

/-- The number of ways to put at least one letter of a word on a factor. -/
theorem outerChartSplits_length {α : Type*} (w : List α) :
    (outerChartSplits w).length + 1 = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [outerChartSplits, List.length_cons, List.length_append, List.length_map, pow_succ]
    omega

/-- A sum over a list is bounded by its length times a bound for the terms. -/
theorem abs_list_sum_le {κ : Type*} (L : List κ) {g : κ → ℝ} {C : ℝ}
    (h : ∀ k ∈ L, |g k| ≤ C) : |(L.map g).sum| ≤ L.length * C := by
  induction L with
  | nil => simp
  | cons k L ih =>
    have h₁ := h k List.mem_cons_self
    have h₂ := ih fun q hq ↦ h q (List.mem_cons_of_mem k hq)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ |g k| + |(L.map g).sum| := abs_add_le _ _
      _ ≤ _ := by linarith only [h₁, h₂]

namespace OuterBounded

variable {P : Type*} {n : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint}
  {f g : P → OuterChartPoint → ℝ}

theorem nonneg_bound (hf : OuterBounded n ε Ω f) : ∃ C, 0 ≤ C ∧
    ∀ w : List (Option BootLetter), w.length ≤ n → ∀ i, ∀ z ∈ Ω i,
      |outerChartWord (outerScaledLetter (ε i)) w (f i) z| ≤ C := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨max C 0, le_max_right _ _, fun w hw i z hz ↦ (hC w hw i z hz).trans (le_max_left _ _)⟩

theorem mono {k : ℕ} (hf : OuterBounded n ε Ω f) (h : k ≤ n) : OuterBounded k ε Ω f := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1, C, fun w hw ↦ hC w (hw.trans h)⟩

theorem mono_set {Ω' : P → Set OuterChartPoint} (hf : OuterBounded n ε Ω f)
    (h : ∀ i, Ω' i ⊆ Ω i) : OuterBounded n ε Ω' f := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1, C, fun w hw i z hz ↦ hC w hw i z (h i hz)⟩

/-- The undifferentiated functions are bounded. -/
theorem bound (hf : OuterBounded n ε Ω f) : ∃ C, 0 ≤ C ∧ ∀ i, ∀ z ∈ Ω i, |f i z| ≤ C := by
  obtain ⟨C, h₀, hC⟩ := hf.nonneg_bound
  exact ⟨C, h₀, fun i z hz ↦ hC [] (Nat.zero_le n) i z hz⟩

theorem const {c : P → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) :
    OuterBounded n ε Ω fun i _ ↦ c i := by
  refine ⟨fun _ ↦ contDiff_const, max C 0, fun w _ i z _ ↦ ?_⟩
  rcases eq_or_ne w [] with rfl | h
  · exact (hc i).trans (le_max_left _ _)
  · rw [outerChartWord_const _ h, abs_zero]
    exact le_max_right _ _

theorem add (hf : OuterBounded n ε Ω f) (hg : OuterBounded n ε Ω g) :
    OuterBounded n ε Ω fun i z ↦ f i z + g i z := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨fun i ↦ (hf.1 i).add (hg.1 i), C + D, fun w hw i z hz ↦ ?_⟩
  rw [outerChartWord_add (hf.1 i) (hg.1 i)]
  exact (abs_add_le _ _).trans (add_le_add (hC w hw i z hz) (hD w hw i z hz))

theorem mul (hf : OuterBounded n ε Ω f) (hg : OuterBounded n ε Ω g) :
    OuterBounded n ε Ω fun i z ↦ f i z * g i z := by
  obtain ⟨C, hC₀, hC⟩ := hf.nonneg_bound
  obtain ⟨D, hD₀, hD⟩ := hg.nonneg_bound
  refine ⟨fun i ↦ (hf.1 i).mul (hg.1 i), 2 ^ n * (C * D), fun w hw i z hz ↦ ?_⟩
  rw [outerChartWord_mul (hf.1 i) (hg.1 i)]
  have h₁ : |f i z * outerChartWord (outerScaledLetter (ε i)) w (g i) z| ≤ C * D := by
    rw [abs_mul]
    exact mul_le_mul (hC [] (Nat.zero_le n) i z hz) (hD w hw i z hz) (abs_nonneg _) hC₀
  have h₂ := abs_list_sum_le (outerChartSplits w) (C := C * D)
    (g := fun q ↦ outerChartWord (outerScaledLetter (ε i)) q.1 (f i) z *
      outerChartWord (outerScaledLetter (ε i)) q.2 (g i) z) fun q hq ↦ by
    have hl := (outerChartSplits_perm hq).1.length_eq
    rw [List.length_append] at hl
    rw [abs_mul]
    exact mul_le_mul (hC _ (by omega) i z hz) (hD _ (by omega) i z hz) (abs_nonneg _) hC₀
  have h₃ : ((outerChartSplits w).length : ℝ) + 1 ≤ 2 ^ n := by
    rw [← Nat.cast_one, ← Nat.cast_add, outerChartSplits_length, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_right₀ one_le_two hw
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hC₀ hD₀)
  refine (abs_add_le _ _).trans ?_
  linarith only [h₁, h₂, h₄]

/-- Factors depending only on the parameters. -/
theorem const_mul (hf : OuterBounded n ε Ω f) {c : P → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) :
    OuterBounded n ε Ω fun i z ↦ c i * f i z := (const hc).mul hf

theorem neg (hf : OuterBounded n ε Ω f) : OuterBounded n ε Ω fun i z ↦ -f i z := by
  have h := hf.const_mul (c := fun _ ↦ -1) (C := 1) fun _ ↦ by rw [abs_neg, abs_one]
  simpa only [neg_one_mul] using h

theorem sub (hf : OuterBounded n ε Ω f) (hg : OuterBounded n ε Ω g) :
    OuterBounded n ε Ω fun i z ↦ f i z - g i z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {κ : Type*} (s : Finset κ) {F : κ → P → OuterChartPoint → ℝ}
    (hF : ∀ k, OuterBounded n ε Ω (F k)) :
    OuterBounded n ε Ω fun i z ↦ ∑ k ∈ s, F k i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const (c := fun _ ↦ 0) (C := 0) fun _ ↦ abs_zero.le
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k).add ih

private theorem letter (hf : OuterBounded (n + 1) ε Ω f) (c : Option BootLetter) :
    OuterBounded n ε Ω fun i ↦ inwardTraceDirectional (outerScaledLetter (ε i) c) (f i) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨fun i ↦ contDiff_inwardTraceDirectional (hf.1 i) _, C, fun w hw i z hz ↦ ?_⟩
  rw [outerChartWord_directional (hf.1 i)]
  exact hC (c :: w) (by simpa using hw) i z hz

/-- A coordinate derivative costs one order. -/
theorem space (hf : OuterBounded (n + 1) ε Ω f) (j : BootLetter) :
    OuterBounded n ε Ω fun i ↦ outerChartSpace j (f i) := hf.letter (some j)

/-- The scaled evolution derivative `ε ∂_s` costs one order. -/
theorem time (hf : OuterBounded (n + 1) ε Ω f) :
    OuterBounded n ε Ω fun i z ↦ ε i * outerChartTime (f i) z := by
  have h := hf.letter none
  have e : (fun i z ↦ ε i * outerChartTime (f i) z) =
      fun i ↦ inwardTraceDirectional (outerScaledLetter (ε i) none) (f i) := by
    funext i z
    have h : outerScaledLetter (ε i) none = ε i • ((1 : ℝ), (0 : InwardTraceParameters)) := by
      simp [outerScaledLetter]
    rw [h]
    exact ((fderiv ℝ (f i) z).map_smul _ _).symm
  rw [e]
  exact h

/-- Reciprocals of functions which are bounded below stay in the class. -/
theorem inv (hf : OuterBounded n ε Ω f) (h₀ : ∀ i z, f i z ≠ 0) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ i, ∀ z ∈ Ω i, c ≤ |f i z|) : OuterBounded n ε Ω fun i z ↦ (f i z)⁻¹ := by
  obtain ⟨C, hC₀, hC⟩ := hf.nonneg_bound
  have hs (i : P) : ContDiff ℝ ∞ fun z ↦ (f i z)⁻¹ := (hf.1 i).inv (h₀ i)
  refine ⟨hs, ?_⟩
  suffices h : ∀ k ≤ n, ∃ D, 0 ≤ D ∧ ∀ w : List (Option BootLetter), w.length ≤ k →
      ∀ i, ∀ z ∈ Ω i, |outerChartWord (outerScaledLetter (ε i)) w (fun z ↦ (f i z)⁻¹) z| ≤ D by
    obtain ⟨D, _, hD⟩ := h n le_rfl
    exact ⟨D, hD⟩
  have hzero (i : P) (z) (hz : z ∈ Ω i) : |(f i z)⁻¹| ≤ c⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hc (hfc i z hz)
  intro k
  induction k with
  | zero =>
    refine fun _ ↦ ⟨c⁻¹, (inv_pos.mpr hc).le, fun w hw i z hz ↦ ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)]
    exact hzero i z hz
  | succ k ih =>
    intro hk
    obtain ⟨D, hD₀, hD⟩ := ih (by omega)
    have hbig : 0 ≤ c⁻¹ * (2 ^ (k + 1) * (C * D)) := by positivity
    refine ⟨D + c⁻¹ * (2 ^ (k + 1) * (C * D)), add_nonneg hD₀ hbig, fun w hw i z hz ↦ ?_⟩
    rcases Nat.lt_or_ge w.length (k + 1) with hlt | hge
    · exact (hD w (by omega) i z hz).trans (le_add_of_nonneg_right hbig)
    have hne : w ≠ [] := by
      rintro rfl
      simp at hge
    have hp := congrFun (outerChartWord_mul (δ := outerScaledLetter (ε i)) (hf.1 i) (hs i) w) z
    have hone : (fun p ↦ f i p * (f i p)⁻¹) = fun _ ↦ (1 : ℝ) :=
      funext fun p ↦ mul_inv_cancel₀ (h₀ i p)
    rw [hone, outerChartWord_const 1 hne] at hp
    have h₂ := abs_list_sum_le (outerChartSplits w) (C := C * D)
      (g := fun q ↦ outerChartWord (outerScaledLetter (ε i)) q.1 (f i) z *
        outerChartWord (outerScaledLetter (ε i)) q.2 (fun z ↦ (f i z)⁻¹) z) fun q hq ↦ by
      have hl := (outerChartSplits_perm hq).1.length_eq
      have hl' := List.length_pos_iff.mpr (outerChartSplits_perm hq).2
      rw [List.length_append] at hl
      rw [abs_mul]
      exact mul_le_mul (hC _ (by omega) i z hz) (hD _ (by omega) i z hz) (abs_nonneg _) hC₀
    have h₃ : ((outerChartSplits w).length : ℝ) ≤ 2 ^ (k + 1) := by
      have h := outerChartSplits_length w
      have h' : (outerChartSplits w).length ≤ 2 ^ (k + 1) :=
        (Nat.le_of_lt (Nat.lt_of_succ_le h.le)).trans (Nat.pow_le_pow_right two_pos hw)
      exact_mod_cast h'
    have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ (mul_nonneg hC₀ hD₀))
    set y := outerChartWord (outerScaledLetter (ε i)) w (fun z ↦ (f i z)⁻¹) z
    have h₅ : |f i z| * |y| ≤ 2 ^ (k + 1) * (C * D) := by
      rw [← abs_mul, show f i z * y = -_ from eq_neg_of_add_eq_zero_left hp.symm, abs_neg]
      exact h₄
    have h₆ : c * |y| ≤ 2 ^ (k + 1) * (C * D) :=
      (mul_le_mul_of_nonneg_right (hfc i z hz) (abs_nonneg _)).trans h₅
    calc
      |y| = c⁻¹ * (c * |y|) := (inv_mul_cancel_left₀ hc.ne' _).symm
      _ ≤ c⁻¹ * (2 ^ (k + 1) * (C * D)) := mul_le_mul_of_nonneg_left h₆ (inv_pos.mpr hc).le
      _ ≤ _ := le_add_of_nonneg_left hD₀

end OuterBounded

end NLW
