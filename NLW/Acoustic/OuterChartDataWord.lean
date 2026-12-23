module

public import NLW.Angular.InwardTraceMixed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Words of chart derivatives

Section 4.4, (4.29): the fields `(ε² ∂ₛ)^m ∂^l w₁` are words in the letters `ε² ∂ₛ` and the
coordinate derivatives at fixed `Θ` and `y`. A letter acts through a fixed direction, so the letters
commute, and the product rule is a sum over ordered splittings of a word.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

section Splits

variable {α : Type*}

/-- The splittings of a word in which the first part is not empty. -/
@[expose] def outerChartSplits : List α → List (List α × List α)
  | [] => []
  | a :: w => ([a], w) :: ((outerChartSplits w).map (fun p ↦ (a :: p.1, p.2)) ++
      (outerChartSplits w).map fun p ↦ (p.1, a :: p.2))

/-- The splittings of a word in which the first part is a single letter. -/
@[expose] def outerChartSingles : List α → List (α × List α)
  | [] => []
  | a :: w => (a, w) :: (outerChartSingles w).map fun p ↦ (p.1, a :: p.2)

/-- The splittings of a word in which the first part has at least two letters. -/
@[expose] def outerChartHighSplits : List α → List (List α × List α)
  | [] => []
  | a :: w => (outerChartSplits w).map (fun p ↦ (a :: p.1, p.2)) ++
      (outerChartHighSplits w).map fun p ↦ (p.1, a :: p.2)

/-- Both parts of a splitting together contain exactly the letters of the word. -/
theorem outerChartSplits_perm {w : List α} {p : List α × List α} (hp : p ∈ outerChartSplits w) :
    (p.1 ++ p.2).Perm w ∧ p.1 ≠ [] := by
  induction w generalizing p with
  | nil => simp [outerChartSplits] at hp
  | cons a w ih =>
    simp only [outerChartSplits, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨.refl _, by simp⟩
    · exact ⟨(ih hq).1.cons a, by simp⟩
    · exact ⟨List.perm_middle.trans ((ih hq).1.cons a), (ih hq).2⟩

/-- A single letter and its remaining word contain exactly the letters of the word. -/
theorem outerChartSingles_perm {w : List α} {p : α × List α} (hp : p ∈ outerChartSingles w) :
    (p.1 :: p.2).Perm w := by
  induction w generalizing p with
  | nil => simp [outerChartSingles] at hp
  | cons a w ih =>
    simp only [outerChartSingles, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact .refl _
    · exact (List.Perm.swap a q.1 q.2).trans ((ih hq).cons a)

/-- In a high splitting at least two letters act on the coefficient. -/
theorem outerChartHighSplits_perm {w : List α} {p : List α × List α} (hp : p ∈ outerChartHighSplits w) :
    (p.1 ++ p.2).Perm w ∧ 2 ≤ p.1.length := by
  induction w generalizing p with
  | nil => simp [outerChartHighSplits] at hp
  | cons a w ih =>
    simp only [outerChartHighSplits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · refine ⟨(outerChartSplits_perm hq).1.cons a, ?_⟩
      have := List.length_pos_iff.mpr (outerChartSplits_perm hq).2
      simp only [List.length_cons]
      omega
    · exact ⟨List.perm_middle.trans ((ih hq).1.cons a), (ih hq).2⟩

/-- The nonempty splittings consist of the single letters and the high ones. -/
theorem outerChartSplits_sum {M : Type*} [AddCommMonoid M] (w : List α) (g : List α → List α → M) :
    ((outerChartSplits w).map fun p ↦ g p.1 p.2).sum =
      ((outerChartSingles w).map fun p ↦ g [p.1] p.2).sum +
        ((outerChartHighSplits w).map fun p ↦ g p.1 p.2).sum := by
  induction w generalizing g with
  | nil => simp [outerChartSplits, outerChartSingles, outerChartHighSplits]
  | cons a w ih =>
    have h := ih fun u v ↦ g u (a :: v)
    simp only [outerChartSplits, outerChartSingles, outerChartHighSplits, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, List.map_map, Function.comp_def, h]
    abel

end Splits

section Word

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivatives with fixed directions commute. -/
theorem outerChartDirectional_swap (u v : E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    inwardTraceDirectional u (inwardTraceDirectional v f) =
      inwardTraceDirectional v (inwardTraceDirectional u f) :=
  inwardTraceWord_directional [u] v hf

variable {α : Type*} (δ : α → E)

/-- A word of chart derivatives, the letter `a` acting in the direction `δ a`. -/
@[expose] noncomputable def outerChartWord (w : List α) (f : E → ℝ) : E → ℝ :=
  inwardTraceWord (w.map δ) f

@[simp] theorem outerChartWord_nil (f : E → ℝ) : outerChartWord δ [] f = f := rfl

theorem outerChartWord_cons (a : α) (w : List α) (f : E → ℝ) :
    outerChartWord δ (a :: w) f = inwardTraceDirectional (δ a) (outerChartWord δ w f) := rfl

variable {δ} {f g : E → ℝ}

/-- A word of a smooth function is smooth. -/
theorem contDiff_outerChartWord (hf : ContDiff ℝ ∞ f) (w : List α) :
    ContDiff ℝ ∞ (outerChartWord δ w f) := contDiff_inwardTraceWord hf _

/-- A directional derivative passes through a word. -/
theorem outerChartWord_directional (hf : ContDiff ℝ ∞ f) (w : List α) (v : E) :
    outerChartWord δ w (inwardTraceDirectional v f) = inwardTraceDirectional v (outerChartWord δ w f) :=
  inwardTraceWord_directional _ v hf

/-- Words compose by concatenation. -/
theorem outerChartWord_append (u v : List α) (f : E → ℝ) :
    outerChartWord δ (u ++ v) f = outerChartWord δ u (outerChartWord δ v f) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, outerChartWord_cons, outerChartWord_cons, ih]

/-- The value of a word depends only on its letters, not on their order. -/
theorem outerChartWord_perm (hf : ContDiff ℝ ∞ f) {u v : List α} (h : u.Perm v) :
    outerChartWord δ u f = outerChartWord δ v f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [outerChartWord_cons, outerChartWord_cons, ih]
  | swap a b w =>
    simp only [outerChartWord_cons]
    exact outerChartDirectional_swap _ _ (contDiff_outerChartWord hf w)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A directional derivative is additive. -/
theorem outerChartDirectional_add' (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
    inwardTraceDirectional v (fun p ↦ f p + g p) =
      fun p ↦ inwardTraceDirectional v f p + inwardTraceDirectional v g p := by
  funext p
  have h := ((hf.differentiable (by simp) p).hasFDerivAt.add
    (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h

/-- The product rule for a directional derivative. -/
theorem outerChartDirectional_mul' (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) :
    inwardTraceDirectional v (fun p ↦ f p * g p) =
      fun p ↦ inwardTraceDirectional v f p * g p + f p * inwardTraceDirectional v g p := by
  funext p
  have h := ((hf.differentiable (by simp) p).hasFDerivAt.mul
    (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  have h' := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h
  refine h'.trans ?_
  change f p * fderiv ℝ g p v + g p * fderiv ℝ f p v = fderiv ℝ f p v * g p + f p * fderiv ℝ g p v
  ring

/-- A constant has no directional derivative. -/
theorem outerChartDirectional_const' (c : ℝ) (v : E) :
    inwardTraceDirectional v (fun _ : E ↦ c) = fun _ ↦ 0 := by
  funext p
  simp only [inwardTraceDirectional, fderiv_const_apply]
  rfl

/-- Words are additive. -/
theorem outerChartWord_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : List α) :
    outerChartWord δ w (fun p ↦ f p + g p) = fun p ↦ outerChartWord δ w f p + outerChartWord δ w g p := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [outerChartWord_cons, ih, outerChartDirectional_add' (contDiff_outerChartWord hf w)
      (contDiff_outerChartWord hg w)]
    rfl

/-- A nonempty word annihilates constants. -/
theorem outerChartWord_const (c : ℝ) {w : List α} (hw : w ≠ []) :
    outerChartWord δ w (fun _ : E ↦ c) = fun _ ↦ 0 := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    rw [outerChartWord_cons]
    rcases eq_or_ne w [] with rfl | h
    · exact outerChartDirectional_const' c _
    · rw [ih h]
      exact outerChartDirectional_const' 0 _

/-- Constant factors pass through a word. -/
theorem outerChartWord_const_mul (c : ℝ) (hf : ContDiff ℝ ∞ f) (w : List α) :
    outerChartWord δ w (fun p ↦ c * f p) = fun p ↦ c * outerChartWord δ w f p := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [outerChartWord_cons, ih, outerChartDirectional_mul' contDiff_const (contDiff_outerChartWord hf w),
      outerChartDirectional_const']
    funext p
    simp only [zero_mul, zero_add]
    rfl

/-- Finite sums pass through a word. -/
theorem outerChartWord_sum {κ : Type*} (s : Finset κ) {F : κ → E → ℝ}
    (hF : ∀ k, ContDiff ℝ ∞ (F k)) (w : List α) :
    outerChartWord δ w (fun p ↦ ∑ k ∈ s, F k p) = fun p ↦ ∑ k ∈ s, outerChartWord δ w (F k) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rcases eq_or_ne w [] with rfl | h
    · rfl
    · exact outerChartWord_const 0 h
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [outerChartWord_add (hF k) (ContDiff.sum fun i _ ↦ hF i), ih]

/-- Functions which agree on an open set have the same words there. -/
theorem outerChartWord_congr_of_isOpen {Ω : Set E} (hΩ : IsOpen Ω) (h : EqOn f g Ω) (w : List α) :
    EqOn (outerChartWord δ w f) (outerChartWord δ w g) Ω := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    intro p hp
    have he : outerChartWord δ w f =ᶠ[𝓝 p] outerChartWord δ w g :=
      Filter.eventually_of_mem (hΩ.mem_nhds hp) ih
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (δ a)) he.fderiv_eq

private theorem directional_list_sum (v : E) (l : List (List α × List α))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p ↦ (l.map fun q ↦ outerChartWord δ q.1 f p * outerChartWord δ q.2 g p).sum) ∧
    inwardTraceDirectional v
      (fun p ↦ (l.map fun q ↦ outerChartWord δ q.1 f p * outerChartWord δ q.2 g p).sum) =
      fun p ↦ (l.map fun q ↦ inwardTraceDirectional v (outerChartWord δ q.1 f) p *
        outerChartWord δ q.2 g p + outerChartWord δ q.1 f p *
          inwardTraceDirectional v (outerChartWord δ q.2 g) p).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨contDiff_const, outerChartDirectional_const' 0 v⟩
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hq := (contDiff_outerChartWord (δ := δ) hf q.1).mul (contDiff_outerChartWord (δ := δ) hg q.2)
    refine ⟨hq.add ih.1, ?_⟩
    rw [outerChartDirectional_add' hq ih.1, ih.2,
      outerChartDirectional_mul' (contDiff_outerChartWord hf q.1) (contDiff_outerChartWord hg q.2)]

/-- The product rule for a word, with the undifferentiated coefficient separated. -/
theorem outerChartWord_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : List α) :
    outerChartWord δ w (fun p ↦ f p * g p) = fun p ↦ f p * outerChartWord δ w g p +
      ((outerChartSplits w).map fun q ↦ outerChartWord δ q.1 f p * outerChartWord δ q.2 g p).sum := by
  induction w with
  | nil =>
    funext p
    simp [outerChartSplits]
  | cons a w ih =>
    have h := directional_list_sum (δ := δ) (δ a) (outerChartSplits w) hf hg
    rw [outerChartWord_cons, ih, outerChartDirectional_add' (hf.mul (contDiff_outerChartWord hg w)) h.1,
      h.2, outerChartDirectional_mul' hf (contDiff_outerChartWord hg w)]
    funext p
    simp only [outerChartSplits, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, List.sum_map_add, outerChartWord_cons, outerChartWord_nil]
    ring

end Word

end NLW
