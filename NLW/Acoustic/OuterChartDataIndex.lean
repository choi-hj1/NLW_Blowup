module

public import NLW.Acoustic.OuterChartDataLift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The words indexing the differentiated outgoing fields

Section 4.4, (4.29): the field `(ε² ∂ₛ)^m ∂^l w₁` has components indexed by the words of length `l`
in the four coordinate letters. The product rule separates one radial derivative of a coefficient
(the source of `m A_s`) and one spatial derivative (the source of `Y_l`) from the terms with at
least two letters on the coefficient.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

section Singles

variable {α M : Type*} [AddCommMonoid M]

/-- The single-letter splittings enumerate the positions of the word. -/
theorem outerChartSingles_sum (w : List α) (g : α → List α → M) :
    ((outerChartSingles w).map fun p ↦ g p.1 p.2).sum =
      ∑ k : Fin w.length, g w[k] (w.eraseIdx k) := by
  induction w generalizing g with
  | nil => simp [outerChartSingles]
  | cons a w ih =>
    simp only [outerChartSingles, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rw [ih fun b r ↦ g b (a :: r)]
    exact (Fin.sum_univ_succ (n := w.length)
      (fun k : Fin (w.length + 1) ↦ g (a :: w)[k] ((a :: w).eraseIdx k))).symm

private theorem singles_append (u v : List α) (g : α → List α → M) :
    ((outerChartSingles (u ++ v)).map fun p ↦ g p.1 p.2).sum =
      ((outerChartSingles u).map fun p ↦ g p.1 (p.2 ++ v)).sum +
        ((outerChartSingles v).map fun p ↦ g p.1 (u ++ p.2)).sum := by
  induction u generalizing g with
  | nil => simp [outerChartSingles]
  | cons a u ih =>
    have h := ih fun b r ↦ g b (a :: r)
    simp only [List.cons_append, outerChartSingles, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, h]
    abel

private theorem singles_replicate (m : ℕ) (a : α) (g : α → List α → ℝ) :
    ((outerChartSingles (List.replicate m a)).map fun p ↦ g p.1 p.2).sum =
      m * g a (List.replicate (m - 1) a) := by
  induction m generalizing g with
  | zero => simp [outerChartSingles]
  | succ m ih =>
    have h := ih fun b r ↦ g b (a :: r)
    simp only [List.replicate_succ, outerChartSingles, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, h, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, ← List.replicate_succ]
      push_cast
      ring

private theorem singles_map {β : Type*} (e : α → β) (w : List α) (g : β → List β → M) :
    ((outerChartSingles (w.map e)).map fun p ↦ g p.1 p.2).sum =
      ((outerChartSingles w).map fun p ↦ g (e p.1) (p.2.map e)).sum := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    have h := ih fun b r ↦ g b (e a :: r)
    simp only [List.map_cons, outerChartSingles, List.sum_cons, List.map_map, Function.comp_def, h]

end Singles

section Index

variable {L : Type*} {l : ℕ}

/-- The word `(ε² ∂ₛ)^m ∂_I`. -/
@[expose] def outerChartIndex (m : ℕ) (I : Fin l → L) : List (Option L) :=
  List.replicate m none ++ (List.ofFn I).map some

/-- The word `(ε² ∂ₛ)^m ∂_I` with the spatial letter at position `k` removed. -/
@[expose] def outerChartIndexErase (m : ℕ) (I : Fin l → L) (k : Fin l) : List (Option L) :=
  List.replicate m none ++ ((List.ofFn I).eraseIdx k).map some

theorem length_outerChartIndex (m : ℕ) (I : Fin l → L) : (outerChartIndex m I).length = m + l := by
  simp [outerChartIndex]

/-- The single-letter splittings of `(ε² ∂ₛ)^m ∂_I`: one of the `m` radial letters, or the spatial
letter at one of the positions. -/
theorem outerChartSingles_index (m : ℕ) (I : Fin l → L) (g : Option L → List (Option L) → ℝ) :
    ((outerChartSingles (outerChartIndex m I)).map fun p ↦ g p.1 p.2).sum =
      m * g none (outerChartIndex (m - 1) I) + ∑ k, g (some (I k)) (outerChartIndexErase m I k) := by
  have h₁ := singles_replicate m (none : Option L)
    (fun a r ↦ g a (r ++ (List.ofFn I).map some))
  have h₂ := singles_map (some : L → Option L) (List.ofFn I)
    (fun a r ↦ g a (List.replicate m none ++ r))
  have h₃ := outerChartSingles_sum (List.ofFn I)
    (fun a r ↦ g (some a) (List.replicate m none ++ r.map some))
  rw [outerChartIndex, singles_append, h₁, h₂, h₃]
  refine congrArg₂ (· + ·) rfl ?_
  exact Fintype.sum_equiv (finCongr (List.length_ofFn (f := I))) _ _ fun k ↦ by
    simp only [outerChartIndexErase, Fin.getElem_fin, List.getElem_ofFn, finCongr_apply, Fin.val_cast]
    rfl

/-- Replacing the letter at one position gives, up to order, the word in which
that letter was removed and the new one was added. -/
theorem outerChartIndex_update_perm [DecidableEq L] (m : ℕ) (I : Fin l → L) (k : Fin l) (j : L) :
    (outerChartIndex m (Function.update I k j)).Perm (some j :: outerChartIndexErase m I k) := by
  have h : List.ofFn (Function.update I k j) = (List.ofFn I).set k j := by
    apply List.ext_getElem (by simp)
    intro n h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply, Fin.ext_iff]
    simp only [eq_comm]
  have hp : ((List.ofFn I).set k j).Perm (j :: (List.ofFn I).eraseIdx k) :=
    List.set_perm_cons_eraseIdx (by simp) j
  unfold outerChartIndex outerChartIndexErase
  rw [h]
  exact ((hp.map some).append_left _).trans (by simp)

/-- Every word is, up to order, one of the indexing words. -/
theorem exists_outerChartIndex_perm (w : List (Option L)) :
    ∃ (m k : ℕ) (I : Fin k → L), m + k = w.length ∧ w.Perm (outerChartIndex m I) := by
  induction w with
  | nil => exact ⟨0, 0, Fin.elim0, rfl, by simp [outerChartIndex]⟩
  | cons a w ih =>
    obtain ⟨m, k, I, hm, hw⟩ := ih
    cases a with
    | none =>
      refine ⟨m + 1, k, I, by simp only [List.length_cons]; omega, ?_⟩
      simpa only [outerChartIndex, List.replicate_succ, List.cons_append] using hw.cons none
    | some j =>
      refine ⟨m, k + 1, Fin.cons j I, by simp only [List.length_cons]; omega, ?_⟩
      refine (hw.cons (some j)).trans ?_
      simp only [outerChartIndex, List.ofFn_cons, List.map_cons]
      exact List.perm_middle.symm

end Index

section Product

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {δ : Option L → E}
variable {a b : E → ℝ} {l : ℕ}

/-- The terms of the product rule with at least one letter on the coefficient. -/
@[expose] noncomputable def outerChartSplitSum {α : Type*} (δ : α → E) (w : List α) (a b : E → ℝ)
    (z : E) : ℝ :=
  ((outerChartSplits w).map fun q ↦ outerChartWord δ q.1 a z * outerChartWord δ q.2 b z).sum

/-- The terms of the product rule with at least two letters on the coefficient. -/
@[expose] noncomputable def outerChartHighSum {α : Type*} (δ : α → E) (w : List α) (a b : E → ℝ)
    (z : E) : ℝ :=
  ((outerChartHighSplits w).map fun q ↦ outerChartWord δ q.1 a z * outerChartWord δ q.2 b z).sum

/-- The product rule in the form used in (4.29): one radial derivative on the coefficient, one
spatial derivative on it, and the remaining terms. -/
theorem outerChartSplitSum_index (m : ℕ) (I : Fin l → L) (z : E) :
    outerChartSplitSum δ (outerChartIndex m I) a b z =
      m * (inwardTraceDirectional (δ none) a z * outerChartWord δ (outerChartIndex (m - 1) I) b z) +
        (∑ k, inwardTraceDirectional (δ (some (I k))) a z *
          outerChartWord δ (outerChartIndexErase m I k) b z) +
        outerChartHighSum δ (outerChartIndex m I) a b z := by
  unfold outerChartSplitSum outerChartHighSum
  rw [outerChartSplits_sum _ fun u v ↦ outerChartWord δ u a z * outerChartWord δ v b z,
    outerChartSingles_index m I fun u v ↦ outerChartWord δ [u] a z * outerChartWord δ v b z]
  rfl

/-- The coefficient of a splitting sum may be changed by a constant. -/
theorem outerChartSplitSum_const_add {α : Type*} {δ : α → E} (ha : ContDiff ℝ ∞ a) (c : ℝ)
    (w : List α) (z : E) :
    outerChartSplitSum δ w (fun p ↦ c + a p) b z = outerChartSplitSum δ w a b z := by
  unfold outerChartSplitSum
  congr 1
  refine List.map_congr_left fun q hq ↦ ?_
  rw [outerChartWord_add contDiff_const ha, outerChartWord_const c (outerChartSplits_perm hq).2]
  simp only [zero_add]

end Product

end NLW
