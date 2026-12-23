module

public import NLW.Radial.JoinedLinearOrderEnergy
public import NLW.Radial.JoinedLinearBridgeNorm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The norms of the joined problem as sums over words

Section 5.1. The norm `ℋ_m` of a pair of smooth functions and the norm `𝒳_m` of a smooth joined
field (`𝒴_n` and `𝒳_n` in the paper), in the measure of a center `i`, are written as sums of
weighted `L²` seminorms over the words of length at most `m`. On the outer interval the sum over the
words is the recursive norm `smallJet`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Words

variable {A I : Type*} [CommRing A] [Algebra ℝ A] [Fintype I]

omit [Fintype I] in
theorem derivationWord_append (D : I → Derivation ℝ A A) (a b : List I) (f : A) :
    derivationWord D (a ++ b) f = derivationWord D a (derivationWord D b f) := by
  induction a with
  | nil => rfl
  | cons j a ih => exact congrArg (D j) ih

/-- The sum over the words with the innermost letter first. -/
private theorem sum_words_succ (D : I → Derivation ℝ A A) (φ : A → ℝ) (k : ℕ) (f : A) :
    ∑ w : Fin (k + 1) → I, φ (derivationWord D (List.ofFn w) f) =
      ∑ i, ∑ w : Fin k → I, φ (derivationWord D (List.ofFn w) (D i f)) := by
  rw [← (Fin.snocEquiv fun _ : Fin (k + 1) => I).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  have h : List.ofFn (Fin.snoc w i : Fin (k + 1) → I) = List.ofFn w ++ [i] := by
    rw [List.ofFn_succ']
    simp
  change φ (derivationWord D (List.ofFn (Fin.snoc w i : Fin (k + 1) → I)) f) = _
  rw [h, derivationWord_append]
  rfl

/-- The recursive norm of the derivatives is the sum over the words. -/
theorem smallJet_eq_sum_words (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) (n : ℕ) (f : A) :
    smallJet p D n f = ∑ w : JoinedLinearWord I n, p (w.map D f) := by
  have h (n : ℕ) (f : A) : smallJet p D n f =
      ∑ k ∈ range (n + 1), ∑ w : Fin k → I, p (derivationWord D (List.ofFn w) f) := by
    induction n generalizing f with
    | zero => simp [smallJet]
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [sum_words_succ D (fun u => p u)]
      rw [Finset.sum_comm]
      simp only [← ih]
      simp [smallJet, add_comm]
  rw [h, Fintype.sum_sigma, Finset.sum_range]
  rfl

/-- One word is at most the recursive norm. -/
theorem word_le_smallJet (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) {n : ℕ} (b : List I)
    (hb : b.length ≤ n) (f : A) : p (derivationWord D b f) ≤ smallJet p D n f := by
  rw [smallJet_eq_sum_words]
  have h := Finset.single_le_sum (f := fun w : JoinedLinearWord I n => p (w.map D f))
    (fun _ _ => apply_nonneg _ _) (Finset.mem_univ ⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩)
  change p (derivationWord D (List.ofFn b.get) f) ≤ _ at h
  rwa [List.ofFn_get] at h

end Words

namespace JoinedParams

variable (q : JoinedParams)

/-- The norm `ℋ_m` of a pair of smooth functions as a sum over the words. -/
theorem sourceNorm_eq (m : ℕ) (i₀ i : Option UnitSphere) (h : Ball × Smooth) :
    q.sourceNorm i (q.sourceJet m i₀ h) =
      ∑ w : JoinedLinearWord Letters m, q.orderBall i (w.map joinedLinearBallLetter h.1) +
        smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) m h.2 := by
  rw [smallJet_eq_sum_words, ← q.outerLetter_eq]
  exact q.slotNorm_joinedLinearJet i₀ i _ _ h

/-- The norm `𝒳_m` of a smooth joined field as a sum over the words of the components. -/
theorem fieldNorm_eq (m : ℕ) (i₀ i : Option UnitSphere) (z : q.fieldSpace) :
    q.fieldNorm i (q.fieldJet m i₀ z) =
      ∑ a : JoinedLinearBallIndex m, q.orderBall i (a.1.map joinedLinearBallLetter
          (q.ballComponent a.2 (z : Ball × Smooth).1)) +
        ∑ k, smallJet (q.orderOuter i) (joinedLinearOrderLetter q.S) m
          (q.outerComponent k (z : Ball × Smooth).2) := by
  have h := q.slotNorm_joinedLinearJet i₀ i
    (fun a : JoinedLinearBallIndex m => a.1.map joinedLinearBallLetter ∘ₗ q.ballComponent a.2)
    (fun b : JoinedLinearOuterIndex m => b.1.map q.outerLetter ∘ₗ q.outerComponent b.2)
    (z : Ball × Smooth)
  refine h.trans (congrArg₂ (· + ·) rfl ?_)
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smallJet_eq_sum_words, ← q.outerLetter_eq]
  rfl

theorem sourceNorm_nonneg (m : ℕ) (i₀ i : Option UnitSphere) (h : Ball × Smooth) :
    0 ≤ q.sourceNorm i (q.sourceJet m i₀ h) := by
  rw [sourceNorm_eq]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) (smallJet_nonneg _ _ _ _)

end JoinedParams

end NLW
