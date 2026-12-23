module

public import NLW.Acoustic.SeedTrialOpFamily
import NLW.Radial.JoinedLinearDefsScale
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sums of families of small operators

Section 6.1. The conditions on a family of small operators which depends on a smooth field are
stable under sums, and they hold for a family which does not depend on the field.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace SeedTrialOpCoeffLe

variable {q : JoinedParams} {k : ℕ} {E D : JoinedSmallOperator} {Λ Λ' : ℝ} {φ : Outer → ℝ} {ψ : Cell → ℝ}

theorem add (h : SeedTrialOpCoeffLe q k E Λ φ ψ) (h' : SeedTrialOpCoeffLe q k D Λ' φ ψ) :
    SeedTrialOpCoeffLe q k (E + D) (Λ + Λ') φ ψ := by
  refine ⟨fun w hw₀ hw₁ hw => ?_, fun y hy => ?_⟩
  · obtain ⟨a, b, c⟩ := h.outer w hw₀ hw₁ hw
    obtain ⟨a', b', c'⟩ := h'.outer w hw₀ hw₁ hw
    have hs {e e' : Smooth} (he : q.orderJet w k e ≤ Λ * φ w) (he' : q.orderJet w k e' ≤ Λ' * φ w) :
        q.orderJet w k (e + e') ≤ (Λ + Λ') * φ w := by
      rw [add_mul]
      exact (smallJet_add_le _ _ _ _ _).trans (add_le_add he he')
    exact ⟨fun i l => hs (a i l) (a' i l), fun i => hs (b i) (b' i), hs c c'⟩
  · obtain ⟨a, b, c⟩ := h.ball y hy
    obtain ⟨a', b', c'⟩ := h'.ball y hy
    have hs {e e' : Ball} (he : smallJet (joinedLinearPoint y) joinedLinearBallLetter k e ≤ Λ * ψ y)
        (he' : smallJet (joinedLinearPoint y) joinedLinearBallLetter k e' ≤ Λ' * ψ y) :
        smallJet (joinedLinearPoint y) joinedLinearBallLetter k (e + e') ≤ (Λ + Λ') * ψ y := by
      rw [add_mul]
      exact (smallJet_add_le _ _ _ _ _).trans (add_le_add he he')
    exact ⟨fun i l => hs (a i l) (a' i l), fun i => hs (b i) (b' i), hs c c'⟩

theorem mono (h : SeedTrialOpCoeffLe q k E Λ φ ψ) (hΛ : Λ ≤ Λ') (hφ : ∀ w, 0 ≤ φ w) (hψ : ∀ y, 0 ≤ ψ y) :
    SeedTrialOpCoeffLe q k E Λ' φ ψ := by
  refine ⟨fun w hw₀ hw₁ hw => ?_, fun y hy => ?_⟩
  · obtain ⟨a, b, c⟩ := h.outer w hw₀ hw₁ hw
    have hs := mul_le_mul_of_nonneg_right hΛ (hφ w)
    exact ⟨fun i l => (a i l).trans hs, fun i => (b i).trans hs, c.trans hs⟩
  · obtain ⟨a, b, c⟩ := h.ball y hy
    have hs := mul_le_mul_of_nonneg_right hΛ (hψ y)
    exact ⟨fun i l => (a i l).trans hs, fun i => (b i).trans hs, c.trans hs⟩

/-- A lower order. -/
theorem _root_.NLW.SeedTrialOpCoeffSup.order_le {k' : ℕ} (h : SeedTrialOpCoeffSup q k E Λ) (hk : k' ≤ k) :
    SeedTrialOpCoeffSup q k' E Λ := by
  refine ⟨fun w hw₀ hw₁ hw => ?_, fun y hy => ?_⟩
  · obtain ⟨a, b, c⟩ := h.outer w hw₀ hw₁ hw
    exact ⟨fun i l => (smallJet_mono _ _ hk _).trans (a i l), fun i => (smallJet_mono _ _ hk _).trans (b i),
      (smallJet_mono _ _ hk _).trans c⟩
  · obtain ⟨a, b, c⟩ := h.ball y hy
    exact ⟨fun i l => (smallJet_mono _ _ hk _).trans (a i l), fun i => (smallJet_mono _ _ hk _).trans (b i),
      (smallJet_mono _ _ hk _).trans c⟩

/-- The difference of an operator with itself has zero coefficients. -/
theorem sub_self (E : JoinedSmallOperator) (hΛ : 0 ≤ Λ) (hφ : ∀ w, 0 ≤ φ w) (hψ : ∀ y, 0 ≤ ψ y) :
    SeedTrialOpCoeffLe q k (E + (-1 : ℝ) • E) Λ φ ψ := by
  refine ⟨fun w _ _ _ => ?_, fun y _ => ?_⟩
  · have hs (e : Smooth) : q.orderJet w k (e + (-1 : ℝ) • e) ≤ Λ * φ w := by
      rw [neg_one_smul, add_neg_cancel]
      exact (smallJet_zero _ _ _).trans_le (mul_nonneg hΛ (hφ w))
    exact ⟨fun i l => hs _, fun i => hs _, hs _⟩
  · have hs (e : Ball) : smallJet (joinedLinearPoint y) joinedLinearBallLetter k (e + (-1 : ℝ) • e) ≤ Λ * ψ y := by
      rw [neg_one_smul, add_neg_cancel]
      exact (smallJet_zero _ _ _).trans_le (mul_nonneg hΛ (hψ y))
    exact ⟨fun i l => hs _, fun i => hs _, hs _⟩

end SeedTrialOpCoeffLe

/-- The difference of two sums of operators. -/
private theorem add_sub_add (E E' D D' : JoinedSmallOperator) :
    (E + E') + (-1 : ℝ) • (D + D') = (E + (-1 : ℝ) • D) + (E' + (-1 : ℝ) • D') := by
  have h {V : Type} [AddCommGroup V] [Module ℝ V] (a b c d : V) :
      (a + b) + (-1 : ℝ) • (c + d) = (a + (-1 : ℝ) • c) + (b + (-1 : ℝ) • d) := by
    rw [smul_add]
    abel
  change JoinedSmallOperator.mk _ _ _ _ _ _ = JoinedSmallOperator.mk _ _ _ _ _ _
  rw [JoinedSmallOperator.mk.injEq]
  exact ⟨funext fun k => funext fun n => h (E.outer₂ k n) (E'.outer₂ k n) (D.outer₂ k n) (D'.outer₂ k n),
    funext fun k => h (E.outer₁ k) (E'.outer₁ k) (D.outer₁ k) (D'.outer₁ k),
    h E.outer₀ E'.outer₀ D.outer₀ D'.outer₀,
    funext fun k => funext fun n => h (E.ball₂ k n) (E'.ball₂ k n) (D.ball₂ k n) (D'.ball₂ k n),
    funext fun k => h (E.ball₁ k) (E'.ball₁ k) (D.ball₁ k) (D'.ball₁ k), h E.ball₀ E'.ball₀ D.ball₀ D'.ball₀⟩

namespace SeedTrialOpFamily

variable {q : JoinedParams} {m mid : ℕ} {y₀ : UnitSphere} {r η η' Λ Λ' : ℝ}
  {S T : q.fieldSpace → JoinedSmallOperator}

/-- The sum of two families. -/
theorem add (hS : SeedTrialOpFamily q m mid y₀ r η Λ S) (hT : SeedTrialOpFamily q m mid y₀ r η' Λ' T) :
    SeedTrialOpFamily q m mid y₀ r (2 * (η + η')) (Λ + Λ') fun z => S z + T z := by
  have h₀ := add_nonneg hS.size_nonneg hT.size_nonneg
  exact
    { size_nonneg := mul_nonneg zero_le_two h₀
      bound_nonneg := add_nonneg hS.bound_nonneg hT.bound_nonneg
      small := fun z hz => ((hS.small z hz).of_le hS.size_nonneg (le_add_of_nonneg_right hT.size_nonneg)).add h₀
        ((hT.small z hz).of_le hT.size_nonneg (le_add_of_nonneg_left hS.size_nonneg))
      sup := fun z hz => (hS.sup z hz).add (hT.sup z hz)
      low := fun z w hz hw => by
        rw [add_sub_add]
        exact (hS.low z w hz hw).add (hT.low z w hz hw)
      step := fun z w hz hw => by
        rw [add_sub_add]
        exact (hS.step z w hz hw).add (hT.step z w hz hw) }

/-- A family which does not depend on the field. -/
theorem const {E : JoinedSmallOperator} (hη : 0 ≤ η) (hΛ : 0 ≤ Λ) (hE : E.Small q m η)
    (hE' : SeedTrialOpCoeffSup q mid E Λ) : SeedTrialOpFamily q m mid y₀ r η Λ fun _ => E where
  size_nonneg := hη
  bound_nonneg := hΛ
  small _ _ := hE
  sup _ _ := hE'
  low _ _ _ _ := .sub_self E hΛ (seedTrialOpFieldJet_nonneg _ _ _) (smallCenterFrameJet_nonneg _ _ _ _)
  step _ _ _ _ := .sub_self E hΛ (seedTrialOpFieldJet_nonneg _ _ _) (smallCenterFrameJet_nonneg _ _ _ _)

/-- Larger numbers. -/
theorem mono (hS : SeedTrialOpFamily q m mid y₀ r η Λ S) (hη : η ≤ η') (hΛ : Λ ≤ Λ') :
    SeedTrialOpFamily q m mid y₀ r η' Λ' S where
  size_nonneg := hS.size_nonneg.trans hη
  bound_nonneg := hS.bound_nonneg.trans hΛ
  small z hz := (hS.small z hz).of_le hS.size_nonneg hη
  sup z hz := (hS.sup z hz).mono hΛ (fun _ => zero_le_one) fun _ => zero_le_one
  low z w hz hw := (hS.low z w hz hw).mono hΛ (seedTrialOpFieldJet_nonneg _ _ _) (smallCenterFrameJet_nonneg _ _ _ _)
  step z w hz hw := (hS.step z w hz hw).mono hΛ (seedTrialOpFieldJet_nonneg _ _ _)
    (smallCenterFrameJet_nonneg _ _ _ _)

end SeedTrialOpFamily

end NLW
