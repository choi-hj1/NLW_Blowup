module

public import NLW.Acoustic.VanishCloseLowActualShift
public import NLW.Acoustic.VanishClosePositiveBasic

import Mathlib.Tactic.Ring

/-! # The basic pair under translations in time

(8.1), and step 2 of the proof of Theorem 5 (the translation of the time). The translation of the
tests to positive times keeps the slow pairings of the basic pair `(⟨ξ⟩ ŵ, Π₁ D w)` and of its
polarizations, if the phases and the scales are translated.

* `vanishClosePositiveTransport_adjointTimeRebase`: the second field.
* `vanishCloseLowSlowPairing_basic_shift`: the pairings, with a time which depends on the member.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

/-- The cut velocity of a translated test. -/
theorem vanishClosePositiveTransport_adjointTimeRebase (η a : ℝ) (H : ℝ → ℝ) (D : Fin 3 → CT → ℝ)
    (v : CT → ℂ) :
    vanishClosePositiveTransport η (fun t ↦ H (t + a)) (fun i ↦ D i ∘ adjointTimeRebase a)
      (v ∘ adjointTimeRebase a) = vanishClosePositiveTransport η H D v ∘ adjointTimeRebase a := by
  unfold vanishClosePositiveTransport
  rw [scalarTransport_adjointTimeRebase]
  rfl

/-- The slow pairings of the polarizations of the basic pair do not change if the member `n` is translated
in time by `a n`, from the phases which start at `s n` to those which start at `s n + a n`. -/
theorem vanishCloseLowSlowPairing_basic_shift {outer : ℝ} (hO : 0 < outer) (B : Metric₃)
    (rate : ℝ × ℝ) (L₁ L₂ δ η : ℝ) {s a c : ℕ → ℝ} (hc : ∀ n, c n = s n + a n) (h : ℕ → ℝ)
    (D : ℕ → Fin 3 → CT → ℝ) (v : ℕ → CT → ℂ) (j : Fin 4) (q : WeylTestAmbient → ℝ) (n : ℕ) :
    vanishCloseLowSlowPairing hO B (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (c n))
      (fun n ↦ carrierScale (carrierScale (h n) δ (a n)) δ)
      (fun n ↦ weylLpPolarization (rowsBracketField (v n ∘ adjointTimeRebase (a n)))
        (vanishClosePositiveTransport η (carrierScale (carrierScale (h n) δ (a n)) δ)
          (fun i ↦ D n i ∘ adjointTimeRebase (a n)) (v n ∘ adjointTimeRebase (a n))) j) q n =
    vanishCloseLowSlowPairing hO B (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n))
      (fun n ↦ carrierScale (h n) δ) (fun n ↦ weylLpPolarization (rowsBracketField (v n))
        (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) j) q n := by
  have e₁ : graphJoinLargeRebasedPhase rate L₁ L₂ (c n) =
      fun t ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n) (t + a n) := funext fun t ↦ by
    have h₁ : t + a n + s n = t + c n := by
      rw [hc]
      ring
    unfold graphJoinLargeRebasedPhase
    rw [h₁]
  have e₂ : carrierScale (carrierScale (h n) δ (a n)) δ = fun t ↦ carrierScale (h n) δ (t + a n) :=
    funext fun t ↦ (carrierScale_adjointTimeRebase (h n) δ (a n) t).symm
  have e₃ : weylLpPolarization (rowsBracketField (v n ∘ adjointTimeRebase (a n)))
      (vanishClosePositiveTransport η (carrierScale (carrierScale (h n) δ (a n)) δ)
        (fun i ↦ D n i ∘ adjointTimeRebase (a n)) (v n ∘ adjointTimeRebase (a n))) j =
      weylLpPolarization (rowsBracketField (v n))
        (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) j ∘
          adjointTimeRebase (a n) := by
    rw [e₂, vanishClosePositiveTransport_adjointTimeRebase, rowsBracketField_adjointTimeRebase]
    fin_cases j <;> rfl
  refine Eq.trans ?_ (vanishCloseLowSlowPairing_shift hO B (a n)
    (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)) (fun n ↦ carrierScale (h n) δ)
    (fun n ↦ weylLpPolarization (rowsBracketField (v n))
      (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n)) j) q n)
  unfold vanishCloseLowSlowPairing
  dsimp only
  rw [e₁, e₃, e₂]

end NLW
