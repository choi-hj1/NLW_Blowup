module

public import NLW.Acoustic.SeedTrialOpJet
import NLW.Acoustic.SeedTrialOpField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds with one factor of high order from bounds for all weights

Section 6.1. Let `B_i` be a quantity which bounds the derivatives of order at most `i` of a trial
field at a point, and let `h ≤ m ≤ 2 h + 1`. If a function of the trial field is bounded linearly
for every weight for which `B` is small, then its derivatives of order at most `m` are at most a
constant times `B_m`. Only `B_h` has to be small.
-/

public section

set_option linter.concreteInstances false

open Filter
open scoped ContDiff Topology

namespace NLW

open SeedTrialOpWeight (weight)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m h : ℕ} {f : E → ℝ} {x : E}
  {B : ℕ → ℝ} {K s₀ : ℝ}

private theorem smooth_of (W : SeedTrialOpWeight) {A : ℝ} (H : @SeedTrialOpJet E _ _ m W f x A) :
    ContDiffAt ℝ m f x := @SeedTrialOpJet.smooth E _ _ m W f x A H

private theorem le_of (W : SeedTrialOpWeight) {A : ℝ} (H : @SeedTrialOpJet E _ _ m W f x A) {i : ℕ}
    (hi : i ≤ m) : ‖iteratedFDeriv ℝ i f x‖ ≤ A * W.weight i :=
  @SeedTrialOpJet.le_weight E _ _ m W f x A H i hi

/-- The weight for a quantity with a small part of low order. -/
theorem seedTrialOp_step_le (hB : Monotone B) (hm : m ≤ 2 * h + 1) {η : ℝ} (hη : 0 < η)
    (hη' : B h ≤ η) (h₁ : 1 ≤ 1 + B m / η) :
    ∀ i ≤ m, B i ≤ η * (SeedTrialOpWeight.step h (1 + B m / η) h₁).weight i := by
  intro i hi
  rcases le_or_gt i h with hih | hih
  · rw [SeedTrialOpWeight.step_eq_one _ hih, mul_one]
    exact (hB hih).trans hη'
  · rw [SeedTrialOpWeight.step_eq _ hih (hi.trans hm), mul_add, mul_div_cancel₀ _ hη.ne']
    have := hB hi
    linarith

/-- If a function is bounded linearly for every weight for which the quantity `B` is small, then its
derivatives through order `m` are bounded linearly by the quantity of order `m`. -/
theorem SeedTrialOpJet.of_step (hB : Monotone B) (hB₀ : 0 ≤ B 0) (hhm : h ≤ m) (hm : m ≤ 2 * h + 1)
    (hK : 0 ≤ K) (hs₀ : 0 < s₀)
    (H : ∀ [SeedTrialOpWeight] (η : ℝ), 0 ≤ η → η ≤ B h + s₀ → (∀ i ≤ m, B i ≤ η * weight i) →
      SeedTrialOpJet m f x (K * η)) : SeedTrialOpJet m f x (K * (2 * B m)) := by
  have hBh : 0 ≤ B h := hB₀.trans (hB (Nat.zero_le h))
  have hBm : 0 ≤ B m := hBh.trans (hB hhm)
  have main (s : ℝ) (hs : 0 < s) (hs' : s ≤ s₀) : SeedTrialOpJet m f x (K * (2 * B m + s)) := by
    have hη : 0 < B h + s := by linarith
    have h₁ : 1 ≤ 1 + B m / (B h + s) := le_add_of_nonneg_right (div_nonneg hBm hη.le)
    have h₂ := @H (SeedTrialOpWeight.step h _ h₁) (B h + s) hη.le (by linarith)
      (seedTrialOp_step_le hB hm hη (by linarith) h₁)
    refine .of_forall_le (smooth_of _ h₂) fun i hi => ?_
    refine (le_of _ h₂ hi).trans ?_
    have h₃ : (SeedTrialOpWeight.step h _ h₁).weight i ≤ 1 + B m / (B h + s) := by
      rcases le_or_gt i h with hih | hih
      · rwa [SeedTrialOpWeight.step_eq_one _ hih]
      · rw [SeedTrialOpWeight.step_eq _ hih (hi.trans hm)]
    refine (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hK hη.le)).trans ?_
    rw [mul_assoc, mul_add, mul_div_cancel₀ _ hη.ne', mul_one]
    have := hB hhm
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  refine .of_forall_le (main s₀ hs₀ le_rfl).smooth fun i hi =>
    seedTrialOp_le_mul_of_forall_gt hK fun T hT => ?_
  have h₁ : 0 < T - 2 * B m := by linarith
  refine ((main (min s₀ (T - 2 * B m)) (lt_min hs₀ h₁) (min_le_left _ _)).le i hi).trans ?_
  have := min_le_right s₀ (T - 2 * B m)
  exact mul_le_mul_of_nonneg_left (by linarith) hK

/-- The same for a function which is bounded for every weight for which the quantity is small. -/
theorem SeedTrialOpJet.of_step_one (hB : Monotone B) (hB₀ : 0 ≤ B 0) (hhm : h ≤ m) (hm : m ≤ 2 * h + 1)
    (hK : 0 ≤ K) (hs₀ : 0 < s₀)
    (H : ∀ [SeedTrialOpWeight] (η : ℝ), 0 ≤ η → η ≤ B h + s₀ → (∀ i ≤ m, B i ≤ η * weight i) →
      SeedTrialOpJet m f x K) : SeedTrialOpJet m f x (K * (1 + B m / s₀)) := by
  have hBh : 0 ≤ B h := hB₀.trans (hB (Nat.zero_le h))
  have hBm : 0 ≤ B m := hBh.trans (hB hhm)
  have hη : 0 < B h + s₀ := by linarith
  have h₁ : 1 ≤ 1 + B m / (B h + s₀) := le_add_of_nonneg_right (div_nonneg hBm hη.le)
  have h₂ := @H (SeedTrialOpWeight.step h _ h₁) (B h + s₀) hη.le le_rfl
    (seedTrialOp_step_le hB hm hη (by linarith) h₁)
  refine .of_forall_le (smooth_of _ h₂) fun i hi => ?_
  refine (le_of _ h₂ hi).trans ?_
  have h₃ : (SeedTrialOpWeight.step h _ h₁).weight i ≤ 1 + B m / (B h + s₀) := by
    rcases le_or_gt i h with hih | hih
    · rwa [SeedTrialOpWeight.step_eq_one _ hih]
    · rw [SeedTrialOpWeight.step_eq _ hih (hi.trans hm)]
  refine (mul_le_mul_of_nonneg_left h₃ hK).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have := div_le_div_of_nonneg_left hBm hs₀ (by linarith : s₀ ≤ B h + s₀)
  linarith

end NLW
