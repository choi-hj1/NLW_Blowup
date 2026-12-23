module

public import NLW.Acoustic.SeedTrialOpLetterBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smoothness of the coefficients of the outer operator

Proof of Lemma 6.2 on the outer interval. The coefficients of the operator of a trial field are
smooth functions of the point where the derivatives of the base and of the trial field are smooth
and the denominators do not vanish on the trial segment.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Frame" => Option (Option (Fin 3))

/-- A smooth function has a finite jet of every order. -/
theorem exists_seedTrialOpJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} (h : ContDiffAt ℝ ∞ f x) (m : ℕ) : ∀ᶠ A : ℝ in atTop, SeedTrialOpJet m f x A := by
  filter_upwards [eventually_ge_atTop (∑ i ∈ range (m + 1), ‖iteratedFDeriv ℝ i f x‖)] with A hA
  refine .of_forall_le (h.of_le (by exact_mod_cast le_top)) fun i hi => le_trans ?_ hA
  exact single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f x‖) (fun i _ => norm_nonneg _)
    (mem_range.2 (Nat.lt_succ_of_le hi))

theorem SeedTrialOpInvGap.mono {j : ℕ} {Λ Λ' α L κ : ℝ} {b : SeedTrialOpInv}
    (h : SeedTrialOpInvGap j Λ α L κ b) (h₀ : 0 ≤ Λ) (hΛ : Λ ≤ Λ') :
    SeedTrialOpInvGap j Λ' α L κ b :=
  ⟨h.chart, h.numerator.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hΛ j)
    (abs_nonneg _)), h.slope⟩

variable {j : ℕ} {Λ α L : ℝ}

/-- The coefficients of second order are smooth. -/
theorem contDiffAt_seedTrialOpC₂ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {κ : D → ℝ}
    {u : D → Frame → ℝ} {x : D} (hα : |α| ≤ 1) (hL : |L| ≤ 1) (hΛ : 0 ≤ Λ)
    (hκ : ContDiffAt ℝ ∞ κ x) (hu : ∀ n, ContDiffAt ℝ ∞ (fun y => u y n) x)
    (hgap : SeedTrialOpInvGap j Λ α L (κ x) (seedTrialOpInvOf (u x) 0)) (k n : Frame) :
    ContDiffAt ℝ ∞ (fun y => seedTrialOpC₂ α L (κ y) (u y) k n) x := by
  refine contDiffAt_infty.2 fun m => ?_
  obtain ⟨N, hN⟩ := exists_seedTrialOpC₂_pair (D := D) m j 1
  obtain ⟨A, h₁, h₂, h₃, h₄⟩ := ((exists_seedTrialOpJet hκ m).and
    ((eventually_all.2 fun n => exists_seedTrialOpJet (hu n) m).and
      ((eventually_ge_atTop (seedTrialOpThreshold m)).and (eventually_ge_atTop Λ)))).exists
  have h0 : 0 ≤ A := hΛ.trans h₄
  have s : SeedTrialOpOuterScale m A 1 α α L :=
    ⟨h₃, zero_le_one, hα, hα, by simp, hL⟩
  have hg := hgap.mono hΛ h₄
  exact (hN (u := u) (u' := u) ⟨s, by rwa [pow_one], fun n =>
    .same (by rw [pow_one]; exact h₂ n) h0 zero_le_one, fun n l =>
      .const (abs_zero.trans_le (pow_nonneg h0 _)) h0 zero_le_one, hg, hg⟩ k n).left.smooth

/-- The coefficients of first order are smooth. -/
theorem contDiffAt_seedTrialOpC₁ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : E → ℝ}
    {p w : E → Frame → ℝ} {H : E → Frame → Frame → ℝ} {x : E} (hα : |α| ≤ 1) (hL : |L| ≤ 1)
    (hΛ : 0 ≤ Λ) (hκ : ContDiffAt ℝ ∞ κ x) (hp : ∀ n, ContDiffAt ℝ ∞ (fun y => p y n) x)
    (hw : ∀ n, ContDiffAt ℝ ∞ (fun y => w y n) x)
    (hH : ∀ n l, ContDiffAt ℝ ∞ (fun y => H y n l) x)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1,
      SeedTrialOpInvGap j Λ α L (κ x) (seedTrialOpInvOf (p x + t • w x) (H x))) (k : Frame) :
    ContDiffAt ℝ ∞ (fun y => seedTrialOpC₁ α L (κ y) (p y) (w y) (H y) k) x := by
  refine contDiffAt_infty.2 fun m => ?_
  obtain ⟨N, hN⟩ := exists_seedTrialOpC₁_pair (E := E) m j 1
  obtain ⟨A, h₁, h₂, h₂', h₂'', h₃, h₄⟩ := ((exists_seedTrialOpJet hκ m).and
    ((eventually_all.2 fun n => exists_seedTrialOpJet (hp n) m).and
      ((eventually_all.2 fun n => exists_seedTrialOpJet (hw n) m).and
        ((eventually_all.2 fun n => eventually_all.2 fun l => exists_seedTrialOpJet (hH n l) m).and
          ((eventually_ge_atTop (seedTrialOpThreshold m)).and (eventually_ge_atTop Λ)))))).exists
  have h0 : 0 ≤ A := hΛ.trans h₄
  have s : SeedTrialOpOuterScale m A 1 α α L :=
    ⟨h₃, zero_le_one, hα, hα, by simp, hL⟩
  have e {f : E → ℝ} (hf : SeedTrialOpJet m f x A) : SeedTrialOpPair m A 1 1 f f x :=
    .same (by rwa [pow_one]) h0 zero_le_one
  exact (hN (p := p) (p' := p) (w := w) (w' := w) (H := H) (H' := H) s (by rwa [pow_one])
    (fun n => e (h₂ n)) (fun n => e (h₂' n)) (fun n l => e (h₂'' n l))
      (fun t ht => (hgap t ht).mono hΛ h₄) (fun t ht => (hgap t ht).mono hΛ h₄) k).left.smooth

end NLW
