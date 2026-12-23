module

public import NLW.Radial.BallEllipticStep

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products and derivatives of functions with bounded derivatives at a point

Section 5.5 (the elliptic part of (5.44)). The coefficients of the operator on the ball are built
from the velocity field and radial functions by products and one derivative. The bounds of all fixed
derivatives at a point pass through these operations with explicit powers.
-/

public section

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

/-- The derivatives of order at most `n` at one point are bounded by `Λ`. -/
@[expose] def BallPointJetLe {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (f : E → F) (x : E) (Λ : ℝ) : Prop :=
  ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ Λ

namespace BallPointJetLe

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {x : E} {Λ M : ℝ}

theorem nonneg {f : E → F} (h : BallPointJetLe n f x Λ) : 0 ≤ Λ :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

theorem mono {f : E → F} (h : BallPointJetLe n f x Λ) {k : ℕ} (hk : k ≤ n) (hΛ : Λ ≤ M) :
    BallPointJetLe k f x M := fun i hi => (h i (hi.trans hk)).trans hΛ

theorem const (n : ℕ) (x : E) (c : F) : BallPointJetLe n (fun _ : E => c) x ‖c‖ := fun i _ => by
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
    simp

theorem add {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : BallPointJetLe n f x Λ) (h' : BallPointJetLe n g x M) :
    BallPointJetLe n (fun z => f z + g z) x (Λ + M) := fun i hi => by
  have he : iteratedFDeriv ℝ i (fun z => f z + g z) x =
      iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x :=
    iteratedFDeriv_add_apply (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (h i hi) (h' i hi))

theorem neg {f : E → F} (h : BallPointJetLe n f x Λ) : BallPointJetLe n (fun z => -f z) x Λ :=
  fun i hi => by
    have he : iteratedFDeriv ℝ i (fun z => -f z) x = -iteratedFDeriv ℝ i f x :=
      iteratedFDeriv_neg_apply
    rw [he, norm_neg]
    exact h i hi

theorem sub {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : BallPointJetLe n f x Λ) (h' : BallPointJetLe n g x M) :
    BallPointJetLe n (fun z => f z - g z) x (Λ + M) := by
  simp only [sub_eq_add_neg]
  exact h.add hf hg.neg h'.neg

theorem clm {f : E → F} (hf : ContDiff ℝ ∞ f) (L : F →L[ℝ] G) (h : BallPointJetLe n f x Λ) :
    BallPointJetLe n (fun z => L (f z)) x (‖L‖ * Λ) := fun i hi =>
  (L.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _))

theorem smul {f : E → ℝ} {g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : BallPointJetLe n f x Λ) (h' : BallPointJetLe n g x M) :
    BallPointJetLe n (fun z => f z • g z) x (2 ^ n * (Λ * M)) := fun i hi => by
  refine (norm_iteratedFDeriv_smul_le hf hg x (n := i) (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Λ * M) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h j (by omega)) (h' (i - j) (by omega))
        (norm_nonneg _) h.nonneg) (Nat.cast_nonneg _)
    _ = 2 ^ i * (Λ * M) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi)
      (mul_nonneg h.nonneg h'.nonneg)

theorem mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : BallPointJetLe n f x Λ) (h' : BallPointJetLe n g x M) :
    BallPointJetLe n (fun z => f z * g z) x (2 ^ n * (Λ * M)) := h.smul hf hg h'

/-- The derivative of a vector field along itself. -/
theorem fderiv_self {V : E → E} (hV : ContDiff ℝ ∞ V) (h : BallPointJetLe (n + 1) V x Λ) :
    BallPointJetLe n (fun z => fderiv ℝ V z (V z)) x (2 ^ n * (Λ * Λ)) := fun i hi => by
  have hd : ContDiff ℝ ∞ (fderiv ℝ V) := hV.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_clm_apply hd hV x (n := i) (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Λ * Λ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [mul_assoc, norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h (j + 1) (by omega)) (h (i - j) (by omega))
        (norm_nonneg _) h.nonneg) (Nat.cast_nonneg _)
    _ = 2 ^ i * (Λ * Λ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi)
      (mul_nonneg h.nonneg h.nonneg)

end BallPointJetLe

/-- Pointwise bounds of the derivatives give the coefficient bounds along the frame. -/
theorem ballCoeffLe_of_pointJetLe {S : Set Space} {n : ℕ} {a : Space → ℝ} (ha : ContDiff ℝ ∞ a)
    {Λ : ℝ} (h : ∀ x ∈ S, BallPointJetLe n a x Λ) : BallCoeffLe S n a Λ := fun w hw x hx => by
  refine (norm_ballChartJet_le (fun p hp => ?_) (Complex.ofRealCLM.contDiff.comp ha) x).trans ?_
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact (norm_ballFrame i).le
  · rw [List.length_map]
    have h₁ := (h x hx).clm ha Complex.ofRealCLM w.length hw
    refine h₁.trans (mul_le_of_le_one_left (h x hx).nonneg ?_)
    exact (Complex.ofRealCLM_norm : ‖Complex.ofRealCLM‖ = 1).le

end NLW
