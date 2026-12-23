module

public import NLW.Angular.SmoothHeat
public import NLW.Angular.SpectralReconstruction
public import NLW.Angular.ShortHeat

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Initial values, boundary derivatives and uniform bounds for spherical heat flow -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- Smooth heat flow has its prescribed initial value at every unit center. -/
@[simp] theorem smoothHeat_zero (r : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : UnitSphere) : smoothHeat r 0 f x = f (x : Space) := by
  unfold smoothHeat
  simp only [mul_zero, Real.exp_zero, mul_one]
  exact (hasSum_legendre_reconstruction hf x).tsum_eq

/-- The time derivative taken within the nonnegative half-line is given by the
spherical Laplacian of the initial datum. -/
theorem derivWithin_smoothHeat (r : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : UnitSphere) :
    derivWithin (fun s => smoothHeat r s f x) (Ici 0) t =
      r ^ 2 * smoothHeat r t (sphericalLaplaceAt f) x :=
  (hasDerivWithinAt_smoothHeat r ht hf x).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Time derivatives of every order extend to the initial time as
derivatives within the closed half-line. -/
theorem iteratedDerivWithin_smoothHeat (r : ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : UnitSphere) :
    iteratedDerivWithin j (fun s => smoothHeat r s f x) (Ici 0) t =
      (r ^ 2) ^ j * smoothHeat r t ((sphericalLaplaceAt^[j]) f) x := by
  induction j generalizing t with
  | zero => simp only [iteratedDerivWithin_zero, Function.iterate_zero_apply, pow_zero, one_mul]
  | succ j ih =>
    let g := (sphericalLaplaceAt^[j]) f
    have hg : ContDiff ℝ ∞ g := contDiff_iterate_sphericalLaplaceAt hf j
    rw [iteratedDerivWithin_succ]
    have heq : EqOn (iteratedDerivWithin j (fun s => smoothHeat r s f x) (Ici 0))
        (fun s => (r ^ 2) ^ j * smoothHeat r s g x) (Ici 0) :=
      fun _ hs => ih hs
    rw [derivWithin_congr heq (heq ht)]
    rw [((hasDerivWithinAt_smoothHeat r ht hg x).const_mul ((r ^ 2) ^ j)).derivWithin
      (uniqueDiffOn_Ici 0 t ht), Function.iterate_succ_apply', pow_succ (r ^ 2) j, mul_assoc]

/-- At the initial time, the right derivatives are the iterated Laplacians
of the datum with the appropriate scale factors. -/
theorem iteratedDerivWithin_smoothHeat_zero (r : ℝ) (j : ℕ)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : UnitSphere) :
    iteratedDerivWithin j (fun s => smoothHeat r s f x) (Ici 0) 0 =
      (r ^ 2) ^ j * ((sphericalLaplaceAt^[j]) f) (x : Space) := by
  rw [iteratedDerivWithin_smoothHeat r j le_rfl hf,
    smoothHeat_zero r (contDiff_iterate_sphericalLaplaceAt hf j)]

/-- The heat flow is smooth in nonnegative time, including the initial
boundary in the sense of smoothness on a closed domain. -/
theorem contDiffOn_smoothHeat (r : ℝ) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (x : UnitSphere) :
    ContDiffOn ℝ ∞ (fun t => smoothHeat r t f x) (Ici 0) := by
  apply contDiffOn_infty.mpr
  intro j
  induction j generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (hasDerivWithinAt_smoothHeat r ht hf x).continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici (0 : ℝ))]
    refine ⟨fun t ht => (hasDerivWithinAt_smoothHeat r ht hf x).differentiableWithinAt,
      by simp, ?_⟩
    have h := (contDiffOn_const (c := r ^ 2)).mul (ih (contDiff_sphericalLaplaceAt hf))
    exact h.congr fun t ht => derivWithin_smoothHeat r ht hf x

/-- For scale in `(0,1/2]`, the short-time heat bounds are uniform down to
time zero for smooth data. -/
theorem exists_abs_smoothHeat_le_of_le_one :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {r t : ℝ}, 0 < r → r ≤ 1 / 2 → 0 ≤ t → t ≤ 1 →
        ∀ {f : Space → ℝ}, ContDiff ℝ ∞ f → ∀ {M : ℝ},
          (∀ w : UnitSphere, |f (w : Space)| ≤ M) → ∀ x : UnitSphere,
            |smoothHeat r t f x| ≤ C * M := by
  obtain ⟨C, _, hC⟩ := exists_abs_tsum_full_heat_le_of_le_one
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro r t hr hr₂ ht ht₁ f hf M hM x
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM x)
  rcases lt_or_eq_of_le ht with hp | rfl
  · have h := hC hr hr₂ hp ht₁ (hf.continuous.comp continuous_subtypeVal) hM x
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM₀)
  · rw [smoothHeat_zero r hf]
    exact (hM x).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C) hM₀)

end NLW
