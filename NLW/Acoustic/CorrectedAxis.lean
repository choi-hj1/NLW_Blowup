module

public import NLW.Acoustic.NegativeTimeTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Axis estimates and Cauchy transfer for the corrected physical field -/

public section

open Filter Function Metric Set
open scoped ContDiff

namespace NLW

/-- A bounded time shift and a positive lower bound on the renormalized mass
give an explicit lower bound on the mass in logarithmic time. -/
theorem corrected_axis_mass_lower_bound {a s B m c : ℝ}
    (hc : 0 < c) (hs : |s - a| ≤ B) (hm : c ≤ Real.exp (-s) * m) :
    c * Real.exp (-B) * Real.exp a ≤ m := by
  have htime : a - B ≤ s := by
    linarith only [(abs_le.mp hs).1]
  calc
    c * Real.exp (-B) * Real.exp a = c * Real.exp (a - B) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ c * Real.exp s :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htime) hc.le
    _ ≤ m := by
      rw [Real.exp_neg, ← div_eq_inv_mul] at hm
      exact (le_div_iff₀ (Real.exp_pos s)).mp hm

/-- Dividing the mass by the shrinking scale adds `δ` to the growth rate
before taking the positive amplitude power. -/
theorem corrected_axis_amplitude_lower_bound {a s B m c h δ α : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hα : 0 ≤ α)
    (hs : |s - a| ≤ B) (hm : c ≤ Real.exp (-s) * m) :
    (c * Real.exp (-B) / h) ^ α * Real.exp (α * (1 + δ) * a) ≤
      (m / (h * Real.exp (-δ * a))) ^ α := by
  have hratio : (c * Real.exp (-B) / h) * Real.exp ((1 + δ) * a) ≤
      m / (h * Real.exp (-δ * a)) := calc
    _ = (c * Real.exp (-B) * Real.exp a) / (h * Real.exp (-δ * a)) := by
      rw [show (1 + δ) * a = a + δ * a by ring, Real.exp_add, neg_mul, Real.exp_neg]
      field_simp [(Real.exp_pos (δ * a)).ne', hh.ne']
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ _ := div_le_div_of_nonneg_right (corrected_axis_mass_lower_bound hc hs hm)
      (mul_nonneg hh.le (Real.exp_nonneg _))
  calc
    _ = ((c * Real.exp (-B) / h) * Real.exp ((1 + δ) * a)) ^ α := by
      rw [Real.mul_rpow (by positivity : 0 ≤ c * Real.exp (-B) / h) (Real.exp_nonneg _),
        ← Real.exp_mul]
      congr 2
      ring
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hratio hα

/-- The error inside the amplitude is the sum of the trial-profile error and
the weighted correction. The inverse square root costs at most `c ^ (-1/2)`. -/
theorem corrected_axis_error_bound {a h δ C c σ V q P : ℝ}
    (hc : 0 < c) (hσ : c ≤ σ)
    (hV : |V - P| ≤ C * (h * Real.exp (-δ * a)) ^ 2)
    (hq : |q| ≤ C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a)) :
    |V + σ ^ (-1 / 2 : ℝ) * q - P| ≤
      C * (h * Real.exp (-δ * a)) ^ 2 +
        C * c ^ (-1 / 2 : ℝ) * (h ^ (-20 : ℝ) * Real.exp (-80 * δ * a)) := by
  have hweight : σ ^ (-1 / 2 : ℝ) ≤ c ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hc hσ (by norm_num)
  have hcorrection : |σ ^ (-1 / 2 : ℝ) * q| ≤
      C * c ^ (-1 / 2 : ℝ) * (h ^ (-20 : ℝ) * Real.exp (-80 * δ * a)) := calc
    _ = σ ^ (-1 / 2 : ℝ) * |q| := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hc.le.trans hσ) _)]
    _ ≤ c ^ (-1 / 2 : ℝ) * (C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a)) :=
      mul_le_mul hweight hq (abs_nonneg _) (Real.rpow_nonneg hc.le _)
    _ = _ := by ring
  rw [show V + σ ^ (-1 / 2 : ℝ) * q - P = (V - P) + σ ^ (-1 / 2 : ℝ) * q by ring]
  exact (abs_add_le _ _).trans (add_le_add hV hcorrection)

private theorem corrected_axis_decay_identity {h : ℝ} (hh : 0 < h) (a δ : ℝ) :
    (h * Real.exp (-δ * a)) ^ (-20 : ℝ) * Real.exp (-100 * δ * a) =
      h ^ (-20 : ℝ) * Real.exp (-80 * δ * a) := by
  rw [Real.mul_rpow hh.le (Real.exp_nonneg _), ← Real.exp_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A smooth negative-time wave on a cone wider than the light cone, whose
axis trace is the corrected physical field, produces compactly supported smooth
Cauchy data for a maximal forward solution with finite lifespan and unbounded
spatial supremum limsup. The data agree with both negative-time traces on the
closed cone base. -/
theorem exists_forward_blowup_of_corrected_negative_time_axis
    {p : ℕ} (hp : 1 ≤ p) {s₀ R : ℝ} (hR : 1 < R) {f : ℝ → Space → ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) {y : ℝ × Space |
      -Real.exp (-s₀) < y.1 ∧ y.1 < 0 ∧ ‖y.2‖ < -y.1 * R})
    (hfPDE : ∀ t x, -Real.exp (-s₀) < t → t < 0 → ‖x‖ < -t * R →
      waveOperator f t x + f t x ^ p = 0)
    {δ h α c τ B C : ℝ} {P m σ V q ψ : ℝ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hα : 0 < α) (hc : 0 < c) (hτ : 0 < τ)
    (hperiod : Function.Periodic P τ) (hP : 0 < P 0)
    (hψ : ∀ᶠ a in atTop, |ψ a| ≤ B)
    (hm : ∀ᶠ a in atTop, c ≤ Real.exp (-(a + ψ a)) * m a)
    (hσ : ∀ᶠ a in atTop, c ≤ σ a)
    (hC : 0 ≤ C)
    (hV : ∀ᶠ a in atTop, |V a - P (1 / (δ * (h * Real.exp (-δ * a))))| ≤
      C * (h * Real.exp (-δ * a)) ^ 2)
    (hq : ∀ᶠ a in atTop, |q a| ≤ C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a))
    (hrealized : ∀ᶠ a in atTop, f (-Real.exp (-(a + ψ a))) 0 =
      (m a / (h * Real.exp (-δ * a))) ^ α *
        (V a + (σ a) ^ (-1 / 2 : ℝ) * q a)) :
    let T := Real.exp (-(s₀ + 1))
    ∃ (u₀ u₁ : Space → ℝ) (S : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      EqOn u₀ (f (-T)) (closedBall 0 T) ∧
      EqOn u₁ (fun x => deriv (f · x) (-T)) (closedBall 0 T) ∧
      0 < S ∧ S ≤ T ∧ IsForwardSolution p u₀ u₁ S u ∧
      (¬ ∃ (A : ℝ) (v : ℝ → Space → ℝ),
        S < A ∧ IsForwardSolution p u₀ u₁ A v ∧
        ∀ t ∈ Ico 0 S, ∀ x, v t x = u t x) ∧
      (∀ M ε : ℝ, 0 < ε →
        ∃ t ∈ Ico 0 S, S - ε < t ∧ ∃ x, M < |u t x|) := by
  let s := fun a : ℝ => a + ψ a
  let error := fun a : ℝ =>
    V a + (σ a) ^ (-1 / 2 : ℝ) * q a - P (1 / (δ * (h * Real.exp (-δ * a))))
  have hc' : 0 < c * Real.exp (-B) := mul_pos hc (Real.exp_pos _)
  have hs' : ∀ᶠ a in atTop, a - B ≤ s a := by
    refine hψ.mono fun a ha => ?_
    dsimp only [s]
    linarith only [(abs_le.mp ha).1]
  have hm' : ∀ᶠ a in atTop, c * Real.exp (-B) * Real.exp a ≤ m a := by
    filter_upwards [hψ, hm] with a hψa hma
    refine corrected_axis_mass_lower_bound (s := s a) hc ?_ hma
    simpa only [s, add_sub_cancel_left] using hψa
  have hC' : 0 ≤ C * (1 + c ^ (-1 / 2 : ℝ)) :=
    mul_nonneg hC (add_nonneg zero_le_one (Real.rpow_nonneg hc.le _))
  have he : ∀ᶠ a in atTop, |error a| ≤ C * (1 + c ^ (-1 / 2 : ℝ)) *
      ((h * Real.exp (-δ * a)) ^ 2 +
        (h * Real.exp (-δ * a)) ^ (-20 : ℝ) * Real.exp (-100 * δ * a)) := by
    filter_upwards [hσ, hV, hq] with a hσa hVa hqa
    rw [corrected_axis_decay_identity hh]
    refine (corrected_axis_error_bound hc hσa hVa hqa).trans ?_
    rw [mul_add]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hw := Real.rpow_nonneg hc.le (-1 / 2 : ℝ)
      linarith only [mul_nonneg hC hw]
    · apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.exp_nonneg _))
      linarith only [hC]
  have hrealized' : ∀ᶠ a in atTop, f (-Real.exp (-s a)) 0 =
      (m a / (h * Real.exp (-δ * a))) ^ α *
        (P (1 / (δ * (h * Real.exp (-δ * a)))) + error a) := by
    refine hrealized.mono fun a ha => ?_
    have hsum : P (1 / (δ * (h * Real.exp (-δ * a)))) + error a =
        V a + (σ a) ^ (-1 / 2 : ℝ) * q a := by
      dsimp only [error]
      ring
    rw [hsum]
    exact ha
  exact exists_forward_blowup_of_negative_time_axis_profile hp hR hf hfPDE
    hδ hh hα hc' hτ hperiod hP hm' hC' he hs' hrealized'

end NLW

end
