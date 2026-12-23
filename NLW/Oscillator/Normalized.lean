module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import NLW.Oscillator.Energy
import NLW.Oscillator.Existence
import NLW.Oscillator.Least
import NLW.Oscillator.Rescale
import NLW.Oscillator.Symmetry
import NLW.Oscillator.Zero
import Mathlib.Tactic.Ring

/-! # Amplitude bounds and period normalization for the power oscillator -/

public section

open scoped ContDiff

namespace NLW

/-- Dilation of the input multiplies a candidate period by the same time scale,
and multiplication of the output by a nonzero scalar preserves periodicity. -/
theorem periodic_dilation_iff {f : ℝ → ℝ} {A c r : ℝ} (hA : A ≠ 0) (hc : c ≠ 0) :
    Function.Periodic (fun t => A * f (c * t)) r ↔ Function.Periodic f (c * r) := by
  constructor
  · intro h t
    have ht := h (t / c)
    change A * f (c * (t / c + r)) = A * f (c * (t / c)) at ht
    rw [mul_add, mul_div_cancel₀ t hc] at ht
    exact mul_left_cancel₀ hA ht
  · intro h t
    change A * f (c * (t + r)) = A * f (c * t)
    rw [mul_add, h (c * t)]

/-- A positive time dilation divides the least positive period by the dilation
factor, even after multiplying the function by a nonzero amplitude. -/
theorem isLeast_positive_period_dilation {f : ℝ → ℝ} {A c T : ℝ}
    (hA : A ≠ 0) (hc : 0 < c) (hT : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic f r} T) :
    IsLeast {r : ℝ | 0 < r ∧ Function.Periodic (fun t => A * f (c * t)) r} (T / c) := by
  refine ⟨⟨div_pos hT.1.1 hc, (periodic_dilation_iff hA hc.ne').mpr ?_⟩, ?_⟩
  · rw [mul_div_cancel₀ T hc.ne']
    exact hT.1.2
  · intro r hr
    have hr' := (periodic_dilation_iff hA hc.ne').mp hr.2
    apply (div_le_iff₀ hc).mpr
    rw [mul_comm r c]
    exact hT.2 ⟨mul_pos hc hr.1, hr'⟩

/-- For an odd-power oscillator starting at a nonnegative position with zero
velocity, the initial position bounds the magnitude of the position at all times. -/
theorem oscillator_abs_le_initial {p : ℕ} {P v : ℝ → ℝ} (hp : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP0 : 0 ≤ P 0) (hv0 : v 0 = 0) (t : ℝ) : |P t| ≤ P 0 := by
  have he := oscillatorEnergy_conserved hP hv 0 t
  rw [oscillatorEnergy, oscillatorEnergy, hv0, zero_pow two_ne_zero, zero_add] at he
  have hcoef : 0 < (2 : ℝ) / ((p : ℝ) + 1) :=
    div_pos zero_lt_two (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  have hpot : (2 / ((p : ℝ) + 1)) * P t ^ (p + 1) ≤
      (2 / ((p : ℝ) + 1)) * P 0 ^ (p + 1) := by
    rw [← he]
    exact le_add_of_nonneg_left (sq_nonneg _)
  apply (pow_le_pow_iff_left₀ (n := p + 1) (abs_nonneg (P t)) hP0 (Nat.succ_ne_zero p)).mp
  rw [hp.add_one.pow_abs]
  exact le_of_mul_le_mul_left hpot hcoef

private theorem normalize_oscillator {p : ℕ} {P v : ℝ → ℝ}
    (hp : Odd p) (hp1 : 1 < p) (hP0 : 0 < P 0) (hv0 : v 0 = 0)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) :
    ∃ Q w : ℝ → ℝ, 0 < Q 0 ∧ w 0 = 0 ∧
      (∀ t, HasDerivAt Q (w t) t) ∧ (∀ t, HasDerivAt w (-(Q t ^ p)) t) ∧
      Function.Even Q ∧ Function.Antiperiodic Q Real.pi ∧
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic Q r} (2 * Real.pi) := by
  obtain ⟨a, ha, hzero, hpos, _⟩ := oscillator_exists_first_positive_zero hP hv hP0 hv0
  have heven := oscillator_even hP hv hv0
  have hanti := oscillator_antiperiodic hP hv hp hv0 hzero
  have hleast := least_period_of_first_zero P ha hzero hpos heven hanti
  let c := 2 * a / Real.pi
  have hc : 0 < c := div_pos (mul_pos zero_lt_two ha) Real.pi_pos
  have hA : 0 < c ^ (2 / ((p : ℝ) - 1)) := Real.rpow_pos_of_pos hc _
  have hhalf : (2 * a) / c = Real.pi := by
    rw [div_eq_iff hc.ne']
    dsimp only [c]
    rw [mul_comm Real.pi, div_mul_cancel₀ _ Real.pi_ne_zero]
  have hwhole : (4 * a) / c = 2 * Real.pi := by
    rw [show (4 : ℝ) * a = 2 * (2 * a) by ring, mul_div_assoc, hhalf]
  let Q := oscillatorRescale p c P
  let w := oscillatorRescaleVelocity p c v
  obtain ⟨hQ, hw⟩ := oscillator_rescale_system hp1 hc hP hv
  have hQ0 : 0 < Q 0 := by
    simpa only [Q, oscillatorRescale, mul_zero] using mul_pos hA hP0
  have hw0 : w 0 = 0 := by
    simp only [w, oscillatorRescaleVelocity, mul_zero, hv0]
  have hQanti : Function.Antiperiodic Q Real.pi := by
    rw [← hhalf]
    exact oscillator_rescale_antiperiodic hc.ne' hanti
  have hQleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic Q r} (2 * Real.pi) := by
    rw [← hwhole]
    exact isLeast_positive_period_dilation hA.ne' hc hleast
  exact ⟨Q, w, hQ0, hw0, hQ, hw, oscillator_even hQ hw hw0, hQanti, hQleast⟩

/-- For every odd power greater than one, the power oscillator has a smooth
even solution whose positive maximum occurs at zero, with antiperiod `π`
and least positive period `2π`. -/
theorem exists_normalized_oscillator {p : ℕ} (hp : Odd p) (hp1 : 1 < p) :
    ∃ P v : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧ 0 < P 0 ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt P (v t) t) ∧ (∀ t, HasDerivAt v (-(P t ^ p)) t) ∧
      Function.Even P ∧ Function.Antiperiodic P Real.pi ∧
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) ∧
      ∀ t, |P t| ≤ P 0 := by
  obtain ⟨P₁, v₁, hP₁0, hv₁0, hP₁, hv₁⟩ := exists_global_oscillator hp
  have hpositive : 0 < P₁ 0 := hP₁0.symm ▸ zero_lt_one
  obtain ⟨P, v, hP0, hv0, hP, hv, heven, hanti, hleast⟩ :=
    normalize_oscillator hp hp1 hpositive hv₁0 hP₁ hv₁
  obtain ⟨hPdiff, hvdiff⟩ := oscillator_contDiff hP hv
  exact ⟨P, v, hPdiff, hvdiff, hP0, hv0, hP, hv, heven, hanti, hleast,
    oscillator_abs_le_initial hp hP hv hP0.le hv0⟩

end NLW
