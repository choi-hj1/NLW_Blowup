module

public import NLW.Oscillator.QuarterPulse
public import NLW.Oscillator.PulseMoment
public import NLW.Oscillator.PulseScale
import NLW.Oscillator.PulseGlobal
import NLW.Oscillator.Symmetry
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The truncated oscillator potential and its weighted convergence -/

public section

open MeasureTheory Set

namespace NLW

variable {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}

/-- The Hill potential in scaled time, extended by zero at and beyond the two
quarter-period endpoints. -/
@[expose] noncomputable def truncatedScaledPotential (p : ℕ) (P : ℝ → ℝ) (η T : ℝ) : ℝ :=
  if |T| < Real.pi * η / 2 then (p : ℝ) * P (T / η) ^ (p - 1) / η ^ 2 else 0

/-- Inside the quarter-period endpoints the truncated potential is the scaled
Hill potential. -/
theorem truncatedScaledPotential_eq_of_abs_lt {T : ℝ} (hT : |T| < Real.pi * η / 2) :
    truncatedScaledPotential p P η T = (p : ℝ) * P (T / η) ^ (p - 1) / η ^ 2 :=
  ite_eq_left hT

/-- At and beyond the endpoints the truncated potential is zero. -/
theorem truncatedScaledPotential_eq_zero {T : ℝ} (hT : Real.pi * η / 2 ≤ |T|) :
    truncatedScaledPotential p P η T = 0 :=
  ite_eq_right (not_lt.mpr hT)

private theorem pulseExponent_pos (p : ℕ) : 0 < pulseExponent p := by
  unfold pulseExponent
  positivity

private theorem pulseExponent_le_quarter (hp : 3 ≤ p) : pulseExponent p ≤ 1 / 4 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold pulseExponent
  apply (div_le_iff₀ (show 0 < (p : ℝ) + 1 by positivity)).2
  linarith only [hp']

section Normalized

variable (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
  (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
  (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
  (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
  (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))

include hp hp₁ hη hscale hP hv hP₀ hv₀ hleast

/-- The scale of the normalized oscillator is the scale determined by the
quarter-period pulse integral. -/
theorem oscillator_scale_eq_pulseScale : η = pulseScale (pulseExponent p) := by
  rw [pulseScale, pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
  field_simp [Real.pi_ne_zero]

/-- For the normalized oscillator the scale differs from
`(p + 1) / π` by at most `2 / π`. -/
theorem abs_oscillator_scale_sub_le :
    |η - ((p : ℝ) + 1) / Real.pi| ≤ 2 / Real.pi := by
  rw [oscillator_scale_eq_pulseScale hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
  have hinv : 1 / (Real.pi * pulseExponent p) = ((p : ℝ) + 1) / Real.pi := by
    unfold pulseExponent
    field_simp [Real.pi_ne_zero, show (p : ℝ) + 1 ≠ 0 by positivity]
  rw [← hinv]
  apply abs_pulseScale_sub_inv_pi_mul_le (pulseExponent_pos p)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp₁.le
  unfold pulseExponent
  exact (div_le_iff₀ (show 0 < (p : ℝ) + 1 by positivity)).2 (by linarith only [hp'])

/-- The untruncated profile vanishes at both endpoints by the first-zero
identity and evenness of the oscillator. -/
theorem oscillator_eq_zero_at_scaled_endpoint {T : ℝ}
    (hT : |T| = Real.pi * η / 2) : P (T / η) = 0 := by
  have hzero := (oscillator_first_zero_at_pulseEnd hp₁.le hη hscale hP hv hP₀ hv₀).2.1
  rw [pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast, ← hT] at hzero
  rcases le_total 0 T with hT₀ | hT₀
  · rwa [abs_of_nonneg hT₀] at hzero
  · rwa [abs_of_nonpos hT₀, neg_div, oscillator_even hP hv hv₀] at hzero

/-- The zero extension of the scaled normalized potential is continuous on the
whole real line, including at both quarter-period endpoints. -/
theorem continuous_truncatedScaledPotential : Continuous (truncatedScaledPotential p P η) := by
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hraw : Continuous (fun T : ℝ => (p : ℝ) * P (T / η) ^ (p - 1) / η ^ 2) := by
    fun_prop
  unfold truncatedScaledPotential
  apply hraw.if _ continuous_const
  intro T hT
  have habs : |T| = Real.pi * η / 2 :=
    frontier_lt_subset_eq continuous_abs continuous_const hT
  rw [oscillator_eq_zero_at_scaled_endpoint hp hp₁ hη hscale hP hv hP₀ hv₀ hleast habs,
    zero_pow (Nat.sub_ne_zero_of_lt hp₁), mul_zero, zero_div]

/-- The truncated potential agrees with the explicit hyperbolic profile at
every finite pulse coordinate. -/
theorem truncatedScaledPotential_at_pulseMap (x : ℝ) :
    truncatedScaledPotential p P η (pulseMap (pulseExponent p) x) =
      2 * (1 - pulseExponent p) * Real.cosh x ^ (-2 + 4 * pulseExponent p) := by
  have hx := abs_pulseMap_lt_pulseEnd (pulseExponent_pos p) x
  rw [pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast] at hx
  rw [truncatedScaledPotential_eq_of_abs_lt hx]
  exact oscillator_scaled_potential_at_pulseMap hp₁.le hη hscale hP hv hP₀ hv₀ x

omit hp₁ in
/-- The difference from the limiting pulse is bounded pointwise by a quadratic
weight times exponential decay, with a uniform constant of 200. -/
theorem abs_truncatedScaledPotential_sub_limiting_le (hp₃ : 3 ≤ p) (T : ℝ) :
    |truncatedScaledPotential p P η T - 2 / Real.cosh T ^ 2| ≤
      200 * pulseExponent p * (1 + |T|) ^ 2 * Real.exp (-|T|) := by
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  apply abs_sub_limiting_pulse_le_of_eq_profile (pulseExponent_pos p)
      (pulseExponent_le_quarter hp₃)
      (truncatedScaledPotential_at_pulseMap hp hp₁ hη hscale hP hv hP₀ hv₀ hleast) _ T
  intro U hU
  apply truncatedScaledPotential_eq_zero
  rwa [pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast] at hU

end Normalized

/-- The weighted difference is integrable at every natural moment order and
satisfies the pulse-L1 bound. The positive constant depends only on the order. -/
theorem exists_integral_weighted_abs_truncatedScaledPotential_sub_limiting_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ},
      Odd p → 3 ≤ p → 0 < η →
      η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) →
      0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
      Integrable (fun T : ℝ => (1 + |T|) ^ j *
        |truncatedScaledPotential p P η T - 2 / Real.cosh T ^ 2|) ∧
      (∫ T : ℝ, (1 + |T|) ^ j * |truncatedScaledPotential p P η T - 2 / Real.cosh T ^ 2|) ≤
        C / ((p : ℝ) + 1) := by
  let I := ∫ T : ℝ, (1 + |T|) ^ (j + 2) * Real.exp (-|T|)
  have hI : 0 ≤ I := integral_nonneg fun T => by positivity
  refine ⟨200 * I + 1, by positivity, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  have hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hlim : Continuous (fun T : ℝ => 2 / Real.cosh T ^ 2) :=
    continuous_const.div (Real.continuous_cosh.pow 2)
      (fun T => pow_ne_zero 2 (Real.cosh_pos T).ne')
  have hbound := integrable_and_integral_weighted_abs_le j 2 (hW.sub hlim).measurable
    (abs_truncatedScaledPotential_sub_limiting_le hp hη hscale hP hv hP₀ hv₀ hleast hp₃)
  refine ⟨hbound.1, hbound.2.trans ?_⟩
  change 200 * pulseExponent p * I ≤ (200 * I + 1) / ((p : ℝ) + 1)
  unfold pulseExponent
  have hd : 0 < (p : ℝ) + 1 := by positivity
  calc
    200 * (1 / ((p : ℝ) + 1)) * I = (200 * I) / ((p : ℝ) + 1) := by
      field_simp [hd.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le

end NLW
