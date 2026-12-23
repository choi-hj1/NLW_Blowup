module

public import NLW.Oscillator.HillTransfer

import NLW.Oscillator.HillComplex
import NLW.Oscillator.HighReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# High-frequency bounds for the oscillator pulse transfer

The complex Hill trajectory realizes the incoming unit wave of the actual
pulse. The reflection estimate controls its outgoing backward coefficient,
and the Wronskian controls the modulus of the transmitted coefficient.
-/

public section

namespace NLW

variable {p : ℕ} {P v : ℝ → ℝ} {η u : ℝ}

/-- The centered normalized oscillator vanishes at both quarter-period endpoints. -/
theorem oscillator_zero_at_quarter_period_endpoints
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) :
    P (-(Real.pi / 2)) = 0 ∧ P (Real.pi / 2) = 0 := by
  let L := Real.pi * η / 2
  have hL : 0 ≤ L := (div_pos (mul_pos Real.pi_pos hη) zero_lt_two).le
  have hangle : L / η = Real.pi / 2 := by
    dsimp only [L]
    field_simp [hη.ne']
  have hzero {T : ℝ} (hT : |T| = L) : P (T / η) = 0 :=
    oscillator_eq_zero_at_scaled_endpoint hp hp₁ hη hscale hP hv hP₀ hv₀ hleast hT
  constructor
  · simpa only [neg_div, hangle] using hzero (T := -L)
      (by rw [abs_neg, abs_of_nonneg hL])
  · simpa only [hangle] using hzero (abs_of_nonneg hL)

/-- At nonzero frequency the transmitted modulus is at least one, and its
excess over one is bounded by the square of the reflected modulus. -/
theorem pulse_hill_transfer_norm_a_bounds (hu : u ≠ 0)
    (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) :
    let M := pulseHillTransfer u hp hη hP hleft hright
    1 ≤ ‖transferA u M‖ ∧ ‖transferA u M‖ - 1 ≤ ‖transferB u M‖ ^ 2 := by
  intro M
  have hnorm : ‖transferA u M‖ ^ 2 - ‖transferB u M‖ ^ 2 = 1 :=
    transfer_norm_sq_sub hu (det_pulse_hill_transfer hp hη hP hleft hright)
  have ha : 1 ≤ ‖transferA u M‖ :=
    (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by
      nlinarith only [hnorm, sq_nonneg ‖transferB u M‖])
  exact ⟨ha, by
    nlinarith only [hnorm, mul_nonneg (sub_nonneg.mpr ha) (norm_nonneg (transferA u M))]⟩

/-- For the actual oscillator pulse at every frequency at least one, an absolute
constant controls reflection by C s/u and the excess transmitted modulus by
C² s²/u², where s is the pulse exponent. -/
theorem exists_pulse_hill_transfer_high_frequency_bounds :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      ∀ {u : ℝ}, 1 ≤ u →
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hzero := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let M := pulseHillTransfer u hp₁ hη
          (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt) hzero.1 hzero.2
        ‖transferB u M‖ ≤ C * (pulseExponent p / u) ∧
          1 ≤ ‖transferA u M‖ ∧
          ‖transferA u M‖ - 1 ≤ C ^ 2 * (pulseExponent p) ^ 2 / u ^ 2 := by
  obtain ⟨C, hC, hreflect⟩ := exists_norm_freeCoeffB_truncatedScaledPotential_le
  refine ⟨C, hC, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u hu hp₁ hzero M
  have hu₀ : u ≠ 0 := (zero_lt_one.trans_le hu).ne'
  let L := Real.pi * η / 2
  let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  let hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  let X := hillComplexPosition u hW (-L)
  let V := hillComplexVelocity u hW (-L)
  have hin : freeCoeffPair u X V (-L) = (1, 0) := hill_complex_coeffs_initial hW hu₀
  have hout : freeCoeffB u X V L = transferB u M :=
    congrArg Prod.snd (hill_complex_coeffs_eq_transfer (a := -L) (b := L) hW hu₀)
  have hb : ‖transferB u M‖ ≤ C * (pulseExponent p / u) := by
    rw [← hout]
    exact hreflect hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hu
      (fun _ => hasDerivAt_hillComplexPosition hW)
      (fun _ => hasDerivAt_hillComplexVelocity hW) hin (b := L) le_rfl
  obtain ⟨ha, hexcess⟩ := pulse_hill_transfer_norm_a_bounds hu₀ hp₁ hη hPc hzero.1 hzero.2
  refine ⟨hb, ha, hexcess.trans ?_⟩
  calc
    ‖transferB u M‖ ^ 2 ≤ (C * (pulseExponent p / u)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hb)).mpr hb
    _ = C ^ 2 * (pulseExponent p) ^ 2 / u ^ 2 := by rw [mul_pow, div_pow, mul_div_assoc]

end NLW
