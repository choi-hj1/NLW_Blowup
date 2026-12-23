module

public import NLW.Oscillator.MonodromyBound
public import NLW.Oscillator.HillStability
public import NLW.Oscillator.QuarterPulse

/-! # Transfer across the normalized oscillator pulse in real time -/

public section

open scoped Matrix

namespace NLW

variable {p : ℕ} {P v : ℝ → ℝ} {η u : ℝ}
variable (hodd : Odd p) (hp : 1 < p) (hη : 0 < η)
variable (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
variable (hdP : ∀ t, HasDerivAt P (v t) t) (hdv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
variable (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
variable (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))

include hodd hp hη hscale hdP hdv hP₀ hv₀ hleast


/-- The untruncated oscillator transfer between the two pulse endpoints agrees
with the angle transfer in frequency-normalized position and velocity coordinates. -/
theorem oscillator_pulse_transfer_eq_angle (hu : u ≠ 0) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
    let hW := continuous_oscillatorZeroPotential (p := p) (η := η) hPc
    let hV : Continuous (fun t => (p : ℝ) * P t ^ (p - 1)) :=
      continuous_const.mul (hPc.pow _)
    let T := pulseEnd (pulseExponent p)
    normalizedHillTransfer u hW (-T) T =
      normalizedHillTransfer (η * u) hV (-(Real.pi / 2)) (Real.pi / 2) := by
  intro hPc hW hV T
  have hend : T = η * (Real.pi / 2) := by
    change pulseEnd (pulseExponent p) = _
    rw [pulseEnd_eq_pi_mul_div_two hodd hp hη hscale hdP hdv hP₀ hv₀ hleast,
      mul_comm Real.pi η, mul_div_assoc]
  have h := normalized_hill_transfer_rescale_time (a := -(Real.pi / 2)) (b := Real.pi / 2)
    hV (mul_ne_zero hη.ne' hu) hη.ne'
  change normalizedHillTransfer ((η * u) / η) hW (η * -(Real.pi / 2)) (η * (Real.pi / 2)) = _ at h
  rwa [mul_div_cancel_left₀ u hη.ne', mul_neg, ← hend] at h

/-- At an integer phase center, the transfer of the actual real-time potential
from the left pulse endpoint to the right endpoint sends each complex state
within twice the reflected amplitude times its norm of its signed copy.
The phase and reflection coefficients both come from the real-time transfer
in free-wave coordinates. -/
theorem norm_oscillator_pulse_transfer_sub_signed_state_le {n : ℕ} (hu : 0 < u)
    (hcenter :
      let T := pulseEnd (pulseExponent p)
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
      let hW := continuous_oscillatorZeroPotential (p := p) (η := η) hPc
      let A := fun w => transferA w (hillTransfer w hW (-T) T)
      η * u + phaseArgument A u / Real.pi = n) (z : ℂ × ℂ) :
    let T := pulseEnd (pulseExponent p)
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
    let hW := continuous_oscillatorZeroPotential (p := p) (η := η) hPc
    let B := transferB u (hillTransfer u hW (-T) T)
    let y := (normalizedHillTransfer u hW (-T) T).map Complex.ofReal *ᵥ ![z.1, z.2]
    ‖(y 0, y 1) - (-1 : ℂ) ^ n • z‖ ≤ 2 * ‖B‖ * ‖z‖ := by
  intro T hPc hW B y
  let hends := oscillator_zero_at_quarter_period_endpoints hodd hp hη hscale
    hdP hdv hP₀ hv₀ hleast
  have hend : T = Real.pi * η / 2 :=
    pulseEnd_eq_pi_mul_div_two hodd hp hη hscale hdP hdv hP₀ hv₀ hleast
  have hfree (w : ℝ) :
      pulseHillTransfer w hp hη hPc hends.1 hends.2 = hillTransfer w hW (-T) T := by
    have h := hill_transfer_truncatedScaledPotential_eq_oscillatorZeroPotential (u := w)
      hodd hp hη hscale hdP hdv hP₀ hv₀ hleast
    rw [hend]
    exact h
  have hbound := norm_oscillator_period_transfer_sub_signed_id_mulVec_le
    hodd hp hη hscale hdP hdv hP₀ hv₀ hleast (mul_pos hη hu)
    (by
      dsimp only
      simpa only [mul_div_cancel_left₀ u hη.ne', hfree] using hcenter)
    ![z.1, z.2]
  dsimp only at hbound
  rw [mul_div_cancel_left₀ u hη.ne', hfree, norm_phase_vector_eq_norm_pair,
    ← oscillator_pulse_transfer_eq_angle hodd hp hη hscale hdP hdv hP₀ hv₀ hleast hu.ne',
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hbound
  change ‖y - (-1 : ℂ) ^ n • ![z.1, z.2]‖ ≤ 2 * ‖B‖ * ‖z‖ at hbound
  rw [Prod.norm_def]
  exact max_le ((norm_le_pi_norm _ (0 : Fin 2)).trans hbound)
    ((norm_le_pi_norm _ (1 : Fin 2)).trans hbound)

end NLW
