module

public import NLW.Oscillator.HillStability
public import NLW.Oscillator.PhaseArgument
public import NLW.Oscillator.RectanglePaths

import NLW.Oscillator.AngleTransfer
import NLW.Oscillator.RectangleBottom

/-! # Bottom-edge mismatch at an oscillator phase center -/

public section

open Set
open scoped Matrix

namespace NLW

/-- At the phase center `k` with label `n`, the difference between the right
state and `(-1)^n` times the left state has norm at most `2 * ‖B‖` times
the norm of the left state. The states use position and frequency-normalized
velocity, with the maximum norm on the complex pair. The phase and `B` come
from the free-wave transfer across the actual real pulse at `k / η`. -/
theorem norm_oscillator_rectangle_bottom_sub_signed_state_le
    {p n : ℕ} {P v : ℝ → ℝ} {η k : ℝ} {V : ℂ → ℂ} {Y : ℂ → ℂ × ℂ}
    (hodd : Odd p) (hp : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hdP : ∀ t, HasDerivAt P (v t) t) (hdv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
    (hk : 0 < k)
    (hcenter :
      let T := pulseEnd (pulseExponent p)
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
      let hW := continuous_oscillatorZeroPotential (p := p) (η := η) hPc
      let A := fun w => transferA w (hillTransfer w hW (-T) T)
      k + phaseArgument A (k / η) / Real.pi = n)
    (hV : let T := pulseEnd (pulseExponent p)
      ∀ t ∈ Icc (-T) T, V (t : ℂ) = (oscillatorZeroPotential p P η t : ℂ))
    (hY : let T := pulseEnd (pulseExponent p)
      ∀ t ∈ Icc (-T) T, HasDerivAt Y
        (rectangleGenerator (k / η) (V (t : ℂ)) (Y (t : ℂ))) (t : ℂ)) :
    let T := pulseEnd (pulseExponent p)
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
    let hW := continuous_oscillatorZeroPotential (p := p) (η := η) hPc
    let B := transferB (k / η) (hillTransfer (k / η) hW (-T) T)
    ‖Y (T : ℂ) - (-1 : ℂ) ^ n • Y ((-T : ℝ) : ℂ)‖ ≤
      2 * ‖B‖ * ‖Y ((-T : ℝ) : ℂ)‖ := by
  intro T hPc hW B
  have hT : 0 ≤ T := by
    change 0 ≤ pulseEnd (pulseExponent p)
    rw [pulseEnd_eq_pi_mul_div_two hodd hp hη hscale hdP hdv hP₀ hv₀ hleast]
    exact (div_pos (mul_pos Real.pi_pos hη) zero_lt_two).le
  have hu := div_pos hk hη
  have hbottom := rectangle_bottom_eq_normalized_hill_transfer_mulVec hu hT hW hV hY
  have hbound := norm_oscillator_pulse_transfer_sub_signed_state_le
    hodd hp hη hscale hdP hdv hP₀ hv₀ hleast hu
    (by
      dsimp only at hcenter ⊢
      simpa only [mul_div_cancel₀ k hη.ne'] using hcenter)
    (Y ((-T : ℝ) : ℂ))
  dsimp only at hbottom hbound
  rw [← hbottom] at hbound
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hbound

end NLW
