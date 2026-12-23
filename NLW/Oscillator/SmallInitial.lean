module

public import NLW.Oscillator.SmallGeneratorBounds
public import NLW.Oscillator.SmallSmooth

import NLW.Oscillator.SmallDet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Initial data for the small-frequency Hill period transfer

The canonical transfer preserves determinant and its first frequency jet at zero
is given by the oscillator velocity average. The change to scaled Hill coordinates
reverses sign over one period of the Hill potential.
-/

public section

open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

/-- The canonical small-frequency Hill transfer is smooth in frequency at every fixed time. -/
theorem contDiff_smallHillTransfer {P v : ℝ → ℝ} (hP : Continuous P) (hv : Continuous v)
    (α E t : ℝ) : ContDiff ℝ ∞ (fun k => smallHillTransfer hP hv α E k t) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    contDiff_smallHillTransfer_entry hP hv α E t i j

/-- The canonical transfer has determinant one at every real frequency and time. -/
theorem det_smallHillTransfer {P v : ℝ → ℝ} (hP : Continuous P) (hv : Continuous v)
    (α E k t : ℝ) : (smallHillTransfer hP hv α E k t).det = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun r => (smallHillTransfer hP hv α E k r).det) 0 s := by
    have htrace : (smallHillGenerator P v α E k s).trace = 0 := by
      rw [smallHillGenerator, Matrix.trace_smul, smallHillReducedGenerator,
        Matrix.trace_fin_two_of, add_neg_cancel, smul_zero]
    simpa only [htrace, zero_mul] using
      hasDerivAt_det_of_matrix_ode (hasDerivAt_smallHillTransfer hP hv α E k s)
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [smallHillTransfer_initial, Matrix.det_one] using h

/-- At zero frequency the transfer over the Hill period is the identity. -/
theorem smallHillTransfer_period_zero {P v : ℝ → ℝ} (hP : Continuous P) (hv : Continuous v)
    (α E : ℝ) : smallHillTransfer hP hv α E 0 Real.pi = 1 :=
  smallHillTransfer_zero hP hv α E Real.pi

/-- The first frequency derivative of the actual period transfer at zero has
zero diagonal and off-diagonal entries π and minus π divided by 1 + 2α. -/
theorem hasDerivAt_smallHillTransfer_period_zero {p : ℕ} {P v : ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi) :
    HasDerivAt (fun k => smallHillTransfer
      (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt)
      (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)
      (oscillatorAlpha p) (smallHillEnergy p P v) k Real.pi)
      !![0, Real.pi; -(Real.pi / (1 + 2 * oscillatorAlpha p)), 0] 0 :=
  hasDerivAt_small_hill_period_transfer_zero hp hodd hP hv h₀ heven hanti
    (smallHillTransfer_initial _ _ _ _) (fun k t _ => hasDerivAt_smallHillTransfer _ _ _ _ k t)

/-- The matrix derivative at zero in the form used by the Bloch initial-data theorem. -/
theorem deriv_smallHillTransfer_period_zero {p : ℕ} {P v : ℝ → ℝ}
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0) (heven : Function.Even P) (hanti : Function.Antiperiodic P Real.pi) :
    deriv (fun k => smallHillTransfer
      (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt)
      (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)
      (oscillatorAlpha p) (smallHillEnergy p P v) k Real.pi) 0 =
      !![0, Real.pi; -(Real.pi / (1 + 2 * oscillatorAlpha p)), 0] :=
  (hasDerivAt_smallHillTransfer_period_zero hp hodd hP hv h₀ heven hanti).deriv

/-- The change to scaled Hill coordinates reverses sign under the oscillator's
shift by π. The velocity and its derivative inherit the position's antiperiod. -/
theorem smallHillChange_add_pi {P v : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (v t) t)
    (hanti : Function.Antiperiodic P Real.pi) (α k t : ℝ) :
    smallHillChange P v α k (t + Real.pi) = -smallHillChange P v α k t := by
  have hvanti := antiperiodic_of_hasDerivAt hP hanti
  have hshift : (fun s => v (s + Real.pi)) = -v := funext hvanti
  have hd : deriv v (t + Real.pi) = -deriv v t := by
    rw [← deriv_comp_add_const, hshift, deriv.neg]
  apply Matrix.ext
  simp only [Fin.forall_fin_two, smallHillChange, Matrix.neg_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hanti t, hvanti t, hd, mul_neg, neg_div,
    and_self]

end NLW
