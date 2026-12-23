module

public import NLW.Cauchy.Kirchhoff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import NLW.Cauchy.IntervalTrace
import NLW.Cauchy.Leibniz
import NLW.Cauchy.ShiftKernel

/-! # The forced wave with zero initial data -/

public section

open Function
open scoped ContDiff

namespace NLW

/-- Duhamel's formula for a source and zero initial data on three-dimensional space. -/
@[expose] noncomputable def forcedWave (F : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  ∫ s in (0 : ℝ)..t, kirchhoff (F s) (t - s) x

/-- The initial displacement of the forced wave is zero. -/
@[simp] theorem forcedWave_zero (F : ℝ → Space → ℝ) (x : Space) : forcedWave F 0 x = 0 :=
  intervalIntegral.integral_same

private theorem contDiff_forcing_slice {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (s : ℝ) : ContDiff ℝ ∞ (F s) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

private theorem contDiff_kernel_time {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (s : ℝ) (x : Space) :
    ContDiff ℝ ∞ (fun r => kirchhoff (F s) (r - s) x) :=
  (contDiff_kirchhoff_shift hF).comp
    (contDiff_id.prodMk (contDiff_const (c := (s, x))))

private theorem continuous_kernel_times {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (x : Space) :
    Continuous (fun p : ℝ × ℝ => kirchhoff (F p.2) (p.1 - p.2) x) :=
  (contDiff_kirchhoff_shift hF).continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- The observation-time derivative integrates the time derivative of the
Kirchhoff kernel. The moving-endpoint term is zero. -/
theorem hasDerivAt_forcedWave {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (t : ℝ) (x : Space) :
    HasDerivAt (fun r => forcedWave F r x)
      (∫ s in (0 : ℝ)..t, deriv (fun r => kirchhoff (F s) (r - s) x) t) t := by
  have h := hasDerivAt_integral_variable_upper
    (f := fun r s => kirchhoff (F s) (r - s) x)
    (D := fun r s => deriv (fun q => kirchhoff (F s) (q - s) x) r)
    (continuous_kernel_times hF x)
    (continuous_deriv_kirchhoff_shift hF x)
    (fun r s => ((contDiff_kernel_time hF s x).differentiable (by simp) r).hasDerivAt) t
  simpa only [forcedWave, sub_self, kirchhoff_zero, zero_add] using h

/-- The initial velocity of the forced wave is zero. -/
theorem hasDerivAt_forcedWave_zero {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (x : Space) :
    HasDerivAt (fun t => forcedWave F t x) 0 0 := by
  simpa only [intervalIntegral.integral_same] using hasDerivAt_forcedWave hF 0 x

private theorem deriv_kernel_diagonal {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (t : ℝ) (x : Space) :
    deriv (fun r => kirchhoff (F t) (r - t) x) t = F t x := by
  rw [deriv_comp_sub_const (fun r => kirchhoff (F t) r x) t t, sub_self,
    (hasDerivAt_kirchhoff_zero (contDiff_forcing_slice hF t) x).deriv]

private theorem deriv_deriv_kernel_eq_laplacian {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (t s : ℝ) (x : Space) :
    deriv (deriv (fun r => kirchhoff (F s) (r - s) x)) t =
      Laplacian.laplacian (kirchhoff (F s) (t - s)) x := by
  have hshift : deriv (fun r => kirchhoff (F s) (r - s) x) =
      fun r => deriv (fun q => kirchhoff (F s) q x) (r - s) :=
    funext fun r => deriv_comp_sub_const (fun q => kirchhoff (F s) q x) s r
  rw [hshift, deriv_comp_sub_const (deriv (fun q => kirchhoff (F s) q x)) s t]
  exact sub_eq_zero.mp (kirchhoff_wave_eq (contDiff_forcing_slice hF s) (t - s) x)

/-- The second time derivative adds the source to the integrated spatial
Laplacian of the kernel. -/
theorem hasDerivAt_deriv_forcedWave {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (t : ℝ) (x : Space) :
    HasDerivAt (deriv (fun r => forcedWave F r x))
      (F t x + ∫ s in (0 : ℝ)..t, Laplacian.laplacian (kirchhoff (F s) (t - s)) x) t := by
  have h := hasDerivAt_deriv_integral_variable_upper_of_diagonal_zero
    (f := fun r s => kirchhoff (F s) (r - s) x)
    (D := fun r s => deriv (fun q => kirchhoff (F s) (q - s) x) r)
    (E := fun r s => deriv (deriv (fun q => kirchhoff (F s) (q - s) x)) r)
    (continuous_kernel_times hF x) (continuous_deriv_kirchhoff_shift hF x)
    (continuous_deriv_deriv_kirchhoff_shift hF x)
    (fun r s => ((contDiff_kernel_time hF s x).differentiable (by simp) r).hasDerivAt)
    (fun r s => (((contDiff_kernel_time hF s x).deriv' (n := ∞)).differentiable
      (by simp) r).hasDerivAt)
    (fun r => by rw [sub_self, kirchhoff_zero]) t
  simpa only [forcedWave, deriv_kernel_diagonal hF t x, deriv_deriv_kernel_eq_laplacian hF t] using h

/-- Duhamel's profile satisfies the forced wave equation at every spacetime point. -/
theorem forcedWave_wave_eq {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F)) (t : ℝ) (x : Space) :
    deriv (deriv (fun s => forcedWave F s x)) t - Laplacian.laplacian (forcedWave F t) x =
      F t x := by
  have hslice : ContDiff ℝ ∞ (uncurry (fun s y => kirchhoff (F s) (t - s) y)) :=
    (contDiff_kirchhoff_shift hF).comp (contDiff_const.prodMk contDiff_id)
  have hlap := laplacian_intervalIntegral hslice t x
  change Laplacian.laplacian (forcedWave F t) x =
    ∫ s in (0 : ℝ)..t, Laplacian.laplacian (kirchhoff (F s) (t - s)) x at hlap
  rw [(hasDerivAt_deriv_forcedWave hF t x).deriv, hlap, add_sub_cancel_right]

end NLW
