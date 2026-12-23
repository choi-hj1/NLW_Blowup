module

public import NLW.Oscillator.IntegralGrowth

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Abel

/-!
# Stability of linear evolution equations

Integral Grönwall bounds the difference between solutions with different initial data,
time-dependent operators, and forcings.
-/

public section

open Set MeasureTheory

namespace NLW

private theorem intervalIntegral_norm_le_of_mem_Icc
    {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    (∫ s in a..t, ‖f s‖) ≤ ∫ s in a..b, ‖f s‖ :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun s => norm_nonneg (f s))
    (hf.norm.intervalIntegrable_of_Icc (ht.1.trans ht.2))

/-- Stability for two inhomogeneous linear equations on a closed interval. The mismatch
of the operators is multiplied by a bound on the reference solution, which includes its
initial norm and the integrated norm of its forcing. The differential equations are
required in the interior. -/
theorem norm_sub_le_mul_exp_integral_of_hasDerivAt_linear_inhomogeneous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y Z g h : ℝ → E} {L K : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hY : ContinuousOn Y (Icc a b)) (hZ : ContinuousOn Z (Icc a b))
    (hL : ContinuousOn L (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hY' : ∀ s ∈ Ioo a b, HasDerivAt Y (L s (Y s) + g s) s)
    (hZ' : ∀ s ∈ Ioo a b, HasDerivAt Z (K s (Z s) + h s) s) :
    ∀ t ∈ Icc a b, ‖Y t - Z t‖ ≤
      (‖Y a - Z a‖ + (‖Z a‖ + ∫ s in a..b, ‖h s‖) *
        Real.exp (∫ s in a..b, ‖K s‖) * (∫ s in a..b, ‖L s - K s‖) +
        (∫ s in a..b, ‖g s - h s‖)) * Real.exp (∫ s in a..b, ‖L s‖) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  let M := (‖Z a‖ + ∫ s in a..b, ‖h s‖) * Real.exp (∫ s in a..b, ‖K s‖)
  have hZ_bound (s : ℝ) (hs : s ∈ Icc a b) : ‖Z s‖ ≤ M := by
    refine (norm_le_mul_exp_integral_of_hasDerivAt_linear hZ hK hh hZ' s hs).trans ?_
    exact mul_le_mul
      (add_le_add_right (intervalIntegral_norm_le_of_mem_Icc hh hs) _)
      (Real.exp_le_exp.mpr (intervalIntegral_norm_le_of_mem_Icc hK hs))
      (Real.exp_pos _).le
      (add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg_of_forall hab fun x => norm_nonneg (h x)))
  let error := fun s => (L s - K s) (Z s) + (g s - h s)
  have herror : ContinuousOn error (Icc a b) := ((hL.sub hK).clm_apply hZ).add (hg.sub hh)
  have hdiff' : ∀ s ∈ Ioo a b,
      HasDerivAt (fun x => Y x - Z x) (L s (Y s - Z s) + error s) s := by
    intro s hs
    have heq : L s (Y s) + g s - (K s (Z s) + h s) =
        L s (Y s - Z s) + error s := by
      dsimp only [error]
      rw [map_sub]
      change L s (Y s) + g s - (K s (Z s) + h s) =
        L s (Y s) - L s (Z s) + (L s (Z s) - K s (Z s) + (g s - h s))
      abel
    rw [← heq]
    exact (hY' s hs).sub (hZ' s hs)
  have herror_bound : (∫ s in a..t, ‖error s‖) ≤
      M * (∫ s in a..b, ‖L s - K s‖) + ∫ s in a..b, ‖g s - h s‖ := by
    have hcoeff : ContinuousOn (fun s => M * ‖L s - K s‖) (Icc a b) :=
      continuousOn_const.mul (hL.sub hK).norm
    have hforcing : ContinuousOn (fun s => ‖g s - h s‖) (Icc a b) :=
      (hg.sub hh).norm
    calc
      (∫ s in a..t, ‖error s‖) ≤ ∫ s in a..b, ‖error s‖ :=
        intervalIntegral_norm_le_of_mem_Icc herror ht
      _ ≤ ∫ s in a..b, (M * ‖L s - K s‖ + ‖g s - h s‖) := by
        apply intervalIntegral.integral_mono_on hab (herror.norm.intervalIntegrable_of_Icc hab)
          ((hcoeff.add hforcing).intervalIntegrable_of_Icc hab)
        intro s hs
        calc
          ‖error s‖ ≤ ‖(L s - K s) (Z s)‖ + ‖g s - h s‖ := norm_add_le _ _
          _ ≤ M * ‖L s - K s‖ + ‖g s - h s‖ := by
            rw [mul_comm M]
            exact add_le_add_left ((L s - K s).le_opNorm_of_le (hZ_bound s hs)) _
      _ = M * (∫ s in a..b, ‖L s - K s‖) + ∫ s in a..b, ‖g s - h s‖ := by
        rw [intervalIntegral.integral_add (hcoeff.intervalIntegrable_of_Icc hab)
          (hforcing.intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul]
  have hdiff_bound :=
    norm_le_mul_exp_integral_of_hasDerivAt_linear (hY.sub hZ) hL herror hdiff' t ht
  refine hdiff_bound.trans ?_
  rw [add_assoc]
  exact mul_le_mul
    (add_le_add_right herror_bound _)
    (Real.exp_le_exp.mpr (intervalIntegral_norm_le_of_mem_Icc hL ht))
    (Real.exp_pos _).le
    (add_nonneg (norm_nonneg _)
      ((intervalIntegral.integral_nonneg_of_forall ht.1
        (fun s => norm_nonneg (error s))).trans herror_bound))

/-- Stability for two homogeneous linear equations on a closed interval, with all
integrals taken over the full interval. The differential equations are required in
the interior. -/
theorem norm_sub_le_mul_exp_integral_of_hasDerivAt_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y Z : ℝ → E} {L K : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hY : ContinuousOn Y (Icc a b)) (hZ : ContinuousOn Z (Icc a b))
    (hL : ContinuousOn L (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hY' : ∀ s ∈ Ioo a b, HasDerivAt Y (L s (Y s)) s)
    (hZ' : ∀ s ∈ Ioo a b, HasDerivAt Z (K s (Z s)) s) :
    ∀ t ∈ Icc a b, ‖Y t - Z t‖ ≤
      (‖Y a - Z a‖ + ‖Z a‖ * Real.exp (∫ s in a..b, ‖K s‖) *
        (∫ s in a..b, ‖L s - K s‖)) * Real.exp (∫ s in a..b, ‖L s‖) := by
  have hzero : ContinuousOn (fun _ : ℝ => (0 : E)) (Icc a b) := continuousOn_const
  simpa only [add_zero, sub_self, norm_zero, intervalIntegral.integral_zero] using
    (norm_sub_le_mul_exp_integral_of_hasDerivAt_linear_inhomogeneous hY hZ hL hK hzero hzero
      (fun s hs => by simpa only [add_zero] using hY' s hs)
      (fun s hs => by simpa only [add_zero] using hZ' s hs))

end NLW
