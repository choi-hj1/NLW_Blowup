module

public import NLW.Cauchy.FreeWave
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Cauchy.CompactIntegral
import NLW.Cauchy.MeanDerivatives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

/-! # Integral formulas for the free wave and the forcing term -/

public section

open MeasureTheory Metric
open scoped ContDiff

namespace NLW

/-- At every signed time, the smooth free wave agrees with the spherical
integral used for the initial data term. -/
theorem freeWave_eq_sphere_integral {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) (t : ℝ) (x : Space) :
    freeWave u₀ u₁ t x =
      ∫ η : UnitSphere, u₀ (x + t • (η : Space)) +
        t * fderiv ℝ u₀ (x + t • (η : Space)) (η : Space) +
        t * u₁ (x + t • (η : Space)) ∂sphereProb := by
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let y := fun η : UnitSphere => x + t • (η : Space)
  have hy : Continuous y := continuous_const.add ((continuous_const_smul t).comp continuous_subtypeVal)
  have integrable {g : UnitSphere → ℝ} (hg : Continuous g) : Integrable g sphereProb :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : Integrable (fun η => u₀ (y η)) sphereProb := integrable (hu₀.continuous.comp hy)
  have h1 : Integrable (fun η => t * u₁ (y η)) sphereProb :=
    (integrable (hu₁.continuous.comp hy)).const_mul t
  have hD : Integrable (fun η => t * fderiv ℝ u₀ (y η) (η : Space)) sphereProb :=
    (integrable (((hu₀.continuous_fderiv (by simp)).comp hy).clm_apply
      continuous_subtypeVal)).const_mul t
  have hderiv := ((hasDerivAt_id' t).fun_mul (hasDerivAt_sphereMean_time hu₀ t x)).deriv
  have hfree : freeWave u₀ u₁ t x = sphereMean u₀ t x +
      t * (∫ η : UnitSphere, fderiv ℝ u₀ (y η) (η : Space) ∂sphereProb) +
      t * sphereMean u₁ t x := by
    rw [freeWave, kirchhoff]
    rw [show deriv (fun s => kirchhoff u₀ s x) t = _ from by
      simpa only [kirchhoff, one_mul] using hderiv]
  unfold sphereMean at hfree
  change freeWave u₀ u₁ t x =
    ∫ η : UnitSphere, u₀ (y η) + t * fderiv ℝ u₀ (y η) (η : Space) + t * u₁ (y η) ∂sphereProb
  have hsplit := integral_add (h0.add hD) h1
  simp only [Pi.add_apply] at hsplit
  rw [hfree, hsplit, integral_add h0 hD]
  simp only [integral_const_mul, y]

/-- The oriented retarded integral equals its rescaling to the unit interval.
The substitution `s = r * t` accounts for the sign of time. -/
theorem integral_kirchhoff_eq_rescaled {F : ℝ → Space → ℝ}
    (hF : Continuous (Function.uncurry F)) (t : ℝ) (x : Space) :
    (∫ s in (0 : ℝ)..t, kirchhoff (F s) (t - s) x) =
      t ^ 2 * ∫ r in Set.Ioc (0 : ℝ) 1, (1 - r) *
        ∫ η : UnitSphere, F (r * t) (x + ((1 - r) * t) • (η : Space)) ∂sphereProb := by
  let G := fun s => kirchhoff (F s) (t - s) x
  let H := fun r => (1 - r) *
    ∫ η : UnitSphere, F (r * t) (x + ((1 - r) * t) • (η : Space)) ∂sphereProb
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have hsample : Continuous (fun z : ℝ × UnitSphere => x + (t - z.1) • (z.2 : Space)) :=
    continuous_const.add ((continuous_const.sub continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd))
  have hAngular : Continuous (fun s =>
      ∫ η : UnitSphere, F s (x + (t - s) • (η : Space)) ∂sphereProb) :=
    continuous_compact_integral (μ := sphereProb) (hF.comp (continuous_fst.prodMk hsample))
  have hG : Continuous G := (continuous_const.sub continuous_id).mul hAngular
  have hscale (r : ℝ) : HasDerivAt (fun s : ℝ => s * t) t r := by
    simpa only [one_mul] using (hasDerivAt_id' r).mul_const t
  have hsubst : (∫ r in (0 : ℝ)..1, G (r * t) * t) = ∫ s in (0 : ℝ)..t, G s := by
    simpa only [Function.comp_apply, zero_mul, one_mul] using
      intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
        (fun r _ => hscale r) continuousOn_const hG
  change (∫ s in (0 : ℝ)..t, G s) = t ^ 2 * ∫ r in Set.Ioc (0 : ℝ) 1, H r
  calc
    _ = ∫ r in (0 : ℝ)..1, G (r * t) * t := hsubst.symm
    _ = ∫ r in (0 : ℝ)..1, t ^ 2 * H r := by
      apply intervalIntegral.integral_congr
      intro r _
      have hrad : t - r * t = (1 - r) * t := by ring
      simp only [G, H, kirchhoff, sphereMean, hrad]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]

end NLW

end
