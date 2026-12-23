module

public import NLW.Angular.SourceProjection
public import NLW.Angular.ModeSolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The summed spherical heat inverse for an inhomogeneous source -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- The spherical heat inverse obtained by summing the scalar mode inverses. -/
@[expose] noncomputable def angularHeatInverse (r b a : ℝ) (f : ℝ → Space → ℝ)
    (x : ℝ) (y : UnitSphere) : ℝ :=
  ∑' l, heatModeInverse (zonalEigen r l) b a (heatSourceMode f y l) x

/-- A constant factor in the forcing factors out of the scalar heat inverse. -/
theorem heatModeInverse_const_mul (μ b a c x : ℝ) (g : ℝ → ℝ) :
    heatModeInverse μ b a (fun t => c * g t) x = c * heatModeInverse μ b a g x := by
  have hforward (t : ℝ) : Real.exp (μ * t) * (c * g t) =
      c * (Real.exp (μ * t) * g t) := by ring
  have hbackward (t : ℝ) : Real.exp (μ * t) * spectralCutoff ((b + t) * μ) * (c * g t) =
      c * (Real.exp (μ * t) * spectralCutoff ((b + t) * μ) * g t) := by ring
  unfold heatModeInverse
  simp_rw [hforward, hbackward, intervalIntegral.integral_const_mul, MeasureTheory.integral_const_mul]
  ring

/-- Projecting the spherical Laplacian multiplies each source mode by its
negative unit-scale eigenvalue. -/
theorem heatSourceMode_sphericalLaplaceAt {f : ℝ → Space → ℝ} {t : ℝ}
    (hf : ContDiff ℝ ∞ (f t)) (y : UnitSphere) (l : ℕ) :
    heatSourceMode (fun s => sphericalLaplaceAt (f s)) y l t =
      -zonalEigen 1 l * heatSourceMode f y l t := by
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have htransfer := zonalIntegral_legendre_iterate_sphericalLaplaceAt l 1 hf hy
  simp only [Function.iterate_one, pow_one] at htransfer
  simp only [heatSourceMode, htransfer, zonalEigen, one_pow, one_mul]
  ring

/-- The eigenvalue-weighted inverse series is the scaled inverse of the
negative spherical Laplacian of the source. -/
theorem tsum_zonalEigen_mul_heatModeInverse_eq {f : ℝ → Space → ℝ}
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (r b a x : ℝ) (y : UnitSphere) :
    (∑' l, zonalEigen r l * heatModeInverse (zonalEigen r l) b a (heatSourceMode f y l) x) =
      -(r ^ 2) * angularHeatInverse r b a (fun t => sphericalLaplaceAt (f t)) x y := by
  rw [angularHeatInverse, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have heq : heatSourceMode (fun t => sphericalLaplaceAt (f t)) y l =
      fun t => -zonalEigen 1 l * heatSourceMode f y l t :=
    funext fun t => heatSourceMode_sphericalLaplaceAt (hf t) y l
  rw [heq, heatModeInverse_const_mul]
  simp only [zonalEigen, one_pow, one_mul]
  ring

/-- A smooth spatial source whose values and sixth spherical Laplacian power
decay quadratically in time yields integrable modes and summable inverse
series. The inverse solves the heat equation on the closed time half-line
with the Laplacian transferred onto the source. -/
theorem angularHeatInverse_solves_on_Ici {f : ℝ → Space → ℝ} {A a b r : ℝ}
    (hcont : Continuous (Function.uncurry f)) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hsize : ∀ t, a ≤ t → ∀ y : UnitSphere, |f t (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹)
    (hlap : ∀ t, a ≤ t → ∀ y : UnitSphere,
      |(sphericalLaplaceAt^[6]) (f t) (y : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹) (y : UnitSphere) :
    (∀ l, IntegrableOn (heatSourceMode f y l) (Ioi a)) ∧
      ∀ x ≥ a,
        Summable (fun l => heatSourceMode f y l x) ∧
        Summable (fun l => heatModeInverse (zonalEigen r l) b a (heatSourceMode f y l) x) ∧
        Summable (fun l => zonalEigen r l *
          heatModeInverse (zonalEigen r l) b a (heatSourceMode f y l) x) ∧
        HasDerivWithinAt (fun t => angularHeatInverse r b a f t y)
          (f x (y : Space) + r ^ 2 *
            angularHeatInverse r b a (fun t => sphericalLaplaceAt (f t)) x y) (Ici a) x := by
  obtain ⟨c, hc, _, hweighted, hdecay⟩ := exists_heatSourceMode_majorant hf hA hsize hlap r
  have heig (l : ℕ) : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  have hcontinuous (l : ℕ) : Continuous (heatSourceMode f y l) := continuous_heatSourceMode hcont y l
  obtain ⟨hint, hsum⟩ := integrableOn_Ioi_and_summable_heat_mode_inverse_of_scaled_time_decay
    heig hcontinuous ha hb hc hweighted (hdecay y)
  refine ⟨hint, fun x hx => ⟨(hsum x hx).1, (hsum x hx).2.1, (hsum x hx).2.2, ?_⟩⟩
  have hd := hasDerivWithinAt_tsum_heat_mode_inverse_of_scaled_time_decay
    heig hcontinuous ha hx hb hc hweighted (hdecay y)
  rw [(hasSum_heatSourceMode (hf x) y).tsum_eq,
    tsum_zonalEigen_mul_heatModeInverse_eq hf r b a x y, neg_mul, sub_neg_eq_add] at hd
  exact hd

end NLW
