module

public import NLW.Angular.HeatPolynomial
public import NLW.Angular.LowWords

import NLW.Angular.InhomogeneousHeat
import NLW.Angular.LowTransfer
import NLW.Angular.MixedLaplacian

/-! # Commutation of spherical Laplacians with scaled angular words -/

public section

open scoped ContDiff

namespace NLW

/-- At every unit point, the spherical Laplacian commutes with each scaled angular
word applied to a smooth ambient function. -/
theorem sphericalLaplaceAt_scaledAngularWord (J : ℝ) (w : List (Fin 3 × Fin 3))
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (y : UnitSphere) :
    sphericalLaplaceAt (scaledAngularWord J w f) (y : Space) =
      scaledAngularWord J w (sphericalLaplaceAt f) (y : Space) := by
  have hfWord := contDiff_scaledAngularWord J w hf
  have hfLaplace := contDiff_sphericalLaplaceAt hf
  have hmode (l : ℕ) :
      heatSourceMode (fun _ => sphericalLaplaceAt (scaledAngularWord J w f)) y l 0 =
        heatSourceMode (fun _ => scaledAngularWord J w (sphericalLaplaceAt f)) y l 0 := by
    have hk := contDiff_legendre l
    have htransfer : Set.EqOn
        (zonalIntegral (legendre l) (sphericalLaplaceAt f))
        (fun x => -zonalEigen 1 l * zonalIntegral (legendre l) f x)
        (Metric.sphere (0 : Space) 1) := by
      intro x hx
      simpa only [Function.iterate_one, pow_one, zonalEigen, one_pow, one_mul] using
        zonalIntegral_legendre_iterate_sphericalLaplaceAt l 1 hf
          (mem_sphere_zero_iff_norm.mp hx)
    have hword := scaledAngularWord_eqOn_unitSphere J w
      (contDiff_zonalIntegral hk hfLaplace)
      (contDiff_const.mul (contDiff_zonalIntegral hk hf)) htransfer y.property
    rw [scaledAngularWord_zonalIntegral J w hk hfLaplace,
      scaledAngularWord_const_mul J _ w (contDiff_zonalIntegral hk hf),
      scaledAngularWord_zonalIntegral J w hk hf] at hword
    rw [heatSourceMode_sphericalLaplaceAt (f := fun _ => scaledAngularWord J w f) hfWord y l]
    simp only [heatSourceMode, hword, mul_left_comm]
  have hleft := hasSum_legendre_reconstruction (contDiff_sphericalLaplaceAt hfWord) y
  have hright := hasSum_legendre_reconstruction (contDiff_scaledAngularWord J w hfLaplace) y
  rw [← hleft.tsum_eq, ← hright.tsum_eq]
  exact tsum_congr hmode

end NLW
