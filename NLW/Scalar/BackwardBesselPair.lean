module

public import NLW.Scalar.BackwardBesselForm
public import NLW.Scalar.BackwardBesselDrift

import Mathlib.Tactic.Ring

/-! # Spatial pairings for the wave energy

The order-lowering map lets the normalized derivative implement integration
by parts between adjacent Sobolev charts. Real coefficients can be moved
across the order-zero pairing by Plancherel.
-/

public section

open Filter MeasureTheory FourierTransform
open scoped ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "realInner" => (@Inner.inner ℝ L² (Inner.rclikeToReal ℂ L²))

private theorem pair_reconstruct_zero (u : L²) :
    backwardBesselReconstruct 0 u = ((𝓕⁻ u : L²) : 𝓢'(Space, ℂ)) := by
  simpa only [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using
    besselPotential_backwardBesselReconstruct 0 u

private theorem inner_inv_fourier_pair (u v : L²) :
    inner ℂ (𝓕⁻ u : L²) (𝓕⁻ v : L²) = inner ℂ u v := by
  simpa only [fourier_fourierInv_eq] using (Lp.inner_fourier_eq (𝓕⁻ u : L²) (𝓕⁻ v : L²)).symm

/-- The order-zero chart coefficient acts as its physical representative after inverse Fourier transform. -/
theorem fourierInv_backwardBesselCoefficient_zero_ae (c : ℂ) (a : 𝓢(Space, ℂ)) (u : L²) :
    ⇑(𝓕⁻ (backwardBesselCoefficient 0 c a u) : L²) =ᵐ[volume]
      fun x ↦ backwardBesselPhysicalCoefficient c a x * (𝓕⁻ u : L²) x := by
  let b := backwardBesselPhysicalCoefficient c a
  have hc : MemLp (fun _ : Space ↦ c) ∞ (volume : Measure Space) :=
    memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (Eventually.of_forall fun _ ↦ le_rfl)
  have hb : MemLp b ∞ (volume : Measure Space) := hc.add ((𝓕⁻ a : 𝓢(Space, ℂ)).memLp_top)
  have htemp : b.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const c).add (𝓕⁻ a : 𝓢(Space, ℂ)).hasTemperateGrowth
  have heq : (𝓕⁻ (backwardBesselCoefficient 0 c a u) : L²) = hb.toLp _ • (𝓕⁻ u : L²) := by
    have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2) :=
      LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
    apply hinj
    change ((𝓕⁻ (backwardBesselCoefficient 0 c a u) : L²) : 𝓢'(Space, ℂ)) =
      ((hb.toLp _ • (𝓕⁻ u : L²) : L²) : 𝓢'(Space, ℂ))
    rw [Lp.toTemperedDistribution_smul_eq htemp hb, ← pair_reconstruct_zero, ← pair_reconstruct_zero]
    simpa only [Int.cast_zero] using backwardBesselReconstruct_coefficient 0 c a u
  rw [heq]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hb.toLp _) (𝓕⁻ u : L²), hb.coeFn_toLp] with x hx hb'
  exact hx.trans (congrArg (fun z : ℂ ↦ z * (𝓕⁻ u : L²) x) hb')

/-- The coefficient operators used in the stiffness form and the drift construction
coincide in the order-zero chart. -/
theorem backwardBesselCoefficient_zero_eq_formCoeff (c : ℝ) (a : 𝓢(Space, ℂ)) :
    backwardBesselCoefficient 0 (c : ℂ) a = backwardBesselFormCoeff c a := by
  ext1 u
  apply ((fourierEquiv ℂ L²).symm).injective
  change (𝓕⁻ (backwardBesselCoefficient 0 (c : ℂ) a u) : L²) =
    𝓕⁻ (backwardBesselFormCoeff c a u)
  apply Lp.ext
  exact (fourierInv_backwardBesselCoefficient_zero_ae (c : ℂ) a u).trans
    (fourierInv_backwardBesselFormCoeff_ae c a u).symm

/-- Real physical coefficients are symmetric for the order-zero complex inner product. -/
theorem inner_backwardBesselCoefficient_zero {c : ℂ} {a : 𝓢(Space, ℂ)}
    (hreal : ∀ x, (backwardBesselPhysicalCoefficient c a x).im = 0) (u v : L²) :
    inner ℂ (backwardBesselCoefficient 0 c a u) v =
      inner ℂ u (backwardBesselCoefficient 0 c a v) := by
  rw [← inner_inv_fourier_pair (backwardBesselCoefficient 0 c a u) v,
    ← inner_inv_fourier_pair u (backwardBesselCoefficient 0 c a v)]
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourierInv_backwardBesselCoefficient_zero_ae c a u,
    fourierInv_backwardBesselCoefficient_zero_ae c a v] with x hu hv
  rw [RCLike.inner_apply, RCLike.inner_apply, hu, hv, map_mul]
  have hconj : (starRingEnd ℂ) (backwardBesselPhysicalCoefficient c a x) =
      backwardBesselPhysicalCoefficient c a x :=
    Complex.conj_eq_iff_im.mpr (hreal x)
  rw [hconj]
  ring

/-- The order-lowering map is symmetric for the common coordinate inner product. -/
theorem inner_backwardBesselLower (n : ℕ) (u v : L²) :
    inner ℂ (backwardBesselLower n u) v = inner ℂ u (backwardBesselLower n v) := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [backwardBesselLower_ae n u, backwardBesselLower_ae n v] with x hu hv
  rw [RCLike.inner_apply, RCLike.inner_apply, hu, hv]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- The derivative and order-lowering map commute on the common weighted Fourier coordinates. -/
theorem backwardBesselLower_deriv (n : ℕ) (i : Fin 3) (u : L²) :
    backwardBesselLower n (backwardBesselDeriv i u) =
      backwardBesselDeriv i (backwardBesselLower n u) := by
  apply Lp.ext
  filter_upwards [backwardBesselLower_ae n (backwardBesselDeriv i u), backwardBesselDeriv_ae i u,
    backwardBesselDeriv_ae i (backwardBesselLower n u), backwardBesselLower_ae n u]
    with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  simp only [Complex.real_smul]
  ring

/-- Coefficient multiplication commutes with lowering between any two integer-order charts. -/
theorem backwardBesselLower_coefficient (s : ℤ) (n : ℕ) (c : ℂ) (a : 𝓢(Space, ℂ)) (u : L²) :
    backwardBesselLower n (backwardBesselCoefficient s c a u) =
      backwardBesselCoefficient (s - (n : ℤ)) c a (backwardBesselLower n u) := by
  apply backwardBesselReconstruct_injective ((s : ℝ) - (n : ℝ))
  rw [backwardBesselReconstruct_lower, backwardBesselReconstruct_coefficient, ← Int.cast_natCast,
    ← Int.cast_sub, backwardBesselReconstruct_coefficient, Int.cast_sub, Int.cast_natCast,
    backwardBesselReconstruct_lower]

private theorem inner_lower_deriv (i : Fin 3) (u v : L²) :
    inner ℂ (backwardBesselLower 1 u) (backwardBesselDeriv i v) =
      -inner ℂ (backwardBesselDeriv i u) (backwardBesselLower 1 v) := by
  rw [inner_backwardBesselLower, backwardBesselLower_deriv,
    inner_backwardBesselDeriv i u (backwardBesselLower 1 v), neg_neg]

private theorem drift_order_one_apply (c : Fin 3 → ℂ) (a : Fin 3 → 𝓢(Space, ℂ)) (u : L²) :
    backwardBesselDrift 1 c a u = (1 / 2 : ℂ) •
      ∑ i, (backwardBesselCoefficient 0 (c i) (a i) (backwardBesselDeriv i u) +
        backwardBesselDeriv i (backwardBesselCoefficient 1 (c i) (a i) u)) := by
  simp only [backwardBesselDrift, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, sub_self]

/-- The half-divergence drift is skew when paired against the lowered order-one coordinates. -/
theorem backwardBesselDrift_order_one_skew (c : Fin 3 → ℂ) (a : Fin 3 → 𝓢(Space, ℂ))
    (hreal : ∀ i x, (backwardBesselPhysicalCoefficient (c i) (a i) x).im = 0) (u v : L²) :
    realInner (backwardBesselLower 1 u) (backwardBesselDrift 1 c a v) +
      realInner (backwardBesselDrift 1 c a u) (backwardBesselLower 1 v) = 0 := by
  have h : inner ℂ (backwardBesselLower 1 u) (backwardBesselDrift 1 c a v) =
      -inner ℂ (backwardBesselDrift 1 c a u) (backwardBesselLower 1 v) := by
    rw [drift_order_one_apply, drift_order_one_apply, inner_smul_right, inner_smul_left]
    simp only [map_div₀, map_one, map_ofNat, ← mul_neg, inner_sum, sum_inner, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [inner_add_left, inner_add_right]
    rw [inner_lower_deriv,
      inner_backwardBesselDeriv i (backwardBesselCoefficient 1 (c i) (a i) u),
      ← backwardBesselLower_deriv 1 i v,
      ← inner_backwardBesselLower 1 (backwardBesselCoefficient 1 (c i) (a i) u) (backwardBesselDeriv i v),
      backwardBesselLower_coefficient 1 1 (c i) (a i) v,
      backwardBesselLower_coefficient 1 1 (c i) (a i) u]
    simp only [Nat.cast_one, sub_self, inner_backwardBesselCoefficient_zero (hreal i)]
    ring
  change (inner ℂ (backwardBesselLower 1 u) (backwardBesselDrift 1 c a v)).re +
    (inner ℂ (backwardBesselDrift 1 c a u) (backwardBesselLower 1 v)).re = 0
  rw [h, Complex.neg_re, neg_add_cancel]

/-- The divergence operator on order-two coordinates pairs with a lowered order-one
test as the symmetric form on the common order-one chart. -/
theorem backwardBesselDivergence_order_two_pair {c : Fin 3 → Fin 3 → ℝ}
    {a : Fin 3 → Fin 3 → 𝓢(Space, ℂ)} {b : Space → Fin 3 → Fin 3 → ℝ}
    (hb : ∀ x i j, (b x i j : ℂ) = backwardBesselPhysicalCoefficient (c i j : ℂ) (a i j) x)
    (hsymm : ∀ x i j, b x i j = b x j i) (u v : L²) :
    realInner (backwardBesselLower 1 v)
      (backwardBesselDivergence 2 (fun i j ↦ (c i j : ℂ)) a u) =
      backwardBesselForm c a (backwardBesselLower 1 u) v := by
  change (inner ℂ (backwardBesselLower 1 v)
    (backwardBesselDivergence 2 (fun i j ↦ (c i j : ℂ)) a u)).re = _
  rw [backwardBesselForm_symm hb hsymm]
  unfold backwardBesselDivergence backwardBesselForm
  simp only [FunLike.coe_neg, Pi.neg_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib,
    Complex.re_sum, inner_lower_deriv, neg_neg, backwardBesselLower_coefficient,
    backwardBesselLower_deriv, Nat.cast_one]
  norm_num only
  simp only [backwardBesselCoefficient_zero_eq_formCoeff]

/-- The order-two drift provides the order-one transport lift for the energy identity. -/
theorem backwardBesselDrift_order_two_lift (c : Fin 3 → ℂ) (a : Fin 3 → 𝓢(Space, ℂ)) (u : L²) :
    backwardBesselLower 1 (backwardBesselDrift 2 c a u) =
      backwardBesselDrift 1 c a (backwardBesselLower 1 u) := by
  simpa only [Nat.cast_one, show (2 : ℤ) - 1 = 1 by decide] using
    backwardBesselLower_drift 2 1 c a u

end NLW
