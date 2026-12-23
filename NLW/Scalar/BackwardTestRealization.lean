module

public import NLW.Scalar.BackwardTestCoordinates
public import NLW.Scalar.BackwardTestPhysical
public import NLW.Scalar.BackwardTestIntegral

import all NLW.Scalar.BackwardWaveOrthogonal
import all NLW.Scalar.BackwardBesselUniqueness

/-! # Realization of the forced system by compact wave tests

The coordinate curves of the displacement, the two time derivatives and the
physical wave are taken from the same smooth compact spacetime function.
-/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "κ" => (2 * Real.pi)

/-- Lowering an integer test chart gives the coordinates of the same slice
at the lower order. -/
theorem backwardBesselLower_testCoordinates {z : ST → ℂ} (j : ℤ) (n : ℕ)
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) (t : ℝ) :
    backwardBesselLower n (backwardTestCoordinates j hz hzc t) =
      backwardTestCoordinates (j - (n : ℤ)) hz hzc t := by
  apply backwardBesselReconstruct_injective ((j - (n : ℤ) : ℤ) : ℝ)
  have hl :
      backwardBesselReconstruct ((j - (n : ℤ) : ℤ) : ℝ)
          (backwardBesselLower n (backwardTestCoordinates j hz hzc t)) =
        backwardBesselReconstruct (j : ℝ) (backwardTestCoordinates j hz hzc t) := by
    simpa only [Int.cast_sub, Int.cast_natCast] using
      backwardBesselReconstruct_lower (j : ℝ) n (backwardTestCoordinates j hz hzc t)
  rw [hl, backwardBesselReconstruct_testCoordinates, backwardBesselReconstruct_testCoordinates]

/-- The lowered coordinate curve has derivative given by the time derivative
slice in the lowered chart. -/
theorem hasDerivAt_backwardBesselLower_testCoordinates {z : ST → ℂ} (j : ℤ) (n : ℕ)
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) (t : ℝ) :
    HasDerivAt (fun s ↦ backwardBesselLower n (backwardTestCoordinates j hz hzc s))
      (backwardTestCoordinates (j - (n : ℤ)) (contDiff_backwardTestTimeDeriv hz)
        (hasCompactSupport_backwardTestTimeDeriv hzc) t) t := by
  simp only [backwardBesselLower_testCoordinates]
  exact hasDerivAt_backwardTestCoordinates (j - (n : ℤ)) hz hzc t

/-- The source assembled from the three compact test curves equals the
coordinates of the physical wave with the actual shifted half divergence. -/
theorem backwardTestSource_eq_testCoordinates_wave
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {z : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (j : ℤ) (b t : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (hmatch : ∀ i x,
      backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ i x,
      backwardBesselPhysicalCoefficient ((β i).constantDeriv t) ((β i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hmetric : ∀ i k x, backwardBesselPhysicalCoefficient ((g i k).constant t) ((g i k).profile t) x =
      (d i k (t, x) : ℂ)) :
    let hzt := contDiff_backwardTestTimeDeriv hz
    let hztc := hasCompactSupport_backwardTestTimeDeriv hzc
    let hc := contDiff_backwardHalfDivergenceShift hB b
    backwardTestSource j b β g (backwardTestCoordinates (j + 1) hz hzc)
        (backwardTestCoordinates j hzt hztc)
        (backwardTestCoordinates (j - 1) (contDiff_backwardTestTimeDeriv hzt)
          (hasCompactSupport_backwardTestTimeDeriv hztc) t) t =
      backwardTestCoordinates (j - 1) (contDiff_backwardTestWave hB hc hd hz)
        (hasCompactSupport_backwardTestWave B (backwardHalfDivergenceShift B b) d hzc) t := by
  dsimp only
  let hzt := contDiff_backwardTestTimeDeriv hz
  let hztc := hasCompactSupport_backwardTestTimeDeriv hzc
  let hztt := contDiff_backwardTestTimeDeriv hzt
  let hzttc := hasCompactSupport_backwardTestTimeDeriv hztc
  let c := backwardHalfDivergenceShift B b
  let hc := contDiff_backwardHalfDivergenceShift hB b
  let hF := contDiff_backwardTestWave hB hc hd hz
  let hFc := hasCompactSupport_backwardTestWave B c d hzc
  apply backwardBesselReconstruct_injective ((j - 1 : ℤ) : ℝ)
  rw [backwardBesselReconstruct_testCoordinates]
  have hphys := backwardBesselReconstruct_backwardTestSource hB hc hd hz hzc j b t β g
    hmatch hmatchDeriv (backwardHalfDivergenceShift_eq_spatial hB t b)
    (fderiv_backwardHalfDivergenceShift_time hB t b) hmetric
    (backwardTestCoordinates (j + 1) hz hzc)
    (backwardTestCoordinates j hzt hztc) (backwardTestCoordinates (j - 1) hztt hzttc t)
    (backwardTestSlice hz hzc t) (backwardTestSlice hzt hztc t) (backwardTestSlice hztt hzttc t)
    (backwardTestSlice_apply hz hzc t) (backwardTestSlice_apply hzt hztc t)
    (backwardTestSlice_apply hztt hzttc t)
    (backwardBesselReconstruct_testCoordinates (j + 1) hz hzc t)
    (backwardBesselReconstruct_testCoordinates j hzt hztc t)
    (backwardBesselReconstruct_testCoordinates (j - 1) hztt hzttc t)
  refine hphys.trans (congrArg (SchwartzMap.toTemperedDistributionCLM Space ℂ volume) ?_)
  exact DFunLike.ext _ _ fun x ↦
    (backwardWaveTestOperator_apply hB hc hd hz hzc t x).trans (backwardTestSlice_apply hF hFc t x).symm

private theorem testCoordinates_ae_physical {z : ST → ℂ} (j : ℤ)
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) (t : ℝ) :
    backwardTestCoordinates j hz hzc t =ᵐ[volume]
      fun ξ ↦ japaneseBracket ξ ^ j • 𝓕 (fun x ↦ z (t, x)) ξ := by
  simpa only [SchwartzMap.fourier_coe, show (backwardTestSlice hz hzc t : Space → ℂ) =
    (fun x ↦ z (t, x)) from funext (backwardTestSlice_apply hz hzc t)] using
    backwardTestCoordinates_ae j hz hzc t

/-- The unweighted backward integral estimate for the physical wave on every
smooth compact spacetime test, with the actual shifted half divergence.
The coefficient controls are absolute Fourier moments and pointwise coercivity. -/
theorem backwardTestWave_slice_norm_le_integral_of_moments
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {z : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4) (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {a c R ell : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hell : 0 < ell)
    (hcoerc : 1 ≤ c ^ 2 * min 1 (ell * κ ^ 2))
    (hβ : ∀ t ∈ Ioi a, ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 5 ((β i).profile t) ≤ R)
    (hg : ∀ t ∈ Ioi a, ∀ i k, ‖(g i k).constant t‖ ≤ R ∧ backwardBesselMoment 4 ((g i k).profile t) ≤ R)
    (hgt : ∀ t ∈ Ioi a, ∀ i k, ‖(g i k).constantDeriv t‖ ≤ R ∧
      backwardBesselMoment 0 ((g i k).profileDeriv t) ≤ R)
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((β i).constantDeriv t) ((β i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hmetric : ∀ t i k x, backwardBesselPhysicalCoefficient ((g i k).constant t) ((g i k).profile t) x =
      (d i k (t, x) : ℂ))
    (hsymm : ∀ t ∈ Ioi a, ∀ x i k, d i k (t, x) = d k i (t, x))
    (helliptic : ∀ t ∈ Ioi a, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ k, d i k (t, x) * (η i * η k))
    {t : ℝ} (ht : t ∈ Ioi a) :
    lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • 𝓕 (fun x ↦ z (t, x)) ξ) 2 volume +
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ (j - 1) •
        𝓕 (fun x ↦ backwardTestTimeDeriv z (t, x)) ξ) 2 volume ≤
      backwardTestIntegralConstant b c R *
        ∫ s in Ioi t, Real.exp (backwardTestIntegralConstant b c R * (s - t)) *
          lpNorm (fun ξ ↦ japaneseBracket ξ ^ (j - 1) •
            𝓕 (fun x ↦ backwardTestWave B (backwardHalfDivergenceShift B b) d z (s, x)) ξ) 2 volume := by
  let hzt := contDiff_backwardTestTimeDeriv hz
  let hztc := hasCompactSupport_backwardTestTimeDeriv hzc
  let hztt := contDiff_backwardTestTimeDeriv hzt
  let hzttc := hasCompactSupport_backwardTestTimeDeriv hztc
  let hshift := contDiff_backwardHalfDivergenceShift hB b
  let hF := contDiff_backwardTestWave hB hshift hd hz
  let hFc := hasCompactSupport_backwardTestWave B (backwardHalfDivergenceShift B b) d hzc
  let Z := backwardTestCoordinates (j + 1) hz hzc
  let Zt := backwardTestCoordinates j hzt hztc
  let Ztt := backwardTestCoordinates (j - 1) hztt hzttc
  let F := backwardTestCoordinates (j - 1) hF hFc
  have hreal (s : ℝ) (i : Fin 3) (x : Space) :
      (backwardBesselPhysicalCoefficient ((β i).constant s) ((β i).profile s) x).im = 0 := by
    rw [hmatch, Complex.ofReal_im]
  have hconst (s : ℝ) (i k : Fin 3) : ((g i k).constant s).im = 0 := by
    have h := real_constant_of_real_coefficient ((g i k).constant s) ((g i k).profile s)
      (fun x ↦ by rw [hmetric, Complex.ofReal_im])
    exact (congrArg Complex.im h.symm).trans (Complex.ofReal_im _)
  have hZ (s : ℝ) : HasDerivAt (fun u ↦ backwardBesselLower 1 (Z u)) (Zt s) s := by
    simpa only [Z, Zt, Nat.cast_one, add_sub_cancel_right] using
      hasDerivAt_backwardBesselLower_testCoordinates (j + 1) 1 hz hzc s
  have hZt (s : ℝ) : HasDerivAt (fun u ↦ backwardBesselLower 1 (Zt u)) (Ztt s) s := by
    simpa only [Zt, Ztt, Nat.cast_one] using
      hasDerivAt_backwardBesselLower_testCoordinates j 1 hzt hztc s
  have hsource (s : ℝ) : backwardTestSource j b β g Z Zt (Ztt s) s = F s :=
    backwardTestSource_eq_testCoordinates_wave hB hd hz hzc j b s β g
      (hmatch s) (hmatchDeriv s) (hmetric s)
  have h := backwardTest_norm_le_integral j hj₀ hj₁ b β g hc hR hell hcoerc hβ hg hgt
    (fun s _ ↦ hreal s) (fun s _ ↦ hconst s)
    (B := fun s x i k ↦ d i k (s, x)) (fun s _ x i k ↦ (hmetric s i k x).symm)
    hsymm helliptic
    (continuous_backwardTestCoordinates (j + 1) hz hzc)
    (continuous_backwardTestCoordinates j hzt hztc) (continuous_backwardTestCoordinates (j - 1) hF hFc)
    (hasCompactSupport_backwardTestCoordinates (j + 1) hz hzc)
    (hasCompactSupport_backwardTestCoordinates j hzt hztc)
    (hasCompactSupport_backwardTestCoordinates (j - 1) hF hFc)
    (fun s _ ↦ hZ s) (fun s _ ↦ hZt s) (fun s _ ↦ hsource s) ht
  have hnZ := backwardTest_norm_lower_eq_lpNorm j (testCoordinates_ae_physical (j + 1) hz hzc t)
  have hnZt := backwardTest_norm_lower_eq_lpNorm (j - 1)
    (by simpa only [sub_add_cancel] using testCoordinates_ae_physical j hzt hztc t)
  have hnF (s : ℝ) := backwardTest_norm_eq_lpNorm_of_ae (testCoordinates_ae_physical (j - 1) hF hFc s)
  simpa only [Z, Zt, F, hnZ, hnZt, hnF] using h

end NLW
