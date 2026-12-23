module

public import NLW.Scalar.BackwardCapIntegral
public import NLW.Scalar.BackwardCapRecovery
public import NLW.Scalar.BackwardCapLimit
public import NLW.Scalar.BackwardProductTests
public import NLW.Scalar.BackwardTestCoordinates
public import NLW.Scalar.BackwardWaveOutput

import NLW.Scalar.BackwardTestRealization
import NLW.Scalar.BackwardWeightedTests
import NLW.Scalar.NonproductSource
import NLW.Scalar.FieldIntegrability
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier profiles for backward cap energies

The physical field, time derivative, and wave source use orders one, zero,
and zero after the displacement and velocity charts are lowered. The
time-weighted slice norms are exactly the joint Fourier norms.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "J" => backwardBesselLower 1
local notation "κ" => (2 * Real.pi)

/-- Capping an order-`j` test chart gives the symbol
`min (japaneseBracket ξ) R ^ k * japaneseBracket ξ ^ j` on its physical Fourier slice. -/
theorem backwardCapMap_testCoordinates_ae {f : ST → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (R : ℝ) (k : ℕ) (j : ℤ) (t : ℝ) :
    (backwardCapMap R k (backwardTestCoordinates j hf hfc t) : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ (backwardCap R k ξ * japaneseBracket ξ ^ j) •
        backwardWaveSpatialFourier f (t, ξ) := by
  filter_upwards [backwardCapMap_ae R k (backwardTestCoordinates j hf hfc t),
    backwardTestCoordinates_ae j hf hfc t] with ξ hcap hchart
  rw [hcap, hchart, ← Complex.real_smul, smul_smul, SchwartzMap.fourier_coe]
  rw [show (backwardTestSlice hf hfc t : Space → ℂ) = fun x ↦ f (t, x) from
    funext (backwardTestSlice_apply hf hfc t)]
  rfl

/-- Capping and lowering the order-`j + 1` chart gives exactly the capped
order-`j` Fourier slice. -/
theorem backwardBesselLower_backwardCapMap_testCoordinates_ae {f : ST → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (R : ℝ) (k : ℕ) (j : ℤ) (t : ℝ) :
    (J (backwardCapMap R k (backwardTestCoordinates (j + 1) hf hfc t)) : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ (backwardCap R k ξ * japaneseBracket ξ ^ j) •
        backwardWaveSpatialFourier f (t, ξ) := by
  rw [← backwardCapMap_commute_lower R k 1 (backwardTestCoordinates (j + 1) hf hfc t),
    backwardBesselLower_testCoordinates]
  simpa only [Nat.cast_one, add_sub_cancel_right] using
    backwardCapMap_testCoordinates_ae hf hfc R k j t

/-- Differentiating the lowered capped displacement in time gives the
capped order-one chart of the physical time derivative. -/
theorem hasDerivAt_backwardBesselLower_backwardCapMap_testCoordinates
    {z : ST → ℂ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (R : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ J (backwardCapMap R k (backwardTestCoordinates 2 hz hzc s)))
      (backwardCapMap R k (backwardTestCoordinates 1 (contDiff_backwardTestTimeDeriv hz)
        (hasCompactSupport_backwardTestTimeDeriv hzc) t)) t := by
  simp only [show ∀ x, J (backwardCapMap R k x) = backwardCapMap R k (J x) from
    fun x ↦ (backwardCapMap_commute_lower R k 1 x).symm]
  exact ((backwardCapMap R k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_backwardBesselLower_testCoordinates 2 1 hz hzc t)

/-- The lowered capped velocity chart has the cap multiplier on the
spatial Fourier transform of the physical time derivative. -/
theorem backwardBesselLower_backwardCapMap_testVelocity_ae
    {z : ST → ℂ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (R : ℝ) (k : ℕ) (t : ℝ) :
    (J (backwardCapMap R k (backwardTestCoordinates 1 (contDiff_backwardTestTimeDeriv hz)
      (hasCompactSupport_backwardTestTimeDeriv hzc) t)) : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ backwardCap R k ξ •
        backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) (t, ξ) := by
  rw [show backwardWavePhysicalTimeDerivative z = backwardTestTimeDeriv z from rfl]
  simpa only [zero_add, zpow_zero, mul_one] using
    backwardBesselLower_backwardCapMap_testCoordinates_ae (contDiff_backwardTestTimeDeriv hz)
      (hasCompactSupport_backwardTestTimeDeriv hzc) R k 0 t

private theorem weighted_capped_slice_ae {f : ST → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (U : ℝ → ℝ)
    (R : ℝ) (k : ℕ) (j : ℤ) (t : ℝ) :
    ((U t : ℂ) • backwardCapMap R k (backwardTestCoordinates j hf hfc t) : Lp ℂ 2 (volume : Measure Space))
        =ᵐ[volume] (fun ξ ↦ backwardCappedWeight U j k R (t, ξ) •
          backwardWaveSpatialFourier f (t, ξ)) := by
  filter_upwards [Lp.coeFn_smul (U t : ℂ) (backwardCapMap R k (backwardTestCoordinates j hf hfc t)),
    backwardCapMap_testCoordinates_ae hf hfc R k j t] with ξ hsmul hcap
  rw [hsmul, Pi.smul_apply, hcap]
  change U t • ((backwardCap R k ξ * japaneseBracket ξ ^ j) •
    backwardWaveSpatialFourier f (t, ξ)) = _
  rw [smul_smul]
  congr 1
  simp only [backwardCappedWeight, backwardBracketWeight, backwardCap]
  ring

/-- Weighted time membership of capped chart norms is equivalent to joint
membership of the capped physical Fourier profile. The two norms agree
whenever either membership holds. -/
theorem backwardCappedWeight_time_joint {f : ST → ℂ} {U : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hU : Measurable U)
    (hU₀ : ∀ᵐ t ∂μ[a], 0 ≤ U t) (R : ℝ) (k : ℕ) (j : ℤ) :
    let V := fun t ↦ U t * ‖backwardCapMap R k (backwardTestCoordinates j hf hfc t)‖
    let F := fun q ↦ backwardCappedWeight U j k R q • backwardWaveSpatialFourier f q
    (MemLp V 2 μ[a] → MemLp F 2 (backwardSourceMeasure a) ∧
      lpNorm F 2 (backwardSourceMeasure a) = lpNorm V 2 μ[a]) ∧
    (MemLp F 2 (backwardSourceMeasure a) → MemLp V 2 μ[a] ∧
      lpNorm V 2 μ[a] = lpNorm F 2 (backwardSourceMeasure a)) := by
  intro V F
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]
  have hm : Measurable F :=
    (measurable_backwardCappedWeight hU j k R).smul (measurable_backwardWaveSpatialFourier hf hfc)
  have hs (t : ℝ) : MemLp (fun ξ ↦ F (t, ξ)) 2 volume :=
    (Lp.memLp _).ae_eq (weighted_capped_slice_ae hf hfc U R k j t)
  have hn : (fun t ↦ lpNorm (fun ξ ↦ F (t, ξ)) 2 volume) =ᵐ[μ[a]] V := by
    filter_upwards [hU₀] with t ht
    change lpNorm (fun ξ ↦ F (t, ξ)) 2 volume = U t * _
    rw [← backwardTest_norm_eq_lpNorm_of_ae (weighted_capped_slice_ae hf hfc U R k j t),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
  have heq := congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) hn)
  simp only [toReal_eLpNorm] at heq
  constructor
  · intro htime
    obtain ⟨hF, hN⟩ := memLp_prod_two_and_lpNorm_eq_of_slice hm
      (Filter.Eventually.of_forall hs) (htime.ae_eq hn.symm)
    exact ⟨hF, hN.trans heq⟩
  · intro hF
    obtain ⟨_, hV, hN⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hm hF
    exact ⟨hV.ae_eq hn, heq.symm.trans hN⟩

/-- The lowered chart version of the weighted slice-to-joint identity. This
applies to order two for the field and order one for the time derivative. -/
theorem memLp_lpNorm_backwardCappedWeight_of_lowered_time {f : ST → ℂ}
    {U : ℝ → ℝ} {a : ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hU : Measurable U) (hU₀ : ∀ᵐ t ∂μ[a], 0 ≤ U t) (R : ℝ) (k : ℕ) (j : ℤ)
    (h : MemLp (fun t ↦ U t * ‖backwardCapMap R k
      (J (backwardTestCoordinates (j + 1) hf hfc t))‖) 2 μ[a]) :
    let F := fun q ↦ backwardCappedWeight U j k R q • backwardWaveSpatialFourier f q
    MemLp F 2 (backwardSourceMeasure a) ∧
      lpNorm F 2 (backwardSourceMeasure a) = lpNorm (fun t ↦ U t * ‖backwardCapMap R k
        (J (backwardTestCoordinates (j + 1) hf hfc t))‖) 2 μ[a] := by
  simpa only [backwardBesselLower_testCoordinates, Nat.cast_one, add_sub_cancel_right] using
    (backwardCappedWeight_time_joint hf hfc hU hU₀ R k j).1
      (by simpa only [backwardBesselLower_testCoordinates, Nat.cast_one, add_sub_cancel_right] using h)

/-- The physical source uses the order-zero capped chart and the same joint
measure and time factor as the field and time derivative. -/
theorem backwardCappedWeight_wave_time_joint {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    {z : ST → ℂ} {U : ℝ → ℝ} {a : ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i l, ContDiff ℝ ∞ (d i l)) (b : ℝ)
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (hU : Measurable U) (hU₀ : ∀ᵐ t ∂μ[a], 0 ≤ U t) (R : ℝ) (k : ℕ) :
    let c := backwardHalfDivergenceShift B b
    let F := backwardTestWave B c d z
    let hF := contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB b) hd hz
    let hFc := hasCompactSupport_backwardTestWave B c d hzc
    let v := fun t ↦ U t * ‖backwardCapMap R k (backwardTestCoordinates 0 hF hFc t)‖
    let p := fun q ↦ backwardCappedWeight U 0 k R q • backwardWaveSpatialFourier F q
    (MemLp v 2 μ[a] → MemLp p 2 (backwardSourceMeasure a) ∧
      lpNorm p 2 (backwardSourceMeasure a) = lpNorm v 2 μ[a]) ∧
    (MemLp p 2 (backwardSourceMeasure a) → MemLp v 2 μ[a] ∧
      lpNorm v 2 μ[a] = lpNorm p 2 (backwardSourceMeasure a)) :=
  backwardCappedWeight_time_joint _ _ hU hU₀ R k 0

/-- The cap on the source of the actual scalar test system acts by the
order-zero physical wave profile. -/
theorem backwardCapMap_testSource_wave_ae
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {z : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i l, ContDiff ℝ ∞ (d i l))
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (R b t : ℝ) (k : ℕ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (hmatch : ∀ i x,
      backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ i x,
      backwardBesselPhysicalCoefficient ((β i).constantDeriv t) ((β i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hmetric : ∀ i l x, backwardBesselPhysicalCoefficient ((g i l).constant t) ((g i l).profile t) x =
      (d i l (t, x) : ℂ)) :
    let hzt := contDiff_backwardTestTimeDeriv hz
    let hztc := hasCompactSupport_backwardTestTimeDeriv hzc
    let Z := backwardTestCoordinates 2 hz hzc
    let Zt := backwardTestCoordinates 1 hzt hztc
    let Ztt := backwardTestCoordinates 0 (contDiff_backwardTestTimeDeriv hzt)
      (hasCompactSupport_backwardTestTimeDeriv hztc)
    (backwardCapMap R k (backwardTestSource 1 b β g Z Zt (Ztt t) t) : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ backwardCap R k ξ •
        backwardWaveSpatialFourier (backwardTestWave B (backwardHalfDivergenceShift B b) d z) (t, ξ) := by
  dsimp only
  rw [show (2 : ℤ) = 1 + 1 by decide, show (0 : ℤ) = 1 - 1 by decide,
    backwardTestSource_eq_testCoordinates_wave hB hd hz hzc 1 b t β g hmatch hmatchDeriv hmetric]
  simpa only [sub_self, zpow_zero, mul_one] using
    backwardCapMap_testCoordinates_ae _ _ R k 0 t

/-- The displacement component of the shifted cap energy controls the
physical order-one joint norm with coefficient one. -/
theorem memLp_lpNorm_backwardCappedWeight_field_of_shifted_energy
    {z : ST → ℂ} {U : ℝ → ℝ} {a : ℝ}
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (hU : Measurable U) (hU₀ : ∀ᵐ t ∂μ[a], 0 ≤ U t)
    (R : ℝ) (k : ℕ) (W : ℝ → Lp ℂ 2 (volume : Measure Space)) :
    let Z := backwardTestCoordinates 2 hz hzc
    let P := backwardCapMap R k
    let E := fun t ↦ U t * backwardCapSliceNorm P Z W t
    let F := fun q ↦ backwardCappedWeight U 1 k R q • backwardWaveSpatialFourier z q
    MemLp E 2 μ[a] → MemLp F 2 (backwardSourceMeasure a) ∧
      lpNorm F 2 (backwardSourceMeasure a) ≤ lpNorm E 2 μ[a] := by
  intro Z P E F hE
  let V := fun t ↦ U t * ‖P (J (Z t))‖
  have hm : AEStronglyMeasurable V μ[a] :=
    (hU.mul ((P.continuous.comp ((backwardBesselLower 1).continuous.comp
      (continuous_backwardTestCoordinates 2 hz hzc))).norm.measurable)).aestronglyMeasurable
  have hle : ∀ᵐ t ∂μ[a], ‖V t‖ ≤ E t := by
    filter_upwards [hU₀] with t ht
    rw [show ‖V t‖ = V t from Real.norm_of_nonneg (mul_nonneg ht (norm_nonneg _))]
    change U t * ‖P (J (Z t))‖ ≤ U t * backwardCapSliceNorm P Z W t
    change U t * ‖backwardCapMap R k (J (Z t))‖ ≤
      U t * backwardCapSliceNorm (backwardCapMap R k) Z W t
    rw [backwardCapMap_commute_lower R k 1, backwardCapSliceNorm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) ht
  obtain ⟨hF, hn⟩ := memLp_lpNorm_backwardCappedWeight_of_lowered_time
    hz hzc hU hU₀ R k 1 (hE.mono' hm hle)
  refine ⟨hF, hn.le.trans ?_⟩
  exact ENNReal.toReal_mono hE.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hle)

/-- At a successor cap, shifted time energy gives physical field and velocity
bounds on joint spacetime. The drift and preceding-cap coefficients are
exactly those of the scalar recovery estimate. -/
theorem memLp_lpNorm_backwardCappedWeight_outputs_succ
    {z : ST → ℂ} {H U : ℝ → ℝ} {a : ℝ}
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (hHc : Continuous H) (hH : ∀ t, 0 < H t)
    (hU : Measurable U) (hU₀ : ∀ᵐ t ∂μ[a], 0 ≤ U t)
    (R b : ℝ) (k : ℕ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    {A d M L B : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hβ : ∀ᵐ t ∂μ[a], ∀ i,
      ‖(β i).constant t‖ ≤ M ∧ backwardBesselMoment 2 ((β i).profile t) ≤ M)
    (hcomm : ∀ᵐ t ∂μ[a], ∀ s : ℤ, 1 ≤ s → s ≤ 2 → ∀ i x,
      ‖backwardCapCommutator (backwardCapMap R (k + 1))
        (backwardBesselCoefficient s 0 ((β i).profile t)) x‖ ≤
        backwardCapInputBound (backwardCapMap R (k + 1)) (backwardCapMap R k) L
          (B * H t ^ (-d)) x) :
    let Z := backwardTestCoordinates 2 hz hzc
    let Zt := backwardTestCoordinates 1 (contDiff_backwardTestTimeDeriv hz)
      (hasCompactSupport_backwardTestTimeDeriv hzc)
    let W := backwardTestVelocityLift 1 b β Z Zt
    let V := fun t ↦ U t * H t ^ (-A)
    let E := fun t ↦ V t * backwardCapSliceNorm (backwardCapMap R (k + 1)) Z W t
    let G := fun t ↦ (U t * H t ^ (-(A + d))) * ‖backwardCapMap R k (J (Z t))‖
    let F := fun q ↦ backwardCappedWeight V 1 (k + 1) R q • backwardWaveSpatialFourier z q
    let T := fun q ↦ backwardCappedWeight V 0 (k + 1) R q •
      backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) q
    MemLp E 2 μ[a] → MemLp G 2 μ[a] →
      (MemLp F 2 (backwardSourceMeasure a) ∧
        lpNorm F 2 (backwardSourceMeasure a) ≤ lpNorm E 2 μ[a]) ∧
      (MemLp T 2 (backwardSourceMeasure a) ∧
        lpNorm T 2 (backwardSourceMeasure a) ≤
          (1 + 15 * κ * M + |b| + 3 * κ * L) * lpNorm E 2 μ[a] +
            (3 * κ * B) * lpNorm G 2 μ[a]) := by
  intro Z Zt W V E G F T hE hG
  have hV : Measurable V := hU.mul
    (hHc.rpow_const (fun t ↦ Or.inl (hH t).ne')).measurable
  have hV₀ : ∀ᵐ t ∂μ[a], 0 ≤ V t :=
    hU₀.mono fun t ht ↦ mul_nonneg ht (Real.rpow_nonneg (hH t).le _)
  have hm : AEStronglyMeasurable
      (fun t ↦ V t * ‖backwardCapMap R (k + 1) (J (Zt t))‖) μ[a] :=
    (hV.mul (((backwardCapMap R (k + 1)).continuous.comp
      ((backwardBesselLower 1).continuous.comp
        (continuous_backwardTestCoordinates 1 (contDiff_backwardTestTimeDeriv hz)
          (hasCompactSupport_backwardTestTimeDeriv hzc)))).norm.measurable)).aestronglyMeasurable
  have hcommute (x : Lp ℂ 2 (volume : Measure Space)) :=
    backwardCapMap_commute_lower R (k + 1) 1 x
  have hE' : MemLp (fun t ↦ V t *
      (‖backwardCapMap R (k + 1) (J (Z t))‖ + ‖backwardCapMap R (k + 1) (J (W t))‖)) 2 μ[a] := by
    simpa only [E, backwardCapSliceNorm, ← hcommute] using hE
  obtain ⟨hTm, hTn⟩ := memLp_lpNorm_backwardCap_physicalVelocity_succ
    R b k β Z Zt hM hL hB (Filter.Eventually.of_forall hH) hU₀ hβ hcomm hm hE' hG
  obtain ⟨hjoint, hnorm⟩ := memLp_lpNorm_backwardCappedWeight_of_lowered_time
    (contDiff_backwardTestTimeDeriv hz) (hasCompactSupport_backwardTestTimeDeriv hzc)
    hV hV₀ R (k + 1) 0 hTm
  refine ⟨memLp_lpNorm_backwardCappedWeight_field_of_shifted_energy hz hzc hV hV₀ R (k + 1) W hE,
    hjoint, hnorm.le.trans ?_⟩
  simpa only [E, backwardCapSliceNorm, ← hcommute, zero_add] using hTn

/-- At cap order zero the physical velocity estimate requires only the current
shifted energy and retains the zero-cap recovery coefficient. -/
theorem memLp_lpNorm_backwardCappedWeight_outputs_zero
    {z : ST → ℂ} {U : ℝ → ℝ} {a : ℝ}
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (hU : Measurable U) (hU₀ : ∀ᵐ t ∂μ[a], 0 ≤ U t)
    (R b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    {M : ℝ} (hM : 0 ≤ M)
    (hβ : ∀ᵐ t ∂μ[a], ∀ i,
      ‖(β i).constant t‖ ≤ M ∧ backwardBesselMoment 2 ((β i).profile t) ≤ M) :
    let Z := backwardTestCoordinates 2 hz hzc
    let Zt := backwardTestCoordinates 1 (contDiff_backwardTestTimeDeriv hz)
      (hasCompactSupport_backwardTestTimeDeriv hzc)
    let W := backwardTestVelocityLift 1 b β Z Zt
    let E := fun t ↦ U t * backwardCapSliceNorm (backwardCapMap R 0) Z W t
    let F := fun q ↦ backwardCappedWeight U 1 0 R q • backwardWaveSpatialFourier z q
    let T := fun q ↦ backwardCappedWeight U 0 0 R q •
      backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) q
    MemLp E 2 μ[a] →
      (MemLp F 2 (backwardSourceMeasure a) ∧
        lpNorm F 2 (backwardSourceMeasure a) ≤ lpNorm E 2 μ[a]) ∧
      (MemLp T 2 (backwardSourceMeasure a) ∧
        lpNorm T 2 (backwardSourceMeasure a) ≤ (1 + 15 * κ * M + |b|) * lpNorm E 2 μ[a]) := by
  intro Z Zt W E F T hE
  have hm : AEStronglyMeasurable
      (fun t ↦ U t * ‖backwardCapMap R 0 (J (Zt t))‖) μ[a] :=
    (hU.mul (((backwardCapMap R 0).continuous.comp ((backwardBesselLower 1).continuous.comp
      (continuous_backwardTestCoordinates 1 (contDiff_backwardTestTimeDeriv hz)
        (hasCompactSupport_backwardTestTimeDeriv hzc)))).norm.measurable)).aestronglyMeasurable
  have hE' : MemLp (fun t ↦ U t * (‖J (Z t)‖ + ‖J (W t)‖)) 2 μ[a] := by
    simpa only [E, backwardCapSliceNorm, backwardCapMap_zero, ContinuousLinearMap.id_apply] using hE
  obtain ⟨hTm, hTn⟩ := memLp_lpNorm_backwardCap_physicalVelocity_zero
    (H := fun _ ↦ 1) (A := 0) R b β Z Zt hM
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) hU₀ hβ
    (by simpa only [Real.one_rpow, mul_one] using hm)
    (by simpa only [Real.one_rpow, mul_one] using hE')
  obtain ⟨hjoint, hnorm⟩ := memLp_lpNorm_backwardCappedWeight_of_lowered_time
    (contDiff_backwardTestTimeDeriv hz) (hasCompactSupport_backwardTestTimeDeriv hzc)
    hU hU₀ R 0 0 (by simpa only [Real.one_rpow, mul_one, zero_add] using hTm)
  refine ⟨memLp_lpNorm_backwardCappedWeight_field_of_shifted_energy hz hzc hU hU₀ R 0 W hE,
    hjoint, hnorm.le.trans ?_⟩
  simpa only [E, backwardCapSliceNorm, backwardCapMap_zero, ContinuousLinearMap.id_apply,
    Real.one_rpow, mul_one, zero_add] using hTn

/-- With a continuous time weight, compact smooth tests have both weighted
time and joint spacetime membership, with equality of the two norms. -/
theorem memLp_lpNorm_backwardCappedWeight_test {f : ST → ℂ} {U : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hU : Continuous U) (hU₀ : ∀ᵐ t ∂μ[a], 0 ≤ U t)
    (R : ℝ) (k : ℕ) (j : ℤ) :
    let V := fun t ↦ U t * ‖backwardCapMap R k (backwardTestCoordinates j hf hfc t)‖
    let F := fun q ↦ backwardCappedWeight U j k R q • backwardWaveSpatialFourier f q
    MemLp V 2 μ[a] ∧ MemLp F 2 (backwardSourceMeasure a) ∧
      lpNorm F 2 (backwardSourceMeasure a) = lpNorm V 2 μ[a] := by
  intro V F
  have hc : Continuous V := hU.mul ((backwardCapMap R k).continuous.comp
    (continuous_backwardTestCoordinates j hf hfc)).norm
  have hs : HasCompactSupport V :=
    ((hasCompactSupport_backwardTestCoordinates j hf hfc).comp_left
      (g := fun u ↦ ‖backwardCapMap R k u‖) (by rw [map_zero, norm_zero])).mul_left
  have hm : MemLp V 2 μ[a] := hc.memLp_of_hasCompactSupport hs
  exact ⟨hm, (backwardCappedWeight_time_joint hf hfc hU.measurable hU₀ R k j).1 hm⟩

/-- An estimate for the time L² norms of the physical capped charts transfers
to the joint smooth-test estimate with the same source sum and constant. -/
theorem backwardCappedWeight_wave_gain_of_time_estimate
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {z : ST → ℂ}
    {U : ℝ → ℝ} {V : ℕ → ℝ → ℝ} {a C : ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i l, ContDiff ℝ ∞ (d i l))
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (hU : Continuous U) (hU₀ : ∀ᵐ t ∂μ[a], 0 ≤ U t)
    (hV : ∀ i, Continuous (V i)) (hV₀ : ∀ i, ∀ᵐ t ∂μ[a], 0 ≤ V i t)
    (R b : ℝ) (k : ℕ) :
    let c := backwardHalfDivergenceShift B b
    let hF := contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB b) hd hz
    let hFc := hasCompactSupport_backwardTestWave B c d hzc
    let Z := backwardTestCoordinates 2 hz hzc
    let Zt := backwardTestCoordinates 1 (contDiff_backwardTestTimeDeriv hz)
      (hasCompactSupport_backwardTestTimeDeriv hzc)
    let F := backwardTestCoordinates 0 hF hFc
    let Nt := fun (v : ℝ → ℝ) ↦ lpNorm v 2 μ[a]
    let N := fun (v : ST → ℂ) ↦ lpNorm v 2 (backwardSourceMeasure a)
    Nt (fun t ↦ U t * ‖backwardCapMap R k (J (Z t))‖) +
      Nt (fun t ↦ U t * ‖backwardCapMap R k (J (Zt t))‖) ≤
        C * ∑ i ∈ Finset.range (k + 1), Nt (fun t ↦ V i t * ‖backwardCapMap R i (F t)‖) →
    N (fun q ↦ backwardCappedWeight U 1 k R q • backwardWaveSpatialFourier z q) +
      N (fun q ↦ backwardCappedWeight U 0 k R q •
        backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) q) ≤
        C * ∑ i ∈ Finset.range (k + 1), N (fun q ↦
          backwardCappedWeight (V i) 0 i R q • backwardWaveSpatialFourier (backwardTestWave B c d z) q) := by
  intro c hF hFc Z Zt F Nt N hest
  have hzn := (memLp_lpNorm_backwardCappedWeight_test hz hzc hU hU₀ R k 1).2.2
  have htn := (memLp_lpNorm_backwardCappedWeight_test (contDiff_backwardTestTimeDeriv hz)
    (hasCompactSupport_backwardTestTimeDeriv hzc) hU hU₀ R k 0).2.2
  have hfn (i : ℕ) := (memLp_lpNorm_backwardCappedWeight_test hF hFc (hV i) (hV₀ i) R i 0).2.2
  change lpNorm _ 2 (backwardSourceMeasure a) + lpNorm _ 2 (backwardSourceMeasure a) ≤
    C * ∑ i ∈ Finset.range (k + 1), lpNorm _ 2 (backwardSourceMeasure a)
  rw [hzn, show backwardWavePhysicalTimeDerivative z = backwardTestTimeDeriv z from rfl, htn]
  rw [Finset.sum_congr rfl (fun i _ ↦ hfn i)]
  simpa only [Nt, Z, Zt, F, backwardBesselLower_testCoordinates, Nat.cast_one,
    show (2 : ℤ) - 1 = 1 by decide, sub_self] using hest

end NLW
