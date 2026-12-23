module

public import NLW.Scalar.BackwardAdjointBridge
public import NLW.Scalar.WeightedFourierPhysical

import NLW.Scalar.BackwardBesselEnergyData
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Module

/-! # The localized second time equation of Section 9.3

Time integration by parts is performed on the adjoint test. The spatial
cutoff is moved to that test before applying the wave equation.
-/

public section

noncomputable section

open MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)

/-- Multiplication by a fixed spatial cutoff in the order-`s` Bessel chart. -/
noncomputable def temporalPDECutoff (s : ℤ) (χ₁ : S) : L² →L[ℂ] L² :=
  backwardBesselCoefficient s 0 (𝓕 χ₁)

/-- The cutoff in the Bessel chart reconstructs to multiplication of the spatial
distribution by the physical cutoff. -/
theorem backwardBesselReconstruct_temporalPDECutoff (s : ℤ) (χ₁ : S) (u : L²) :
    backwardBesselReconstruct (s : ℝ) (temporalPDECutoff s χ₁ u) =
      TemperedDistribution.smulLeftCLM ℂ (χ₁ : Space → ℂ)
        (backwardBesselReconstruct (s : ℝ) u) := by
  rw [temporalPDECutoff, backwardBesselReconstruct_coefficient]
  rw [show backwardBesselPhysicalCoefficient 0 (𝓕 χ₁) = (χ₁ : Space → ℂ) by
    funext x
    change (0 : ℂ) + (𝓕⁻ (𝓕 χ₁) : S) x = χ₁ x
    rw [fourierInv_fourier_eq, zero_add]]

private def spatialTest (s : ℝ) (ψ : S) : L² →L[ℝ] ℂ :=
  (((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ).comp
    (TemperedDistribution.besselPotential Space ℂ (-s))).comp
    ((fourierInvCLM ℂ (𝓢'(Space, ℂ))).comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2))).restrictScalars ℝ

private theorem spatialTest_apply (s : ℝ) (ψ : S) (u : L²) :
    spatialTest s ψ u = backwardBesselReconstruct s u ψ := by
  have h : TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (u : 𝓢'(Space, ℂ))) =
      backwardBesselReconstruct s u := by
    apply (TemperedDistribution.besselPotential_neg_apply_eq_iff s _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  change TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (u : 𝓢'(Space, ℂ))) ψ = _
  rw [h]

private theorem cutoff_pair (s : ℤ) (χ₁ ψ : S) (u : L²) :
    spatialTest (s : ℝ) ψ (temporalPDECutoff s χ₁ u) =
      spatialTest (s : ℝ) (SchwartzMap.smulLeftCLM ℂ (χ₁ : Space → ℂ) ψ) u := by
  rw [spatialTest_apply, spatialTest_apply, backwardBesselReconstruct_temporalPDECutoff,
    TemperedDistribution.smulLeftCLM_apply_apply]

private theorem locallyIntegrable_apply {μ : Measure ℝ} {A : ℝ → L² →L[ℂ] L²}
    {u : ℝ → L²} (hA : Continuous A) (hu : LocallyIntegrable u μ) :
    LocallyIntegrable (fun t ↦ A t (u t)) μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hi := hu.integrableOn_isCompact hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  refine (hi.norm.const_mul M).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hi.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with t ht
    exact ((A t).le_opNorm (u t)).trans
      (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))

/-- In the order-two loss chart, the lower-order term from time integration by parts
is the time derivative of `T₁ = 2(T+b)`, lowered once, minus
`T₂ = T' + (T+b)^2 + M` for the principal wave. -/
theorem backwardBesselAdjointC_eq_time_derivative_sub (b t : ℝ)
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (u : L²) :
    backwardBesselAdjointC 0 b v m t u =
      backwardBesselLower 1
        (deriv (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a) t u) -
      (backwardBesselLower 1
          (backwardBesselDrift 0 (fun i ↦ (v i).constantDeriv t)
            (fun i ↦ (v i).profileDeriv t) u) +
        backwardBesselDriftShift (-1) b v t (backwardBesselDriftShift 0 b v t u) +
        backwardBesselDivergence 0 (fun i j ↦ (m i j).constant t)
          (fun i j ↦ (m i j).profile t) u) := by
  have hd : HasDerivAt (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a)
      ((2 : ℂ) • backwardBesselDrift 0 (fun i ↦ (v i).constantDeriv t)
        (fun i ↦ (v i).profileDeriv t)) t :=
    (hasDerivAt_backwardBesselDriftShift 0 b v t).const_smul (2 : ℂ)
  rw [hd.deriv]
  simp only [backwardBesselAdjointC, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, map_smul, zero_sub]
  module

/-- Compact spatial tests recover the Bochner weak second-time equation in any
common Bessel chart. All three time integrals use the same measure. -/
theorem temporal_weak_second_of_compact_spatial_tests {μ : Measure ℝ} {s : ℝ}
    {g h₁ h₂ : ℝ → L²} {φ : ℝ → ℝ}
    (hg : Integrable (fun t ↦ deriv (deriv φ) t • g t) μ)
    (h₁i : Integrable (fun t ↦ deriv φ t • h₁ t) μ)
    (h₂i : Integrable (fun t ↦ φ t • h₂ t) μ)
    (hscalar : ∀ ψ : S, HasCompactSupport (ψ : Space → ℂ) →
      (∫ t, deriv (deriv φ) t • backwardBesselReconstruct s (g t) ψ ∂μ) +
        (∫ t, deriv φ t • backwardBesselReconstruct s (h₁ t) ψ ∂μ) =
          ∫ t, φ t • backwardBesselReconstruct s (h₂ t) ψ ∂μ) :
    (∫ t, deriv (deriv φ) t • g t ∂μ) + (∫ t, deriv φ t • h₁ t ∂μ) =
      ∫ t, φ t • h₂ t ∂μ := by
  apply backwardBesselReconstruct_eq_of_compact_tests (σ := s)
  intro ψ hψ
  simp only [← spatialTest_apply, map_add, ← (spatialTest s ψ).integral_comp_comm hg,
    ← (spatialTest s ψ).integral_comp_comm h₁i,
    ← (spatialTest s ψ).integral_comp_comm h₂i, map_smul]
  simpa only [← spatialTest_apply] using hscalar ψ hψ

private theorem test_integral_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} {p : ℝ → ℝ} {u : ℝ → E} (hp : tsupport p ⊆ Ioi a) :
    (∫ t in Ioi a, p t • u t) = ∫ t, p t • u t := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hp h)), zero_smul]

/-- The distributional wave equation on the open time tail and a spatial region containing the
support of the cutoff gives the Bochner identity `g'' = h₁' + h₂` in the order-minus-two Bessel
chart. Here `w` is in the order-zero chart and `F` in the order-minus-two chart. The three fields
represent `χ₁ w`, `−χ₁ T₁ w`, and `χ₁ (F + (∂_τ T₁) w − T₂ w − h⁻² 𝒱 w)` when `b = −c_δ` and the
potential is `𝒱₁ + h⁻² 𝒱`. The potential is supplied by its constant part and Schwartz Fourier
profile, and `T₂` includes `𝒱₁`. -/
theorem temporalPDE_weak_second
    {a b : ℝ} {Ω : Set Space} {w F : ℝ → L²} {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (χ₁ : S) (hχ₁ : tsupport (χ₁ : Space → ℂ) ⊆ Ω) {Vconst : ℝ → ℂ} {Vprofile : ℝ → S}
    (hVconst : Continuous Vconst) (hVprofile : Continuous Vprofile)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hhalf : ∀ t x, c (t, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (t, y) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 - b)
    (hhalfDeriv : ∀ t x, fderiv ℝ c (t, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (t, y) (1, 0)) i) x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2)
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hw : LocallyIntegrable w (volume.restrict (Ioi a)))
    (hF : LocallyIntegrable F (volume.restrict (Ioi a)))
    (hweak : ∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
      tsupport p ⊆ Ioi a ×ˢ Ω →
      (∫ t in Ioi a, backwardBesselReconstruct 0 (w t)
        (backwardTestWave_schwartzSlice hB hc hd hp hpc t)) =
      ∫ t in Ioi a, backwardBesselReconstruct (-2)
        (F t - backwardBesselCoefficient (-2) (Vconst t) (Vprofile t) (backwardBesselLower 2 (w t)))
        (weightedPhysicalTestSlice p hp hpc t)) :
    let g := fun t ↦ temporalPDECutoff (-2) χ₁ (backwardBesselLower 2 (w t))
    let h₁ := fun t ↦ temporalPDECutoff (-2) χ₁ (backwardBesselWeakAdjointB 0 b v t (w t))
    let h₂ := fun t ↦ temporalPDECutoff (-2) χ₁
      (F t - backwardBesselCoefficient (-2) (Vconst t) (Vprofile t) (backwardBesselLower 2 (w t)) +
        backwardBesselAdjointC 0 b v m t (w t))
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv (deriv φ) t • g t) + (∫ t, deriv φ t • h₁ t) =
        ∫ t, φ t • h₂ t := by
  intro g h₁ h₂ φ hφ hφc hφs
  let μ : Measure ℝ := volume.restrict (Ioi a)
  let U t := backwardBesselLower 2 (w t)
  let J t := backwardBesselWeakAdjointB 0 b v t (w t)
  let K t := backwardBesselAdjointC 0 b v m t (w t)
  let R t := F t - backwardBesselCoefficient (-2) (Vconst t) (Vprofile t) (U t)
  have hφd := (contDiff_infty_iff_deriv.mp hφ).2
  have hφdd := (contDiff_infty_iff_deriv.mp hφd).2
  rw [← test_integral_Ioi (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hφs)),
    ← test_integral_Ioi (tsupport_deriv_subset.trans hφs), ← test_integral_Ioi hφs]
  have hU : LocallyIntegrable U μ := locallyIntegrable_apply continuous_const hw
  have hJ : LocallyIntegrable J μ :=
    locallyIntegrable_apply (continuous_backwardBesselWeakAdjointB 0 b v) hw
  have hK : LocallyIntegrable K μ :=
    locallyIntegrable_apply (continuous_backwardBesselAdjointC 0 b v m) hw
  have hR : LocallyIntegrable R μ :=
    hF.sub (locallyIntegrable_apply
      (continuous_backwardBesselCoefficient_of_profiles (-2) hVconst hVprofile) hU)
  have hUi := hU.integrable_smul_left_of_hasCompactSupport hφdd.continuous hφc.deriv.deriv
  have hJi := hJ.integrable_smul_left_of_hasCompactSupport hφd.continuous hφc.deriv
  have hKi := hK.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  have hRi := hR.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  apply temporal_weak_second_of_compact_spatial_tests (s := -2)
    ((locallyIntegrable_apply continuous_const hU).integrable_smul_left_of_hasCompactSupport
      hφdd.continuous hφc.deriv.deriv)
    ((locallyIntegrable_apply continuous_const hJ).integrable_smul_left_of_hasCompactSupport
      hφd.continuous hφc.deriv)
    ((locallyIntegrable_apply continuous_const (hR.add hK)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc)
  intro ψ hψ
  let ψ₀ := SchwartzMap.smulLeftCLM ℂ (χ₁ : Space → ℂ) ψ
  have hψ₀eval : (ψ₀ : Space → ℂ) = fun x ↦ χ₁ x * ψ x :=
    funext (SchwartzMap.smulLeftCLM_apply_apply χ₁.hasTemperateGrowth ψ)
  have hψ₀ : HasCompactSupport (ψ₀ : Space → ℂ) := by
    rw [hψ₀eval]
    exact hψ.mul_left
  have hψ₀s : tsupport (ψ₀ : Space → ℂ) ⊆ Ω := by
    rw [hψ₀eval]
    exact (tsupport_smul_subset_left (χ₁ : Space → ℂ) (ψ : Space → ℂ)).trans hχ₁
  let p := backwardProductTest φ ψ₀
  obtain ⟨hp, hpc⟩ := backwardProductTest_smooth_compact hφ hφc (ψ₀.smooth ⊤) hψ₀
  have hps : tsupport p ⊆ Ioi a ×ˢ Ω := by
    apply (closure_minimal (t := tsupport φ ×ˢ tsupport (ψ₀ : Space → ℂ)) _
      (isClosed_closure.prod isClosed_closure)).trans (prod_mono hφs hψ₀s)
    intro q hq
    refine ⟨subset_tsupport φ ?_, subset_tsupport (ψ₀ : Space → ℂ) ?_⟩
    · exact fun h ↦ hq (show φ q.1 • ψ₀ q.2 = 0 by rw [h, zero_smul])
    · exact fun h ↦ hq (show φ q.1 • ψ₀ q.2 = 0 by rw [h, smul_zero])
  have hEq := hweak p hp hpc hps
  have hwave (t : ℝ) :
      backwardTestWave_schwartzSlice hB hc hd hp hpc t =
        deriv (deriv φ) t • ψ₀ + deriv φ t • backwardBesselAdjointTestB b v t ψ₀ -
          φ t • backwardBesselAdjointTestC b v m t ψ₀ := by
    ext x
    rw [backwardTestWave_schwartzSlice_apply]
    exact backwardTestWave_product_eq_adjointTests v m b hB hc hd hmatch hmatchDeriv
      hhalf hhalfDeriv hmetric hφ ψ₀ t x
  have hslice (t : ℝ) : weightedPhysicalTestSlice p hp hpc t = φ t • ψ₀ := by
    ext x
    rfl
  have hzero (t : ℝ) : backwardBesselReconstruct (-2) (U t) = backwardBesselReconstruct 0 (w t) := by
    simpa only [Nat.cast_ofNat, zero_sub] using backwardBesselReconstruct_lower 0 2 (w t)
  have hfirst (t : ℝ) :
      backwardBesselReconstruct (-2) (J t) ψ₀ =
        backwardBesselReconstruct 0 (w t) (backwardBesselAdjointTestB b v t ψ₀) := by
    simpa only [Int.reduceSub, Int.cast_neg, Int.cast_ofNat, Int.cast_zero] using
      backwardBesselReconstruct_weakAdjointB_apply 0 b v t (w t) ψ₀
  have hsecond (t : ℝ) :
      backwardBesselReconstruct (-2) (K t) ψ₀ =
        backwardBesselReconstruct 0 (w t) (backwardBesselAdjointTestC b v m t ψ₀) := by
    simpa only [Int.reduceSub, Int.cast_neg, Int.cast_ofNat, Int.cast_zero] using
      backwardBesselReconstruct_adjointC_apply 0 b v m t (w t) ψ₀
  have hsmul (D : 𝓢'(Space, ℂ)) (r : ℝ) (f : S) : D (r • f) = r • D f := by
    rw [← algebraMap_smul ℂ r f, map_smul]
    rfl
  simp only [hwave, hslice, map_sub, map_add, hsmul, ← hfirst, ← hsecond] at hEq
  simp only [← hzero, ← spatialTest_apply] at hEq
  let P := spatialTest (-2) ψ₀
  change (∫ t, deriv (deriv φ) t • P (U t) + deriv φ t • P (J t) -
    φ t • P (K t) ∂μ) = (∫ t, φ t • P (R t) ∂μ) at hEq
  simp only [← P.map_smul] at hEq
  have hPi₀ := P.integrable_comp hUi
  have hPi₁ := P.integrable_comp hJi
  have hPi₂ := P.integrable_comp hKi
  have hPiR := P.integrable_comp hRi
  have hPi₀₁ : Integrable (fun t ↦ P (deriv (deriv φ) t • U t) + P (deriv φ t • J t)) μ :=
    hPi₀.add hPi₁
  rw [integral_sub hPi₀₁ hPi₂, integral_add hPi₀ hPi₁, sub_eq_iff_eq_add] at hEq
  have hcut (u : L²) : spatialTest (-2) ψ (temporalPDECutoff (-2) χ₁ u) = P u := by
    simpa only [Int.cast_neg, Int.cast_ofNat] using cutoff_pair (-2) χ₁ ψ u
  simp only [← spatialTest_apply, hcut]
  simpa only [Pi.add_apply, ← P.map_smul, smul_add, map_add, integral_add hPiR hPi₂] using hEq

end NLW
