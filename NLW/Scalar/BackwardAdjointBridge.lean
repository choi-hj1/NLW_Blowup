module

public import NLW.Scalar.BackwardAdjointTests
public import NLW.Scalar.BackwardBesselTestPair
public import NLW.Scalar.BackwardProductTests

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # From orthogonality of backward wave tests to the vector weak equation -/

public section

noncomputable section

open MeasureTheory FourierTransform LineDeriv Filter
open scoped ComplexConjugate ContDiff ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem backwardBesselPhysicalCoefficient_temperate (c : ℂ) (a : S) :
    (backwardBesselPhysicalCoefficient c a).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const c).add (𝓕⁻ a : S).hasTemperateGrowth

private theorem backwardBesselTestDrift_pointwise
    {B : Space → Space} {c : Fin 3 → ℂ} {a : Fin 3 → S}
    (hB : Differentiable ℝ B)
    (hmatch : ∀ i x, backwardBesselPhysicalCoefficient (c i) (a i) x = (B x i : ℂ))
    (χ : S) (x : Space) :
    backwardBesselTestDrift c a χ x =
      fderiv ℝ χ x (B x) +
        ((∑ i : Fin 3, fderiv ℝ (fun y ↦ B y i) x e[i]) / 2) • χ x := by
  have hprod (i : Fin 3) :
      (SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c i) (a i)) χ :
        Space → ℂ) = fun y ↦ B y i • χ y := by
    funext y
    rw [SchwartzMap.smulLeftCLM_apply_apply (backwardBesselPhysicalCoefficient_temperate _ _),
      hmatch, Complex.real_smul, smul_eq_mul]
  have hterm (i : Fin 3) :
      fderiv ℝ (fun y ↦ B y i • χ y) x e[i] =
        B x i • fderiv ℝ χ x e[i] + fderiv ℝ (fun y ↦ B y i) x e[i] • χ x := by
    have hd : DifferentiableAt ℝ (fun y ↦ B y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hB x)
    have he := (hd.hasFDerivAt.smul (χ.hasFDerivAt x)).fderiv
    exact congrArg (fun D : Space →L[ℝ] ℂ ↦ D e[i]) he
  have hbasis : ∑ i : Fin 3, B x i • e[i] = B x :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr (B x)
  have hsum : ∑ i : Fin 3, B x i • fderiv ℝ χ x e[i] = fderiv ℝ χ x (B x) := by
    calc
      _ = fderiv ℝ χ x (∑ i : Fin 3, B x i • e[i]) := by simp only [map_sum, map_smul]
      _ = _ := by rw [hbasis]
  have hd (i : Fin 3) :
      (lineDerivOpCLM ℂ S e[i]
        (SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c i) (a i)) χ)) x =
      B x i • fderiv ℝ χ x e[i] + fderiv ℝ (fun y ↦ B y i) x e[i] • χ x := by
    rw [lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hprod, hterm]
  have hm (i : Fin 3) :
      (SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c i) (a i))
        (lineDerivOpCLM ℂ S e[i] χ)) x = B x i • fderiv ℝ χ x e[i] := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (backwardBesselPhysicalCoefficient_temperate _ _),
      hmatch, lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      Complex.real_smul, smul_eq_mul]
  simp only [backwardBesselTestDrift, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, hm, hd]
  have hcast : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, smul_eq_mul, ← Complex.real_smul]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, hsum]
  module

private theorem backwardBesselTestDivergence_pointwise
    {b : Fin 3 → Fin 3 → ST → ℝ} {c : Fin 3 → Fin 3 → ℂ} {a : Fin 3 → Fin 3 → S} (s : ℝ)
    (hmatch : ∀ i k x, backwardBesselPhysicalCoefficient (c i k) (a i k) x = (b i k (s, x) : ℂ))
    (χ : S) (x : Space) :
    backwardBesselTestDivergence c a χ x = backwardSpatialDivergence b χ (s, x) := by
  have hflux (i k : Fin 3) :
      (SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c i k) (a i k))
        (lineDerivOpCLM ℂ S e[k] χ) : Space → ℂ) =
      fun y ↦ b i k (s, y) • fderiv ℝ χ y e[k] := by
    funext y
    rw [SchwartzMap.smulLeftCLM_apply_apply (backwardBesselPhysicalCoefficient_temperate _ _),
      hmatch, lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul, smul_eq_mul]
  simp only [backwardBesselTestDivergence, FunLike.coe_neg, Pi.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.comp_apply, lineDerivOpCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, backwardSpatialDivergence]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [← EuclideanSpace.basisFun_apply (Fin 3) ℝ]
  have hf (k : Fin 3) :
      (SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c i k) (a i k))
        (∂_{e[k]} χ) : Space → ℂ) =
      fun y ↦ b i k (s, y) • fderiv ℝ χ y e[k] :=
    hflux i k
  simp_rw [hf]
  have hd (k : Fin 3) :
      DifferentiableAt ℝ (fun y : Space ↦ b i k (s, y) • fderiv ℝ χ y e[k]) x := by
    rw [← hflux i k]
    exact SchwartzMap.differentiableAt _
  rw [show (fun y : Space ↦ ∑ k : Fin 3, b i k (s, y) • fderiv ℝ χ y e[k]) =
    ∑ k : Fin 3, fun y : Space ↦ b i k (s, y) • fderiv ℝ χ y e[k] from
    by funext y; simp only [Finset.sum_apply],
    fderiv_sum (fun k _ ↦ hd k)]
  simp only [FunLike.coe_sum, Finset.sum_apply]

variable (v : Fin 3 → BackwardBesselCoefficientFamily)
variable (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)

private theorem backwardBesselTestDriftShift_pointwise {B : ST → Space} {c : ST → ℝ} (b s : ℝ)
    (hB : Differentiable ℝ (fun x : Space ↦ B (s, x)))
    (hmatch : ∀ i x,
      backwardBesselPhysicalCoefficient ((v i).constant s) ((v i).profile s) x = (B (s, x) i : ℂ))
    (hc : ∀ x, c (s, x) = (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x e[i]) / 2 - b)
    (χ : S) (x : Space) :
    backwardBesselTestDriftShift b v s χ x = backwardSpatialTransport B c χ (s, x) := by
  simp only [backwardBesselTestDriftShift, ContinuousLinearMap.id_apply, smul_apply, sub_apply,
    backwardSpatialTransport, hc, sub_smul]
  rw [backwardBesselTestDrift_pointwise hB hmatch,
    show (b : ℂ) • χ x = b • χ x by rw [smul_eq_mul, Complex.real_smul]]
  abel

/-- The first-order transpose test and the negative zeroth-time transpose test
are the two spatial coefficients in the product-test wave expansion. -/
theorem backwardTestWave_product_eq_adjointTests {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ} (b : ℝ)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hmatch : ∀ s i x,
      backwardBesselPhysicalCoefficient ((v i).constant s) ((v i).profile s) x = (B (s, x) i : ℂ))
    (hmatchDeriv : ∀ s i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv s) ((v i).profileDeriv s) x =
        ((fderiv ℝ B (s, x) (1, 0)) i : ℂ))
    (hhalf : ∀ s x, c (s, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x e[i]) / 2 - b)
    (hhalfDeriv : ∀ s x, fderiv ℝ c (s, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (s, y) (1, 0)) i) x e[i]) / 2)
    (hmetric : ∀ s i j x,
      backwardBesselPhysicalCoefficient ((g j i).constant s) ((g j i).profile s) x =
        (d i j (s, x) : ℂ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (χ : S) (s : ℝ) (x : Space) :
    backwardTestWave B c d (backwardProductTest φ χ) (s, x) =
      (deriv (deriv φ) s • χ +
        deriv φ s • backwardBesselAdjointTestB b v s χ -
        φ s • backwardBesselAdjointTestC b v g s χ) x := by
  have hbs : Differentiable ℝ (fun x : Space ↦ B (s, x)) :=
    (hB.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hdB : ContDiff ℝ ∞ (fun p : ST ↦ fderiv ℝ B p (1, 0)) :=
    (hB.fderiv_right (by simp)).clm_apply contDiff_const
  have hbt : Differentiable ℝ (fun x : Space ↦ fderiv ℝ B (s, x) (1, 0)) :=
    (hdB.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hS (ψ : S) (y : Space) :
      backwardBesselTestDriftShift b v s ψ y = backwardSpatialTransport B c ψ (s, y) :=
    backwardBesselTestDriftShift_pointwise v b s hbs (hmatch s) (hhalf s) ψ y
  have hS2 (y : Space) :
      backwardBesselTestDriftShift b v s (backwardBesselTestDriftShift b v s χ) y =
        backwardSpatialTransport B c (fun x ↦ backwardSpatialTransport B c χ (s, x)) (s, y) := by
    rw [hS, show (backwardBesselTestDriftShift b v s χ : Space → ℂ) =
      (fun x ↦ backwardSpatialTransport B c χ (s, x)) from funext (hS χ)]
  have hDt :
      backwardBesselTestDrift (fun i ↦ (v i).constantDeriv s) (fun i ↦ (v i).profileDeriv s) χ x =
        backwardSpatialTransport (fun p ↦ fderiv ℝ B p (1, 0))
          (fun p ↦ fderiv ℝ c p (1, 0)) χ (s, x) := by
    rw [backwardBesselTestDrift_pointwise hbt (hmatchDeriv s), backwardSpatialTransport, hhalfDeriv]
  have hM := backwardBesselTestDivergence_pointwise s (hmetric s) χ x
  rw [backwardTestWave_product hB hc hd hφ (χ.smooth ⊤)]
  simp only [backwardBesselAdjointTestB, backwardBesselAdjointTestC, FunLike.coe_neg,
    Pi.neg_apply, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, hS2, hS, hDt, hM]
  module

private theorem integrable_reconstruct_test {F : ℝ → L²} {σ : ℝ} (χ : S)
    (hF : Integrable F) :
    Integrable (fun t ↦ backwardBesselReconstruct σ (F t) χ) := by
  let P : L² →L[ℂ] 𝓢'(Space, ℂ) :=
    (TemperedDistribution.besselPotential Space ℂ (-σ)).comp
      ((fourierInvCLM ℂ (𝓢'(Space, ℂ))).comp
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2))
  let Q := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ χ).comp P
  have he (z : L²) : P z = backwardBesselReconstruct σ z := by
    change TemperedDistribution.besselPotential Space ℂ (-σ) (𝓕⁻ (z : 𝓢'(Space, ℂ))) = _
    apply (TemperedDistribution.besselPotential_neg_apply_eq_iff σ _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  have hQ (z : L²) : Q z = backwardBesselReconstruct σ z χ := by
    simp only [Q, ContinuousLinearMap.comp_apply, PointwiseConvergenceCLM.evalCLM_apply, he]
    rfl
  simpa only [hQ] using Q.integrable_comp hF

private theorem reconstruct_test_real_smul (σ r : ℝ) (z : L²) (χ : S) :
    backwardBesselReconstruct σ (r • z) χ = r • backwardBesselReconstruct σ z χ := by
  have he (u : L²) : backwardBesselReconstruct σ u =
      TemperedDistribution.besselPotential Space ℂ (-σ) (𝓕⁻ (u : 𝓢'(Space, ℂ))) := by
    symm
    apply (TemperedDistribution.besselPotential_neg_apply_eq_iff σ _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  have hco (u : L²) : (u : 𝓢'(Space, ℂ)) = Lp.toTemperedDistributionCLM ℂ volume 2 u :=
    (Lp.toTemperedDistributionCLM_apply u).symm
  simp only [he, hco]
  rw [← algebraMap_smul ℂ r z, map_smul, FourierTransform.fourierInv_smul, map_smul]
  rfl

private theorem locallyIntegrable_adjoint_clm {F : ℝ → L²} {D : ℝ → L² →L[ℂ] L²}
    (hF : LocallyIntegrable F) (hD : Continuous D) :
    LocallyIntegrable (fun t ↦ D t (F t)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hFK := hF.integrableOn_isCompact hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  refine (hFK.norm.const_mul M).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hD.aestronglyMeasurable.prodMk hFK.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with t ht
    exact ((D t).le_opNorm (F t)).trans
      (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))

private theorem continuous_adjoint_restrict {D : ℝ → L² →L[ℂ] L²} (hD : Continuous D) :
    Continuous (fun s ↦ (D s).restrictScalars ℝ) :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ L² L² ℝ ℝ).continuous.comp hD

section Weak

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
local notation "Z" => backwardOrthogonalBesselSlice h δ γ A t
local notation "D" => backwardOrthogonalDistribution h δ γ A t
local notation "W" => backwardWaveWeight h δ γ A t

/-- Orthogonality to the encoded backward wave yields the vector second-time weak
equation in the order-minus-five Bessel chart. The coefficient identities concern
the physical drift, shifted half divergence, their time derivatives, and the transposed
matrix. For symmetric coefficients the matrix identity is the usual reconstruction. -/
theorem backwardOrthogonal_weak_second_of_wave {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ} (b : ℝ)
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hmatch : ∀ s i x,
      backwardBesselPhysicalCoefficient ((v i).constant s) ((v i).profile s) x = (B (s, x) i : ℂ))
    (hmatchDeriv : ∀ s i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv s) ((v i).profileDeriv s) x =
        ((fderiv ℝ B (s, x) (1, 0)) i : ℂ))
    (hhalf : ∀ s x, c (s, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x e[i]) / 2 - b)
    (hhalfDeriv : ∀ s x, fderiv ℝ c (s, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (s, y) (1, 0)) i) x e[i]) / 2)
    (hmetric : ∀ s i j x,
      backwardBesselPhysicalCoefficient ((g j i).constant s) ((g j i).profile s) x =
        (d i j (s, x) : ℂ))
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a) (u : Lp ℂ 2 (backwardSourceMeasure a))
    (L : (ST → ℂ) → ℝ → S)
    (hWave : ∀ z : ST → ℂ, ContDiff ℝ ∞ z → HasCompactSupport z →
      ∀ s x, L z s x = backwardTestWave B c d z (s, x))
    (hL : ∀ z : ST → ℂ, ContDiff ℝ ∞ z → HasCompactSupport z →
      MemLp (backwardEncode W 1 (fun p ↦ (𝓕 (L z p.1) : S) p.2)) 2 (backwardSourceMeasure a))
    (hu : ∀ z hz hzc, inner ℂ u ((hL z hz hzc).toLp
      (backwardEncode W 1 (fun p ↦ (𝓕 (L z p.1) : S) p.2))) = 0) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ s, deriv (deriv φ) s • backwardBesselLower 2 (Z u s)) +
        (∫ s, deriv φ s • backwardBesselWeakAdjointB (-3) b v s (Z u s)) =
          ∫ s, φ s • backwardBesselAdjointC (-3) b v g s (Z u s) := by
  have hz := locallyIntegrable_backwardOrthogonalBesselSlice (γ := γ) hh hδ ht hA ha u
  have hbc := continuous_backwardBesselWeakAdjointB (-3) b v
  have hcc := continuous_backwardBesselAdjointC (-3) b v g
  apply backwardOrthogonal_weak_second_of_compact_spatial_tests hh hδ ht hA ha u
    (B := fun s ↦ (backwardBesselWeakAdjointB (-3) b v s).restrictScalars ℝ)
    (C := fun s ↦ (backwardBesselAdjointC (-3) b v g s).restrictScalars ℝ)
    (continuous_adjoint_restrict hbc) (continuous_adjoint_restrict hcc)
  intro φ hφ hφc χ hχc
  let p := backwardProductTest φ χ
  obtain ⟨hp, hpc⟩ := backwardProductTest_smooth_compact hφ hφc (χ.smooth ⊤) hχc
  let pconj : ST → ℂ := fun q ↦ conj (p q)
  have hpconj : ContDiff ℝ ∞ pconj := (conj_backward_test hp).1
  have hpconjc : HasCompactSupport pconj := by
    change IsCompact (closure (Function.support (fun q ↦ conj (p q))))
    rw [(conj_backward_test hp).2]
    exact hpc
  obtain ⟨_, hzero⟩ := backwardOrthogonal_weak_adjoint_distribution ht hA u L hL hu pconj
    hpconj hpconjc
  have hconj (s : ℝ) :
      (L pconj s).postcompCLM Complex.conjCLE.toContinuousLinearMap = L p s := by
    ext x
    simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply]
    rw [hWave pconj hpconj hpconjc, hWave p hp hpc]
    change conj (backwardTestWave B c d (fun q ↦ conj (p q)) (s, x)) = _
    rw [backwardTestWave_conj]
    exact star_star _
  simp only [hconj, Complex.star_def, integral_conj] at hzero
  have hzero' : (∫ s, D u s (L p s)) = 0 := (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hzero
  have hprod (s : ℝ) : L p s =
      deriv (deriv φ) s • χ + deriv φ s • backwardBesselAdjointTestB b v s χ -
        φ s • backwardBesselAdjointTestC b v g s χ := by
    ext x
    rw [hWave _ hp hpc]
    exact backwardTestWave_product_eq_adjointTests v g b hB hc hd hmatch hmatchDeriv
      hhalf hhalfDeriv hmetric hφ χ s x
  have hpair (s : ℝ) : D u s (L p s) =
      deriv (deriv φ) s • D u s χ +
        deriv φ s • backwardBesselReconstruct (-5) (backwardBesselWeakAdjointB (-3) b v s (Z u s)) χ -
        φ s • backwardBesselReconstruct (-5) (backwardBesselAdjointC (-3) b v g s (Z u s)) χ := by
    have hs (r : ℝ) (w : S) : D u s (r • w) = r • D u s w := by
      rw [← algebraMap_smul ℂ r w, map_smul]
      rfl
    rw [hprod, map_sub, map_add, hs, hs, hs,
      ← backwardBesselReconstruct_orthogonal_slice u s,
      backwardBesselReconstruct_negFive_weakAdjointB_apply,
      backwardBesselReconstruct_negFive_adjointC_apply]
  have hφd := (contDiff_infty_iff_deriv.mp hφ).2
  have hφdd := (contDiff_infty_iff_deriv.mp hφd).2
  have h0 := integrable_reconstruct_test (σ := -3) χ
    (hz.integrable_smul_left_of_hasCompactSupport hφdd.continuous hφc.deriv.deriv)
  have h1 := integrable_reconstruct_test (σ := -5) χ
    ((locallyIntegrable_adjoint_clm hz hbc).integrable_smul_left_of_hasCompactSupport
      hφd.continuous hφc.deriv)
  have h2 := integrable_reconstruct_test (σ := -5) χ
    ((locallyIntegrable_adjoint_clm hz hcc).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc)
  simp only [reconstruct_test_real_smul, backwardBesselReconstruct_orthogonal_slice] at h0 h1 h2
  let F₀ (s : ℝ) := deriv (deriv φ) s • D u s χ
  let F₁ (s : ℝ) := deriv φ s • backwardBesselReconstruct (-5)
    (backwardBesselWeakAdjointB (-3) b v s (Z u s)) χ
  let F₂ (s : ℝ) := φ s • backwardBesselReconstruct (-5)
    (backwardBesselAdjointC (-3) b v g s (Z u s)) χ
  have hF₀ : Integrable F₀ := h0
  have hF₁ : Integrable F₁ := h1
  have hF₂ : Integrable F₂ := h2
  simp only [hpair] at hzero'
  change (∫ s, (F₀ + F₁) s - F₂ s) = 0 at hzero'
  rw [integral_sub (hF₀.add hF₁) hF₂] at hzero'
  change (∫ s, F₀ s + F₁ s) - (∫ s, F₂ s) = 0 at hzero'
  rw [integral_add hF₀ hF₁] at hzero'
  exact sub_eq_zero.mp hzero'

end Weak

end NLW
