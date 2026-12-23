module

public import NLW.Angular.DyadicOperators
public import NLW.Angular.FourierModulation
public import NLW.Angular.KernelCommutator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Normed.Group.InfiniteSum
import NLW.Angular.LowModulation
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The low-modulation commutator budget -/

public section

open MeasureTheory FourierTransform
open scoped Convolution ENNReal NNReal SchwartzMap FourierTransform

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation:67 K " ⋆ₘ " v:66 => K ⋆[ContinuousLinearMap.mul ℂ ℂ] v

private theorem memLp_two_convolution_schwartz_of_integrable
    (K : 𝓢(Space, ℂ)) {v : Space → ℂ} (hv : Integrable v) :
    MemLp ((K : Space → ℂ) ⋆ₘ v) 2 volume := by
  let f := (K : Space → ℂ) ⋆ₘ v
  have hf : Integrable f := K.integrable.integrable_convolution _ hv
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 K * ∫ z : Space, ‖v z‖
  have hM (x : Space) : ‖f x‖ ≤ M := by
    change ‖((K : Space → ℂ) ⋆ₘ v) x‖ ≤ M
    rw [convolution_mul]
    calc
      _ ≤ ∫ z, SchwartzMap.seminorm ℝ 0 0 K * ‖v (x - z)‖ :=
        norm_integral_le_of_norm_le ((hv.norm.comp_sub_left x).const_mul _)
          (.of_forall fun z ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (K.norm_le_seminorm ℝ z) (norm_nonneg _))
      _ = M := by
        rw [integral_const_mul]
        exact congrArg (fun r : ℝ ↦ SchwartzMap.seminorm ℝ 0 0 K * r)
          (integral_sub_left_eq_self (fun z : Space ↦ ‖v z‖) volume x)
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 ?_
  refine (hf.norm.const_mul M).mono' (hf.aestronglyMeasurable.norm.pow 2)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private theorem coe_boundedFourierMultiplierL2_kernel_of_integrable
    (χ : 𝓢(Space, ℂ)) {D : ℝ} (hχ : ∀ ξ, ‖χ ξ‖ ≤ D) (v : L²)
    (hv : Integrable (v : Space → ℂ)) :
    (boundedFourierMultiplierL2 χ χ.continuous.measurable hχ v : Space → ℂ) =ᵐ[volume]
      ((↑(𝓕⁻ χ : 𝓢(Space, ℂ)) : Space → ℂ) ⋆ₘ (v : Space → ℂ)) := by
  let K : 𝓢(Space, ℂ) := 𝓕⁻ χ
  let f := (K : Space → ℂ) ⋆ₘ (v : Space → ℂ)
  have hf : Integrable f := K.integrable.integrable_convolution _ hv
  let w : L² := (memLp_two_convolution_schwartz_of_integrable K hv).toLp f
  have hw : (w : Space → ℂ) =ᵐ[volume] f :=
    (memLp_two_convolution_schwartz_of_integrable K hv).coeFn_toLp
  have heq : boundedFourierMultiplierL2 χ χ.continuous.measurable hχ v = w := by
    apply (Lp.fourierTransformₗᵢ Space ℂ).injective
    apply Lp.ext
    filter_upwards [coeFn_fourier_boundedFourierMultiplierL2 χ χ.continuous.measurable hχ v,
      coe_fourier_eq_fourier_integral_ae v hv,
      coe_fourier_eq_fourier_integral_ae w (hf.congr hw.symm)] with ξ h₁ h₂ h₃
    change (𝓕 (boundedFourierMultiplierL2 χ χ.continuous.measurable hχ v) : L²) ξ =
      (𝓕 w : L²) ξ
    rw [h₁, h₂, h₃, Real.fourier_congr_ae hw]
    change χ ξ * 𝓕 (v : Space → ℂ) ξ = 𝓕 ((K : Space → ℂ) ⋆ₘ (v : Space → ℂ)) ξ
    rw [Real.fourier_mul_convolution_eq K.integrable hv, ← SchwartzMap.fourier_coe,
      show 𝓕 K = χ from fourier_fourierInv_eq χ]
  rw [heq]
  exact hw

/-- The commutator of a Schwartz Fourier cutoff with a bounded Lipschitz coefficient
has operator norm bounded by the Lipschitz constant times the kernel's absolute first moment. -/
theorem norm_schwartz_multiplier_commutator_le
    (χ : 𝓢(Space, ℂ)) {D : ℝ} (hχ : ∀ ξ, ‖χ ξ‖ ≤ D)
    {a : Space → ℂ} {C B : ℝ≥0} (ha : LipschitzWith C a) (hB : ∀ x, ‖a x‖ ≤ B) :
    ‖coefficientCommutatorL2CLM (boundedFourierMultiplierL2 χ χ.continuous.measurable hχ)
      a ha.continuous.measurable hB‖ ≤
      (∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖) * (C : ℝ) := by
  let K : 𝓢(Space, ℂ) := 𝓕⁻ χ
  let A := boundedFourierMultiplierL2 χ χ.continuous.measurable hχ
  let M := coefficientCommutatorL2CLM A a ha.continuous.measurable hB
  let m : ℝ := (C : ℝ) * ∫ z : Space, ‖z‖ * ‖K z‖
  change ‖M‖ ≤ _
  rw [mul_comm]
  change ‖M‖ ≤ m
  have hm : 0 ≤ m := mul_nonneg C.coe_nonneg
    (integral_nonneg fun z ↦ mul_nonneg (norm_nonneg z) (norm_nonneg (K z)))
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro v
  refine (SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun v ↦ ‖M v‖ ≤ m * ‖v‖) v
    (isClosed_le M.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro φ
  let u : L² := φ.toLp 2
  change ‖M u‖ ≤ m * ‖u‖
  have hu : Integrable (u : Space → ℂ) := φ.integrable.congr
    (φ.coeFn_toLp (by norm_num) volume).symm
  let b := mulCoefficientL2 a ha.continuous.measurable hB u
  have hb : (b : Space → ℂ) =ᵐ[volume] a * (u : Space → ℂ) :=
    coeFn_mulCoefficientL2 a ha.continuous.measurable hB u
  have hbi : Integrable (b : Space → ℂ) := by
    apply Integrable.congr _ hb.symm
    rw [mul_comm]
    exact hu.mul_bdd ha.continuous.aestronglyMeasurable (.of_forall hB)
  have hfirst := (coe_boundedFourierMultiplierL2_kernel_of_integrable χ hχ b hbi).trans
    (.of_forall (congrFun (convolution_congr (ContinuousLinearMap.mul ℂ ℂ)
      Filter.EventuallyEq.rfl hb)))
  have hsecond := (coeFn_mulCoefficientL2 a ha.continuous.measurable hB (A u)).trans
    (Filter.EventuallyEq.rfl.mul (coe_boundedFourierMultiplierL2_kernel_of_integrable χ hχ u hu))
  have heq : M u = kernelCommutatorLp K ha hB u := by
    change coefficientCommutatorL2CLM A a ha.continuous.measurable hB u = _
    rw [coefficientCommutatorL2CLM_apply, coefficientCommutatorL2]
    apply Lp.ext
    exact (Lp.coeFn_sub _ _).trans ((hfirst.sub hsecond).trans
      (kernel_commutatorLp_coeFn K ha hB u).symm)
  rw [heq]
  exact norm_kernel_commutatorLp_le K ha hB u

/-- Summable Lipschitz bounds at scale `ε ^ (7 / 8)` give summable operator norms and
a uniform bound on their sum. The constant is the absolute first moment of the inverse cutoff. -/
theorem summable_norm_schwartz_multiplier_commutator_le {ι : Type*}
    (χ : 𝓢(Space, ℂ)) {D ε : ℝ} (hχ : ∀ ξ, ‖χ ξ‖ ≤ D) (hε : 0 ≤ ε)
    (a : ι → Space → ℂ) (B d : ι → ℝ≥0) (hd : Summable fun i ↦ (d i : ℝ))
    (ha : ∀ i, LipschitzWith (⟨ε ^ (7 / 8 : ℝ), Real.rpow_nonneg hε _⟩ * d i) (a i))
    (hB : ∀ i x, ‖a i x‖ ≤ B i) :
    let T (i : ι) := coefficientCommutatorL2CLM
      (boundedFourierMultiplierL2 χ χ.continuous.measurable hχ)
      (a i) (ha i).continuous.measurable (hB i)
    (Summable fun i ↦ ‖T i‖) ∧
      (∑' i, ‖T i‖) ≤
        (∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖) *
          ε ^ (7 / 8 : ℝ) * ∑' i, (d i : ℝ) := by
  dsimp only
  let m : ℝ := ∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖
  have hterm (i : ι) :
      ‖coefficientCommutatorL2CLM (boundedFourierMultiplierL2 χ χ.continuous.measurable hχ)
        (a i) (ha i).continuous.measurable (hB i)‖ ≤
        (m * ε ^ (7 / 8 : ℝ)) * (d i : ℝ) := by
    rw [mul_assoc]
    exact norm_schwartz_multiplier_commutator_le χ hχ (ha i) (hB i)
  have hdom := hd.mul_left (m * ε ^ (7 / 8 : ℝ))
  have hs := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine ⟨hs, ?_⟩
  simpa only [tsum_mul_left] using hs.tsum_le_tsum hterm hdom

/-- A differentiable amplitude family with summable scaled first derivative bounds
has the same operator-norm budget as a Lipschitz family. -/
theorem summable_norm_schwartz_multiplier_commutator_le_of_fderiv {ι : Type*}
    (χ : 𝓢(Space, ℂ)) {D ε : ℝ} (hχ : ∀ ξ, ‖χ ξ‖ ≤ D) (hε : 0 ≤ ε)
    (a : ι → Space → ℂ) (B d : ι → ℝ≥0) (hd : Summable fun i ↦ (d i : ℝ))
    (ha : ∀ i, Differentiable ℝ (a i))
    (hDa : ∀ i x, ‖fderiv ℝ (a i) x‖ ≤ ε ^ (7 / 8 : ℝ) * (d i : ℝ))
    (hB : ∀ i x, ‖a i x‖ ≤ B i) :
    let T (i : ι) := coefficientCommutatorL2CLM
      (boundedFourierMultiplierL2 χ χ.continuous.measurable hχ)
      (a i) (ha i).continuous.measurable (hB i)
    (Summable fun i ↦ ‖T i‖) ∧
      (∑' i, ‖T i‖) ≤
        (∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖) *
          ε ^ (7 / 8 : ℝ) * ∑' i, (d i : ℝ) := by
  exact summable_norm_schwartz_multiplier_commutator_le χ hχ hε a B d hd
    (fun i ↦ lipschitzWith_of_nnNorm_fderiv_le (ha i) (fun x ↦ hDa i x)) hB

private theorem norm_plane_wave (w x : Space) : ‖fourierPlaneWave w x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- Plane-wave multiplication on `L²`, with the shift measured in Mathlib Fourier frequency. -/
noncomputable def planeWaveModulationL2 (w : Space) : Op :=
  mulCoefficientL2CLM (fourierPlaneWave ((2 * Real.pi) • w))
    (hasTemperateGrowth_fourierPlaneWave _).1.continuous.measurable
    (fun x ↦ (norm_plane_wave _ x).le)

/-- Plane-wave multiplication on `L²` is contractive. -/
theorem norm_planeWaveModulationL2_le_one (w : Space) : ‖planeWaveModulationL2 w‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_mulCoefficientL2 (fourierPlaneWave ((2 * Real.pi) • w)) _ _ v]
    with x hx
  change ‖mulCoefficientL2 (fourierPlaneWave ((2 * Real.pi) • w)) _ _ v x‖ ≤ 1 * ‖v x‖
  rw [hx, norm_mul, norm_plane_wave]

/-- Plane-wave multiplication translates the `L²` Fourier transform by the given frequency. -/
theorem fourier_planeWaveModulationL2_ae (w : Space) (v : L²) :
    (𝓕 (planeWaveModulationL2 w v) : L²) =ᵐ[volume]
      (fun ξ ↦ (𝓕 v : L²) (ξ - w)) := by
  let F := Lp.fourierTransformₗᵢ Space ℂ
  let p := measurePreserving_sub_right (volume : Measure Space) w
  let S : L² →ₗᵢ[ℂ] L² := Lp.compMeasurePreservingₗᵢ ℂ (fun ξ ↦ ξ - w) p
  have heq : F (planeWaveModulationL2 w v) = S (F v) := by
    refine (SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top).induction_on
      (p := fun u ↦ F (planeWaveModulationL2 w u) = S (F u)) v
      (isClosed_eq (F.continuous.comp (planeWaveModulationL2 w).continuous)
        (S.continuous.comp F.continuous)) ?_
    intro φ
    let w' : Space := (2 * Real.pi) • w
    have hmod : planeWaveModulationL2 w (φ.toLp 2) =
        (fourierModulation w' φ).toLp 2 := by
      apply Lp.ext
      filter_upwards [coeFn_mulCoefficientL2 (fourierPlaneWave w') _ _ (φ.toLp 2),
        φ.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
        (fourierModulation w' φ).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume]
        with x h₁ h₂ h₃
      change mulCoefficientL2 (fourierPlaneWave w') _ _ (φ.toLp 2) x =
        ((fourierModulation w' φ).toLp 2) x
      rw [h₁, h₂, h₃, fourierModulation_apply]
    change F (planeWaveModulationL2 w (φ.toLp 2)) = S (F (φ.toLp 2))
    rw [hmod]
    change 𝓕 ((fourierModulation w' φ).toLp 2) = S (𝓕 (φ.toLp 2))
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕 (fourierModulation w' φ) : 𝓢(Space, ℂ)).coeFn_toLp
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
      Lp.coeFn_compMeasurePreserving ((𝓕 φ : 𝓢(Space, ℂ)).toLp 2) p,
      p.quasiMeasurePreserving.ae_eq_comp ((𝓕 φ : 𝓢(Space, ℂ)).coeFn_toLp
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume)] with ξ h₁ h₂ h₃
    change ((𝓕 (fourierModulation w' φ) : 𝓢(Space, ℂ)).toLp 2) ξ =
      Lp.compMeasurePreserving (fun ξ ↦ ξ - w) p ((𝓕 φ : 𝓢(Space, ℂ)).toLp 2) ξ
    rw [h₁, h₂, h₃, fourier_fourierModulation_apply]
    simp only [w', smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul, Function.comp_apply]
  change (F (planeWaveModulationL2 w v) : Space → ℂ) =ᵐ[volume] _
  rw [heq]
  exact Lp.coeFn_compMeasurePreserving (F v) p

local notation "P[" r "]" => Submodule.starProjection
  (l2FourierBand (F := ℂ) (Metric.closedBall (0 : Space) r)
    (IsClosed.measurableSet Metric.isClosed_closedBall))

private theorem commonBall_mul_schwartz_multiplier
    (χ : 𝓢(Space, ℂ)) {D r : ℝ} (hχ : ∀ ξ, ‖χ ξ‖ ≤ D)
    (hone : ∀ ξ ∈ Metric.closedBall (0 : Space) r, χ ξ = 1) :
    P[r] * boundedFourierMultiplierL2 χ χ.continuous.measurable hχ = P[r] := by
  let S := Metric.closedBall (0 : Space) r
  let hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  let P := (l2FourierBand (F := ℂ) S hS).starProjection
  let A := boundedFourierMultiplierL2 χ χ.continuous.measurable hχ
  apply ContinuousLinearMap.ext
  intro u
  change P (A u) = P u
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  filter_upwards [fourierTransform_starProjection_l2FourierBand_ae hS (A u),
    fourierTransform_starProjection_l2FourierBand_ae hS u,
    coeFn_fourier_boundedFourierMultiplierL2 χ χ.continuous.measurable hχ u] with ξ h₁ h₂ h₃
  change (𝓕 (P (A u)) : L²) ξ = S.indicator (𝓕 (A u) : L²) ξ at h₁
  change (𝓕 (P u) : L²) ξ = S.indicator (𝓕 u : L²) ξ at h₂
  change (𝓕 (A u) : L²) ξ = χ ξ * (𝓕 u : L²) ξ at h₃
  change (𝓕 (P (A u)) : L²) ξ = (𝓕 (P u) : L²) ξ
  rw [h₁, h₂]
  by_cases hξ : ξ ∈ S
  · simp only [Set.indicator_of_mem hξ, h₃, hone ξ hξ, one_mul]
  · simp only [Set.indicator_of_notMem hξ]

private theorem schwartz_multiplier_mul_modulation_mul_commonBall
    (χ : 𝓢(Space, ℂ)) {D r : ℝ} (hχ : ∀ ξ, ‖χ ξ‖ ≤ D)
    (hzero : ∀ ξ ∉ Metric.closedBall (0 : Space) (2 * r), χ ξ = 0)
    {w : Space} (hw : 3 * r < ‖w‖) :
    boundedFourierMultiplierL2 χ χ.continuous.measurable hχ * planeWaveModulationL2 w * P[r] = 0 := by
  let S := Metric.closedBall (0 : Space) r
  let hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  let P := (l2FourierBand (F := ℂ) S hS).starProjection
  let E := planeWaveModulationL2 w
  let A := boundedFourierMultiplierL2 χ χ.continuous.measurable hχ
  apply ContinuousLinearMap.ext
  intro u
  change A (E (P u)) = (0 : L²)
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space),
    coeFn_fourier_boundedFourierMultiplierL2 χ χ.continuous.measurable hχ (E (P u)),
    fourier_planeWaveModulationL2_ae w (P u),
    (measurePreserving_sub_right (volume : Measure Space) w).quasiMeasurePreserving.ae_eq_comp
      (fourierTransform_starProjection_l2FourierBand_ae hS u)] with ξ h₀ h₁ h₂ h₃
  change (𝓕 (A (E (P u))) : L²) ξ = (0 : L²) ξ
  change (𝓕 (P u) : L²) (ξ - w) = S.indicator (𝓕 u : L²) (ξ - w) at h₃
  rw [h₀, h₁, h₂, h₃]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : Space) (2 * r)
  · have hξw : ξ - w ∉ S := by
      intro h
      have hlo : ‖ξ - w‖ ≤ r := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right] using h
      have hhi := Metric.mem_closedBall.mp hξ
      rw [dist_zero_right] at hhi
      have htri : ‖w‖ ≤ ‖ξ‖ + ‖ξ - w‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le ξ (ξ - w)
      linarith only [hlo, hhi, htri, hw]
    simp only [Set.indicator_of_notMem hξw, mul_zero, Pi.zero_apply]
  · simp only [hzero ξ hξ, zero_mul, Pi.zero_apply]

/-- The common-ball compression of an amplitude followed by a separated modulation
is bounded by the commutator with a cutoff equal to one on the ball and zero outside
the ball of twice its radius. -/
theorem norm_commonBall_modulation_le_commutator
    (χ : 𝓢(Space, ℂ)) {D r : ℝ} (hχ : ∀ ξ, ‖χ ξ‖ ≤ D)
    (hone : ∀ ξ ∈ Metric.closedBall (0 : Space) r, χ ξ = 1)
    (hzero : ∀ ξ ∉ Metric.closedBall (0 : Space) (2 * r), χ ξ = 0)
    {w : Space} (hw : 3 * r < ‖w‖)
    (a : Space → ℂ) (ha : Measurable a) {B : ℝ} (hB : ∀ x, ‖a x‖ ≤ B) :
    ‖P[r] * mulCoefficientL2CLM a ha hB * planeWaveModulationL2 w * P[r]‖ ≤
      ‖coefficientCommutatorL2CLM (boundedFourierMultiplierL2 χ χ.continuous.measurable hχ)
        a ha hB‖ := by
  let A := boundedFourierMultiplierL2 χ χ.continuous.measurable hχ
  let M := mulCoefficientL2CLM a ha hB
  have heq : coefficientCommutatorL2CLM A a ha hB = A * M - M * A := by
    apply ContinuousLinearMap.ext
    intro u
    rw [coefficientCommutatorL2CLM_apply, coefficientCommutatorL2]
    rfl
  change ‖P[r] * M * planeWaveModulationL2 w * P[r]‖ ≤
    ‖coefficientCommutatorL2CLM A a ha hB‖
  rw [heq]
  exact norm_low_modulation_le (Submodule.starProjection_norm_le _)
    (norm_planeWaveModulationL2_le_one w)
    (commonBall_mul_schwartz_multiplier χ hχ hone)
    (schwartz_multiplier_mul_modulation_mul_commonBall χ hχ hzero hw)

/-- The compressed low-modulation terms are absolutely summable in operator norm.
Their norm sum is bounded by the same uniform first-derivative budget as the cutoff
commutators. -/
theorem summable_norm_commonBall_modulation_le_of_fderiv {ι : Type*}
    (χ : 𝓢(Space, ℂ)) {D r ε : ℝ} (hχ : ∀ ξ, ‖χ ξ‖ ≤ D) (hε : 0 ≤ ε)
    (hone : ∀ ξ ∈ Metric.closedBall (0 : Space) r, χ ξ = 1)
    (hzero : ∀ ξ ∉ Metric.closedBall (0 : Space) (2 * r), χ ξ = 0)
    (w : ι → Space) (hw : ∀ i, 3 * r < ‖w i‖)
    (a : ι → Space → ℂ) (B d : ι → ℝ≥0) (hd : Summable fun i ↦ (d i : ℝ))
    (ha : ∀ i, Differentiable ℝ (a i))
    (hDa : ∀ i x, ‖fderiv ℝ (a i) x‖ ≤ ε ^ (7 / 8 : ℝ) * (d i : ℝ))
    (hB : ∀ i x, ‖a i x‖ ≤ B i) :
    let T (i : ι) := P[r] * mulCoefficientL2CLM (a i) (ha i).continuous.measurable (hB i) *
      planeWaveModulationL2 (w i) * P[r]
    (Summable fun i ↦ ‖T i‖) ∧
      (∑' i, ‖T i‖) ≤
        (∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖) *
          ε ^ (7 / 8 : ℝ) * ∑' i, (d i : ℝ) := by
  dsimp only
  obtain ⟨hs, hsum⟩ :=
    summable_norm_schwartz_multiplier_commutator_le_of_fderiv χ hχ hε a B d hd ha hDa hB
  have hterm (i : ι) := norm_commonBall_modulation_le_commutator χ hχ hone hzero (hw i)
    (a i) (ha i).continuous.measurable (hB i)
  have h := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact ⟨h, (h.tsum_le_tsum hterm hs).trans hsum⟩

end NLW
