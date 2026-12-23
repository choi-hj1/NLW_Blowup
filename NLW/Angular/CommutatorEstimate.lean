module

public import NLW.Angular.CompactCommutator

import NLW.Angular.CutoffDerivative
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-! # Sobolev bounds for commutators with bounded coefficients -/

public section

open Filter MeasureTheory
open scoped ContDiff ENNReal FourierTransform Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem coefficientCommutatorL2_const (M : L² →L[ℂ] L²) (c : ℂ)
    {K : ℝ} (hK : ∀ _ : Space, ‖c‖ ≤ K) (v : L²) :
    coefficientCommutatorL2 M (fun _ ↦ c) measurable_const hK v = 0 := by
  have hmul (w : L²) :
      mulCoefficientL2 (fun _ ↦ c) measurable_const hK w = c • w := by
    apply Lp.ext
    filter_upwards [coeFn_mulCoefficientL2 (fun _ ↦ c) measurable_const hK w,
      Lp.coeFn_smul c w] with x hx hy
    rw [hx, hy, Pi.smul_apply, smul_eq_mul]
  rw [coefficientCommutatorL2, hmul, hmul, map_smul, sub_self]

/-- A bounded smooth coefficient has a commutator of order `d - 1` with a smooth
Fourier multiplier of order `d`. For `|u| ≤ 5` and `d ∈ {-2, 0}`, the weighted
Fourier L² norm of the commutator is bounded linearly by the symbol seminorm
through order three and the common coefficient bound for derivative orders
one through ten. The constant is independent of the coefficient's amplitude
bound. The estimate holds on all L² inputs, with extended weighted norms. -/
theorem exists_weighted_fourier_eLpNorm_coefficientCommutatorL2_le_of_order
    {u d : ℤ} (hu : |u| ≤ 5) (hd : d = -2 ∨ d = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {A a : Space → ℂ} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
        {Ka C D : ℝ} (hKa : ∀ x, ‖a x‖ ≤ Ka) (hC : 0 ≤ C)
        (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
          C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) - (j : ℝ)))
        (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D)
        (v : L²),
      let hd₀ : (d : ℝ) ≤ 0 := by rcases hd with rfl | rfl <;> norm_num
      let M := boundedFourierMultiplierL2 A hA.continuous.measurable
        (norm_symbol_le_of_order hd₀ hC horder)
      eLpNorm (fun ξ : Space ↦ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ (u - d + 1)) •
          (𝓕 (coefficientCommutatorL2 M a ha.continuous.measurable hKa v)) ξ) 2 volume ≤
        ENNReal.ofReal (K * C * D) *
          eLpNorm (fun ξ : Space ↦ Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ u) • (𝓕 v) ξ) 2 volume := by
  let χ : ContDiffBump (0 : Space) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hχ : ContDiff ℝ ∞ (χ : Space → ℝ) := χ.contDiff
  have hχc := χ.hasCompactSupport
  have hχ₁ : ∀ᶠ x in 𝓝 (0 : Space), χ x = 1 := χ.eventuallyEq_one
  have hχle (x : Space) : ‖χ x‖ ≤ 1 :=
    (Real.norm_of_nonneg χ.nonneg).trans_le χ.le_one
  obtain ⟨B, hB, hχDeriv⟩ := hχc.exists_bound_iteratedFDeriv hχ 10
  let K := compactCommutatorConstant u d * ((2 : ℝ) ^ (10 : ℕ) * B)
  have hK : 0 ≤ K :=
    mul_nonneg (compactCommutatorConstant_nonneg u d)
      (mul_nonneg (pow_nonneg zero_le_two _) hB)
  refine ⟨K, hK, ?_⟩
  intro A a hA ha Ka C D hKa hC horder hD v
  dsimp only
  have hd₀ : (d : ℝ) ≤ 0 := by rcases hd with rfl | rfl <;> norm_num
  let M := boundedFourierMultiplierL2 A hA.continuous.measurable
    (norm_symbol_le_of_order hd₀ hC horder)
  let w (s : ℤ) (ξ : Space) := Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ s)
  let Nv := eLpNorm (fun ξ : Space ↦ w u ξ • (𝓕 v) ξ) 2 volume
  change eLpNorm (fun ξ : Space ↦ w (u - d + 1) ξ •
    (𝓕 (coefficientCommutatorL2 M a ha.continuous.measurable hKa v)) ξ) 2 volume ≤
      ENNReal.ofReal (K * C * D) * Nv
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 1 le_rfl (by norm_num) 0)
  by_cases hDz : D = 0
  · have hL : LipschitzWith 0 a := by
      apply lipschitzWith_of_nnNorm_fderiv_le (ha.differentiable (by simp))
      intro x
      change ‖fderiv ℝ a x‖ ≤ 0
      simpa only [norm_iteratedFDeriv_one, hDz] using hD 1 le_rfl (by norm_num) x
    have heq : a = fun _ ↦ a 0 := by
      funext x
      apply dist_le_zero.mp
      simpa only [NNReal.coe_zero, zero_mul] using hL.dist_le_mul x 0
    have hcomm : coefficientCommutatorL2 M a ha.continuous.measurable hKa v = 0 := by
      revert hKa ha
      rw [heq]
      intro ha hKa
      exact coefficientCommutatorL2_const M (a 0) hKa v
    rw [hcomm]
    have hzero : (𝓕 (0 : L²) : L²) = 0 :=
      (Lp.fourierTransformₗᵢ Space ℂ).map_zero
    rw [hzero]
    apply (le_of_eq (b := 0) ?_).trans zero_le
    apply eLpNorm_zero_of_ae_eNorm_zero
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Space))]
      with ξ hξ
    rw [hξ, Pi.zero_apply, smul_zero, eNorm_zero]
  have hw : Measurable (w (u - d + 1)) := by
    have hbase : Continuous (fun ξ : Space ↦ 1 + ‖ξ‖ ^ 2) :=
      continuous_const.add (continuous_norm.pow 2)
    exact (Real.continuous_sqrt.comp (hbase.zpow₀ _ fun ξ ↦
      Or.inl (ne_of_gt (lt_add_of_pos_of_le zero_lt_one (sq_nonneg ‖ξ‖))))).measurable
  have hlim : Tendsto (fun R : ℝ ↦ K * C * (D + R⁻¹ * Ka)) atTop (𝓝 (K * C * D)) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const Ka).const_add D
    simpa only [zero_mul, add_zero] using h.const_mul (K * C)
  have hlimNorm : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (K * C * (D + R⁻¹ * Ka)) * Nv)
      atTop (𝓝 (ENNReal.ofReal (K * C * D) * Nv)) := by
    rcases (mul_nonneg hK hC).eq_or_lt with hzero | hpos
    · simp only [← hzero, zero_mul, ENNReal.ofReal_zero, tendsto_const_nhds]
    · exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hlim)
        (Or.inl (ENNReal.ofReal_pos.mpr (mul_pos hpos (lt_of_le_of_ne hD₀ (Ne.symm hDz)))).ne')
  refine weighted_fourier_eLpNorm_coefficientCommutatorL2_le M hχ.continuous.measurable
    hχle hχ₁ ha.continuous.measurable hKa v hw hlimNorm ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hDeriv (j : ℕ) (hj : 1 ≤ j) (hj₁₀ : j ≤ 10) (x : Space) :
      ‖iteratedFDeriv ℝ j (spatialCutoff χ a R) x‖ ≤
        (2 : ℝ) ^ (10 : ℕ) * B * (D + R⁻¹ * Ka) :=
    norm_iteratedFDeriv_rescaled_cutoff_smul_le
      (contDiff_infty.mp hχ 10) (contDiff_infty.mp ha 10) hR hB hD₀
      ((norm_nonneg _).trans (hKa 0)) hχDeriv hD hKa hj hj₁₀ x
  have hcompact := weighted_fourier_eLpNorm_compact_coefficientCommutatorL2_le
    hu hd hA (contDiff_spatialCutoff hχ ha R)
    (hasCompactSupport_spatialCutoff hχc a (zero_lt_one.trans_le hR).ne')
    (norm_spatialCutoff_le hχle hKa R) hC horder hDeriv v
  dsimp only at hcompact
  have hscale : compactCommutatorConstant u d * C *
      ((2 : ℝ) ^ (10 : ℕ) * B * (D + R⁻¹ * Ka)) = K * C * (D + R⁻¹ * Ka) := by
    dsimp only [K]
    ring
  rw [hscale] at hcompact
  exact hcompact

end NLW
