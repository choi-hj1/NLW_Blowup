module

public import NLW.Scalar.BackwardBesselMap
public import NLW.Scalar.BackwardOrthogonal

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum

/-! # Recovering the vector weak adjoint equation from spatial tests -/

public section

noncomputable section

open MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private def backwardBesselTestCLM (σ : ℝ) (χ : 𝓢(Space, ℂ)) : L² →L[ℝ] ℂ :=
  (((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ χ).comp
    (TemperedDistribution.besselPotential Space ℂ (-σ))).comp
    ((fourierInvCLM ℂ (𝓢'(Space, ℂ))).comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2))).restrictScalars ℝ

private theorem backwardBesselTestCLM_apply (σ : ℝ) (χ : 𝓢(Space, ℂ)) (u : L²) :
    backwardBesselTestCLM σ χ u = backwardBesselReconstruct σ u χ := by
  have he : backwardBesselReconstruct σ u =
      TemperedDistribution.besselPotential Space ℂ (-σ) (𝓕⁻ (u : 𝓢'(Space, ℂ))) := by
    symm
    apply (TemperedDistribution.besselPotential_neg_apply_eq_iff σ _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  simp only [backwardBesselTestCLM, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.comp_apply, PointwiseConvergenceCLM.evalCLM_apply,
    fourierInvCLM_apply, Lp.toTemperedDistributionCLM_apply, he]
  rfl

/-- Compactly supported Schwartz tests separate the Bessel coordinates. -/
theorem backwardBesselReconstruct_eq_of_compact_tests {σ : ℝ} {u v : L²}
    (h : ∀ χ : 𝓢(Space, ℂ), HasCompactSupport (χ : Space → ℂ) →
      backwardBesselReconstruct σ u χ = backwardBesselReconstruct σ v χ) :
    u = v := by
  apply backwardBesselReconstruct_injective σ
  ext χ
  let S : Set 𝓢(Space, ℂ) := {χ | HasCompactSupport (χ : Space → ℂ)}
  have hS : Dense S := SchwartzMap.dense_hasCompactSupport
  have hs : S ⊆ {χ | backwardBesselReconstruct σ u χ = backwardBesselReconstruct σ v χ} :=
    fun χ hχ ↦ h χ hχ
  have hc : IsClosed {χ | backwardBesselReconstruct σ u χ = backwardBesselReconstruct σ v χ} :=
    isClosed_eq (backwardBesselReconstruct σ u).continuous (backwardBesselReconstruct σ v).continuous
  exact closure_minimal hs hc (hS χ)

private theorem locallyIntegrable_backward_clm_apply {D : ℝ → L² →L[ℝ] L²}
    {z : ℝ → L²} (hD : Continuous D) (hz : LocallyIntegrable z) :
    LocallyIntegrable (fun t ↦ D t (z t)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hzK := hz.integrableOn_isCompact hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  refine (hzK.norm.const_mul M).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hD.aestronglyMeasurable.prodMk hzK.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with t ht
    exact ((D t).le_opNorm (z t)).trans
      (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))

private theorem integral_backwardBesselTest {v : ℝ → L²} {ψ : ℝ → ℝ} {σ : ℝ}
    (χ : 𝓢(Space, ℂ)) (h : Integrable (fun t ↦ ψ t • v t)) :
    backwardBesselTestCLM σ χ (∫ t, ψ t • v t) =
      ∫ t, ψ t • backwardBesselReconstruct σ (v t) χ := by
  rw [← (backwardBesselTestCLM σ χ).integral_comp_comm h]
  simp only [map_smul, backwardBesselTestCLM_apply]

/-- The scalar equations against compactly supported spatial tests imply the vector
weak equation in the order-minus-five chart. Each vector integral is Bochner integrable. -/
theorem backward_weak_second_of_compact_spatial_tests {z : ℝ → L²}
    {B C : ℝ → L² →L[ℝ] L²} (hz : LocallyIntegrable z)
    (hB : Continuous B) (hC : Continuous C)
    (hscalar : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ χ : 𝓢(Space, ℂ), HasCompactSupport (χ : Space → ℂ) →
        (∫ t, deriv (deriv φ) t • backwardBesselReconstruct (-3) (z t) χ) +
          (∫ t, deriv φ t • backwardBesselReconstruct (-5) (B t (z t)) χ) =
            ∫ t, φ t • backwardBesselReconstruct (-5) (C t (z t)) χ) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv (deriv φ) t • backwardBesselLower 2 (z t)) +
          (∫ t, deriv φ t • B t (z t)) =
        ∫ t, φ t • C t (z t) := by
  intro φ hφ hφc
  have hi : LocallyIntegrable (fun t ↦ backwardBesselLower 2 (z t)) := by
    rw [locallyIntegrable_iff]
    exact fun K hK ↦ (backwardBesselLower 2).integrable_comp (hz.integrableOn_isCompact hK)
  have hφd := (contDiff_infty_iff_deriv.mp hφ).2
  have hφdd := (contDiff_infty_iff_deriv.mp hφd).2
  have htesti := hi.integrable_smul_left_of_hasCompactSupport hφdd.continuous hφc.deriv.deriv
  have htestB := (locallyIntegrable_backward_clm_apply hB hz).integrable_smul_left_of_hasCompactSupport
    hφd.continuous hφc.deriv
  have htestC := (locallyIntegrable_backward_clm_apply hC hz).integrable_smul_left_of_hasCompactSupport
    hφ.continuous hφc
  apply backwardBesselReconstruct_eq_of_compact_tests (σ := -5)
  intro χ hχ
  simp only [← backwardBesselTestCLM_apply, map_add]
  rw [integral_backwardBesselTest χ htesti, integral_backwardBesselTest χ htestB,
    integral_backwardBesselTest χ htestC]
  have hlower (t : ℝ) :
      backwardBesselReconstruct (-5) (backwardBesselLower 2 (z t)) χ =
        backwardBesselReconstruct (-3) (z t) χ := by
    have h := backwardBesselReconstruct_lower (-3) 2 (z t)
    norm_num at h
    exact congrArg (fun T : 𝓢'(Space, ℂ) ↦ T χ) h
  simpa only [← hlower] using hscalar φ hφ hφc χ hχ


section Orthogonal

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}

local notation "Z" => backwardOrthogonalBesselSlice h δ γ A t
local notation "D" => backwardOrthogonalDistribution h δ γ A t

/-- The Bessel slice reconstructs the original orthogonal distribution at order minus three. -/
theorem backwardBesselReconstruct_orthogonal_slice
    (u : Lp ℂ 2 (backwardSourceMeasure a)) (s : ℝ) :
    backwardBesselReconstruct (-3) (Z u s) = D u s := by
  have hz := besselPotential_backwardBesselReconstruct (-3) (Z u s)
  have hpair := hz.trans (besselPotential_backwardOrthogonalDistribution u s).symm
  have hinv := congrArg (TemperedDistribution.besselPotential Space ℂ 3) hpair
  simpa only [TemperedDistribution.besselPotential_besselPotential_apply, neg_add_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] using hinv

/-- Scalar adjoint identities for the physical orthogonal distribution give the vector
weak second equation for its order-minus-three chart lowered to order minus five. -/
theorem backwardOrthogonal_weak_second_of_compact_spatial_tests
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Filter.Tendsto A Filter.atTop Filter.atTop)
    (ha : Real.log h / δ < a) (u : Lp ℂ 2 (backwardSourceMeasure a))
    {B C : ℝ → L² →L[ℝ] L²} (hB : Continuous B) (hC : Continuous C)
    (hscalar : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ χ : 𝓢(Space, ℂ), HasCompactSupport (χ : Space → ℂ) →
        (∫ s, deriv (deriv φ) s • D u s χ) +
          (∫ s, deriv φ s • backwardBesselReconstruct (-5) (B s (Z u s)) χ) =
            ∫ s, φ s • backwardBesselReconstruct (-5) (C s (Z u s)) χ) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ s, deriv (deriv φ) s • backwardBesselLower 2 (Z u s)) +
          (∫ s, deriv φ s • B s (Z u s)) =
        ∫ s, φ s • C s (Z u s) := by
  apply backward_weak_second_of_compact_spatial_tests
    (locallyIntegrable_backwardOrthogonalBesselSlice hh hδ ht hA ha u) hB hC
  intro φ hφ hφc χ hχ
  simpa only [backwardBesselReconstruct_orthogonal_slice] using hscalar φ hφ hφc χ hχ

end Orthogonal

end NLW
