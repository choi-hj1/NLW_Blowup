module

public import NLW.Angular.LayerUniform

import NLW.Angular.JetMultipliers
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

/-! # Uniform bounds for the differential operators of the departure layer

Fixed slow and fast derivatives preserve the inward weight. Transport also
uses polynomial bounds for its multiplying coefficients. The centered
zeroth-order term and the lifted slow rate have polynomial bounds of their own.
-/

public section

open scoped ContDiff

namespace NLW.SlowProfile

/-- Lifting the rate to the joint zero mode costs neither a lattice weight nor
a derivative beyond the slow order of the seminorm. -/
theorem jetSeminorm_layerProfileGamma_le {a : ℝ} {Γ : ℝ × ℝ → ℝ}
    (hΓ : ContDiff ℝ ∞ Γ) (n k : ℕ) (x : profileDomain a) :
    (layerProfileGamma a Γ hΓ).jetSeminorm n k x ≤ ‖iteratedFDeriv ℝ n Γ x.val.2‖ := by
  rw [jetSeminorm_eq_of_representative _
    (fun y q ↦ (Γ y.2 : ℂ) * latticeDelta q)
    (fun y q ↦ (layerProfileGamma_apply hΓ y q).symm)]
  unfold profileJetSeminorm
  rw [tsum_eq_single (0 : WaveLattice)]
  · have hweight : latticeWeight (0 : WaveLattice) = 1 := by
      norm_num [latticeWeight, quadHeight]
    simp only [hweight, latticeDelta, ite_true, mul_one, one_pow, one_mul]
    let S := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
    have hsmooth : ContDiff ℝ ∞ (Γ ∘ S) := hΓ.comp S.contDiff
    change ‖iteratedFDerivWithin ℝ n (Complex.ofRealLI ∘ (Γ ∘ S)) (profileDomain a) x.val‖ ≤
      ‖iteratedFDeriv ℝ n Γ (S x.val)‖
    rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left hsmooth.contDiffAt.contDiffWithinAt
        (uniqueDiffOn_profile_domain a) x.property (by simp),
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
        (hsmooth.contDiffAt.of_le (by simp)) x.property,
      S.iteratedFDeriv_comp_right hΓ x.val (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ (ℝ × ℝ)))
  · intro q hq
    simp only [latticeDelta, ite_eq_right hq, mul_zero]
    change latticeWeight q ^ k * ‖iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ) _ _‖ = 0
    rw [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]

namespace LayerUniformBound

variable {ι : Type} {a : ι → ℝ} {w : ι → ProfilePoint → ℝ}
variable {f : ∀ i, SlowProfile (a i)}

private theorem fastTemporal (hf : LayerUniformBound a w f) (P : ℕ) :
    LayerUniformBound a w (fun i ↦ fastTemporalDerivation P (f i)) :=
  hf.of_jetSeminorm_le id (· + 1) (fun _ _ ↦ |(P : ℝ)⁻¹|) (fun _ _ ↦ abs_nonneg _)
    fun n k i x _ ↦ jetSeminorm_fastTemporalDerivation_le P (f i) n k x

private theorem fastSpatial₁ (hf : LayerUniformBound a w f) (P Λ : ℕ) :
    LayerUniformBound a w (fun i ↦ fastSpatialDerivation₁ P Λ (f i)) :=
  hf.fastAngularDerivation ((Λ : ℝ) / (P : ℝ), 0)

private theorem fastSpatial₂ (hf : LayerUniformBound a w f) (P Λ : ℕ) :
    LayerUniformBound a w (fun i ↦ fastSpatialDerivation₂ P Λ (f i)) :=
  hf.fastAngularDerivation (0, (Λ : ℝ) / (P : ℝ))

private theorem slowSpatial₁ (hf : LayerUniformBound a w f) :
    LayerUniformBound a w (fun i ↦ spatialDerivation₁ (a i) (f i)) :=
  hf.directionalDerivation (0, 1, 0)

private theorem slowSpatial₂ (hf : LayerUniformBound a w f) :
    LayerUniformBound a w (fun i ↦ spatialDerivation₂ (a i) (f i)) :=
  hf.directionalDerivation (0, 0, 1)

variable {Γ : ι → ℝ × ℝ → ℝ} (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (P Λ : ℕ)
variable (cTime c₁ c₂ zFull speedCorrection : ∀ i, SlowProfile (a i))
variable (radialTaylor zerothTaylor : ∀ i, ℕ → SlowProfile (a i))

local notation "L" => fun i ↦ layerProfileFormalData (hΓ i) P Λ (cTime i) (c₁ i) (c₂ i)
  (zFull i) (speedCorrection i) (radialTaylor i) (zerothTaylor i)

/-- The radial operator preserves the weight with a loss of one slow jet order. -/
theorem layerProfile_radial (hf : LayerUniformBound a w f) :
    LayerUniformBound a w (fun i ↦ (L i).radial (f i)) :=
  hf.directionalDerivation (1, 0, 0)

/-- The angular transport preserves the weight with a loss of one lattice
weight on the differentiated input and polynomial losses from the coefficients. -/
theorem layerProfile_angularTransport (hf : LayerUniformBound a w f)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val)
    (hTime : LayerUniformBound a (fun _ _ ↦ 1) cTime)
    (h₁ : LayerUniformBound a (fun _ _ ↦ 1) c₁)
    (h₂ : LayerUniformBound a (fun _ _ ↦ 1) c₂) :
    LayerUniformBound a w (fun i ↦ (L i).angularTransport (f i)) :=
  ((hTime.mul_of_polynomial (hf.fastTemporal P) hw).add
    (h₁.mul_of_polynomial (hf.fastSpatial₁ P Λ) hw) hw).add
    (h₂.mul_of_polynomial (hf.fastSpatial₂ P Λ) hw) hw

/-- The slow transport preserves the weight with a loss of one slow jet order
on the differentiated input and polynomial losses from the coefficients. -/
theorem layerProfile_slowTransport (hf : LayerUniformBound a w f)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val)
    (h₁ : LayerUniformBound a (fun _ _ ↦ 1) c₁)
    (h₂ : LayerUniformBound a (fun _ _ ↦ 1) c₂) :
    LayerUniformBound a w (fun i ↦ (L i).slowTransport (f i)) :=
  (h₁.mul_of_polynomial hf.slowSpatial₁ hw).add
    (h₂.mul_of_polynomial hf.slowSpatial₂ hw) hw

/-- The angular square preserves the weight with a loss of two lattice weights. -/
theorem layerProfile_angularSquare (hf : LayerUniformBound a w f) :
    LayerUniformBound a w (fun i ↦ (L i).angularSquare (f i)) :=
  hf.of_jetSeminorm_le id (· + 2) (fun _ _ ↦ 2 * |(Λ : ℝ) / (P : ℝ)| ^ 2)
    (fun _ _ ↦ mul_nonneg zero_le_two (pow_nonneg (abs_nonneg _) _))
    fun n k i x _ ↦ jetSeminorm_layerProfile_angularSquare_le (hΓ i) P Λ
      (cTime i) (c₁ i) (c₂ i) (zFull i) (speedCorrection i)
      (radialTaylor i) (zerothTaylor i) (f i) n k x

/-- The mixed square preserves the weight, costing one slow jet order and one
lattice weight. Both orders of composition are included in each direction. -/
theorem layerProfile_mixedSquare (hf : LayerUniformBound a w f)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound a w (fun i ↦ (L i).mixedSquare (f i)) :=
  ((hf.slowSpatial₁.fastSpatial₁ P Λ).add
    (hf.fastSpatial₁ P Λ).slowSpatial₁ hw).add
    ((hf.slowSpatial₂.fastSpatial₂ P Λ).add
      (hf.fastSpatial₂ P Λ).slowSpatial₂ hw) hw

/-- The slow square preserves the weight with a loss of two slow jet orders. -/
theorem layerProfile_slowSquare (hf : LayerUniformBound a w f)
    (hw : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 ≤ w i x.val) :
    LayerUniformBound a w (fun i ↦ (L i).slowSquare (f i)) :=
  hf.slowSpatial₁.slowSpatial₁.add hf.slowSpatial₂.slowSpatial₂ hw

/-- Centering the full zeroth-order coefficient preserves its uniform weight,
in particular the polynomial bound when the weight is one. -/
theorem layerProfile_z (hz : LayerUniformBound a w zFull) :
    LayerUniformBound a w (fun i ↦ (L i).z) :=
  hz.sub_angularMean

/-- Uniform bounds on the rate and its derivatives yield a weight-one bound
for the lifted rate with radial polynomial degree zero at every jet order. -/
theorem layerProfile_gamma
    (hΓjets : ∀ n : ℕ, ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ n (Γ i) y‖ ≤ B) :
    LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ (L i).gamma) := by
  intro n k
  obtain ⟨B, hB⟩ := hΓjets n
  refine ⟨max 0 B, le_max_left _ _, 0, fun i x _ ↦ ?_⟩
  change (layerProfileGamma (a i) (Γ i) (hΓ i)).jetSeminorm n k x ≤ _
  rw [pow_zero, mul_one, mul_one]
  exact (jetSeminorm_layerProfileGamma_le (hΓ i) n k x).trans
    ((hB i x.val.2).trans (le_max_right 0 B))

end LayerUniformBound

end NLW.SlowProfile
