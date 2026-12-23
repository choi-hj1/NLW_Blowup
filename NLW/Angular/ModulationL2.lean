module

public import NLW.Angular.DyadicProjection

import Mathlib.Tactic.Linarith

/-! # Plane-wave modulation on L² and separation from a low Fourier band -/

public section

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace NLW

variable {X F : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The plane wave at frequency `w` in Mathlib's Fourier convention. -/
@[expose] noncomputable def l2ModulationPhase (w x : X) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * inner ℝ w x) : ℂ) * Complex.I)

/-- The modulation phase has unit modulus. -/
theorem norm_l2ModulationPhase (w x : X) : ‖l2ModulationPhase w x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem hasTemperateGrowth_l2ModulationPhase (w : X) :
    (l2ModulationPhase w).HasTemperateGrowth := by
  change ((fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ∘
    ((2 * Real.pi) • innerSL ℝ w)).HasTemperateGrowth
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    ((2 * Real.pi) • innerSL ℝ w).hasTemperateGrowth

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

local notation "L²" => Lp F 2 (volume : Measure X)
local notation "Op" => L² →L[ℂ] L²

private theorem memLp_l2ModulationPhase (w : X) :
    MemLp (l2ModulationPhase w) ∞ (volume : Measure X) :=
  memLp_top_of_bound (hasTemperateGrowth_l2ModulationPhase w).1.continuous.aestronglyMeasurable
    1 (.of_forall fun x ↦ (norm_l2ModulationPhase w x).le)

private noncomputable def modulationSymbol (w : X) : Lp ℂ ∞ (volume : Measure X) :=
  (memLp_l2ModulationPhase w).toLp (l2ModulationPhase w)

private theorem coe_modulationSymbol_smul (w : X) (U : L²) :
    ((modulationSymbol w • U : L²) : X → F) =ᵐ[volume]
      fun x ↦ l2ModulationPhase w x • U x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (modulationSymbol w) U,
    (memLp_l2ModulationPhase w).coeFn_toLp] with x hprod hphase
  change modulationSymbol w x = l2ModulationPhase w x at hphase
  simpa only [Pi.smul_apply', hphase] using hprod

/-- Multiplication by the actual plane wave on complex Hilbert-space-valued L². -/
noncomputable def l2Modulation (w : X) : Op :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ modulationSymbol w • U
      map_add' := Lp.add_smul _
      map_smul' := fun c U ↦ (Lp.smul_comm c (modulationSymbol w) U).symm } 1
    (fun U ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [coe_modulationSymbol_smul w U] with x hx
      change ‖(modulationSymbol w • U : L²) x‖ ≤ 1 * ‖U x‖
      rw [hx, norm_smul, norm_l2ModulationPhase])

/-- Modulation is represented by multiplication by the phase almost everywhere. -/
theorem coe_l2Modulation_ae (w : X) (U : L²) :
    (l2Modulation w U : X → F) =ᵐ[volume] fun x ↦ l2ModulationPhase w x • U x := by
  rw [l2Modulation, LinearMap.mkContinuous_apply]
  exact coe_modulationSymbol_smul w U

/-- Modulation preserves the L² norm. -/
theorem norm_l2Modulation_apply (w : X) (U : L²) : ‖l2Modulation w U‖ = ‖U‖ := by
  simp only [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [coe_l2Modulation_ae w U] with x hx
  rw [hx, norm_smul, norm_l2ModulationPhase, one_mul]

/-- Modulation has operator norm at most one. -/
theorem norm_l2Modulation_le (w : X) : ‖(l2Modulation w : Op)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun U ↦ by
    rw [norm_l2Modulation_apply, one_mul]

private theorem measurePreserving_sub (w : X) :
    MeasurePreserving (fun ξ : X ↦ ξ - w) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure X) (-w)

/-- Translation of an L² function by the map `ξ ↦ ξ - w`. -/
noncomputable def l2FourierTranslation (w : X) : L² →ₗᵢ[ℂ] L² :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_sub w)

/-- The L² translation has the translated representative almost everywhere. -/
theorem coe_l2FourierTranslation_ae (w : X) (U : L²) :
    (l2FourierTranslation w U : X → F) =ᵐ[volume] fun ξ ↦ U (ξ - w) :=
  Lp.coeFn_compMeasurePreserving U (measurePreserving_sub w)

private theorem fourier_schwartz_modulation (w : X) (f : 𝓢(X, F)) (ξ : X) :
    (𝓕 (SchwartzMap.smulLeftCLM F (l2ModulationPhase w) f)) ξ = (𝓕 f) (ξ - w) := by
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_l2ModulationPhase w),
    smul_smul, l2ModulationPhase, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, real_inner_comm w x]
  push_cast
  ring

variable [CompleteSpace F]

local notation "𝓕₂" => Lp.fourierTransformₗᵢ X F

/-- On L² the Fourier transform intertwines modulation with translation.
The equality extends the Schwartz identity by density. -/
theorem fourierTransform_l2Modulation (w : X) (U : L²) :
    𝓕₂ (l2Modulation w U) = l2FourierTranslation w (𝓕₂ U) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := X) (p := 2)
    ENNReal.ofNat_ne_top).induction_on U
    (isClosed_eq ((𝓕₂).continuous.comp (l2Modulation w).continuous)
      ((l2FourierTranslation w).continuous.comp (𝓕₂).continuous)) ?_
  intro f
  change 𝓕₂ (l2Modulation w (f.toLp 2)) = l2FourierTranslation w (𝓕₂ (f.toLp 2))
  let g := SchwartzMap.smulLeftCLM F (l2ModulationPhase w) f
  have hg : l2Modulation w (f.toLp 2) = g.toLp 2 := by
    apply Lp.ext
    filter_upwards [coe_l2Modulation_ae w (f.toLp 2), f.coeFn_toLp (p := 2) two_ne_zero volume,
      g.coeFn_toLp (p := 2) two_ne_zero volume] with x hmod hf hg
    rw [hmod, hf, hg, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_l2ModulationPhase w)]
  change 𝓕 (l2Modulation w (f.toLp 2)) = l2FourierTranslation w (𝓕 (f.toLp 2))
  rw [hg, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 g).coeFn_toLp (p := 2) two_ne_zero volume,
    coe_l2FourierTranslation_ae w ((𝓕 f).toLp 2),
    (measurePreserving_sub w).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 f).coeFn_toLp (p := 2) two_ne_zero volume)] with ξ hg htranslate hf
  change ((𝓕 f).toLp 2 : L²) (ξ - w) = (𝓕 f) (ξ - w) at hf
  rw [hg, htranslate, hf]
  exact fourier_schwartz_modulation w f ξ

/-- Modulation shifts the almost-everywhere Fourier representative by `w`. -/
theorem fourierTransform_l2Modulation_ae (w : X) (U : L²) :
    (𝓕₂ (l2Modulation w U) : X → F) =ᵐ[volume] fun ξ ↦ 𝓕₂ U (ξ - w) := by
  rw [fourierTransform_l2Modulation]
  exact coe_l2FourierTranslation_ae w _

/-- A cutoff equal to one on the band can be inserted to the right of its sharp projection. -/
theorem starProjection_l2FourierBand_mul_cutoff {B : Set X} (hB : MeasurableSet B)
    (χ : X → ℝ) (hχ : Measurable χ) (hb : ∀ ξ, |χ ξ| ≤ 1)
    (hone : ∀ ξ ∈ B, χ ξ = 1) :
    (l2FourierBand (F := F) B hB).starProjection * l2FourierCutoffCLM χ hχ hb =
      (l2FourierBand B hB).starProjection := by
  ext U : 1
  change (l2FourierBand B hB).starProjection (l2FourierCutoffCLM χ hχ hb U) =
    (l2FourierBand B hB).starProjection U
  rw [l2FourierCutoffCLM_apply]
  apply (𝓕₂).injective
  apply Lp.ext
  filter_upwards [fourierTransform_starProjection_l2FourierBand_ae hB (l2FourierCutoff χ hχ hb U),
    fourierTransform_l2FourierCutoff_ae χ hχ hb U,
    fourierTransform_starProjection_l2FourierBand_ae hB U] with ξ hleft hcut hright
  rw [hleft, hright]
  by_cases hξ : ξ ∈ B
  · simp only [Set.indicator_of_mem hξ, hcut, hone ξ hξ, Complex.ofReal_one, one_smul]
  · simp only [Set.indicator_of_notMem hξ]

/-- A cutoff vanishing outside radius `2 * R` kills a radius-`R` Fourier band
after modulation by a frequency with norm greater than `3 * R`. -/
theorem l2FourierCutoff_mul_modulation_mul_starProjection_eq_zero
    {B : Set X} (hB : MeasurableSet B) {R : ℝ} (hball : B ⊆ Metric.closedBall 0 R)
    (χ : X → ℝ) (hχ : Measurable χ) (hb : ∀ ξ, |χ ξ| ≤ 1)
    (hzero : ∀ ξ, 2 * R < ‖ξ‖ → χ ξ = 0) {w : X} (hw : 3 * R < ‖w‖) :
    l2FourierCutoffCLM χ hχ hb * l2Modulation w *
      (l2FourierBand (F := F) B hB).starProjection = 0 := by
  ext U : 1
  let P := (l2FourierBand (F := F) B hB).starProjection
  change l2FourierCutoffCLM χ hχ hb (l2Modulation w (P U)) = 0
  rw [l2FourierCutoffCLM_apply]
  apply (𝓕₂).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [fourierTransform_l2FourierCutoff_ae χ hχ hb (l2Modulation w (P U)),
    fourierTransform_l2Modulation_ae w (P U),
    (measurePreserving_sub w).quasiMeasurePreserving.ae_eq_comp
      (fourierTransform_starProjection_l2FourierBand_ae hB U),
    Lp.coeFn_zero F 2 (volume : Measure X)] with ξ hcut hmod hproj hz
  change 𝓕₂ (P U) (ξ - w) = B.indicator (𝓕₂ U : X → F) (ξ - w) at hproj
  change (0 : L²) ξ = (0 : F) at hz
  rw [hcut, hmod, hproj, hz]
  by_cases hξ : ξ - w ∈ B
  · have hnear := mem_closedBall_zero_iff.mp (hball hξ)
    have htriangle : ‖w‖ ≤ ‖ξ‖ + ‖ξ - w‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le ξ (ξ - w)
    have hfar : 2 * R < ‖ξ‖ := by linarith only [htriangle, hnear, hw]
    rw [hzero ξ hfar, Complex.ofReal_zero, zero_smul]
  · rw [Set.indicator_of_notMem hξ, smul_zero]

end NLW
