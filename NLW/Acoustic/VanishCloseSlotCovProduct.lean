module

public import NLW.Scalar.WeylPairOrder
public import NLW.Scalar.WeylCompose
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform

import NLW.Angular.DyadicSeparation
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The principal Weyl product of two evaluated symbols

Appendix B.4, (B.19): the principal term of the product of two Weyl quantizations is the
quantization of the pointwise product of the symbols. On the Fourier side the two shift variables
enter the midpoint only through their sum, and the Fourier transform of a product is the convolution
of the Fourier transforms.

The frozen pairings are stated for finite shift measures. Dividing an amplitude by
a positive density and integrating against that density changes neither the single
nor the double shift integral.
-/

public section

open MeasureTheory
open scoped ContDiff Convolution FourierTransform SchwartzMap

namespace NLW

/-- The shift measure with density `w`. -/
@[expose] noncomputable def slotCovShiftMeasure (w : Space → ℝ) : Measure Space :=
  (volume : Measure Space).withDensity fun z ↦ ENNReal.ofReal (w z)

/-- An integrable density gives a finite shift measure. -/
theorem isFiniteMeasure_slotCovShiftMeasure {w : Space → ℝ} (hw : Integrable w) :
    IsFiniteMeasure (slotCovShiftMeasure w) :=
  isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral

/-- Appendix B.4, (B.19): the Fourier-side action is unchanged when the amplitude is divided by the
density of the shift measure. -/
theorem weylFourierOp_slotCovShiftMeasure {w : Space → ℝ} (hw : Measurable w)
    (hw₀ : ∀ z, 0 < w z) (q : Space → Space → ℂ) (v : Space → ℂ) (x : Space) :
    weylFourierOp (slotCovShiftMeasure w) (fun z ξ ↦ (w z)⁻¹ • q z ξ) v x =
      weylFourierOp volume q v x := by
  unfold weylFourierOp slotCovShiftMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hw₀ z).le, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ (hw₀ z).ne', one_smul]

/-- The double-shift integral is unchanged when both factors are divided by the
density of their shift measures. -/
theorem weylPairIntegral_slotCovShiftMeasure {w : Space → ℝ} (hw : Measurable w)
    (hw₀ : ∀ z, 0 < w z) (a : Space × Space → Space → ℂ) (v : Space → ℂ) (x : Space) :
    weylPairIntegral (slotCovShiftMeasure w) (slotCovShiftMeasure w)
        (fun p ξ ↦ ((w p.1)⁻¹ * (w p.2)⁻¹) • a p ξ) v x =
      weylPairIntegral volume volume a v x := by
  have hm : Measurable fun z : Space × Space ↦ ENNReal.ofReal (w z.1) * ENNReal.ofReal (w z.2) :=
    (hw.ennreal_ofReal.comp measurable_fst).mul (hw.ennreal_ofReal.comp measurable_snd)
  unfold weylPairIntegral slotCovShiftMeasure
  rw [prod_withDensity hw.ennreal_ofReal hw.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw₀ _).le, ENNReal.toReal_ofReal (hw₀ _).le,
    smul_mul_assoc, smul_smul, mul_mul_mul_comm, mul_inv_cancel₀ (hw₀ _).ne',
    mul_inv_cancel₀ (hw₀ _).ne', one_mul, one_smul]

/-- The Fourier transform of a product of smooth compactly supported functions is the
convolution of the Fourier transforms. -/
theorem slotCov_fourier_mul_eq_integral {a b : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (z : Space) :
    𝓕 (fun y ↦ a y * b y) z = ∫ p, 𝓕 a p * 𝓕 b (z - p) := by
  let A : 𝓢(Space, ℂ) := hac.toSchwartzMap ha
  let B : 𝓢(Space, ℂ) := hbc.toSchwartzMap hb
  have hB : 𝓕⁻ (𝓕 b) = b := by
    change 𝓕⁻ (𝓕 (B : Space → ℂ)) = (B : Space → ℂ)
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  have hi : Integrable (𝓕 b) := by
    change Integrable (𝓕 (B : Space → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 B).integrable
  have h := congrFun (fourier_mul_fourierInv_eq_convolution A hi) z
  rw [hB] at h
  exact h

/-- Appendix B.4, (B.19): for symbols whose spatial slices are smooth with compact support and whose
Fourier amplitudes have an integrable bound, the principal double-shift integral is the action of
the pointwise product of the symbols. -/
theorem weylPairIntegral_fourier_eq_weylFourierOp_mul {a b : Space → Space → ℂ}
    (ha : ∀ ξ, ContDiff ℝ ∞ (a ξ)) (hac : ∀ ξ, HasCompactSupport (a ξ))
    (hb : ∀ ξ, ContDiff ℝ ∞ (b ξ)) (hbc : ∀ ξ, HasCompactSupport (b ξ))
    (ham : Measurable (Function.uncurry fun z ξ ↦ 𝓕 (a ξ) z))
    (hbm : Measurable (Function.uncurry fun z ξ ↦ 𝓕 (b ξ) z))
    {A B : Space → ℝ} (hA : Integrable A) (hB : Integrable B)
    (haA : ∀ z ξ, ‖𝓕 (a ξ) z‖ ≤ A z) (hbB : ∀ z ξ, ‖𝓕 (b ξ) z‖ ≤ B z)
    {u : Space → ℂ} (hu : Measurable u) {C : ℝ} (huC : ∀ ξ, ‖u ξ‖ ≤ C) (x : Space) :
    weylPairIntegral volume volume (fun p ξ ↦ 𝓕 (a ξ) p.1 * 𝓕 (b ξ) p.2) u x =
      weylFourierOp volume (fun z ξ ↦ 𝓕 (fun y ↦ a ξ y * b ξ y) z) u x := by
  let m (z : Space) : Space := x - (1 / 2 : ℝ) • z
  let G (p : Space × Space) : ℂ :=
    𝓕 (a (m (p.1 + p.2))) p.1 * 𝓕 (b (m (p.1 + p.2))) p.2 * u (x - (p.1 + p.2))
  have hm : Measurable m := by unfold m; fun_prop
  have hs : Measurable fun p : Space × Space ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have hGm : Measurable G :=
    ((ham.comp (measurable_fst.prodMk (hm.comp hs))).mul
      (hbm.comp (measurable_snd.prodMk (hm.comp hs)))).mul (hu.comp (measurable_const.sub hs))
  have hGi : Integrable G ((volume : Measure Space).prod volume) := by
    refine ((hA.mul_prod hB).mul_const C).mono' hGm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    simp only [G, norm_mul]
    exact mul_le_mul (mul_le_mul (haA _ _) (hbB _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (haA p.1 0))) (huC _) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (haA p.1 0)) ((norm_nonneg _).trans (hbB p.2 0)))
  have hT : MeasurePreserving (fun p : Space × Space ↦ (p.1, -p.1 + p.2))
      ((volume : Measure Space).prod volume) (volume.prod volume) :=
    measurePreserving_prod_neg_add volume volume
  have hGT : Integrable (fun p : Space × Space ↦ G (p.1, -p.1 + p.2))
      ((volume : Measure Space).prod volume) := hT.integrable_comp_of_integrable hGi
  have hchange : ∫ p, G p ∂((volume : Measure Space).prod volume) =
      ∫ p : Space × Space, G (p.1, -p.1 + p.2) ∂((volume : Measure Space).prod volume) := by
    conv_lhs => rw [← hT.map_eq]
    exact integral_map hT.measurable.aemeasurable hGm.aestronglyMeasurable
  change ∫ p, G p ∂((volume : Measure Space).prod volume) = _
  rw [hchange, integral_prod_symm _ hGT]
  unfold weylFourierOp
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [slotCov_fourier_mul_eq_integral (ha _) (hac _) (hb _) (hbc _), ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [G, m, add_neg_cancel_left]
  rw [show -p + z = z - p by abel]

end NLW
