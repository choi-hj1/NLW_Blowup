module

public import NLW.Angular.CapArea
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mass of the chordal localization weight on the sphere -/

public section

open MeasureTheory Metric Set

namespace NLW

/-- The angular localization weight with coefficient `H` and center `y`. -/
@[expose] noncomputable def chordalLocalizationWeight (H : ℝ) (y w : UnitSphere) : ℝ :=
  (1 + H * dist w y ^ 2)⁻¹

/-- In the axial coordinate the weight has denominator `1 + 2 H (1 - t)`. -/
theorem chordalLocalizationWeight_eq_inner (H : ℝ) (y w : UnitSphere) :
    chordalLocalizationWeight H y w =
      (1 + 2 * H * (1 - inner ℝ (y : Space) (w : Space)))⁻¹ := by
  rw [chordalLocalizationWeight, unitSphere_dist_sq_eq_two_sub_two_inner]
  ring_nf

/-- At localization coefficient zero the spherical weight has mass one. -/
@[simp] theorem integral_chordalLocalizationWeight_zero (y : UnitSphere) :
    (∫ w, chordalLocalizationWeight 0 y w ∂sphereProb) = 1 := by
  simp [chordalLocalizationWeight]

private theorem intervalIntegral_chordalLocalizationWeight {H : ℝ} (hH : 0 < H) :
    (∫ t in (-1 : ℝ)..1, (1 + 2 * H * (1 - t))⁻¹) =
      Real.log (1 + 4 * H) / (2 * H) := by
  let d := fun t : ℝ => 1 + 2 * H * (1 - t)
  have hend : (-1 : ℝ) ≤ 1 := by norm_num
  have hne (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : d t ≠ 0 := by
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    dsimp only [d]
    positivity
  have hd : Continuous d :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  have hcont : ContinuousOn (fun t => (d t)⁻¹) (Icc (-1 : ℝ) 1) :=
    hd.continuousOn.inv₀ hne
  have hscale : 2 * H ≠ 0 := by positivity
  have hderiv (t : ℝ) (ht : t ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun x => Real.log (d x) / (-(2 * H))) (d t)⁻¹ t := by
    rw [uIcc_of_le hend] at ht
    have hd' : HasDerivAt d (-(2 * H)) t := by
      simpa only [d, mul_neg, mul_one] using
        (((hasDerivAt_id' (x := t)).const_sub 1).const_mul (2 * H)).const_add 1
    simpa only [Function.comp_def, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hscale)] using
      (((Real.hasDerivAt_log (hne t ht)).comp t hd').div_const (-(2 * H)))
  change (∫ t in (-1 : ℝ)..1, (d t)⁻¹) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hend)]
  have hleft : d (-1) = 1 + 4 * H := by dsimp only [d]; ring
  have hright : d 1 = 1 := by simp [d]
  rw [hright, hleft, Real.log_one, zero_div, zero_sub, div_neg, neg_neg]

/-- For positive localization coefficient the mass against sphere probability
is the logarithmic expression, independent of the center. -/
theorem integral_chordalLocalizationWeight_of_pos {H : ℝ} (hH : 0 < H) (y : UnitSphere) :
    (∫ w, chordalLocalizationWeight H y w ∂sphereProb) =
      Real.log (1 + 4 * H) / (4 * H) := by
  let π := fun w : UnitSphere => inner ℝ (y : Space) (w : Space)
  let g := fun t : ℝ => (1 + 2 * H * (1 - t))⁻¹
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hπ : Measurable π := ((innerSL ℝ (y : Space)).continuous.comp continuous_subtypeVal).measurable
  have hg : Measurable g :=
    (measurable_const.add (measurable_const.mul (measurable_const.sub measurable_id))).inv
  have hmap : Measure.map π sphereProb =
      ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1 : ℝ) 1) := by
    ext s hs
    rw [Measure.map_apply hπ hs, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    exact sphereProb_preimage_inner_eq (y : Space) hy hs
  simp_rw [chordalLocalizationWeight_eq_inner]
  change (∫ w, g (π w) ∂sphereProb) = _
  rw [← integral_map hπ.aemeasurable hg.aestronglyMeasurable, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    smul_eq_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  change (1 / 2 : ℝ) * (∫ t in (-1 : ℝ)..1, (1 + 2 * H * (1 - t))⁻¹) = _
  rw [intervalIntegral_chordalLocalizationWeight hH]
  ring

/-- If the localization coefficient is at most `exp (2 ξ)`, the mass is at most
`(1 + ξ) / H`. -/
theorem integral_chordalLocalizationWeight_le {H ξ : ℝ}
    (hH : 0 < H) (hξ : 0 ≤ ξ) (hHξ : H ≤ Real.exp (2 * ξ)) (y : UnitSphere) :
    (∫ w, chordalLocalizationWeight H y w ∂sphereProb) ≤ (1 + ξ) / H := by
  have hexp : 1 ≤ Real.exp (2 * ξ) := Real.one_le_exp (by positivity)
  have harg : 1 + 4 * H ≤ 5 * Real.exp (2 * ξ) := by linarith only [hexp, hHξ]
  have hlog : Real.log (1 + 4 * H) ≤ 4 * (1 + ξ) := by
    calc
      _ ≤ Real.log (5 * Real.exp (2 * ξ)) := Real.log_le_log (by positivity) harg
      _ = Real.log 5 + 2 * ξ := by
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
      _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5), hξ]
  rw [integral_chordalLocalizationWeight_of_pos hH]
  calc
    _ ≤ (4 * (1 + ξ)) / (4 * H) := div_le_div_of_nonneg_right hlog (by positivity)
    _ = _ := by ring

/-- At an interface where the radial cutoff equals one, the scaled angular mass
has the bound used for the localized energy estimate. -/
theorem integral_chordalLocalizationWeight_interface_le (R : ℝ) (N : ℕ) {ε ξ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hξ : 0 ≤ ξ) (y : UnitSphere) :
    (∫ w, chordalLocalizationWeight (ε ^ (2 * N) * Real.exp ((2 - 2 * ε ^ 3) * ξ)) y w
      ∂(ENNReal.ofReal (R ^ 2) • sphereProb)) ≤
      R ^ 2 * (ε ^ (2 * N))⁻¹ * Real.exp (-(2 - 2 * ε ^ 3) * ξ) * (1 + ξ) := by
  let H := ε ^ (2 * N) * Real.exp ((2 - 2 * ε ^ 3) * ξ)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hpow : ε ^ (2 * N) ≤ 1 := pow_le_one₀ hε.le hε₁
  have hHξ : H ≤ Real.exp (2 * ξ) := by
    calc
      H ≤ Real.exp ((2 - 2 * ε ^ 3) * ξ) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg ((2 - 2 * ε ^ 3) * ξ))
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (pow_nonneg hε.le 3) hξ])
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg R), smul_eq_mul]
  change R ^ 2 * (∫ w, chordalLocalizationWeight H y w ∂sphereProb) ≤ _
  calc
    _ ≤ R ^ 2 * ((1 + ξ) / H) :=
      mul_le_mul_of_nonneg_left (integral_chordalLocalizationWeight_le hH hξ hHξ y) (sq_nonneg R)
    _ = _ := by
      simp only [H, div_eq_mul_inv, mul_inv, Real.exp_neg, neg_mul]
      ring

/-- For Euclidean surface area scaled by `R²`, the same interface bound holds
with the total area of the unit sphere as its constant. -/
theorem integral_chordalLocalizationWeight_interface_surface_le (R : ℝ) (N : ℕ) {ε ξ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hξ : 0 ≤ ξ) (y : UnitSphere) :
    (∫ w, chordalLocalizationWeight (ε ^ (2 * N) * Real.exp ((2 - 2 * ε ^ 3) * ξ)) y w
      ∂(ENNReal.ofReal (R ^ 2) • (volume : Measure Space).toSphere)) ≤
      ((volume : Measure Space).toSphere univ).toReal *
        (R ^ 2 * (ε ^ (2 * N))⁻¹ * Real.exp (-(2 - 2 * ε ^ 3) * ξ) * (1 + ξ)) := by
  let σ : Measure UnitSphere := (volume : Measure Space).toSphere
  have hσ : σ univ ≠ 0 := fun h =>
    Measure.toSphere_ne_zero volume (Measure.measure_univ_eq_zero.mp h)
  have hnormalize : σ = σ univ • sphereProb := by
    change (volume : Measure Space).toSphere = σ univ • sphereProb
    rw [sphereProb]
    change σ = σ univ • ((σ univ)⁻¹ • σ)
    rw [smul_smul, mul_comm (σ univ), ENNReal.inv_mul_cancel hσ (measure_ne_top σ _), one_smul]
  have hscaled : ENNReal.ofReal (R ^ 2) • σ =
      σ univ • (ENNReal.ofReal (R ^ 2) • sphereProb) := by
    calc
      _ = ENNReal.ofReal (R ^ 2) • (σ univ • sphereProb) := congrArg _ hnormalize
      _ = _ := smul_comm _ _ _
  change (∫ w, chordalLocalizationWeight (ε ^ (2 * N) * Real.exp ((2 - 2 * ε ^ 3) * ξ)) y w
      ∂(ENNReal.ofReal (R ^ 2) • σ)) ≤ (σ univ).toReal * _
  rw [hscaled, integral_smul_measure, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_chordalLocalizationWeight_interface_le R N hε hε₁ hξ y) ENNReal.toReal_nonneg

end NLW
