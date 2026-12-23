module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-! # All-order spatial regularization

For a compactly supported smooth kernel, convolution differentiates the kernel at every
order. Dilation of the kernel costs exactly one inverse radius per spatial derivative.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

/-- Spatial convolution with the kernel dilated to radius `r` and normalized by the
inverse volume scaling. -/
@[expose] noncomputable def trialSpatialSmooth (r : ℝ) (K f : E → ℝ) (x : E) : ℝ :=
  ∫ y, (r ^ Module.finrank ℝ E)⁻¹ * K (r⁻¹ • (x - y)) * f y

variable [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]

private lemma iteratedFDeriv_smul_convolution {K f : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K)
    (hf : LocallyIntegrable f volume) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun x => ∫ y, f y • K (x - y)) x =
      ∫ y, f y • iteratedFDeriv ℝ n K (x - y) := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let e := (continuousMultilinearCurryFin0 ℝ E ℝ).symm
    change e (∫ y, f y • K (x - y)) = _
    have he := e.toContinuousLinearEquiv.integral_comp_comm (μ := volume)
      (fun y : E => f y • K (x - y))
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at he
    rw [← he]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => e.map_smul (f y) _)
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext ih]
    have hn : ContDiff ℝ 1 (iteratedFDeriv ℝ n K) :=
      hK.iteratedFDeriv_right (by simp)
    have hd := ((hcK.iteratedFDeriv (𝕜 := ℝ) n).hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hf hn x).fderiv
    change fderiv ℝ (fun x => ∫ y, f y • iteratedFDeriv ℝ n K (x - y)) x = _ at hd
    rw [hd]
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ
    change e.symm (∫ y, (ContinuousLinearMap.lsmul ℝ ℝ).precompR E (f y)
        (fderiv ℝ (iteratedFDeriv ℝ n K) (x - y))) = _
    apply e.injective
    rw [e.apply_symm_apply]
    -- Rewrite through the linear isometry that curries the first variable.
    simp only [fderiv_iteratedFDeriv, Function.comp_apply]
    have he := ContinuousLinearEquiv.integral_comp_comm (μ := volume) (𝕜 := ℝ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
      e.toContinuousLinearEquiv (fun y : E => f y • iteratedFDeriv ℝ (n + 1) K (x - y))
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at he
    rw [← he]
    apply integral_congr_ae
    filter_upwards [] with y
    change f y • e (iteratedFDeriv ℝ (n + 1) K (x - y)) =
      e (f y • iteratedFDeriv ℝ (n + 1) K (x - y))
    exact (e.map_smul (f y) _).symm

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] in
private lemma contDiff_dilatedKernel (r : ℝ) {K : E → ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun z => (r ^ Module.finrank ℝ E)⁻¹ • K (r⁻¹ • z)) :=
  (hK.comp (contDiff_id.const_smul r⁻¹)).const_smul _

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] in
private lemma hasCompactSupport_dilatedKernel {r : ℝ} (hr : 0 < r) {K : E → ℝ}
    (hcK : HasCompactSupport K) :
    HasCompactSupport (fun z => (r ^ Module.finrank ℝ E)⁻¹ • K (r⁻¹ • z)) :=
  (hcK.comp_smul (inv_ne_zero hr.ne')).smul_left (f := fun _ => (r ^ Module.finrank ℝ E)⁻¹)

omit [FiniteDimensional ℝ E] [BorelSpace E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] in
private lemma trialSpatialSmooth_eq_convolution (r : ℝ) (K f : E → ℝ) :
    trialSpatialSmooth r K f =
      fun x => ∫ y, f y • ((r ^ Module.finrank ℝ E)⁻¹ • K (r⁻¹ • (x - y))) := by
  funext x
  unfold trialSpatialSmooth
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)

/-- A smooth compactly supported kernel regularizes every continuous input at positive
radius. The input need only be locally integrable for the underlying convolution theorem. -/
theorem contDiff_trialSpatialSmooth {r : ℝ} (hr : 0 < r) {K f : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K) (hf : Continuous f) :
    ContDiff ℝ ∞ (trialSpatialSmooth r K f) := by
  rw [trialSpatialSmooth_eq_convolution]
  exact (hasCompactSupport_dilatedKernel hr hcK).contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) (hf.locallyIntegrable (μ := volume)) (contDiff_dilatedKernel r hK)

/-- At every order the spatial derivative of the regularization places all derivatives
on the dilated kernel. -/
theorem iteratedFDeriv_trialSpatialSmooth {r : ℝ} (hr : 0 < r) {K f : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K) (hf : Continuous f) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (trialSpatialSmooth r K f) x =
      ∫ y, f y • ((r ^ Module.finrank ℝ E)⁻¹ •
        (r⁻¹ ^ n • iteratedFDeriv ℝ n K (r⁻¹ • (x - y)))) := by
  rw [trialSpatialSmooth_eq_convolution, iteratedFDeriv_smul_convolution
    (contDiff_dilatedKernel r hK) (hasCompactSupport_dilatedKernel hr hcK) (hf.locallyIntegrable (μ := volume))]
  have hn : ContDiff ℝ n K := hK.of_le (by simp)
  apply integral_congr_ae
  filter_upwards [] with y
  have hs : ContDiff ℝ n (fun z => K (r⁻¹ • z)) := hn.comp (contDiff_id.const_smul _)
  rw [iteratedFDeriv_const_smul_apply' hs.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hn]

/-- Every derivative is bounded by the kernel derivative's integral norm, a uniform bound
on the input, and one inverse radius per derivative. -/
theorem norm_iteratedFDeriv_trialSpatialSmooth_le_of_bound {r : ℝ} (hr : 0 < r)
    {K f : E → ℝ} (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K) (hf : Continuous f)
    {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (trialSpatialSmooth r K f) x‖ ≤
      r⁻¹ ^ n * (∫ z, ‖iteratedFDeriv ℝ n K z‖) * B := by
  let g (z : E) := ‖iteratedFDeriv ℝ n K z‖
  have hg : Integrable g :=
    ((hK.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
      (hcK.iteratedFDeriv (𝕜 := ℝ) n)).norm
  let e := (Homeomorph.subLeft x).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := volume.measurePreserving_sub_left x
  have hg' : Integrable (fun y => g (r⁻¹ • (x - y))) :=
    he.integrable_comp_of_integrable (hg.comp_smul (inv_ne_zero hr.ne'))
  have hscale : (∫ y, g (r⁻¹ • (x - y))) = r ^ Module.finrank ℝ E * ∫ z, g z := by
    change (∫ y, g (r⁻¹ • e y)) = _
    rw [he.integral_comp' (fun z => g (r⁻¹ • z)),
      Measure.integral_comp_inv_smul_of_nonneg volume g hr.le, smul_eq_mul]
  have hdim : 0 < r ^ Module.finrank ℝ E := pow_pos hr _
  have hn : 0 ≤ r⁻¹ ^ n := pow_nonneg (inv_nonneg.mpr hr.le) _
  rw [iteratedFDeriv_trialSpatialSmooth hr hK hcK hf]
  calc
    _ ≤ ∫ y, B * ((r ^ Module.finrank ℝ E)⁻¹ * (r⁻¹ ^ n * g (r⁻¹ • (x - y)))) := by
      apply norm_integral_le_of_norm_le (((hg'.const_mul _).const_mul _).const_mul _)
      filter_upwards [] with y
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdim.le),
        Real.norm_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right (hB y)
        (mul_nonneg (inv_nonneg.mpr hdim.le) (mul_nonneg hn (norm_nonneg _)))
    _ = r⁻¹ ^ n * (∫ z, g z) * B := by
      simp only [integral_const_mul, hscale]
      calc
        _ = r⁻¹ ^ n * (((r ^ Module.finrank ℝ E)⁻¹ * r ^ Module.finrank ℝ E) *
              ∫ z, g z) * B := by ring
        _ = _ := by rw [inv_mul_cancel₀ hdim.ne', one_mul]

/-- The all-order regularization estimate with the supremum of the absolute value of
the bounded continuous input. -/
theorem norm_iteratedFDeriv_trialSpatialSmooth_le {r : ℝ} (hr : 0 < r)
    {K f : E → ℝ} (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K) (hf : Continuous f)
    (hb : BddAbove (range fun y => ‖f y‖)) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (trialSpatialSmooth r K f) x‖ ≤
      r⁻¹ ^ n * (∫ z, ‖iteratedFDeriv ℝ n K z‖) * (⨆ y, ‖f y‖) :=
  norm_iteratedFDeriv_trialSpatialSmooth_le_of_bound hr hK hcK hf (le_ciSup hb) n x

/-- At the trial radius `√H`, the spatial derivative of order `n` costs the factor
`H ^ (-n / 2)`. -/
theorem norm_iteratedFDeriv_trialSpatialSmooth_sqrt_le {H : ℝ} (hH : 0 < H)
    {K f : E → ℝ} (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K) (hf : Continuous f)
    (hb : BddAbove (range fun y => ‖f y‖)) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (trialSpatialSmooth (Real.sqrt H) K f) x‖ ≤
      H ^ (-(n : ℝ) / 2) * (∫ z, ‖iteratedFDeriv ℝ n K z‖) * (⨆ y, ‖f y‖) := by
  have h := norm_iteratedFDeriv_trialSpatialSmooth_le (Real.sqrt_pos.2 hH) hK hcK hf hb n x
  have hpow : (Real.sqrt H)⁻¹ ^ n = H ^ (-(n : ℝ) / 2) := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hH.le,
      ← Real.rpow_neg hH.le]
    congr 1
    ring
  rwa [hpow] at h

end NLW
