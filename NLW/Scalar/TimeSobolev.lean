module

public import NLW.Statement
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Half-line Sobolev and weighted Fourier estimates

Integration over a forward unit interval gives a bound with the same constant
at every starting point, including the endpoint of the half-line.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

section Time

variable {E : Type*} [NormedAddCommGroup E]

private theorem intervalIntegrable_of_memLp_Ici {g : ℝ → E} {a s t : ℝ}
    (hg : MemLp g 2 (volume.restrict (Ici a))) (has : a ≤ s) (hst : s ≤ t) :
    IntervalIntegrable g volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hsub : Ioc s t ⊆ Ici a := fun _ hx ↦ has.trans hx.1.le
  exact (hg.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)

private theorem volume_real_restrict_unit (t : ℝ) :
    (volume.restrict (Ioc t (t + 1))).real univ = 1 := by
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left]
  norm_num

private theorem integral_norm_Ioc_add_one_le {f : ℝ → E} {a t : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ici a))) (ht : a ≤ t) :
    (∫ s in Ioc t (t + 1), ‖f s‖) ≤ Real.sqrt (∫ s in Ici a, ‖f s‖ ^ 2) := by
  have hsub : Ioc t (t + 1) ⊆ Ici a := fun _ hs ↦ ht.trans hs.1.le
  have hlocal := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := fun s ↦ ‖f s‖) (g := fun _ ↦ (1 : ℝ))
    (by simpa using hlocal.norm) (by simpa using
      (memLp_const (μ := volume.restrict (Ioc t (t + 1))) (p := 2) (1 : ℝ)))
  have hsq : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Ici a) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  calc
    (∫ s in Ioc t (t + 1), ‖f s‖) ≤ Real.sqrt (∫ s in Ioc t (t + 1), ‖f s‖ ^ 2) := by
      simpa [Real.norm_of_nonneg (norm_nonneg _), Real.sqrt_eq_rpow, Real.rpow_natCast,
        integral_const, volume_real_restrict_unit] using hcs
    _ ≤ Real.sqrt (∫ s in Ici a, ‖f s‖ ^ 2) :=
      Real.sqrt_le_sqrt (setIntegral_mono_set hsq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hsub))

variable [NormedSpace ℝ E]

/-- A half-line representative satisfying the interval primitive identity is continuous up to
the initial point. -/
theorem continuousOn_Ici_of_intervalIntegral {f g : ℝ → E} {a : ℝ}
    (hg : MemLp g 2 (volume.restrict (Ici a)))
    (hprimitive : ∀ s t, a ≤ s → s ≤ t → f t - f s = ∫ r in s..t, g r) :
    ContinuousOn f (Ici a) := by
  intro t ht
  have ht' : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
  have hab : a ≤ t + 1 := le_trans ht ht'.le
  have hcont : ContinuousOn (fun s ↦ ∫ r in a..s, g r) (Icc a (t + 1)) := by
    simpa only [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_of_memLp_Ici hg le_rfl hab)
        (left_mem_uIcc (a := a) (b := t + 1))
  have hloc : ContinuousOn f (Icc a (t + 1)) := by
    apply (hcont.add continuousOn_const).congr
    intro s hs
    exact sub_eq_iff_eq_add.mp (hprimitive a s le_rfl hs.1)
  apply (hloc t ⟨ht, ht'.le⟩).mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht'))

/-- On any closed right half-line the norm of an interval primitive is bounded pointwise
by the sum of its time `L²` norm and that of its derivative, with coefficient one.
The primitive identity allows a locally absolutely continuous representative. -/
theorem norm_le_timeSobolev_of_intervalIntegral {f g : ℝ → E} {a : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ici a))) (hg : MemLp g 2 (volume.restrict (Ici a)))
    (hprimitive : ∀ s t, a ≤ s → s ≤ t → f t - f s = ∫ r in s..t, g r)
    {t : ℝ} (ht : a ≤ t) :
    ‖f t‖ ≤ Real.sqrt (∫ s in Ici a, ‖f s‖ ^ 2) + Real.sqrt (∫ s in Ici a, ‖g s‖ ^ 2) := by
  let J := Ioc t (t + 1)
  have ht' : t ≤ t + 1 := le_add_of_nonneg_right zero_le_one
  have hsub : J ⊆ Ici a := fun _ hs ↦ ht.trans hs.1.le
  have hiG : IntegrableOn (fun s ↦ ‖g s‖) J :=
    (intervalIntegrable_of_memLp_Ici hg ht ht').norm.1
  have hiF : IntegrableOn (fun s ↦ ‖f s‖) J :=
    ((hf.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)).norm
  have hJ : (volume.restrict J).real univ = 1 := volume_real_restrict_unit t
  have havg : ‖f t‖ ≤ (∫ s in J, ‖f s‖) + ∫ s in J, ‖g s‖ := by
    calc
      ‖f t‖ = ∫ _ in J, ‖f t‖ := by rw [integral_const, hJ, one_smul]
      _ ≤ ∫ s in J, ‖f s‖ + (∫ r in J, ‖g r‖) := by
        refine integral_mono_ae (integrable_const _) (hiF.add (integrable_const _)) ?_
        refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs ↦ ?_)
        have hs' : t ≤ s := hs.1.le
        calc
          ‖f t‖ = ‖f s - (f s - f t)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖f s‖ + ‖f s - f t‖ := norm_sub_le _ _
          _ ≤ ‖f s‖ + (∫ r in t..s, ‖g r‖) := by
            rw [hprimitive t s ht hs']
            exact add_le_add_right (intervalIntegral.norm_integral_le_integral_norm (f := g) hs') _
          _ ≤ ‖f s‖ + ∫ r in J, ‖g r‖ := by
            rw [intervalIntegral.integral_of_le hs']
            have hsmall : Ioc t s ⊆ J := fun _ hr ↦ ⟨hr.1, hr.2.trans hs.2⟩
            exact add_le_add_right (setIntegral_mono_set hiG
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Filter.Eventually.of_forall hsmall)) _
      _ = (∫ s in J, ‖f s‖) + ∫ s in J, ‖g s‖ := by
        rw [integral_add hiF (integrable_const _), integral_const, hJ, one_smul]
  exact havg.trans (add_le_add (integral_norm_Ioc_add_one_le hf ht)
    (integral_norm_Ioc_add_one_le hg ht))

variable [CompleteSpace E]

/-- Differentiable specialization of the half-line estimate. At the initial point
only continuity from within the half-line is required. -/
theorem norm_le_timeSobolev_of_hasDerivAt {f g : ℝ → E} {a : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ici a))) (hg : MemLp g 2 (volume.restrict (Ici a)))
    (hcont : ContinuousOn f (Ici a)) (hderiv : ∀ t ∈ Ioi a, HasDerivAt f (g t) t)
    {t : ℝ} (ht : a ≤ t) :
    ‖f t‖ ≤ Real.sqrt (∫ s in Ici a, ‖f s‖ ^ 2) + Real.sqrt (∫ s in Ici a, ‖g s‖ ^ 2) := by
  refine norm_le_timeSobolev_of_intervalIntegral hf hg (fun s u has hsu ↦ ?_) ht
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsu
    (hcont.mono fun _ hx ↦ has.trans hx.1)
    (fun x hx ↦ hderiv x (has.trans_lt hx.1))
    (intervalIntegrable_of_memLp_Ici hg has hsu)).symm

end Time

section Fourier

/-- The order-three Fourier weight on three-dimensional space, `⟨ξ⟩³`. -/
@[expose] noncomputable def fourierSobolevWeight (ξ : Space) : ℝ :=
  (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ 3

/-- The order-three Fourier weight is strictly positive. -/
theorem fourierSobolevWeight_pos (ξ : Space) : 0 < fourierSobolevWeight ξ := by
  unfold fourierSobolevWeight
  positivity

/-- The reciprocal of the order-three Fourier weight is square integrable in dimension three. -/
theorem memLp_inv_fourierSobolevWeight :
    MemLp (fun ξ : Space ↦ (fourierSobolevWeight ξ)⁻¹) 2 volume := by
  have hcont : Continuous fourierSobolevWeight := by
    unfold fourierSobolevWeight
    fun_prop
  refine (memLp_two_iff_integrable_sq
    (hcont.inv₀ fun ξ ↦ (fourierSobolevWeight_pos ξ).ne').aestronglyMeasurable).mpr ?_
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure Space)) (r := 6)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine hi.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hp : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
  change _ = ((fourierSobolevWeight ξ)⁻¹) ^ 2
  rw [fourierSobolevWeight, inv_pow, ← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by decide,
    pow_mul, Real.sq_sqrt hp]
  norm_num [Real.rpow_neg hp]

/-- The spatial Cauchy–Schwarz constant is the `L²` norm of `⟨ξ⟩⁻³`. -/
noncomputable def fourierSobolevConstant : ℝ :=
  ‖memLp_inv_fourierSobolevWeight.toLp (fun ξ ↦ (fourierSobolevWeight ξ)⁻¹)‖

/-- Multiplication by `⟨ξ⟩⁻³` sends weighted Fourier data in `L²` to `L¹`. -/
noncomputable def fourierUnweight :
    Lp ℂ 2 (volume : Measure Space) →L[ℝ] Lp ℂ 1 (volume : Measure Space) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).holderL volume 2 2 1)
    (memLp_inv_fourierSobolevWeight.toLp (fun ξ ↦ (fourierSobolevWeight ξ)⁻¹))

/-- The unweighting map has the stated pointwise formula almost everywhere. -/
theorem ae_fourierUnweight (F : Lp ℂ 2 (volume : Measure Space)) :
    fourierUnweight F =ᵐ[volume] fun ξ ↦ (fourierSobolevWeight ξ)⁻¹ • F ξ := by
  unfold fourierUnweight
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder _ F).trans ?_
  filter_upwards [memLp_inv_fourierSobolevWeight.coeFn_toLp] with ξ hξ
  rw [ContinuousLinearMap.lsmul_apply, hξ]

/-- Spatial Cauchy–Schwarz for the Fourier `L¹` norm. -/
theorem norm_fourierUnweight_le (F : Lp ℂ 2 (volume : Measure Space)) :
    ‖fourierUnweight F‖ ≤ fourierSobolevConstant * ‖F‖ := by
  unfold fourierUnweight fourierSobolevConstant
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).norm_holder_apply_apply_le _ F).trans ?_
  calc
    _ ≤ 1 * ‖memLp_inv_fourierSobolevWeight.toLp (fun ξ ↦ (fourierSobolevWeight ξ)⁻¹)‖ *
        ‖F‖ := by gcongr; exact ContinuousLinearMap.opNorm_lsmul_le
    _ = _ := by rw [one_mul]

private theorem ae_fourierUnweight_of_ae_weighted {φ : Space → ℂ}
    {F : Lp ℂ 2 (volume : Measure Space)}
    (hφ : F =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • φ ξ) :
    fourierUnweight F =ᵐ[volume] φ := by
  refine (ae_fourierUnweight F).trans ?_
  filter_upwards [hφ] with ξ hξ
  rw [hξ, ← mul_smul, inv_mul_cancel₀ (fourierSobolevWeight_pos ξ).ne', one_smul]

private theorem norm_fourierUnweight_eq_integral_norm {φ : Space → ℂ}
    {F : Lp ℂ 2 (volume : Measure Space)}
    (hφ : F =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • φ ξ) :
    ‖fourierUnweight F‖ = ∫ ξ, ‖φ ξ‖ :=
  (L1.norm_eq_integral_norm _).trans
    (integral_congr_ae ((ae_fourierUnweight_of_ae_weighted hφ).fun_comp norm))

/-- An actual Fourier profile is integrable whenever its order-three weighted representative
is in `L²`. Its integral norm is bounded by the spatial Cauchy–Schwarz constant. -/
theorem integrable_fourier_of_ae_weighted {φ : Space → ℂ}
    {F : Lp ℂ 2 (volume : Measure Space)}
    (hφ : F =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • φ ξ) :
    Integrable φ ∧ (∫ ξ, ‖φ ξ‖) ≤ fourierSobolevConstant * ‖F‖ :=
  ⟨(memLp_one_iff_integrable.mp (Lp.memLp (fourierUnweight F))).congr
    (ae_fourierUnweight_of_ae_weighted hφ),
    (norm_fourierUnweight_eq_integral_norm hφ) ▸ norm_fourierUnweight_le F⟩

/-- For an interval primitive of weighted spatial Fourier data, the unweighted spatial
`L¹` norm belongs to `L²` in time and satisfies a uniform pointwise bound on the half-line. -/
theorem fourierUnweight_timeSobolev {F G : ℝ → Lp ℂ 2 (volume : Measure Space)} {a : ℝ}
    (hF : MemLp F 2 (volume.restrict (Ici a))) (hG : MemLp G 2 (volume.restrict (Ici a)))
    (hprimitive : ∀ s t, a ≤ s → s ≤ t → F t - F s = ∫ r in s..t, G r) :
    MemLp (fourierUnweight ∘ F) 2 (volume.restrict (Ici a)) ∧
      ∀ t ∈ Ici a, ‖fourierUnweight (F t)‖ ≤ fourierSobolevConstant *
        (Real.sqrt (∫ s in Ici a, ‖F s‖ ^ 2) + Real.sqrt (∫ s in Ici a, ‖G s‖ ^ 2)) := by
  refine ⟨fourierUnweight.comp_memLp' hF, fun t ht ↦ (norm_fourierUnweight_le _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (norm_le_timeSobolev_of_intervalIntegral hF hG hprimitive ht)
    (norm_nonneg _)

/-- For Fourier profiles represented by the weighted interval primitive, the actual spatial
integral norms have the same uniform bound and are square integrable in time. -/
theorem fourierL1_timeSobolev_of_ae_weighted
    {φ : ℝ → Space → ℂ} {F G : ℝ → Lp ℂ 2 (volume : Measure Space)} {a : ℝ}
    (hF : MemLp F 2 (volume.restrict (Ici a))) (hG : MemLp G 2 (volume.restrict (Ici a)))
    (hprimitive : ∀ s t, a ≤ s → s ≤ t → F t - F s = ∫ r in s..t, G r)
    (hφ : ∀ t ∈ Ici a, F t =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • φ t ξ) :
    MemLp (fun t ↦ ∫ ξ, ‖φ t ξ‖) 2 (volume.restrict (Ici a)) ∧
      Real.sqrt (∫ t in Ici a, (∫ ξ, ‖φ t ξ‖) ^ 2) ≤
        fourierSobolevConstant * Real.sqrt (∫ t in Ici a, ‖F t‖ ^ 2) ∧
      ∀ t ∈ Ici a, Integrable (φ t) ∧ (∫ ξ, ‖φ t ξ‖) ≤ fourierSobolevConstant *
        (Real.sqrt (∫ s in Ici a, ‖F s‖ ^ 2) + Real.sqrt (∫ s in Ici a, ‖G s‖ ^ 2)) := by
  have hnorm (t : ℝ) (ht : t ∈ Ici a) :
      ‖fourierUnweight (F t)‖ = ∫ ξ, ‖φ t ξ‖ :=
    norm_fourierUnweight_eq_integral_norm (hφ t ht)
  obtain ⟨hmem, hbound⟩ := fourierUnweight_timeSobolev hF hG hprimitive
  have hL2 : MemLp (fun t ↦ ∫ ξ, ‖φ t ξ‖) 2 (volume.restrict (Ici a)) :=
    hmem.norm.ae_eq ((ae_restrict_iff' measurableSet_Ici).2
      (Filter.Eventually.of_forall hnorm))
  refine ⟨hL2, ?_, fun t ht ↦
    ⟨(integrable_fourier_of_ae_weighted (hφ t ht)).1, (hnorm t ht) ▸ hbound t ht⟩⟩
  have hC : 0 ≤ fourierSobolevConstant := norm_nonneg _
  have hF2 := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hsquare := hF2.const_mul (fourierSobolevConstant ^ 2)
  calc
    _ ≤ Real.sqrt (∫ t in Ici a, fourierSobolevConstant ^ 2 * ‖F t‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      refine integral_mono_ae hL2.integrable_sq hsquare ((ae_restrict_iff' measurableSet_Ici).2 ?_)
      exact Filter.Eventually.of_forall fun t ht ↦ by
        have hb := (hnorm t ht) ▸ norm_fourierUnweight_le (F t)
        simpa only [mul_pow] using
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hb 2
    _ = _ := by rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

end Fourier

end NLW
