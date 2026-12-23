module

public import NLW.Statement
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.NormNum

/-! # Spatial cutoff limits of multiplier commutators -/

public section

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal FourierTransform

namespace NLW

local notation "L²" => Lp (α := Space) ℂ 2 volume

/-- Localize a complex coefficient by the real cutoff at spatial scale `R`. -/
@[expose] def spatialCutoff (χ : Space → ℝ) (a : Space → ℂ) (R : ℝ) (x : Space) : ℂ :=
  χ (R⁻¹ • x) • a x

/-- A compactly supported cutoff gives a compactly supported coefficient at every nonzero scale. -/
theorem hasCompactSupport_spatialCutoff {χ : Space → ℝ} (hχ : HasCompactSupport χ)
    (a : Space → ℂ) {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (spatialCutoff χ a R) :=
  (hχ.comp_smul (inv_ne_zero hR)).smul_right

/-- A cutoff preserves the differentiability class of the coefficient. -/
theorem contDiff_spatialCutoff {n : WithTop ℕ∞} {χ : Space → ℝ} (hχ : ContDiff ℝ n χ)
    {a : Space → ℂ} (ha : ContDiff ℝ n a) (R : ℝ) :
    ContDiff ℝ n (spatialCutoff χ a R) :=
  (hχ.comp (contDiff_const_smul R⁻¹)).smul ha

/-- Uniform bounds on a coefficient are inherited by its cutoff. -/
theorem norm_spatialCutoff_le {χ : Space → ℝ} (hχ : ∀ x, ‖χ x‖ ≤ 1)
    {a : Space → ℂ} {K : ℝ} (ha : ∀ x, ‖a x‖ ≤ K) (R : ℝ) (x : Space) :
    ‖spatialCutoff χ a R x‖ ≤ K := by
  rw [spatialCutoff, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ _)).trans (ha x)

/-- A cutoff equal to one near zero leaves the coefficient at each fixed point eventually equal
to its original value. -/
theorem eventuallyEq_spatialCutoff {χ : Space → ℝ} (hχ : ∀ᶠ y in 𝓝 (0 : Space), χ y = 1)
    (a : Space → ℂ) (x : Space) :
    (fun R : ℝ ↦ spatialCutoff χ a R x) =ᶠ[atTop] fun _ ↦ a x := by
  have hs : Tendsto (fun R : ℝ ↦ R⁻¹ • x) atTop (𝓝 (0 : Space)) :=
    zero_smul ℝ x ▸ tendsto_inv_atTop_zero.smul tendsto_const_nhds
  filter_upwards [hs.eventually hχ] with R hR
  rw [spatialCutoff, hR, one_smul]

private theorem memLp_mul_coeff {a : Space → ℂ} {K : ℝ}
    (ha : Measurable a) (hK : ∀ x, ‖a x‖ ≤ K) (v : L²) :
    MemLp (fun x ↦ a x * v x) 2 volume := by
  have hK₀ : 0 ≤ K := (norm_nonneg (a 0)).trans (hK 0)
  refine ((Lp.memLp v).const_mul (K : ℂ)).of_le
    (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
  exact Eventually.of_forall fun x ↦ by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK₀]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

/-- Multiplication of an `L²` function by a bounded measurable coefficient. -/
def mulCoefficientL2 (a : Space → ℂ) {K : ℝ}
    (ha : Measurable a) (hK : ∀ x, ‖a x‖ ≤ K) (v : L²) : L² :=
  (memLp_mul_coeff ha hK v).toLp (fun x ↦ a x * v x)

/-- The `L²` coefficient product has the pointwise product as an almost-everywhere representative. -/
theorem coeFn_mulCoefficientL2 (a : Space → ℂ) {K : ℝ}
    (ha : Measurable a) (hK : ∀ x, ‖a x‖ ≤ K) (v : L²) :
    ⇑(mulCoefficientL2 a ha hK v) =ᵐ[volume] fun x ↦ a x * v x := by
  unfold mulCoefficientL2
  exact (memLp_mul_coeff ha hK v).coeFn_toLp

/-- Multiplication by a bounded measurable coefficient as a continuous complex linear map. -/
@[expose] def mulCoefficientL2CLM (a : Space → ℂ) {K : ℝ}
    (ha : Measurable a) (hK : ∀ x, ‖a x‖ ≤ K) : L² →L[ℂ] L² := by
  let M : L² →ₗ[ℂ] L² :=
    { toFun := mulCoefficientL2 a ha hK
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [coeFn_mulCoefficientL2 a ha hK (u + v), Lp.coeFn_add u v,
          Lp.coeFn_add (mulCoefficientL2 a ha hK u) (mulCoefficientL2 a ha hK v),
          coeFn_mulCoefficientL2 a ha hK u, coeFn_mulCoefficientL2 a ha hK v]
          with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        apply Lp.ext
        filter_upwards [coeFn_mulCoefficientL2 a ha hK (c • v), Lp.coeFn_smul c v,
          Lp.coeFn_smul c (mulCoefficientL2 a ha hK v), coeFn_mulCoefficientL2 a ha hK v]
          with x h₁ h₂ h₃ h₄
        simp only [h₁, h₂, h₃, h₄, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm] }
  refine M.mkContinuous K fun v ↦ Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulCoefficientL2 a ha hK v] with x hx
  change ‖mulCoefficientL2 a ha hK v x‖ ≤ K * ‖v x‖
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

/-- The `L²` Fourier multiplier with a bounded measurable complex symbol. -/
@[expose] def boundedFourierMultiplierL2 (m : Space → ℂ) {K : ℝ}
    (hm : Measurable m) (hK : ∀ ξ, ‖m ξ‖ ≤ K) : L² →L[ℂ] L² :=
  let F := Lp.fourierTransformₗᵢ Space ℂ
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mulCoefficientL2CLM m hm hK).comp F.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Fourier transform of a bounded multiplier is symbol multiplication almost everywhere. -/
theorem coeFn_fourier_boundedFourierMultiplierL2 (m : Space → ℂ) {K : ℝ}
    (hm : Measurable m) (hK : ∀ ξ, ‖m ξ‖ ≤ K) (v : L²) :
    ⇑(𝓕 (boundedFourierMultiplierL2 m hm hK v) : L²) =ᵐ[volume] fun ξ ↦ m ξ * (𝓕 v) ξ := by
  change ⇑(Lp.fourierTransformₗᵢ Space ℂ ((Lp.fourierTransformₗᵢ Space ℂ).symm
    (mulCoefficientL2 m hm hK (𝓕 v)))) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact coeFn_mulCoefficientL2 m hm hK (𝓕 v)

private theorem tendsto_mulCoefficientL2 {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a : ι → Space → ℂ} {b : Space → ℂ} {K : ℝ}
    (ha : ∀ i, Measurable (a i)) (hb : Measurable b)
    (haK : ∀ i x, ‖a i x‖ ≤ K) (hbK : ∀ x, ‖b x‖ ≤ K) (v : L²)
    (hlim : ∀ x, Tendsto (fun i ↦ a i x) l (𝓝 (b x))) :
    Tendsto (fun i ↦ mulCoefficientL2 (a i) (ha i) (haK i) v) l
      (𝓝 (mulCoefficientL2 b hb hbK v)) := by
  unfold mulCoefficientL2
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2
  let f : ι → Space → ℂ := fun i x ↦ a i x * v x - b x * v x
  let g : Space → ℂ := fun x ↦ (2 * K : ℝ) * v x
  have hf (i : ι) : AEStronglyMeasurable (f i) volume :=
    ((memLp_mul_coeff (ha i) (haK i) v).sub (memLp_mul_coeff hb hbK v)).aestronglyMeasurable
  have hg : MemLp g 2 volume := (Lp.memLp v).const_mul _
  have hK₀ : 0 ≤ K := (norm_nonneg (b 0)).trans (hbK 0)
  have hle (i : ι) (x : Space) : ‖f i x‖ ≤ ‖g x‖ := by
    dsimp only [f, g]
    rw [← sub_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_two hK₀), two_mul]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (haK i x) (hbK x))) (norm_nonneg _)
  have hg_fin : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ)) ≠ ∞ := by
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hg.eLpNorm_lt_top
    simpa using h.ne
  have hdct : Tendsto (fun i ↦ ∫⁻ x, ‖f i x‖ₑ ^ (2 : ℕ)) l (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence'
      (μ := (volume : Measure Space)) (l := l) (f := fun _ ↦ 0)
      (fun x ↦ ‖g x‖ₑ ^ (2 : ℕ))
      (Eventually.of_forall fun i ↦ (hf i).eNorm.pow_const _)
      (Eventually.of_forall fun i ↦ Eventually.of_forall fun x ↦
        pow_le_pow_left (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hle i x)) _)
      hg_fin ?_
    · simpa using h
    · refine Eventually.of_forall fun x ↦ ?_
      have hz : Tendsto (fun i ↦ f i x) l (𝓝 (0 : ℂ)) := by
        simpa only [sub_self] using ((hlim x).mul_const (v x)).sub_const (b x * v x)
      simpa using hz.eNorm.ennrpow_const 2
  change Tendsto (fun i ↦ eLpNorm (f i) 2 volume) l (𝓝 0)
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hf _)]
  simpa using hdct.ennrpow_const (1 / 2 : ℝ)

/-- A measurable cutoff and coefficient produce a measurable coefficient at every scale. -/
theorem measurable_spatialCutoff {χ : Space → ℝ} (hχ : Measurable χ)
    {a : Space → ℂ} (ha : Measurable a) (R : ℝ) :
    Measurable (spatialCutoff χ a R) :=
  (hχ.comp (continuous_const_smul R⁻¹).measurable).smul ha

/-- Multiplication by the spatially cut off coefficient converges strongly on each `L²` input. -/
theorem tendsto_mulCoefficientL2_spatialCutoff {χ : Space → ℝ} (hχ : Measurable χ)
    (hχK : ∀ x, ‖χ x‖ ≤ 1) (hχ₁ : ∀ᶠ x in 𝓝 (0 : Space), χ x = 1)
    {a : Space → ℂ} (ha : Measurable a) {K : ℝ} (haK : ∀ x, ‖a x‖ ≤ K) (v : L²) :
    Tendsto (fun R : ℝ ↦ mulCoefficientL2 (spatialCutoff χ a R)
      (measurable_spatialCutoff hχ ha R) (norm_spatialCutoff_le hχK haK R) v) atTop
      (𝓝 (mulCoefficientL2 a ha haK v)) :=
  tendsto_mulCoefficientL2 (measurable_spatialCutoff hχ ha) ha
    (norm_spatialCutoff_le hχK haK) haK v fun x ↦
      tendsto_const_nhds.congr' (eventuallyEq_spatialCutoff hχ₁ a x).symm

/-- The commutator `A (a v) - a (A v)` of a bounded operator with coefficient multiplication. -/
@[expose] def coefficientCommutatorL2 (A : L² →L[ℂ] L²) (a : Space → ℂ)
    {K : ℝ} (ha : Measurable a) (haK : ∀ x, ‖a x‖ ≤ K) (v : L²) : L² :=
  A (mulCoefficientL2 a ha haK v) - mulCoefficientL2 a ha haK (A v)

/-- Both terms of the commutator converge strongly as the spatial cutoff recedes. -/
theorem tendsto_coefficientCommutatorL2_terms_spatialCutoff
    (A : L² →L[ℂ] L²) {χ : Space → ℝ} (hχ : Measurable χ)
    (hχK : ∀ x, ‖χ x‖ ≤ 1) (hχ₁ : ∀ᶠ x in 𝓝 (0 : Space), χ x = 1)
    {a : Space → ℂ} (ha : Measurable a) {K : ℝ} (haK : ∀ x, ‖a x‖ ≤ K) (v : L²) :
    Tendsto (fun R : ℝ ↦ A (mulCoefficientL2 (spatialCutoff χ a R)
      (measurable_spatialCutoff hχ ha R) (norm_spatialCutoff_le hχK haK R) v)) atTop
      (𝓝 (A (mulCoefficientL2 a ha haK v))) ∧
    Tendsto (fun R : ℝ ↦ mulCoefficientL2 (spatialCutoff χ a R)
      (measurable_spatialCutoff hχ ha R) (norm_spatialCutoff_le hχK haK R) (A v)) atTop
      (𝓝 (mulCoefficientL2 a ha haK (A v))) :=
  ⟨(A.continuous.tendsto _).comp
    (tendsto_mulCoefficientL2_spatialCutoff hχ hχK hχ₁ ha haK v),
    tendsto_mulCoefficientL2_spatialCutoff hχ hχK hχ₁ ha haK (A v)⟩

/-- The cutoff commutator converges strongly on `L²` for any bounded complex linear operator. -/
theorem tendsto_coefficientCommutatorL2_spatialCutoff
    (A : L² →L[ℂ] L²) {χ : Space → ℝ} (hχ : Measurable χ)
    (hχK : ∀ x, ‖χ x‖ ≤ 1) (hχ₁ : ∀ᶠ x in 𝓝 (0 : Space), χ x = 1)
    {a : Space → ℂ} (ha : Measurable a) {K : ℝ} (haK : ∀ x, ‖a x‖ ≤ K) (v : L²) :
    Tendsto (fun R : ℝ ↦ coefficientCommutatorL2 A (spatialCutoff χ a R)
      (measurable_spatialCutoff hχ ha R) (norm_spatialCutoff_le hχK haK R) v) atTop
      (𝓝 (coefficientCommutatorL2 A a ha haK v)) := by
  obtain ⟨h₁, h₂⟩ :=
    tendsto_coefficientCommutatorL2_terms_spatialCutoff A hχ hχK hχ₁ ha haK v
  exact h₁.sub h₂

/-- A weighted Fourier `L²` estimate passes to a strong `L²` limit, with the same limiting
bound. The weight may be unbounded. -/
theorem weighted_fourier_eLpNorm_le_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    [l.IsCountablyGenerated] {f : ι → L²} {g : L²} (h : Tendsto f l (𝓝 g))
    {w : Space → ℝ} (hw : Measurable w) {B : ι → ℝ≥0∞} {C : ℝ≥0∞}
    (hB : Tendsto B l (𝓝 C))
    (hbound : ∀ᶠ i in l, eLpNorm (fun ξ ↦ w ξ • (𝓕 (f i)) ξ) 2 volume ≤ B i) :
    eLpNorm (fun ξ ↦ w ξ • (𝓕 g) ξ) 2 volume ≤ C := by
  have hf : Tendsto (fun i ↦ 𝓕 (f i)) l (𝓝 (𝓕 g)) :=
    ((Lp.fourierTransformₗᵢ Space ℂ).continuous.tendsto g).comp h
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae'
  refine le_of_forall_gt_imp_ge_of_dense fun D hD ↦ ?_
  have hD' : ∀ᶠ i in l, B i < D := hB.eventually (gt_mem_nhds hD)
  have hd : ∀ᶠ n in atTop, eLpNorm (fun ξ ↦ w ξ • (𝓕 (f (s n))) ξ) 2 volume ≤ D :=
    hs.eventually (hbound.mp (hD'.mono fun _ hlt hle ↦ hle.trans hlt.le))
  refine Lp.eLpNorm_le_of_ae_tendsto hd
    (fun n ↦ hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 (f (s n)))))
    (hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 g))) ?_
  filter_upwards [hae] with ξ hξ
  exact hξ.const_smul (w ξ)

/-- A finite weighted Fourier bound gives square integrability of the weighted transform. -/
theorem memLp_weighted_fourier_of_eLpNorm_le (g : L²) {w : Space → ℝ}
    {C : ℝ≥0∞} (hC : C < ∞)
    (h : eLpNorm (fun ξ ↦ w ξ • (𝓕 g) ξ) 2 volume ≤ C) :
    MemLp (fun ξ ↦ w ξ • (𝓕 g) ξ) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2 (h.trans_lt hC)

/-- A weighted Fourier estimate for the cutoff commutators extends to the bounded coefficient,
with the same limiting bound. A finite bound also gives membership in the weighted `L²` space. -/
theorem weighted_fourier_eLpNorm_coefficientCommutatorL2_le
    (A : L² →L[ℂ] L²) {χ : Space → ℝ} (hχ : Measurable χ)
    (hχK : ∀ x, ‖χ x‖ ≤ 1) (hχ₁ : ∀ᶠ x in 𝓝 (0 : Space), χ x = 1)
    {a : Space → ℂ} (ha : Measurable a) {K : ℝ} (haK : ∀ x, ‖a x‖ ≤ K) (v : L²)
    {w : Space → ℝ} (hw : Measurable w) {B : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hB : Tendsto B atTop (𝓝 C))
    (hbound : ∀ᶠ R : ℝ in atTop, eLpNorm (fun ξ ↦ w ξ •
      (𝓕 (coefficientCommutatorL2 A (spatialCutoff χ a R)
        (measurable_spatialCutoff hχ ha R) (norm_spatialCutoff_le hχK haK R) v)) ξ)
      2 volume ≤ B R) :
    eLpNorm (fun ξ ↦ w ξ • (𝓕 (coefficientCommutatorL2 A a ha haK v)) ξ) 2 volume ≤ C :=
  weighted_fourier_eLpNorm_le_of_tendsto
    (tendsto_coefficientCommutatorL2_spatialCutoff A hχ hχK hχ₁ ha haK v) hw hB hbound

end NLW
