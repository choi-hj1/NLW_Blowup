module

public import NLW.Radial.HyperbolicWeightedRegularization
public import NLW.Radial.JoinedRegularizedErrorPairing

import NLW.Cauchy.CompactIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted pairings for the joined physical average -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

private theorem eLpNorm_two_rpow_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one]

private theorem schur_row {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w g : X → ℝ≥0∞} (hw : Measurable w) (hg : Measurable g) :
    (∫⁻ y, w y * g y ∂μ) ^ (2 : ℝ) ≤
      (∫⁻ y, w y ∂μ) * (∫⁻ y, w y * g y ^ (2 : ℝ) ∂μ) := by
  have hp : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp
    (hw.pow_const (1 / 2 : ℝ)).aemeasurable
    ((hw.pow_const (1 / 2 : ℝ)).mul hg).aemeasurable
  have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hprod (a b : ℝ≥0∞) :
      a ^ (1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) * b) = a * b := by
    rw [← mul_assoc, ← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, hsq]
  simp only [Pi.mul_apply, hprod, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hsq] at h
  simpa only [hsq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] using
    ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)

/-- The two absolute kernel masses control the squared extended (L^2) norm,
with possibly different input and output measures. -/
theorem eLpNorm_sq_integral_kernel_le_of_schur
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} [SFinite μ] [SFinite ν]
    {J : X → Z → ℝ} (hJ : Measurable (uncurry J))
    {A B : ℝ≥0∞}
    (hrow : ∀ x, (∫⁻ y, ‖J x y‖ₑ ∂ν) ≤ A)
    (hcol : ∀ y, (∫⁻ x, ‖J x y‖ₑ ∂μ) ≤ B)
    {f : Z → ℝ} (hf : Measurable f) :
    eLpNorm (fun x ↦ ∫ y, J x y * f y ∂ν) 2 μ ^ (2 : ℝ) ≤
      A * B * eLpNorm f 2 ν ^ (2 : ℝ) := by
  have hF : Measurable (fun q : X × Z ↦ J q.1 q.2 * f q.2) :=
    hJ.mul (hf.comp measurable_snd)
  have hG : Measurable (fun q : X × Z ↦ ‖J q.1 q.2‖ₑ * ‖f q.2‖ₑ ^ (2 : ℝ)) :=
    hJ.eNorm.mul ((hf.comp measurable_snd).eNorm.pow_const _)
  rw [eLpNorm_two_rpow_eq hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable,
    eLpNorm_two_rpow_eq hf.stronglyMeasurable.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ x, A * (∫⁻ y, ‖J x y‖ₑ * ‖f y‖ₑ ^ (2 : ℝ) ∂ν) ∂μ := by
      apply lintegral_mono
      intro x
      have h := eNorm_integral_le_lintegral_eNorm (μ := ν) (fun y ↦ J x y * f y)
      simp only [eNorm_mul] at h
      exact (ENNReal.rpow_le_rpow h (by norm_num)).trans
        ((schur_row (hJ.comp measurable_prodMk_left).eNorm hf.eNorm).trans
          (mul_le_mul' (hrow x) le_rfl))
    _ = A * (∫⁻ y, ∫⁻ x, ‖J x y‖ₑ * ‖f y‖ₑ ^ (2 : ℝ) ∂μ ∂ν) := by
      rw [lintegral_const_mul _ hG.lintegral_prod_right', lintegral_lintegral_swap hG.aemeasurable]
    _ ≤ _ := by
      rw [mul_assoc, ← lintegral_const_mul _ (hf.eNorm.pow_const _)]
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro y
      change (∫⁻ x, ‖J x y‖ₑ * ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ≤ B * ‖f y‖ₑ ^ (2 : ℝ)
      have hJy : Measurable (fun x ↦ ‖J x y‖ₑ) := (hJ.comp measurable_prodMk_right).eNorm
      rw [lintegral_mul_const _ hJy]
      exact mul_le_mul' (hcol y) le_rfl

/-- Spatial Schur bounds and the absolute mass of a signed angular profile
control the joint average on the product space. -/
theorem eLpNorm_sq_hyperbolic_kernel_with_angular_shifts_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν]
    {shift : Z → AddCircle p × AddCircle p} (hs : Measurable shift)
    {k : Z → ℝ} (hk : Measurable k)
    {J : Space → Space → ℝ} (hJ : Measurable (uncurry J))
    {A B : ℝ≥0∞}
    (hrow : ∀ x, (∫⁻ y, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ A)
    (hcol : ∀ y, (∫⁻ x, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ B)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Measurable (uncurry f)) :
    eLpNorm (fun q ↦ ∫ y, J q.2 y *
      (∫ a, k a * f (q.1 + shift a) y ∂ν)
      ∂hyperbolicChartVolume) 2 (μ.prod hyperbolicChartVolume) ^ (2 : ℝ) ≤
      A * B * ((∫⁻ a, ‖k a‖ₑ ∂ν) * (∫⁻ a, ‖k a‖ₑ ∂ν) *
        eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) ^ (2 : ℝ)) := by
  let T := AddCircle p × AddCircle p
  let V := hyperbolicChartVolume
  let _ : SigmaFinite hyperbolicChartVolume :=
    SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)
  let _ : SigmaFinite V := inferInstanceAs (SigmaFinite hyperbolicChartVolume)
  let mass := ∫⁻ a, ‖k a‖ₑ ∂ν
  let P (θ : T) (y : Space) := ∫ a, k a * f (θ + shift a) y ∂ν
  let F (θ : T) (x : Space) := ∫ y, J x y * P θ y ∂V
  have hFm : Measurable (fun q : (T × Space) × Z ↦ k q.2 * f (q.1.1 + shift q.2) q.1.2) :=
    (hk.comp measurable_snd).mul
      (hf.comp (((measurable_fst.comp measurable_fst).add (hs.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)))
  have hP : Measurable (uncurry P) := hFm.stronglyMeasurable.integral_prod_right'.measurable
  have hF : Measurable (uncurry F) := (hJ.comp ((measurable_snd.comp measurable_fst).prodMk
    measurable_snd) |>.mul (hP.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hPbound (y : Space) : (∫⁻ θ, ‖P θ y‖ₑ ^ (2 : ℝ) ∂μ) ≤
      mass * mass * (∫⁻ θ, ‖f θ y‖ₑ ^ (2 : ℝ) ∂μ) := by
    let W (θ : T) (a : Z) := ‖k a‖ₑ * ‖f (θ + shift a) y‖ₑ ^ (2 : ℝ)
    have hm : Measurable (uncurry W) :=
      (hk.eNorm.comp measurable_snd).mul
        ((hf.comp ((measurable_fst.add (hs.comp measurable_snd)).prodMk measurable_const)).eNorm.pow_const _)
    calc
      _ ≤ ∫⁻ θ, mass * (∫⁻ a, W θ a ∂ν) ∂μ := by
        apply lintegral_mono
        intro θ
        have hfθ : Measurable (fun a : Z ↦ ‖f (θ + shift a) y‖ₑ) :=
          (hf.comp ((measurable_const.add hs).prodMk measurable_const)).eNorm
        have h := eNorm_integral_le_lintegral_eNorm (μ := ν) (fun a ↦ k a * f (θ + shift a) y)
        simp only [eNorm_mul] at h
        exact (ENNReal.rpow_le_rpow h (by norm_num)).trans (schur_row hk.eNorm hfθ)
      _ = _ := by
        have hW : Measurable (fun θ ↦ ∫⁻ a, W θ a ∂ν) := hm.lintegral_prod_right'
        rw [lintegral_const_mul _ hW, lintegral_lintegral_swap hm.aemeasurable]
        have ht (a : Z) : (∫⁻ θ, ‖f (θ + shift a) y‖ₑ ^ (2 : ℝ) ∂μ) =
            ∫⁻ θ, ‖f θ y‖ₑ ^ (2 : ℝ) ∂μ := by
          simp_rw [add_comm _ (shift a)]
          apply (measurePreserving_add_left μ (shift a)).lintegral_comp
            (f := fun θ : T ↦ ‖f θ y‖ₑ ^ (2 : ℝ))
          exact ((hf.comp (measurable_id.prodMk measurable_const)).eNorm).pow_const _
        have he (a : Z) : (∫⁻ θ, W θ a ∂μ) = ‖k a‖ₑ * (∫⁻ θ, ‖f θ y‖ₑ ^ (2 : ℝ) ∂μ) := by
          change (∫⁻ θ, ‖k a‖ₑ * ‖f (θ + shift a) y‖ₑ ^ (2 : ℝ) ∂μ) = _
          have hfθ : Measurable (fun θ ↦ ‖f (θ + shift a) y‖ₑ ^ (2 : ℝ)) :=
            (hf.comp ((measurable_id.add measurable_const).prodMk measurable_const)).eNorm.pow_const _
          rw [lintegral_const_mul _ hfθ, ht]
        change mass * (∫⁻ a, ∫⁻ θ, W θ a ∂μ ∂ν) = _
        simp_rw [he]
        rw [lintegral_mul_const _ hk.eNorm, ← mul_assoc]
  change eLpNorm (uncurry F) 2 (μ.prod V) ^ (2 : ℝ) ≤ _
  rw [eLpNorm_two_rpow_eq hF.stronglyMeasurable.aestronglyMeasurable,
    eLpNorm_two_rpow_eq hf.stronglyMeasurable.aestronglyMeasurable,
    lintegral_prod _ (hF.eNorm.pow_const _).aemeasurable]
  calc
    _ ≤ ∫⁻ θ, A * B * (∫⁻ y, ‖P θ y‖ₑ ^ (2 : ℝ) ∂V) ∂μ := by
      apply lintegral_mono
      intro θ
      have hpθ : Measurable (P θ) := hP.comp measurable_prodMk_left
      have hFθ : Measurable (F θ) := hF.comp measurable_prodMk_left
      have h : eLpNorm (F θ) 2 V ^ (2 : ℝ) ≤ A * B * eLpNorm (P θ) 2 V ^ (2 : ℝ) :=
        eLpNorm_sq_integral_kernel_le_of_schur hJ hrow hcol hpθ
      rw [eLpNorm_two_rpow_eq hFθ.stronglyMeasurable.aestronglyMeasurable,
        eLpNorm_two_rpow_eq hpθ.stronglyMeasurable.aestronglyMeasurable] at h
      exact h
    _ ≤ _ := by
      let W : T × Space → ℝ≥0∞ := fun q ↦ ‖P q.1 q.2‖ₑ ^ (2 : ℝ)
      have hW : Measurable W := hP.eNorm.pow_const _
      have hPm : Measurable (fun θ ↦ ∫⁻ y, W (θ, y) ∂V) := hW.lintegral_prod_right'
      change (∫⁻ θ, A * B * (∫⁻ y, W (θ, y) ∂V) ∂μ) ≤ _
      rw [lintegral_const_mul _ hPm, ← lintegral_prod W hW.aemeasurable,
        lintegral_prod_symm W hW.aemeasurable, lintegral_prod_symm _ (hf.eNorm.pow_const _).aemeasurable]
      have hfY : Measurable (fun y ↦ ∫⁻ θ, ‖f θ y‖ₑ ^ (2 : ℝ) ∂μ) :=
        (hf.eNorm.pow_const _).lintegral_prod_left'
      change A * B * (∫⁻ y, ∫⁻ θ, W (θ, y) ∂μ ∂V) ≤
        A * B * (mass * mass * (∫⁻ y, ∫⁻ θ, ‖f θ y‖ₑ ^ (2 : ℝ) ∂μ ∂V))
      rw [← lintegral_const_mul _ hfY]
      exact mul_le_mul' le_rfl (lintegral_mono hPbound)

/-- The spatial Schur estimate on the full torus–hyperbolic product.
The angular marginal costs a factor of one by translation invariance. -/
theorem eLpNorm_sq_joinedHyperbolicAngularKernel_le_of_schur
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    {J : Space → Space → ℝ} (hJ : Measurable (uncurry J))
    {A B : ℝ≥0∞}
    (hrow : ∀ x, (∫⁻ y, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ A)
    (hcol : ∀ y, (∫⁻ x, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ B)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Measurable (uncurry f)) :
    eLpNorm (fun q ↦ ∫ y, J q.2 y *
      (∫ a, f (q.1 + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η)
      ∂hyperbolicChartVolume) 2 (μ.prod hyperbolicChartVolume) ^ (2 : ℝ) ≤
      A * B * eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) ^ (2 : ℝ) := by
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  simpa only [id_eq, Pi.one_apply, eNorm_one, one_mul, lintegral_const, measure_univ, mul_one] using
    eLpNorm_sq_hyperbolic_kernel_with_angular_shifts_le μ ν (shift := id) measurable_id
      (k := fun _ ↦ (1 : ℝ)) measurable_const hJ hrow hcol hf

/-- The signed kernel change for a general positive chart density. -/
@[expose] noncomputable def joinedHyperbolicChartDensityDefect
    (ρ : Space → ℝ) (φ : ℝ → ℝ) (τ mass : ℝ) (x y : Space) : ℝ :=
  joinedHyperbolicKernel φ τ mass x y * (Real.sqrt (ρ y / ρ x) - 1)

/-- The spatial defect for the reciprocal density is the transposed defect. -/
theorem joinedHyperbolicChartDensityDefect_inv_eq_swap
    (ρ : Space → ℝ) (φ : ℝ → ℝ) (τ mass : ℝ) (x y : Space) :
    joinedHyperbolicChartDensityDefect (fun z ↦ (ρ z)⁻¹) φ τ mass x y =
      joinedHyperbolicChartDensityDefect ρ φ τ mass y x := by
  unfold joinedHyperbolicChartDensityDefect
  rw [joinedHyperbolicKernel_comm φ τ mass x y]
  have he : (ρ y)⁻¹ / (ρ x)⁻¹ = ρ x / ρ y := by rw [div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  rw [he]

private theorem contDiff_joinedHyperbolicChartDensityDefect
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ) :
    ContDiff ℝ 1 (uncurry (joinedHyperbolicChartDensityDefect ρ φ τ mass)) := by
  have hK : ContDiff ℝ 1 (fun q : Space × Space ↦ joinedHyperbolicKernel φ τ mass q.1 q.2) :=
    (contDiff_joinedHyperbolicKernel hφ τ mass).of_le (by simp)
  exact hK.mul ((((hρ.comp contDiff_snd).div (hρ.comp contDiff_fst)
    (fun q ↦ (hρpos q.1).ne')).sqrt (fun q ↦ (div_pos (hρpos q.2) (hρpos q.1)).ne')).sub
    contDiff_const)

private theorem contDiff_joinedCenteredLine (v x : Space) :
    ContDiff ℝ 1 (fun t : ℝ ↦ joinedHyperboloidBoost (t • v) (-x)) := by
  have htv : ContDiff ℝ 1 (fun t : ℝ ↦ t • v) := contDiff_id.smul contDiff_const
  have ht : ContDiff ℝ 1 joinedHyperboloidTime := by
    unfold joinedHyperboloidTime
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ by positivity
  unfold joinedHyperboloidBoost
  exact htv.add (((htv.inner ℝ contDiff_const).div_const _).sub (ht.comp htv) |>.smul contDiff_const)

private theorem contDiff_joinedCenteredChart (x : Space) :
    ContDiff ℝ 1 (fun z : Space ↦ joinedHyperboloidBoost z (-x)) := by
  have ht : ContDiff ℝ 1 joinedHyperboloidTime := by
    unfold joinedHyperboloidTime
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ by positivity
  unfold joinedHyperboloidBoost
  exact contDiff_id.add (((contDiff_id.inner ℝ contDiff_const).div_const _).sub ht |>.smul contDiff_const)

/-- Centered derivative of the conjugation defect, acting on the output
variable with the input point held fixed. -/
@[expose] noncomputable def joinedHyperbolicChartDensityDefectDeriv
    (ρ : Space → ℝ) (φ : ℝ → ℝ) (τ mass : ℝ) (v x y : Space) : ℝ :=
  deriv (fun t : ℝ ↦
    joinedHyperbolicChartDensityDefect ρ φ τ mass
      (joinedHyperboloidBoost (t • v) (-x)) y) 0

private theorem continuous_joinedHyperbolicChartDensityDefectDeriv
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ) (v : Space) :
    Continuous (uncurry (joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass v)) := by
  have ht : ContDiff ℝ 1 joinedHyperboloidTime := by
    unfold joinedHyperboloidTime
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ ↦ by positivity
  let c := fun q : ℝ × (Space × Space) ↦
    (joinedHyperboloidBoost (q.1 • v) (-q.2.1), q.2.2)
  have htv : ContDiff ℝ 1 (fun q : ℝ × (Space × Space) ↦ q.1 • v) :=
    contDiff_fst.smul contDiff_const
  have hcenter : ContDiff ℝ 1 (fun q : ℝ × (Space × Space) ↦ -q.2.1) :=
    (contDiff_fst.comp contDiff_snd).neg
  have hc : ContDiff ℝ 1 c := by
    unfold c joinedHyperboloidBoost
    have hdiv := (htv.inner ℝ hcenter).div (contDiff_const.add (ht.comp hcenter))
      (fun q ↦ by
        change 1 + joinedHyperboloidTime (-q.2.1) ≠ 0
        unfold joinedHyperboloidTime
        positivity)
    exact (htv.add ((hdiv.sub (ht.comp htv)).smul hcenter)).prodMk
      (contDiff_snd.comp contDiff_snd)
  let F := uncurry (joinedHyperbolicChartDensityDefect ρ φ τ mass) ∘ c
  have hF : ContDiff ℝ 1 F :=
    (contDiff_joinedHyperbolicChartDensityDefect hρ hρpos hφ τ mass).comp hc
  have hD : Continuous (fun q : Space × Space ↦ fderiv ℝ F (0, q) ((1 : ℝ), 0)) :=
    (hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
      |>.clm_apply continuous_const
  convert hD using 1
  funext q
  have hp := HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) q)
  have hd := ((hF.differentiable (by simp)).differentiableAt (x := ((0 : ℝ), q))).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hp rfl
  exact hd.deriv

private theorem hyperbolicChartVolume_le_volume_for_pairing :
    hyperbolicChartVolume ≤ (volume : Measure Space) := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [hyperbolicChartVolume, withDensity_apply _ hs, ← setLIntegral_one s]
  apply lintegral_mono
  intro x
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply inv_le_one_of_one_le₀
  unfold joinedHyperboloidTime
  exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg ‖x‖])

local instance : IsFiniteMeasureOnCompacts hyperbolicChartVolume :=
  ⟨fun s hs ↦ (hyperbolicChartVolume_le_volume_for_pairing s).trans_lt hs.measure_lt_top⟩

private theorem integrable_kernel_slice
    {J : Space → Space → ℝ} (hJ : Continuous (uncurry J)) {R : ℝ}
    (hs : ∀ x y, R < hyperbolicChartDist x y → J x y = 0) (c : Space) :
    Integrable (J c) hyperbolicChartVolume ∧
      Integrable (fun x ↦ J x c) hyperbolicChartVolume := by
  have hrow : HasCompactSupport (J c) := by
    apply (isCompact_hyperbolicChartClosedBall c R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isCompact_hyperbolicChartClosedBall c R).isClosed
    intro y hy
    by_contra hn
    have hd : R < hyperbolicChartDist y c := lt_of_not_ge hn
    exact hy (by rw [hs c y (hyperbolicChartDist_comm y c ▸ hd)])
  have hcol : HasCompactSupport (fun x ↦ J x c) := by
    apply (isCompact_hyperbolicChartClosedBall c R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isCompact_hyperbolicChartClosedBall c R).isClosed
    intro x hx
    by_contra hn
    exact hx (hs x c (lt_of_not_ge hn))
  exact ⟨(hJ.uncurry_left c).integrable_of_hasCompactSupport hrow,
    (hJ.uncurry_right c).integrable_of_hasCompactSupport hcol⟩

private theorem joinedHyperbolic_densityDefectDeriv_schur
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s)
    {m M τ B : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hτ₁ : 2 * τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * τ) * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    (u : Space) :
    let J := joinedHyperbolicChartDensityDefectDeriv (hyperbolicBallRho ε N ψ ystar)
      φ τ (joinedHyperbolicKernelMass φ τ) u
    let C := 256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖u‖ * B / m + B * ‖u‖
    (∀ x, (∫⁻ y, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal C) ∧
      (∀ y, (∫⁻ x, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal C) := by
  dsimp only
  let ρ := hyperbolicBallRho ε N ψ ystar
  let mass := joinedHyperbolicKernelMass φ τ
  let J := joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u
  let C := 256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖u‖ * B / m + B * ‖u‖
  have hpos := hyperbolicBallRho_pos ε N hψ ystar
  have hd (c y : Space) : DifferentiableAt ℝ (fun z ↦ Real.log
      (ρ (joinedHyperboloidBoost z (-c)))) y :=
    ((hρ.comp (contDiff_joinedCenteredChart c)).differentiable (by simp)).differentiableAt.log
      (hpos _).ne'
  have hJ := continuous_joinedHyperbolicChartDensityDefectDeriv hρ hpos hφ τ mass u
  have hmass : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut
    (hm.trans_le (hp 0 (by norm_num))) hτ
  have hz (x y : Space) (hxy : 2 * τ < hyperbolicChartDist x y) : J x y = 0 := by
    have hout : y ∉ hyperbolicChartBall x (2 * τ) := by
      change ¬ hyperbolicChartDist y x < 2 * τ
      rw [hyperbolicChartDist_comm y x]
      exact not_lt_of_ge hxy.le
    have hu := abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hmass u x y
    rw [indicator_of_notMem hout] at hu
    have hDz := abs_eq_zero.mp (le_antisymm hu (abs_nonneg _))
    have hKz := joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ mass
      (show τ ≤ hyperbolicChartDist x y by linarith only [hxy, hτ])
    exact (hasDerivAt_joinedHyperbolicKernel_mul_sqrt_ratio_sub_centered ε N hψ
      hφ τ mass ystar x y u (hd x 0)).deriv.trans (by rw [hDz, hKz, zero_mul, zero_mul, sub_zero])
  have h (c : Space) :
      (∫ y, |J c y| ∂hyperbolicChartVolume) ≤ C ∧
        (∫ x, |J x c| ∂hyperbolicChartVolume) ≤ C :=
    schur_deriv_joinedHyperbolicKernel_mul_sqrt_ratio_sub_le ε N hψ ystar
      hφ hcut hφ₀ hm hp hM hτ hτ₁ hB hscale (fun c y _ ↦ hd c y) hgrad u c
  have row (x : Space) : (∫⁻ y, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_kernel_slice hJ hz x).1]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using (h x).1)
  have col (y : Space) : (∫⁻ x, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_kernel_slice hJ hz y).2]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs, abs_abs] using (h y).2)
  exact ⟨row, col⟩

/-- The full differentiated density defect of the actual average is bounded on
the joint (L^2) space with a constant independent of the width. -/
theorem eLpNorm_joinedHyperbolicChartDensityDefectDeriv_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s)
    {m M τ B : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hτ₁ : 2 * τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * τ) * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    (u : Space) {f : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Measurable (uncurry f)) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let J := joinedHyperbolicChartDensityDefectDeriv ρ φ τ (joinedHyperbolicKernelMass φ τ) u
    let C := 256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖u‖ * B / m + B * ‖u‖
    eLpNorm (fun q ↦ ∫ y, J q.2 y *
        (∫ a, f (q.1 + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η)
        ∂hyperbolicChartVolume) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal C * eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  dsimp only
  have hJ := continuous_joinedHyperbolicChartDensityDefectDeriv hρ (hyperbolicBallRho_pos ε N hψ ystar)
    hφ τ (joinedHyperbolicKernelMass φ τ) u
  obtain ⟨row, col⟩ := joinedHyperbolic_densityDefectDeriv_schur ε N hψ ystar
    hφ hcut hφ₀ hm hp hM hτ hτ₁ hB hscale hρ hgrad u
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [ENNReal.rpow_two, pow_two] using
    eLpNorm_sq_joinedHyperbolicAngularKernel_le_of_schur μ k v w τ η hJ.measurable row col hf

/-- After moving the exterior weighted average to the test, apply the
symmetric tensor cancellation to the interior averaged field. The difference
of the two density conjugations is tested by one integration by parts. -/
theorem abs_inner_density_conjugated_joined_chart_error_le
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    {D L : Module.End ℝ H} {Y : ι → Module.End ℝ H} {e : ι → ι → Module.End ℝ H}
    (hY : ∀ j x y, ⟪Y j x, y⟫_ℝ = -⟪x, Y j y⟫_ℝ)
    (hD : ∀ x y, ⟪D x, y⟫_ℝ = -⟪x, D y⟫_ℝ)
    (he : ∀ i j, (e i j).IsSymmetric) (hsym : ∀ i j, e i j = e j i)
    {δ d E C : ℝ} (hδ : 0 ≤ δ) (hE : 0 ≤ E)
    (hEn : ∀ i j x, ‖e i j x‖ ≤ δ * ‖x‖)
    (hDE : ∀ i j x, ‖endCommutator D (e i j) x‖ ≤ δ * ‖x‖)
    (u r : H) (hu : ‖u‖ ≤ E) (hDu : ‖D u‖ ≤ E)
    (hYu : ∀ j, ‖Y j u‖ ≤ E)
    (hB : ∀ j, ‖endCommutator (Y j) D u‖ ≤ d * E)
    (hL : ‖L u‖ ≤ δ * E) (hr : ‖r‖ ≤ C * E) (hYr : ∀ j, ‖Y j r‖ ≤ C * E) :
    |⟪joinedChartError Y e L u, D u - u + r⟫_ℝ| ≤
      δ * (((Fintype.card ι : ℝ) ^ 2 * (3 / 2 + d + 1) + 2) +
        ((Fintype.card ι : ℝ) ^ 2 + 1) * C) * E ^ 2 := by
  have hId : (1 : Module.End ℝ H).IsSymmetric := fun x y ↦ by
    simp only [one_apply_eq_self]
  have hmain := abs_inner_regularized_joined_physical_error_le
    (Q := 1) hId (show Commute (1 : Module.End ℝ H) D from by simp [Commute, SemiconjBy]) hY hD he hsym hδ hE hEn hDE u
      (by simpa only [one_apply_eq_self] using hYu)
      (by simpa only [one_apply_eq_self] using hDu)
      (by simpa only [one_apply_eq_self] using hu)
      (by simpa only [one_apply_eq_self] using hB)
      (by simpa only [one_apply_eq_self] using hL)
  have hrem := abs_inner_regularized_joined_chart_error_le_of_test
    (Q := 1) hId hY hδ hE hEn u r
      (by simpa only [one_apply_eq_self] using hYu)
      (by simpa only [one_apply_eq_self] using hL)
      (by simpa only [one_apply_eq_self] using hYr)
      (by simpa only [one_apply_eq_self] using hr)
  rw [inner_add_right]
  simp only [one_apply_eq_self] at hmain hrem
  exact (abs_add_le _ _).trans ((add_le_add hmain hrem).trans_eq (by ring))

/-- Exact absorption condition for a width-independent pairing budget. -/
theorem joined_weighted_pairing_half_margin
    {pair interior energy coefficient margin : ℝ} (henergy : 0 ≤ energy)
    (hpair : |pair| ≤ coefficient * energy)
    (hinterior : margin * energy ≤ interior) (hsmall : coefficient ≤ margin / 2) :
    |pair| ≤ interior / 2 := by
  have h := hpair.trans (mul_le_mul_of_nonneg_right hsmall henergy)
  linarith only [h, hinterior, show margin / 2 * energy = (margin * energy) / 2 by ring]

/-- Square-root conjugation of the actual normalized physical average.
The spatial kernel therefore acquires the ratio of input to output weights. -/
@[expose] noncomputable def joinedHyperbolicDensityConjugate
    {p : ℝ} (ρ : Space → ℝ) (φ : ℝ → ℝ) (τ : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (f : (AddCircle p × AddCircle p) → Space → ℝ)
    (θ : AddCircle p × AddCircle p) (x : Space) : ℝ :=
  (Real.sqrt (ρ x))⁻¹ *
    joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
      k v w η (fun a y ↦ Real.sqrt (ρ y) * f a y) θ x

private theorem integral_density_defect_eq_sub
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (τ : ℝ) (k : AcousticAverageProfile)
    (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0)
    (θ : AddCircle p × AddCircle p) (x : Space) :
    joinedHyperbolicDensityConjugate ρ φ τ k v w η f θ x -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η f θ x =
      ∫ y, joinedHyperbolicChartDensityDefect ρ φ τ (joinedHyperbolicKernelMass φ τ) x y *
        (∫ a, f (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η)
        ∂hyperbolicChartVolume := by
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let K := joinedHyperbolicKernel φ τ (joinedHyperbolicKernelMass φ τ)
  let P (y : Space) := ∫ a, f (θ + a) y ∂ν
  have hP : Continuous P := by
    apply continuous_compact_integral
    exact hf.comp ((continuous_const.add continuous_snd).prodMk continuous_fst)
  have hP₀ (y : Space) (hy : y ∉ S) : P y = 0 := by
    simp only [P, hfs _ y hy, integral_zero]
  have hK : Continuous (K x) := by
    unfold K joinedHyperbolicKernel
    exact (hφ.comp ((contDiff_joinedHyperbolicSqDistance.continuous.comp
      (continuous_const.prodMk continuous_id)).div_const _)).div_const _
  have hi {J : Space → ℝ} (hJ : Continuous J) :
      Integrable (fun y ↦ J y * P y) hyperbolicChartVolume := by
    apply (hJ.mul hP).integrable_of_hasCompactSupport
    apply hS.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hS.isClosed
    intro y hy
    by_contra hys
    apply hy
    change J y * P y = 0
    rw [hP₀ y hys, mul_zero]
  have hw : Continuous (uncurry fun a y ↦ Real.sqrt (ρ y) * f a y) :=
    (hρ.sqrt.comp continuous_snd).mul hf
  unfold joinedHyperbolicDensityConjugate
  rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hw,
    joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hf]
  change (Real.sqrt (ρ x))⁻¹ * (∫ y, K x y * (∫ a, Real.sqrt (ρ y) * f (θ + a) y ∂ν) ∂hyperbolicChartVolume) -
    (∫ y, K x y * P y ∂hyperbolicChartVolume) = _
  have hinner (y : Space) : (∫ a, Real.sqrt (ρ y) * f (θ + a) y ∂ν) =
      Real.sqrt (ρ y) * P y := integral_const_mul _ _
  simp_rw [hinner]
  have he (y : Space) : (Real.sqrt (ρ x))⁻¹ * (K x y * (Real.sqrt (ρ y) * P y)) =
      (K x y * Real.sqrt (ρ y / ρ x)) * P y := by
    rw [Real.sqrt_div (hpos y).le, div_eq_mul_inv]
    ring
  rw [← integral_const_mul]
  simp_rw [he]
  have hki : Integrable (fun y ↦ K x y * Real.sqrt (ρ y / ρ x) * P y)
      hyperbolicChartVolume := hi (hK.mul ((hρ.div_const _).sqrt))
  rw [← integral_sub hki (hi hK)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦ by
    change K x y * Real.sqrt (ρ y / ρ x) * P y - K x y * P y =
      K x y * (Real.sqrt (ρ y / ρ x) - 1) * P y
    ring

private theorem hasDerivAt_uncurry_slice {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ 1 (uncurry F)) (t : ℝ) (y : Space) :
    HasDerivAt (fun s ↦ F s y) (fderiv ℝ (uncurry F) (t, y) ((1 : ℝ), (0 : Space))) t := by
  have hp := HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y)
  exact ((hF.differentiable (by simp)).differentiableAt (x := (t, y))).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (x := t) hp rfl

private theorem hasDerivAt_integral_mul_compact_spatial {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ 1 (uncurry F)) {P : Space → ℝ} (hP : Continuous P)
    {S : Set Space} (hS : IsCompact S) (hP₀ : ∀ y ∉ S, P y = 0) :
    HasDerivAt (fun t ↦ ∫ y, F t y * P y ∂hyperbolicChartVolume)
      (∫ y, deriv (fun t ↦ F t y) 0 * P y ∂hyperbolicChartVolume) 0 := by
  let σ := Measure.comap (Subtype.val : S → Space) hyperbolicChartVolume
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hs := hS.isClosed.measurableSet
  let _ : IsFiniteMeasure σ := ⟨by
    rw [comap_subtypeVal_apply hs, image_univ, Subtype.range_coe]
    exact hS.measure_lt_top⟩
  let G (t : ℝ) (y : Space) := fderiv ℝ (uncurry F) (t, y) ((1 : ℝ), (0 : Space))
  have hG : Continuous (uncurry G) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hslice (J : Space → ℝ) : (∫ y : S, J y * P y ∂σ) =
      ∫ y, J y * P y ∂hyperbolicChartVolume := by
    rw [integral_subtype_comap hs (fun y ↦ J y * P y)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by rw [hP₀ y hy, mul_zero])
  let F₀ (t : ℝ) (y : S) := F t y * P y
  let G₀ (t : ℝ) (y : S) := G t y * P y
  have hArg : Continuous (fun q : ℝ × S ↦ (q.1, (q.2 : Space))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hF₀ : Continuous (uncurry F₀) :=
    (hF.continuous.comp hArg).mul (hP.comp (continuous_subtypeVal.comp continuous_snd))
  have hG₀ : Continuous (uncurry G₀) :=
    (hG.comp hArg).mul (hP.comp (continuous_subtypeVal.comp continuous_snd))
  have ht := hasDerivAt_compact_integral (μ := σ) hF₀ hG₀
    (fun t y ↦ (hasDerivAt_uncurry_slice hF t (y : Space)).mul_const (P y)) 0
  have hg (y : Space) : G 0 y = deriv (fun t ↦ F t y) 0 :=
    (hasDerivAt_uncurry_slice hF 0 y).deriv.symm
  have hgv : (∫ y : S, G₀ 0 y ∂σ) =
      ∫ y, deriv (fun t ↦ F t y) 0 * P y ∂hyperbolicChartVolume :=
    (hslice (G 0)).trans (integral_congr_ae (Eventually.of_forall fun y ↦ congrArg (· * P y) (hg y)))
  exact (ht.congr_deriv hgv).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (hslice (F t)).symm)


private theorem hasDerivAt_spatial_kernel_along
    {J : Space → Space → ℝ} (hJ : ContDiff ℝ 1 (uncurry J))
    {c : ℝ → Space} (hc : ContDiff ℝ 1 c)
    {P : Space → ℝ} (hP : Continuous P) {S : Set Space} (hS : IsCompact S)
    (hz : ∀ y ∉ S, P y = 0) :
    HasDerivAt (fun t ↦ ∫ y, J (c t) y * P y ∂hyperbolicChartVolume)
      (∫ y, deriv (fun t ↦ J (c t) y) 0 * P y ∂hyperbolicChartVolume) 0 := by
  have hA : ContDiff ℝ 1 (fun q : ℝ × Space ↦ (c q.1, q.2)) :=
    (hc.comp contDiff_fst).prodMk contDiff_snd
  have hF : ContDiff ℝ 1 (uncurry (fun t y ↦ J (c t) y)) := hJ.comp hA
  exact hasDerivAt_integral_mul_compact_spatial hF hP hS hz

private theorem hasDerivAt_density_defect_integral
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ) (k : AcousticAverageProfile)
    (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0)
    (θ : AddCircle p × AddCircle p) (x u : Space) :
    HasDerivAt (fun t : ℝ ↦
      ∫ y, joinedHyperbolicChartDensityDefect ρ φ τ (joinedHyperbolicKernelMass φ τ)
          (joinedHyperboloidBoost (t • u) (-x)) y *
        (∫ a, f (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η)
        ∂hyperbolicChartVolume)
      (∫ y, joinedHyperbolicChartDensityDefectDeriv ρ φ τ (joinedHyperbolicKernelMass φ τ) u x y *
        (∫ a, f (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η)
        ∂hyperbolicChartVolume) 0 := by
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_joinedHyperbolicAngleMeasure p k v w τ η
  let P (y : Space) := ∫ a, f (θ + a) y ∂ν
  have hP : Continuous P := by
    apply continuous_compact_integral
    exact hf.comp ((continuous_const.add continuous_snd).prodMk continuous_fst)
  have hP₀ (y : Space) (hy : y ∉ S) : P y = 0 := by
    simp only [P, hfs _ y hy, integral_zero]
  have hK : ContDiff ℝ 1
      (uncurry (joinedHyperbolicChartDensityDefect ρ φ τ (joinedHyperbolicKernelMass φ τ))) :=
    contDiff_joinedHyperbolicChartDensityDefect hρ hpos hφ τ (joinedHyperbolicKernelMass φ τ)
  exact hasDerivAt_spatial_kernel_along hK (contDiff_joinedCenteredLine u x) hP hS hP₀


/-- The differentiated conjugation defect is the actual derivative of the
averaged field difference along a centered spatial line. -/
theorem hasDerivAt_joinedHyperbolicDensityConjugate_sub
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ) (k : AcousticAverageProfile)
    (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0)
    (θ : AddCircle p × AddCircle p) (x u : Space) :
    HasDerivAt (fun t : ℝ ↦
      joinedHyperbolicDensityConjugate ρ φ τ k v w η f θ (joinedHyperboloidBoost (t • u) (-x)) -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η f θ (joinedHyperboloidBoost (t • u) (-x)))
      (∫ y, joinedHyperbolicChartDensityDefectDeriv ρ φ τ (joinedHyperbolicKernelMass φ τ) u x y *
        (∫ a, f (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η)
        ∂hyperbolicChartVolume) 0 := by
  have h := hasDerivAt_density_defect_integral hρ hpos hφ τ k v w η hf hS hfs θ x u
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall (fun t ↦ integral_density_defect_eq_sub hρ.continuous hpos
    hφ.continuous τ k v w η hf hS hfs θ (joinedHyperboloidBoost (t • u) (-x)))

/-- A ball-supported source stays disjoint from the physical interface
multiplier after the actual weighted average. -/
theorem mul_joinedHyperbolicDensityConjugate_eq_zero_of_radial_gap
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : Continuous ρ)
    {φ : ℝ → ℝ} (hcut : ∀ s ≥ 1, φ s = 0) {τ : ℝ} (hτ : 0 < τ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {ε P rc R : ℝ} (hL : 0 < Real.log ε⁻¹ ^ 2)
    {r : ℝ → ℝ} (hr : Monotone r) (hsep : r (R + τ) - rc ≤ -2 * Real.log ε⁻¹ ^ 2)
    (ρc : Space → ℝ) {f : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f))
    (hs : ∀ a, support (f a) ⊆ hyperbolicChartClosedBall 0 R)
    (θ : AddCircle p × AddCircle p) (x : Space) :
    ballRadialMultiplier ε P (ρc x) rc (r (hyperbolicChartDist x 0)) *
      joinedHyperbolicDensityConjugate ρ φ τ k v w η f θ x = 0 := by
  let ν := joinedHyperbolicAngleMeasure p k v w τ η
  let b (y : Space) := ∫ a, Real.sqrt (ρ y) * f (θ + a) y ∂ν
  have hb : support b ⊆ hyperbolicChartClosedBall 0 R := by
    intro y hy
    by_contra hn
    have hz (a : AddCircle p × AddCircle p) : f (θ + a) y = 0 := by
      by_contra h
      exact hn (hs (θ + a) h)
    exact hy (by simp only [b, hz, mul_zero, integral_zero])
  have hc : Continuous (uncurry fun a y ↦ Real.sqrt (ρ y) * f a y) :=
    (hρ.sqrt.comp continuous_snd).mul hf
  unfold joinedHyperbolicDensityConjugate
  rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hc]
  let c := ballRadialMultiplier ε P (ρc x) rc (r (hyperbolicChartDist x 0))
  let mass := joinedHyperbolicKernelMass φ τ
  change c * ((Real.sqrt (ρ x))⁻¹ *
    (∫ y, joinedHyperbolicKernel φ τ mass x y * b y ∂hyperbolicChartVolume)) = 0
  rw [← mul_left_comm (Real.sqrt (ρ x))⁻¹ c, ← integral_const_mul]
  have hz (y : Space) : c * (joinedHyperbolicKernel φ τ mass x y * b y) = 0 :=
    (mul_assoc _ _ _).symm.trans (mul_ballRadialMultiplier_joinedHyperbolicKernel_eq_zero
      hcut hτ mass hL hr hsep ρc hb x y)
  rw [integral_congr_ae (Eventually.of_forall hz), integral_zero, mul_zero]

/-- The exterior conjugated average moves to the test with reciprocal
square-root multipliers. -/
theorem integral_joinedHyperbolicDensityConjugate_mul_comm
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f g : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    {S : Set Space} (hS : IsCompact S)
    (hfs : ∀ a y, y ∉ S → f a y = 0) (hgs : ∀ a y, y ∉ S → g a y = 0) :
    (∫ θ, (∫ x, joinedHyperbolicDensityConjugate ρ φ τ k v w η f θ x *
      g θ x ∂hyperbolicChartVolume) ∂μ) =
      ∫ θ, (∫ x, joinedHyperbolicDensityConjugate (fun y ↦ (ρ y)⁻¹) φ τ k v w η g θ x *
        f θ x ∂hyperbolicChartVolume) ∂μ := by
  let F := fun θ x ↦ Real.sqrt (ρ x) * f θ x
  let G := fun θ x ↦ (Real.sqrt (ρ x))⁻¹ * g θ x
  have hF : Continuous (uncurry F) := (hρ.sqrt.comp continuous_snd).mul hf
  have hG : Continuous (uncurry G) :=
    ((hρ.sqrt.inv₀ (fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne')).comp continuous_snd).mul hg
  have hFs (θ x) (hx : x ∉ S) : F θ x = 0 := by simp only [F, hfs θ x hx, mul_zero]
  have hGs (θ x) (hx : x ∉ S) : G θ x = 0 := by simp only [G, hgs θ x hx, mul_zero]
  have h := integral_joinedHyperbolicTorusAverage_mul_comm μ hφ τ
    (joinedHyperbolicKernelMass φ τ) k v w η hF hG hS hFs hGs
  unfold joinedHyperbolicDensityConjugate
  simp_rw [Real.sqrt_inv, inv_inv]
  simpa only [F, G, mul_left_comm, mul_comm, mul_assoc] using h

/-- Conjugating by the spatial density preserves commutation with the physical
angular translation derivative. -/
theorem hasDerivAt_joinedHyperbolicDensityConjugate_angle
    {p : ℝ} [Fact (0 < p)] {ρ : Space → ℝ} (hρ : Continuous ρ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    {τ : ℝ} (hτ : 0 < τ) (k : AcousticAverageProfile)
    (v w b : ℝ × ℝ) (η : ℝ)
    {f g : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    (hd : ∀ a y, HasDerivAt (fun t ↦ f (a + acousticAngleStep p b t) y) (g a y) 0)
    (θ : AddCircle p × AddCircle p) (x : Space) :
    HasDerivAt (fun t ↦ joinedHyperbolicDensityConjugate ρ φ τ k v w η f
      (θ + acousticAngleStep p b t) x)
      (joinedHyperbolicDensityConjugate ρ φ τ k v w η g θ x) 0 := by
  have hF : Continuous (uncurry fun a y ↦ Real.sqrt (ρ y) * f a y) :=
    (hρ.sqrt.comp continuous_snd).mul hf
  have hG : Continuous (uncurry fun a y ↦ Real.sqrt (ρ y) * g a y) :=
    (hρ.sqrt.comp continuous_snd).mul hg
  exact (hasDerivAt_joinedHyperbolicTorusAverage_angle hφ hcut hτ
    (joinedHyperbolicKernelMass φ τ) k v w b η hF hG
    (fun a y ↦ (hd a y).const_mul (Real.sqrt (ρ y))) θ x).const_mul _

private theorem joinedHyperbolic_densityDefect_schur
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
    {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * (τ * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh τ) →
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B) :
    let J := joinedHyperbolicChartDensityDefect (hyperbolicBallRho ε N ψ ystar)
      φ τ (joinedHyperbolicKernelMass φ τ)
    let C := B * (τ * Real.cosh 2)
    (∀ x, (∫⁻ y, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal C) ∧
      (∀ y, (∫⁻ x, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal C) := by
  dsimp only
  let ρ := hyperbolicBallRho ε N ψ ystar
  let mass := joinedHyperbolicKernelMass φ τ
  let K := joinedHyperbolicKernel φ τ mass
  let J := joinedHyperbolicChartDensityDefect ρ φ τ mass
  let C := B * (τ * Real.cosh 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpos := hyperbolicBallRho_pos ε N hψ ystar
  have hd (c y : Space) : DifferentiableAt ℝ (fun z ↦ Real.log
      (ρ (joinedHyperboloidBoost z (-c)))) y :=
    ((hρ.comp (contDiff_joinedCenteredChart c)).differentiable (by simp)).differentiableAt.log
      (hpos _).ne'
  have hmass : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut hφpos hτ
  have hK : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hK₀ (x y : Space) : 0 ≤ K x y := div_nonneg (hφ₀ _) hmass.le
  have hz (x y : Space) (hxy : τ < hyperbolicChartDist x y) : K x y = 0 :=
    joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ mass hxy.le
  have hpoint (x y : Space) : ‖J x y‖ₑ ≤ ENNReal.ofReal C * ‖K x y‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    change |K x y * (Real.sqrt (ρ y / ρ x) - 1)| ≤ C * |K x y|
    by_cases hxy : y ∈ hyperbolicChartClosedBall x τ
    · rw [abs_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left
        (abs_sqrt_hyperbolicBallRho_ratio_sub_one_le ε N hψ ystar x hτ hτ₁ hB hscale
          (fun z _ ↦ hd x z) (hgrad x) hxy) (abs_nonneg _)
    · have hg : τ < hyperbolicChartDist y x := lt_of_not_ge hxy
      rw [hyperbolicChartDist_comm y x] at hg
      rw [hz x y hg, zero_mul, abs_zero, mul_zero]
  have row (x : Space) : (∫⁻ y, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal C := by
    have he : (∫⁻ y, ‖K x y‖ₑ ∂hyperbolicChartVolume) = 1 := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_kernel_slice hK hz x).1]
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ x _)]
      rw [integral_joinedHyperbolicKernel_eq_one hmass.ne', ENNReal.ofReal_one]
    refine (lintegral_mono (hpoint x)).trans_eq ?_
    have hKm : Measurable (fun y ↦ ‖K x y‖ₑ) := (hK.uncurry_left x).measurable.eNorm
    rw [lintegral_const_mul _ hKm, he, mul_one]
  have col (y : Space) : (∫⁻ x, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ ENNReal.ofReal C := by
    have he : (∫⁻ x, ‖K x y‖ₑ ∂hyperbolicChartVolume) = 1 := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_kernel_slice hK hz y).2]
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ _ y)]
      rw [integral_joinedHyperbolicKernel_eq_one_left hmass.ne', ENNReal.ofReal_one]
    refine (lintegral_mono (fun x ↦ hpoint x y)).trans_eq ?_
    have hKm : Measurable (fun x ↦ ‖K x y‖ₑ) := (hK.uncurry_right y).measurable.eNorm
    rw [lintegral_const_mul _ hKm, he, mul_one]
  exact ⟨row, col⟩

/-- The undifferentiated change of the actual normalized average retains
one power of the spatial width in the joint (L^2) bound. -/
theorem eLpNorm_joinedHyperbolicDensityConjugate_sub_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
    {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * (τ * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh τ) →
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    eLpNorm (fun q ↦ joinedHyperbolicDensityConjugate ρ φ τ k v w η f q.1 q.2 -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η f q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (B * (τ * Real.cosh 2)) * eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  dsimp only
  let ρ := hyperbolicBallRho ε N ψ ystar
  let mass := joinedHyperbolicKernelMass φ τ
  have hpos := hyperbolicBallRho_pos ε N hψ ystar
  have hJ := (contDiff_joinedHyperbolicChartDensityDefect hρ hpos hφ τ mass).continuous
  obtain ⟨row, col⟩ := joinedHyperbolic_densityDefect_schur ε N hψ ystar hφ hcut hφ₀ hφpos
    hτ hτ₁ hB hscale hρ hgrad
  simp_rw [integral_density_defect_eq_sub hρ.continuous hpos hφ.continuous τ k v w η hf hS hfs]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [ENNReal.rpow_two, pow_two] using
    eLpNorm_sq_joinedHyperbolicAngularKernel_le_of_schur μ k v w τ η hJ.measurable row col hf.measurable

/-- Normalization bounds the actual joint average on (L^2). -/
theorem eLpNorm_joinedHyperbolicTorusAverage_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0) {τ : ℝ} (hτ : 0 < τ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f)) :
    eLpNorm (uncurry (joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ
      (joinedHyperbolicKernelMass φ τ) k v w η f)) 2 (μ.prod hyperbolicChartVolume) ≤
      eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  let mass := joinedHyperbolicKernelMass φ τ
  let K := joinedHyperbolicKernel φ τ mass
  have hmass : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut hφpos hτ
  have hK : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hK₀ (x y : Space) : 0 ≤ K x y := div_nonneg (hφ₀ _) hmass.le
  have hz (x y : Space) (hxy : τ < hyperbolicChartDist x y) : K x y = 0 :=
    joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ mass hxy.le
  have row (x : Space) : (∫⁻ y, ‖K x y‖ₑ ∂hyperbolicChartVolume) ≤ 1 := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_kernel_slice hK hz x).1]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ x _)]
    rw [integral_joinedHyperbolicKernel_eq_one hmass.ne', ENNReal.ofReal_one]
  have col (y : Space) : (∫⁻ x, ‖K x y‖ₑ ∂hyperbolicChartVolume) ≤ 1 := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_kernel_slice hK hz y).2]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ _ y)]
    rw [integral_joinedHyperbolicKernel_eq_one_left hmass.ne', ENNReal.ofReal_one]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  change eLpNorm (fun q ↦ joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ mass
    k v w η f q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ^ (2 : ℝ) ≤ _
  simp_rw [joinedHyperbolicTorusAverage_eq_angular_marginal _ _ _ _ _ _ _ hf]
  simpa only [one_mul] using
    eLpNorm_sq_joinedHyperbolicAngularKernel_le_of_schur μ k v w τ η hK.measurable row col hf.measurable

/-- Transferring one boost derivative to the field loses no spatial width. -/
theorem eLpNorm_deriv_joinedHyperbolicTorusAverage_boost_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0) {τ : ℝ} (hτ : 0 < τ)
    {c : ℝ → Space} (hc : Continuous c)
    {f : (AddCircle p × AddCircle p) → Space → ℝ}
    {g : ℝ → (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f))
    (hg : Continuous (fun q : ℝ × ((AddCircle p × AddCircle p) × Space) ↦ g q.1 q.2.1 q.2.2))
    (hd : ∀ s a y, HasDerivAt (fun t ↦ f a (joinedHyperboloidBoost y (c t))) (g s a y) s)
    (s : ℝ) :
    eLpNorm (fun q ↦ deriv (fun t ↦ joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ
      (joinedHyperbolicKernelMass φ τ) k v w η f q.1 (joinedHyperboloidBoost q.2 (c t))) s)
      2 (μ.prod hyperbolicChartVolume) ≤
      eLpNorm (uncurry (g s)) 2 (μ.prod hyperbolicChartVolume) := by
  have he (q : (AddCircle p × AddCircle p) × Space) :
      deriv (fun t ↦ joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ
        (joinedHyperbolicKernelMass φ τ) k v w η f q.1 (joinedHyperboloidBoost q.2 (c t))) s =
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ
        (joinedHyperbolicKernelMass φ τ) k v w η (g s) q.1 q.2 :=
    (hasDerivAt_joinedHyperbolicTorusAverage_boost hφ hcut hτ
      (joinedHyperbolicKernelMass φ τ) k v w η hc hf hg hd q.1 q.2 s).deriv
  simp_rw [he]
  exact eLpNorm_joinedHyperbolicTorusAverage_le μ k v w η hφ hcut hφ₀ hφpos hτ
    (hg.comp (continuous_const.prodMk continuous_id))

/-- A centered derivative of the actual weighted-minus-unweighted average has
a width-independent joint (L^2) bound. -/
theorem eLpNorm_deriv_joinedHyperbolicDensityConjugate_sub_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s)
    {m M τ B : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hτ₁ : 2 * τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * τ) * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun z ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-c)))) y‖ ≤ B)
    (u : Space) {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let Q := joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
      k v w η f
    let F := joinedHyperbolicDensityConjugate ρ φ τ k v w η f
    let C := 256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖u‖ * B / m + B * ‖u‖
    eLpNorm (fun q ↦ deriv (fun t : ℝ ↦
      F q.1 (joinedHyperboloidBoost (t • u) (-q.2)) -
        Q q.1 (joinedHyperboloidBoost (t • u) (-q.2))) 0) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal C * eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  dsimp only
  let ρ := hyperbolicBallRho ε N ψ ystar
  let Q := joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
    k v w η f
  let F := joinedHyperbolicDensityConjugate ρ φ τ k v w η f
  let J := joinedHyperbolicChartDensityDefectDeriv ρ φ τ (joinedHyperbolicKernelMass φ τ) u
  have he (q : (AddCircle p × AddCircle p) × Space) :
      deriv (fun t : ℝ ↦
        F q.1 (joinedHyperboloidBoost (t • u) (-q.2)) -
          Q q.1 (joinedHyperboloidBoost (t • u) (-q.2))) 0 =
        ∫ y, J q.2 y * (∫ a, f (q.1 + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η)
          ∂hyperbolicChartVolume :=
    (hasDerivAt_joinedHyperbolicDensityConjugate_sub hρ (hyperbolicBallRho_pos ε N hψ ystar)
      hφ τ k v w η hf hS hfs q.1 q.2 u).deriv
  change eLpNorm (fun q ↦ deriv (fun t : ℝ ↦
    F q.1 (joinedHyperboloidBoost (t • u) (-q.2)) -
      Q q.1 (joinedHyperboloidBoost (t • u) (-q.2))) 0) 2 (μ.prod hyperbolicChartVolume) ≤ _
  simp_rw [he]
  exact eLpNorm_joinedHyperbolicChartDensityDefectDeriv_le μ k v w η ε N hψ ystar
    hφ hcut hφ₀ hm hp hM hτ hτ₁ hB hscale hρ hgrad u hf.measurable

private theorem integral_acousticAverageProfile_Icc (k : AcousticAverageProfile) :
    (∫ s in Icc (-1 : ℝ) 1, k.toFun s) = 1 := by
  calc
    _ = ∫ s, k.toFun s := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun s hs ↦ by
        by_contra h
        exact hs (Ioo_subset_Icc_self (k.support_subset h)))
    _ = 1 := k.integral_eq_one

private theorem continuous_joinedPairing_angleStep (p : ℝ) (v : ℝ × ℝ) :
    Continuous (acousticAngleStep p v) := by
  exact ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const)).prodMk
    ((AddCircle.continuous_mk' p).comp (continuous_id.mul continuous_const))

private theorem joinedPairing_angleStep_add (p : ℝ) (v : ℝ × ℝ) (s t : ℝ) :
    acousticAngleStep p v (s + t) = acousticAngleStep p v s + acousticAngleStep p v t := by
  simp only [acousticAngleStep, add_mul, AddCircle.coe_add, Prod.mk_add_mk]

/-- Integrating the longitudinal angular derivative against the rescaled
profile transfers that derivative to the profile, with the exact factor
(1/	au). -/
theorem integral_joined_longitudinal_profile_derivative_eq
    {p : ℝ} [Fact (0 < p)] (k : AcousticAverageProfile) (v : ℝ × ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) {f df : AddCircle p × AddCircle p → ℝ}
    (hf : Continuous f) (hdf : Continuous df)
    (hd : ∀ θ, HasDerivAt (fun t ↦ f (θ + acousticAngleStep p v t)) (df θ) 0)
    (θ : AddCircle p × AddCircle p) :
    (∫ s in Icc (-1 : ℝ) 1, k.toFun s * df (θ + acousticAngleStep p v (τ * s))) =
      -τ⁻¹ * (∫ s in Icc (-1 : ℝ) 1, deriv k.toFun s * f (θ + acousticAngleStep p v (τ * s))) := by
  let a (s : ℝ) := θ + acousticAngleStep p v (τ * s)
  have ha : Continuous a :=
    continuous_const.add ((continuous_joinedPairing_angleStep p v).comp (continuous_const.mul continuous_id))
  have hv (s : ℝ) : HasDerivAt (fun t ↦ f (a t)) (df (a s) * τ) s := by
    have hlin : HasDerivAt (fun t ↦ τ * t - τ * s) τ s :=
      by simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul τ).sub_const (τ * s)
    have h := (hd (a s)).comp_of_eq s hlin (sub_self (τ * s)).symm
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall fun t ↦ congrArg f (by
      change θ + acousticAngleStep p v (τ * t) =
        (θ + acousticAngleStep p v (τ * s)) + acousticAngleStep p v (τ * t - τ * s)
      rw [add_assoc, ← joinedPairing_angleStep_add, add_comm (τ * s), sub_add_cancel])
  have hk₁ : k.toFun 1 = 0 := by
    by_contra h
    exact (lt_irrefl (1 : ℝ)) (k.support_subset h).2
  have hk₂ : k.toFun (-1) = 0 := by
    by_contra h
    exact (lt_irrefl (-1 : ℝ)) (k.support_subset h).1
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    k.contDiff.continuous.continuousOn (hf.comp ha).continuousOn
    (fun s _ ↦ (k.contDiff.differentiable (by simp) s).hasDerivAt)
    (fun s _ ↦ hv s)
    ((k.contDiff.continuous_deriv (by simp)).intervalIntegrable (-1) 1)
    (((hdf.comp ha).mul continuous_const).intervalIntegrable (-1) 1)
  simp only [hk₁, hk₂, zero_mul, sub_self, zero_sub] at h
  simp_rw [← mul_assoc, intervalIntegral.integral_mul_const] at h
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at h
  change (∫ s in Icc (-1 : ℝ) 1, k.toFun s * df (a s)) =
    -τ⁻¹ * (∫ s in Icc (-1 : ℝ) 1, deriv k.toFun s * f (a s))
  calc
    _ = ((∫ s in Icc (-1 : ℝ) 1, k.toFun s * df (a s)) * τ) * τ⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hτ, mul_one]
    _ = _ := by rw [h]; simp only [Function.comp_apply, neg_mul]; rw [mul_comm]

/-- The normalized angular marginal is the product of the two rescaled
one-dimensional profiles. -/
theorem integral_joinedHyperbolicAngleMeasure_eq_product
    {p : ℝ} [Fact (0 < p)] (k : AcousticAverageProfile) (v w : ℝ × ℝ) (τ η : ℝ)
    {f : AddCircle p × AddCircle p → ℝ} (hf : Continuous f)
    (θ : AddCircle p × AddCircle p) :
    let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
    (∫ a, f (θ + a) ∂joinedHyperbolicAngleMeasure p k v w τ η) =
      ∫ st : ℝ × ℝ, (k.toFun st.1 * k.toFun st.2) *
        f (θ + (acousticAngleStep p v (τ * st.1) + acousticAngleStep p w (τ * η * st.2)))
        ∂m.prod m := by
  dsimp only
  have hf' : Continuous (fun q : AcousticCylinder p ↦ f q.2) := hf.comp continuous_snd
  have hfθ : Continuous (fun a ↦ f (θ + a)) := hf.comp (continuous_const.add continuous_id)
  rw [joinedHyperbolicAngleMeasure, integral_map measurable_snd.aemeasurable hfθ.aestronglyMeasurable]
  have h := acoustic_directional_average_eq_integral_periodicKernel k v w τ η hf' (0, θ)
  have h' := acoustic_directional_average_eq_radial_angular k v w τ η hf' (0, θ)
  rw [h'] at h
  let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
  let c := ∫ st : ℝ × ℝ, (k.toFun st.1 * k.toFun st.2) *
    f (θ + (acousticAngleStep p v (τ * st.1) + acousticAngleStep p w (τ * η * st.2))) ∂m.prod m
  change (∫ r in Icc (-1 : ℝ) 1, k.toFun r * c) =
    (∫ d, f (θ + d.2) ∂acousticPeriodicKernel p k v w τ η) at h
  rw [integral_mul_const, integral_acousticAverageProfile_Icc k, one_mul] at h
  exact h.symm

/-- The full angular marginal transfers a longitudinal derivative to its
longitudinal profile. The transverse profile retains mass one. -/
theorem integral_joinedHyperbolicAngleMeasure_longitudinalDeriv_eq
    {p : ℝ} [Fact (0 < p)] (k : AcousticAverageProfile) (v w : ℝ × ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (η : ℝ)
    {f df : AddCircle p × AddCircle p → ℝ} (hf : Continuous f) (hdf : Continuous df)
    (hd : ∀ θ, HasDerivAt (fun t ↦ f (θ + acousticAngleStep p v t)) (df θ) 0)
    (θ : AddCircle p × AddCircle p) :
    let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
    (∫ a, df (θ + a) ∂joinedHyperbolicAngleMeasure p k v w τ η) =
      ∫ st : ℝ × ℝ, (-τ⁻¹ * deriv k.toFun st.1 * k.toFun st.2) *
        f (θ + (acousticAngleStep p v (τ * st.1) + acousticAngleStep p w (τ * η * st.2)))
        ∂m.prod m := by
  dsimp only
  rw [integral_joinedHyperbolicAngleMeasure_eq_product k v w τ η hdf]
  let s (st : ℝ × ℝ) := θ + (acousticAngleStep p v (τ * st.1) +
    acousticAngleStep p w (τ * η * st.2))
  have hs : Continuous s := continuous_const.add
    (((continuous_joinedPairing_angleStep p v).comp (continuous_const.mul continuous_fst)).add
      ((continuous_joinedPairing_angleStep p w).comp (continuous_const.mul continuous_snd)))
  let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
  let L (st : ℝ × ℝ) := (k.toFun st.1 * k.toFun st.2) * df (s st)
  let R (st : ℝ × ℝ) := (-τ⁻¹ * deriv k.toFun st.1 * k.toFun st.2) * f (s st)
  have hL : Continuous L :=
    ((k.contDiff.continuous.comp continuous_fst).mul (k.contDiff.continuous.comp continuous_snd)).mul
      (hdf.comp hs)
  have hR : Continuous R :=
    ((continuous_const.mul ((k.contDiff.continuous_deriv (by simp)).comp continuous_fst)).mul
      (k.contDiff.continuous.comp continuous_snd)).mul (hf.comp hs)
  have hi {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Integrable F (m.prod m) := by
    unfold m
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change (∫ st, L st ∂m.prod m) = ∫ st, R st ∂m.prod m
  rw [integral_prod_symm L (hi hL), integral_prod_symm R (hi hR)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t ↦ ?_
  let θ' := θ + acousticAngleStep p w (τ * η * t)
  have he (r : ℝ) : s (r, t) = θ' + acousticAngleStep p v (τ * r) := by
    change θ + (_ + _) = (θ + _) + _
    rw [add_assoc, add_comm (acousticAngleStep p w _)]
  have hLr (r : ℝ) : L (r, t) = k.toFun t *
      (k.toFun r * df (θ' + acousticAngleStep p v (τ * r))) := by
    dsimp only [L, Prod.fst, Prod.snd]
    rw [he]
    ring
  have hRr (r : ℝ) : R (r, t) = k.toFun t *
      (-τ⁻¹ * (deriv k.toFun r * f (θ' + acousticAngleStep p v (τ * r)))) := by
    dsimp only [R, Prod.fst, Prod.snd]
    rw [he]
    ring
  simp_rw [hLr, hRr, integral_const_mul]
  exact congrArg (k.toFun t * ·)
    (integral_joined_longitudinal_profile_derivative_eq k v hτ hf hdf hd θ')

private theorem joined_longitudinal_profile_eNorm_mass (k : AcousticAverageProfile) :
    let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
    (∫⁻ st : ℝ × ℝ, ‖-deriv k.toFun st.1 * k.toFun st.2‖ₑ ∂m.prod m) =
      ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) := by
  dsimp only
  let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
  have hi : Integrable (deriv k.toFun) m :=
    (k.contDiff.continuous_deriv (by simp)).continuousOn.integrableOn_compact isCompact_Icc
  have hk : Integrable k.toFun m := k.contDiff.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have h1 : (∫⁻ r, ‖deriv k.toFun r‖ₑ ∂m) = ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
    rfl
  have h2 : (∫⁻ r, ‖k.toFun r‖ₑ ∂m) = 1 := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hk]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (k.nonneg _)]
    rw [integral_acousticAverageProfile_Icc k, ENNReal.ofReal_one]
  simp_rw [eNorm_mul, eNorm_neg]
  rw [lintegral_prod_mul (f := fun r ↦ ‖deriv k.toFun r‖ₑ) (g := fun r ↦ ‖k.toFun r‖ₑ),
    h1, h2, mul_one]
  · exact hi.aestronglyMeasurable.aemeasurable.eNorm
  · exact hk.aestronglyMeasurable.aemeasurable.eNorm

private theorem eLpNorm_longitudinal_conjugate_defect_of_schur
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {τ B : ℝ} (hτ : 0 < τ)
    (hr : ∀ x, (∫⁻ y, ‖joinedHyperbolicChartDensityDefect ρ φ τ
      (joinedHyperbolicKernelMass φ τ) x y‖ₑ ∂hyperbolicChartVolume) ≤
      ENNReal.ofReal (B * (τ * Real.cosh 2)))
    (hc : ∀ y, (∫⁻ x, ‖joinedHyperbolicChartDensityDefect ρ φ τ
      (joinedHyperbolicKernelMass φ τ) x y‖ₑ ∂hyperbolicChartVolume) ≤
      ENNReal.ofReal (B * (τ * Real.cosh 2)))
    {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hd : ∀ θ y, HasDerivAt (fun t ↦ f (θ + acousticAngleStep p v t) y) (df θ y) 0)
    {S : Set Space} (hS : IsCompact S) (hdfs : ∀ a y, y ∉ S → df a y = 0) :
    eLpNorm (fun q ↦ joinedHyperbolicDensityConjugate ρ φ τ k v w η df q.1 q.2 -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η df q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (B * Real.cosh 2) * ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) *
        eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  let J := joinedHyperbolicChartDensityDefect ρ φ τ (joinedHyperbolicKernelMass φ τ)
  let L (x y : Space) := τ⁻¹ * J x y
  let A := ENNReal.ofReal (B * Real.cosh 2)
  let m := (volume : Measure ℝ).restrict (Icc (-1) 1)
  let shift (st : ℝ × ℝ) :=
    acousticAngleStep p v (τ * st.1) + acousticAngleStep p w (τ * η * st.2)
  let g (st : ℝ × ℝ) := -deriv k.toFun st.1 * k.toFun st.2
  have hs : Measurable shift :=
    (((continuous_joinedPairing_angleStep p v).comp (continuous_const.mul continuous_fst)).add
      ((continuous_joinedPairing_angleStep p w).comp (continuous_const.mul continuous_snd))).measurable
  have hg : Measurable g :=
    (((k.contDiff.continuous_deriv (by simp)).comp continuous_fst).neg.mul
      (k.contDiff.continuous.comp continuous_snd)).measurable
  have hJ : Continuous (uncurry J) :=
    (contDiff_joinedHyperbolicKernel hφ τ (joinedHyperbolicKernelMass φ τ)).continuous.mul
      ((((hρ.comp continuous_snd).div (hρ.comp continuous_fst) (fun q ↦ (hpos q.1).ne')).sqrt).sub
        continuous_const)
  have hL : Measurable (uncurry L) := measurable_const.mul hJ.measurable
  have hscale' : ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (B * (τ * Real.cosh 2)) = A := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hτ.le)]
    congr 1
    calc
      _ = (τ⁻¹ * τ) * (B * Real.cosh 2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hτ.ne', one_mul]
  have row (x : Space) : (∫⁻ y, ‖L x y‖ₑ ∂hyperbolicChartVolume) ≤ A := by
    have hj : Measurable (fun y ↦ ‖J x y‖ₑ) := (hJ.uncurry_left x).measurable.eNorm
    simp only [L, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hτ.le)]
    rw [lintegral_const_mul _ hj, ← hscale']
    exact mul_le_mul' le_rfl (hr x)
  have col (y : Space) : (∫⁻ x, ‖L x y‖ₑ ∂hyperbolicChartVolume) ≤ A := by
    have hj : Measurable (fun x ↦ ‖J x y‖ₑ) := (hJ.uncurry_right y).measurable.eNorm
    simp only [L, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hτ.le)]
    rw [lintegral_const_mul _ hj, ← hscale']
    exact mul_le_mul' le_rfl (hc y)
  have hA (θ : AddCircle p × AddCircle p) (y : Space) :
      (∫ a, df (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η) =
        τ⁻¹ * ∫ st, g st * f (θ + shift st) y ∂m.prod m := by
    have hf' : Continuous (fun a ↦ f a y) := hf.comp (continuous_id.prodMk continuous_const)
    have hdf' : Continuous (fun a ↦ df a y) := hdf.comp (continuous_id.prodMk continuous_const)
    rw [integral_joinedHyperbolicAngleMeasure_longitudinalDeriv_eq k v w hτ.ne' η
      hf' hdf' (fun a ↦ hd a y) θ]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun s ↦ by dsimp only [g, shift]; ring
  have hF (θ : AddCircle p × AddCircle p) (x : Space) :
      joinedHyperbolicDensityConjugate ρ φ τ k v w η df θ x -
        joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
          k v w η df θ x =
        ∫ y, L x y * (∫ st, g st * f (θ + shift st) y ∂m.prod m) ∂hyperbolicChartVolume := by
    rw [integral_density_defect_eq_sub hρ hpos hφ.continuous τ k v w η hdf hS hdfs]
    apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    change J x y * (∫ a, df (θ + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η) =
      L x y * (∫ st, g st * f (θ + shift st) y ∂m.prod m)
    rw [hA θ y]
    dsimp only [L]
    ring
  have he : (fun q : (AddCircle p × AddCircle p) × Space ↦
      joinedHyperbolicDensityConjugate ρ φ τ k v w η df q.1 q.2 -
        joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
          k v w η df q.1 q.2) =
      fun q ↦ ∫ y, L q.2 y * (∫ st, g st * f (q.1 + shift st) y ∂m.prod m) ∂hyperbolicChartVolume :=
    funext fun q ↦ hF q.1 q.2
  rw [he]
  have h := eLpNorm_sq_hyperbolic_kernel_with_angular_shifts_le μ (m.prod m) hs hg hL row col hf.measurable
  have hmass : (∫⁻ st, ‖g st‖ₑ ∂m.prod m) = ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) :=
    joined_longitudinal_profile_eNorm_mass k
  rw [hmass] at h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simpa only [ENNReal.rpow_two, mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

/-- For the longitudinal time direction, the inverse angular width cancels
the width retained by the density defect. -/
theorem eLpNorm_longitudinal_joinedHyperbolicDensityConjugate_sub_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
    {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * (τ * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh τ) →
      ‖fderiv ℝ (fun z ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-c)))) y‖ ≤ B)
    {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hd : ∀ θ y, HasDerivAt (fun t ↦ f (θ + acousticAngleStep p v t) y) (df θ y) 0)
    {S : Set Space} (hS : IsCompact S) (hdfs : ∀ a y, y ∉ S → df a y = 0) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    eLpNorm (fun q ↦ joinedHyperbolicDensityConjugate ρ φ τ k v w η df q.1 q.2 -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η df q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (B * Real.cosh 2) * ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) *
        eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  dsimp only
  obtain ⟨hr, hc⟩ := joinedHyperbolic_densityDefect_schur ε N hψ ystar hφ hcut hφ₀ hφpos
    hτ hτ₁ hB hscale hρ hgrad
  exact eLpNorm_longitudinal_conjugate_defect_of_schur μ k v w η hρ.continuous
    (hyperbolicBallRho_pos ε N hψ ystar) hφ hτ hr hc hf hdf hd hS hdfs

/-- Longitudinal first-order estimate for the conjugation with reciprocal density. -/
theorem eLpNorm_longitudinal_joinedHyperbolicDensityConjugate_inv_sub_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
    {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * (τ * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh τ) →
      ‖fderiv ℝ (fun z ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-c)))) y‖ ≤ B)
    {f df : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Continuous (uncurry f)) (hdf : Continuous (uncurry df))
    (hd : ∀ θ y, HasDerivAt (fun t ↦ f (θ + acousticAngleStep p v t) y) (df θ y) 0)
    {S : Set Space} (hS : IsCompact S) (hdfs : ∀ a y, y ∉ S → df a y = 0) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    eLpNorm (fun q ↦ joinedHyperbolicDensityConjugate (fun z ↦ (ρ z)⁻¹) φ τ k v w η df q.1 q.2 -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η df q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (B * Real.cosh 2) * ENNReal.ofReal (∫ r in Icc (-1 : ℝ) 1, |deriv k.toFun r|) *
        eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  dsimp only
  let ρ := hyperbolicBallRho ε N ψ ystar
  let ρ' := fun z ↦ (ρ z)⁻¹
  let J := joinedHyperbolicChartDensityDefect ρ' φ τ (joinedHyperbolicKernelMass φ τ)
  let C := ENNReal.ofReal (B * (τ * Real.cosh 2))
  have hpos := hyperbolicBallRho_pos ε N hψ ystar
  have hρ' : Continuous ρ' := hρ.continuous.inv₀ (fun x ↦ (hpos x).ne')
  have hpos' (x : Space) : 0 < ρ' x := inv_pos.mpr (hpos x)
  obtain ⟨hr, hc⟩ := joinedHyperbolic_densityDefect_schur ε N hψ ystar hφ hcut hφ₀ hφpos
    hτ hτ₁ hB hscale hρ hgrad
  have hs (x y : Space) : J x y =
      joinedHyperbolicChartDensityDefect ρ φ τ (joinedHyperbolicKernelMass φ τ) y x :=
    joinedHyperbolicChartDensityDefect_inv_eq_swap ρ φ τ (joinedHyperbolicKernelMass φ τ) x y
  have hr' (x : Space) : (∫⁻ y, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ C := by
    simp_rw [hs]
    exact hc x
  have hc' (y : Space) : (∫⁻ x, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ C := by
    simp_rw [hs]
    exact hr y
  exact eLpNorm_longitudinal_conjugate_defect_of_schur μ k v w η hρ' hpos'
    hφ hτ hr' hc' hf hdf hd hS hdfs

private theorem eLpNorm_joined_conjugate_defect_of_schur
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] {ρ : Space → ℝ}
    (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0)
    {C : ℝ≥0∞}
    (hr : ∀ x, (∫⁻ y, ‖joinedHyperbolicChartDensityDefect ρ φ τ
      (joinedHyperbolicKernelMass φ τ) x y‖ₑ ∂hyperbolicChartVolume) ≤ C)
    (hc : ∀ y, (∫⁻ x, ‖joinedHyperbolicChartDensityDefect ρ φ τ
      (joinedHyperbolicKernelMass φ τ) x y‖ₑ ∂hyperbolicChartVolume) ≤ C) :
    eLpNorm (fun q ↦ joinedHyperbolicDensityConjugate ρ φ τ k v w η f q.1 q.2 -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η f q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ≤
      C * eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  let m := joinedHyperbolicKernelMass φ τ
  let K := joinedHyperbolicChartDensityDefect ρ φ τ m
  have hK : Continuous (uncurry K) := by
    change Continuous (fun q : Space × Space ↦ joinedHyperbolicKernel φ τ m q.1 q.2 *
      (Real.sqrt (ρ q.2 / ρ q.1) - 1))
    exact (contDiff_joinedHyperbolicKernel hφ τ m).continuous.mul
      ((((hρ.comp continuous_snd).div (hρ.comp continuous_fst) (fun q ↦ (hp q.1).ne')).sqrt).sub
        continuous_const)
  simp_rw [integral_density_defect_eq_sub hρ hp hφ.continuous τ k v w η hf hS hfs]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [ENNReal.rpow_two, pow_two] using
    eLpNorm_sq_joinedHyperbolicAngularKernel_le_of_schur μ k v w τ η hK.measurable hr hc hf.measurable

/-- The test-side conjugation has the same order-zero defect bound as its
adjoint because normalization controls both kernel variables. -/
theorem eLpNorm_joinedHyperbolicDensityConjugate_inv_sub_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s) (hφpos : 0 < φ 0)
    {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * (τ * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh τ) →
      ‖fderiv ℝ (fun z ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-c)))) y‖ ≤ B)
    {f : (AddCircle p × AddCircle p) → Space → ℝ} (hf : Continuous (uncurry f))
    {S : Set Space} (hS : IsCompact S) (hfs : ∀ a y, y ∉ S → f a y = 0) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    eLpNorm (fun q ↦ joinedHyperbolicDensityConjugate (fun x ↦ (ρ x)⁻¹) φ τ k v w η f q.1 q.2 -
      joinedHyperbolicTorusAverage hyperbolicChartVolume φ τ (joinedHyperbolicKernelMass φ τ)
        k v w η f q.1 q.2) 2 (μ.prod hyperbolicChartVolume) ≤
      ENNReal.ofReal (B * (τ * Real.cosh 2)) * eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  dsimp only
  let ρ := hyperbolicBallRho ε N ψ ystar
  let ρ' := fun x ↦ (ρ x)⁻¹
  have hp := hyperbolicBallRho_pos ε N hψ ystar
  have hρ' : Continuous ρ' := hρ.continuous.inv₀ (fun x ↦ (hp x).ne')
  have hp' (x : Space) : 0 < ρ' x := inv_pos.mpr (hp x)
  obtain ⟨row, col⟩ := joinedHyperbolic_densityDefect_schur ε N hψ ystar hφ hcut hφ₀ hφpos
    hτ hτ₁ hB hscale hρ hgrad
  let K := joinedHyperbolicChartDensityDefect ρ' φ τ (joinedHyperbolicKernelMass φ τ)
  let C := ENNReal.ofReal (B * (τ * Real.cosh 2))
  have hs (x y : Space) : K x y =
      joinedHyperbolicChartDensityDefect ρ φ τ (joinedHyperbolicKernelMass φ τ) y x :=
    joinedHyperbolicChartDensityDefect_inv_eq_swap ρ φ τ (joinedHyperbolicKernelMass φ τ) x y
  have hr' (x : Space) : (∫⁻ y, ‖K x y‖ₑ ∂hyperbolicChartVolume) ≤ C := by
    simp_rw [hs]
    exact col x
  have hc' (y : Space) : (∫⁻ x, ‖K x y‖ₑ ∂hyperbolicChartVolume) ≤ C := by
    simp_rw [hs]
    exact row y
  exact eLpNorm_joined_conjugate_defect_of_schur μ hρ' hp' hφ τ k v w η hf hS hfs hr' hc'


/-- The weighted sandwich reduces to one test-side difference. Here the
first-order budgets are those of the averaged field and of the difference
between the two conjugations applied to the multiplier. -/
theorem abs_inner_joined_conjugated_sandwich_le
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    {A Aadj D L : Module.End ℝ H} {Y : ι → Module.End ℝ H} {e : ι → ι → Module.End ℝ H}
    (hAdj : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, Aadj y⟫_ℝ) (hAD : Commute A D)
    (hY : ∀ j x y, ⟪Y j x, y⟫_ℝ = -⟪x, Y j y⟫_ℝ)
    (hD : ∀ x y, ⟪D x, y⟫_ℝ = -⟪x, D y⟫_ℝ)
    (he : ∀ i j, (e i j).IsSymmetric) (hsym : ∀ i j, e i j = e j i)
    {δ d E C : ℝ} (hδ : 0 ≤ δ) (hE : 0 ≤ E)
    (hEn : ∀ i j x, ‖e i j x‖ ≤ δ * ‖x‖)
    (hDE : ∀ i j x, ‖endCommutator D (e i j) x‖ ≤ δ * ‖x‖)
    (f : H) (hf : ‖A f‖ ≤ E) (hDf : ‖D (A f)‖ ≤ E)
    (hYf : ∀ j, ‖Y j (A f)‖ ≤ E)
    (hB : ∀ j, ‖endCommutator (Y j) D (A f)‖ ≤ d * E) (hL : ‖L (A f)‖ ≤ δ * E)
    (hr : ‖(Aadj - A) (D f - f)‖ ≤ C * E)
    (hYr : ∀ j, ‖Y j ((Aadj - A) (D f - f))‖ ≤ C * E) :
    |⟪A (joinedChartError Y e L (A f)), D f - f⟫_ℝ| ≤
      δ * (((Fintype.card ι : ℝ) ^ 2 * (3 / 2 + d + 1) + 2) +
        ((Fintype.card ι : ℝ) ^ 2 + 1) * C) * E ^ 2 := by
  have hcomm : A (D f) = D (A f) := LinearMap.congr_fun hAD.eq f
  have htest : Aadj (D f - f) = D (A f) - A f + (Aadj - A) (D f - f) := by
    rw [LinearMap.sub_apply, map_sub A, hcomm]
    abel
  rw [hAdj, htest]
  exact abs_inner_density_conjugated_joined_chart_error_le hY hD he hsym hδ hE hEn hDE
    (A f) ((Aadj - A) (D f - f)) hf hDf hYf hB hL hr hYr

private theorem joinedHyperbolicChartDensityDefectDeriv_inv_eq
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar x y u : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ mass : ℝ)
    (hd : DifferentiableAt ℝ (fun z ↦ Real.log
      (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost z (-x)))) 0) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let R := Real.sqrt (ρ y / ρ x)
    let d := fderiv ℝ (fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))) 0 u
    joinedHyperbolicChartDensityDefectDeriv (fun z ↦ (ρ z)⁻¹) φ τ mass u x y =
      -R⁻¹ * joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u x y +
        joinedHyperbolicKernel φ τ mass x y * ((R⁻¹ - 1) * d / 2) := by
  dsimp only
  let ρ := hyperbolicBallRho ε N ψ ystar
  let R := Real.sqrt (ρ y / ρ x)
  let d := fderiv ℝ (fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))) 0 u
  let K := joinedHyperbolicKernel φ τ mass
  let X := joinedHyperbolicCenteredKernelDeriv φ τ mass u
  let c (t : ℝ) := joinedHyperboloidBoost (t • u) (-x)
  have hpos := hyperbolicBallRho_pos ε N hψ ystar
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos (hpos y) (hpos x))
  have hc : c 0 = x := by
    simp [c, joinedHyperboloidBoost, joinedHyperboloidTime]
  have he (t : ℝ) : Real.sqrt ((ρ y)⁻¹ / (ρ (c t))⁻¹) =
      (Real.sqrt (ρ y / ρ (c t)))⁻¹ := by rw [← Real.sqrt_inv, inv_div, div_inv_eq_mul, div_eq_mul_inv, mul_comm]
  have hF : HasDerivAt (fun t ↦ Real.sqrt (ρ y / ρ (c t))) (-(R * d / 2)) 0 :=
    hasDerivAt_sqrt_hyperbolicBallRho_ratio_centered ε N hψ ystar x y u hd
  have hinv := hF.inv (by rw [hc]; exact hR.ne')
  have hp : HasDerivAt (fun t ↦ Real.sqrt ((ρ y)⁻¹ / (ρ (c t))⁻¹)) (R⁻¹ * d / 2) 0 := by
    have heq : -( -(R * d / 2)) / Real.sqrt (ρ y / ρ (c 0)) ^ 2 = R⁻¹ * d / 2 := by
      rw [hc]
      change -(-(R * d / 2)) / R ^ 2 = R⁻¹ * d / 2
      field_simp [hR.ne']
    exact (hinv.congr_deriv heq).congr_of_eventuallyEq (Eventually.of_forall he)
  have hK : HasDerivAt (fun t ↦ K (c t) y) (X x y) 0 :=
    hasDerivAt_joinedHyperbolicKernel_centered hφ τ mass u x y
  have h1 := (hK.mul (hp.sub_const 1)).deriv
  rw [he, hc] at h1
  have h2 := (hasDerivAt_joinedHyperbolicKernel_mul_sqrt_ratio_sub_centered ε N hψ
    hφ τ mass ystar x y u hd).deriv
  change joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u x y =
    X x y * (R - 1) - K x y * (R * d / 2) at h2
  change joinedHyperbolicChartDensityDefectDeriv (fun z ↦ (ρ z)⁻¹) φ τ mass u x y =
    -R⁻¹ * joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u x y +
      K x y * ((R⁻¹ - 1) * d / 2)
  change joinedHyperbolicChartDensityDefectDeriv (fun z ↦ (ρ z)⁻¹) φ τ mass u x y =
    X x y * (R⁻¹ - 1) + K x y * (R⁻¹ * d / 2) at h1
  rw [h1, h2]
  field_simp [hR.ne']
  ring

/-- The reciprocal square-root conjugation also has a width-independent
centered derivative bound on the full product space. -/
theorem eLpNorm_joinedHyperbolicChartDensityDefectDeriv_inv_le
    {p : ℝ} [Fact (0 < p)] (μ : Measure (AddCircle p × AddCircle p))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]
    (k : AcousticAverageProfile) (v w : ℝ × ℝ) (η : ℝ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (ystar : Space)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcut : ∀ s ≥ 1, φ s = 0)
    (hφ₀ : ∀ s, 0 ≤ φ s)
    {m M τ B : ℝ} (hm : 0 < m) (hp : ∀ s ∈ Icc (0 : ℝ) (1 / 4), m ≤ φ s)
    (hM : ∀ s, |deriv φ s| ≤ M) (hτ : 0 < τ) (hτ₁ : 2 * τ ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * τ) * Real.cosh 2) ≤ 1)
    (hρ : ContDiff ℝ 1 (hyperbolicBallRho ε N ψ ystar))
    (hgrad : ∀ c y : Space, y ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) →
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ ystar (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    (u : Space) {f : (AddCircle p × AddCircle p) → Space → ℝ}
    (hf : Measurable (uncurry f)) :
    let ρ := hyperbolicBallRho ε N ψ ystar
    let J := joinedHyperbolicChartDensityDefectDeriv (fun z ↦ (ρ z)⁻¹)
      φ τ (joinedHyperbolicKernelMass φ τ) u
    let C := 2 * ENNReal.ofReal (256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖u‖ * B / m + B * ‖u‖) +
      ENNReal.ofReal (B * ‖u‖ / 2)
    eLpNorm (fun q ↦ ∫ y, J q.2 y *
      (∫ a, f (q.1 + a) y ∂joinedHyperbolicAngleMeasure p k v w τ η)
      ∂hyperbolicChartVolume) 2 (μ.prod hyperbolicChartVolume) ≤
      C * eLpNorm (uncurry f) 2 (μ.prod hyperbolicChartVolume) := by
  dsimp only
  let ρ := hyperbolicBallRho ε N ψ ystar
  let ρ' := fun z ↦ (ρ z)⁻¹
  let mass := joinedHyperbolicKernelMass φ τ
  let K := joinedHyperbolicKernel φ τ mass
  let W := joinedHyperbolicChartDensityDefectDeriv ρ φ τ mass u
  let J := joinedHyperbolicChartDensityDefectDeriv ρ' φ τ mass u
  let C := ENNReal.ofReal (256 * Real.cosh 2 ^ 4 * Real.cosh 1 * M * ‖u‖ * B / m + B * ‖u‖)
  let E := ENNReal.ofReal (B * ‖u‖ / 2)
  have hpos := hyperbolicBallRho_pos ε N hψ ystar
  have hρ' : ContDiff ℝ 1 ρ' := hρ.inv (fun x ↦ (hpos x).ne')
  have hpos' (x : Space) : 0 < ρ' x := inv_pos.mpr (hpos x)
  have hW : Continuous (uncurry W) := continuous_joinedHyperbolicChartDensityDefectDeriv hρ hpos hφ τ mass u
  have hJ : Continuous (uncurry J) := continuous_joinedHyperbolicChartDensityDefectDeriv hρ' hpos' hφ τ mass u
  have hK : Continuous (uncurry K) := (contDiff_joinedHyperbolicKernel hφ τ mass).continuous
  have hmass : 0 < mass := joinedHyperbolicKernelMass_pos hφ hφ₀ hcut
    (hm.trans_le (hp 0 (by norm_num))) hτ
  have hK₀ (x y : Space) : 0 ≤ K x y := div_nonneg (hφ₀ _) hmass.le
  have hKz (x y : Space) (hxy : τ < hyperbolicChartDist x y) : K x y = 0 :=
    joinedHyperbolicKernel_eq_zero_of_width_le hcut hτ mass hxy.le
  let ℓ (x : Space) := fun z ↦ Real.log (ρ (joinedHyperboloidBoost z (-x)))
  have hd (x y : Space) : DifferentiableAt ℝ (ℓ x) y :=
    ((hρ.comp (contDiff_joinedCenteredChart x)).differentiable (by simp)).differentiableAt.log
      (hpos _).ne'
  have hpoint (x y : Space) : ‖J x y‖ₑ ≤ 2 * ‖W x y‖ₑ + E * ‖K x y‖ₑ := by
    let R := Real.sqrt (ρ y / ρ x)
    let d := fderiv ℝ (ℓ x) 0 u
    have he : J x y = -R⁻¹ * W x y + K x y * ((R⁻¹ - 1) * d / 2) :=
      joinedHyperbolicChartDensityDefectDeriv_inv_eq ε N hψ ystar x y u hφ τ mass (hd x 0)
    by_cases hxy : x ∈ hyperbolicChartClosedBall y (2 * τ)
    · have hr : R⁻¹ = Real.sqrt (ρ x / ρ y) := by
        dsimp only [R]
        rw [← Real.sqrt_inv, inv_div]
      have hab := abs_sqrt_hyperbolicBallRho_ratio_sub_one_le ε N hψ ystar y
        (by positivity : 0 < 2 * τ) hτ₁ hB hscale (fun z _ ↦ hd y z) (hgrad y) hxy
      rw [← hr] at hab
      have hr₁ := hab.trans hscale
      have hr₂ : R⁻¹ ≤ 2 := by linarith only [(abs_le.mp hr₁).2]
      have hr₀ : 0 ≤ R⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      have h0 : (0 : Space) ∈ Metric.closedBall 0 (Real.sinh (2 * τ)) :=
        Metric.mem_closedBall_self (Real.sinh_nonneg_iff.mpr (by positivity))
      have hd₀ : |d| ≤ B * ‖u‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ (ℓ x) 0).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (hgrad x 0 h0) (norm_nonneg _))
      rw [he]
      have hfirst : |-R⁻¹ * W x y| ≤ 2 * |W x y| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hr₀]
        exact mul_le_mul_of_nonneg_right hr₂ (abs_nonneg _)
      have hsecond : |K x y * ((R⁻¹ - 1) * d / 2)| ≤ (B * ‖u‖ / 2) * |K x y| := by
        rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), mul_comm (B * ‖u‖ / 2)]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hr₁ (abs_nonneg d)).trans (by simpa only [one_mul] using hd₀))
            zero_le_two) (abs_nonneg _)
      have hs := (abs_add_le _ _).trans (add_le_add hfirst hsecond)
      rw [Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_le_ofReal hs).trans_eq (by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul (by positivity : 0 ≤ B * ‖u‖ / 2)]
        simp only [ENNReal.ofReal_ofNat, ← Real.eNorm_eq_ofReal_abs, E])
    · have hn : 2 * τ < hyperbolicChartDist x y := lt_of_not_ge hxy
      have hh : y ∉ hyperbolicChartBall x (2 * τ) := by
        change ¬ hyperbolicChartDist y x < 2 * τ
        rw [hyperbolicChartDist_comm y x]
        exact not_lt_of_ge hn.le
      have hZ := abs_joinedHyperbolicCenteredKernelDeriv_le hφ hcut hM hτ hmass u x y
      rw [indicator_of_notMem hh] at hZ
      have hDz := abs_eq_zero.mp (le_antisymm hZ (abs_nonneg _))
      have hz := hKz x y (by linarith only [hn, hτ])
      have hw : W x y = 0 := (hasDerivAt_joinedHyperbolicKernel_mul_sqrt_ratio_sub_centered
        ε N hψ hφ τ mass ystar x y u (hd x 0)).deriv.trans (by
          change joinedHyperbolicCenteredKernelDeriv φ τ mass u x y * (R - 1) -
            K x y * (R * d / 2) = 0
          rw [hDz, hz, zero_mul, zero_mul, sub_zero])
      simp only [he, hw, hz, mul_zero, zero_mul, add_zero, eNorm_zero, le_refl]
  obtain ⟨hrW, hcW⟩ := joinedHyperbolic_densityDefectDeriv_schur ε N hψ ystar
    hφ hcut hφ₀ hm hp hM hτ hτ₁ hB hscale hρ hgrad u
  have row (x : Space) : (∫⁻ y, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ 2 * C + E := by
    have h1 : (∫⁻ y, ‖K x y‖ₑ ∂hyperbolicChartVolume) = 1 := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_kernel_slice hK hKz x).1]
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ x _)]
      rw [integral_joinedHyperbolicKernel_eq_one hmass.ne', ENNReal.ofReal_one]
    have hw := (hW.uncurry_left x).measurable.eNorm
    have hk := (hK.uncurry_left x).measurable.eNorm
    refine (lintegral_mono (hpoint x)).trans ?_
    have hm' : Measurable (fun y ↦ (2 : ℝ≥0∞) * ‖W x y‖ₑ) := measurable_const.mul hw
    rw [lintegral_add_left hm', lintegral_const_mul _ hw, lintegral_const_mul _ hk, h1, mul_one]
    exact add_le_add (mul_le_mul' le_rfl (hrW x)) le_rfl
  have col (y : Space) : (∫⁻ x, ‖J x y‖ₑ ∂hyperbolicChartVolume) ≤ 2 * C + E := by
    have h1 : (∫⁻ x, ‖K x y‖ₑ ∂hyperbolicChartVolume) = 1 := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_kernel_slice hK hKz y).2]
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hK₀ _ y)]
      rw [integral_joinedHyperbolicKernel_eq_one_left hmass.ne', ENNReal.ofReal_one]
    have hw := (hW.uncurry_right y).measurable.eNorm
    have hk := (hK.uncurry_right y).measurable.eNorm
    refine (lintegral_mono (fun x ↦ hpoint x y)).trans ?_
    have hm' : Measurable (fun x ↦ (2 : ℝ≥0∞) * ‖W x y‖ₑ) := measurable_const.mul hw
    rw [lintegral_add_left hm', lintegral_const_mul _ hw, lintegral_const_mul _ hk, h1, mul_one]
    exact add_le_add (mul_le_mul' le_rfl (hcW y)) le_rfl
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [ENNReal.rpow_two, pow_two] using
    eLpNorm_sq_joinedHyperbolicAngularKernel_le_of_schur μ k v w τ η hJ.measurable row col hf

private theorem hasDerivAt_joinedHyperboloidTime_line_zero (v : Space) :
    HasDerivAt (fun t : ℝ ↦ joinedHyperboloidTime (t • v)) 0 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2))).sqrt (by norm_num)
  convert h using 1
  · ext t
    simp only [joinedHyperboloidTime, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  · norm_num

/-- A centered boost line has the following tangent in the original Cartesian
coordinates. -/
theorem hasDerivAt_joinedHyperboloidBoost_centered_line (x u : Space) :
    HasDerivAt (fun t : ℝ ↦ joinedHyperboloidBoost (t • u) (-x))
      (u + (⟪u, x⟫_ℝ / (1 + joinedHyperboloidTime x)) • x) 0 := by
  have hu := (hasDerivAt_id (0 : ℝ)).smul_const u
  have hi := HasDerivAt.inner ℝ hu (hasDerivAt_const (0 : ℝ) (-x))
  have h := hu.add (((hi.div_const (1 + joinedHyperboloidTime (-x))).sub
    (hasDerivAt_joinedHyperboloidTime_line_zero u)).smul_const (-x))
  convert h using 1
  · rfl
  · simp [joinedHyperboloidTime, neg_div]

/-- Differentiation of an isometry orbit gives the global boost generator. -/
theorem hasDerivAt_joinedHyperboloidBoost_orbit_zero (x v : Space) :
    HasDerivAt (fun t : ℝ ↦ joinedHyperboloidBoost x (t • (-v)))
      (joinedHyperboloidTime x • v) 0 := by
  have hv := (hasDerivAt_id (0 : ℝ)).smul_const (-v)
  have hi := HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) x) hv
  have ht := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_joinedHyperboloidTime_line_zero (-v))
  have hd : 1 + joinedHyperboloidTime ((0 : ℝ) • (-v)) ≠ 0 := by
    unfold joinedHyperboloidTime
    positivity
  have h := (hasDerivAt_const (0 : ℝ) x).add
    (((hi.div ht hd).sub_const (joinedHyperboloidTime x)).smul hv)
  convert h using 1
  · rfl
  · simp [Pi.div_apply]

/-- The global boost tangent agrees with a centered tangent obtained by a
linear change of spatial direction. -/
theorem joinedHyperboloidBoost_centered_direction (x v : Space) :
    let T := joinedHyperboloidTime x
    let u := T • v - (⟪v, x⟫_ℝ / (1 + T)) • x
    u + (⟪u, x⟫_ℝ / (1 + T)) • x = T • v := by
  dsimp only
  let T := joinedHyperboloidTime x
  let a := ⟪v, x⟫_ℝ / (1 + T)
  have hT : 0 < T := by unfold T joinedHyperboloidTime; positivity
  have hT₂ : T ^ 2 = 1 + ‖x‖ ^ 2 := by
    unfold T joinedHyperboloidTime
    exact Real.sq_sqrt (by positivity)
  have hx : a * ‖x‖ ^ 2 = ⟪v, x⟫_ℝ * (T - 1) := by
    have he : ‖x‖ ^ 2 = (T - 1) * (1 + T) := by nlinarith only [hT₂]
    rw [he]
    unfold a
    field_simp [show 1 + T ≠ 0 by positivity]
  have hi : ⟪T • v - a • x, x⟫_ℝ = ⟪v, x⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx]
    ring
  change T • v - a • x + (⟪T • v - a • x, x⟫_ℝ / (1 + T)) • x = T • v
  rw [hi]
  exact sub_add_cancel _ _

/-- A differentiable field has the same derivative along the global boost
orbit and the corresponding centered line. -/
theorem deriv_joinedHyperboloidBoost_orbit_eq_centered
    {F : Space → ℝ} {x : Space} (hF : DifferentiableAt ℝ F x) (v : Space) :
    let u := joinedHyperboloidTime x • v -
      (⟪v, x⟫_ℝ / (1 + joinedHyperboloidTime x)) • x
    deriv (fun t : ℝ ↦ F (joinedHyperboloidBoost x (t • (-v)))) 0 =
      deriv (fun t : ℝ ↦ F (joinedHyperboloidBoost (t • u) (-x))) 0 := by
  dsimp only
  let u := joinedHyperboloidTime x • v -
    (⟪v, x⟫_ℝ / (1 + joinedHyperboloidTime x)) • x
  have h1 : joinedHyperboloidBoost x ((0 : ℝ) • (-v)) = x := by
    simp [joinedHyperboloidBoost]
  have h2 : joinedHyperboloidBoost ((0 : ℝ) • u) (-x) = x := by
    simp [joinedHyperboloidBoost, joinedHyperboloidTime]
  have ha := hF.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
    (hasDerivAt_joinedHyperboloidBoost_orbit_zero x v) h1.symm
  have hb := hF.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
    (hasDerivAt_joinedHyperboloidBoost_centered_line x u) h2.symm
  exact ha.deriv.trans ((congrArg (fderiv ℝ F x)
    (joinedHyperboloidBoost_centered_direction x v)).symm.trans hb.deriv.symm)

end NLW
