module

public import NLW.Scalar.TrialDilation
public import NLW.Scalar.TrialSpatialSmooth
public import NLW.Scalar.TrialTaylor
import NLW.Scalar.TrialMoments
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-! # The signed trial smoothing kernel -/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff Nat

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

section Haar

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem exists_trial_kernel (n : ℕ) :
    ∃ K : E → ℝ, ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      tsupport K ⊆ Metric.ball 0 1 ∧ (∫ y, K y ∂μ) = 1 ∧
      HasVanishingTrialMoments μ K n := by
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb0 : b (0 : E) = 1 := b.one_of_mem_closedBall
    (Metric.mem_closedBall_self b.rIn_pos.le)
  have hbpos : 0 < ∫ y, b y ∂μ :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport
      b.nonneg' (by rw [hb0]; exact one_ne_zero)
  let f : E → ℝ := fun y ↦ b y / (∫ z, b z ∂μ)
  have hf : ContDiff ℝ ∞ f := b.contDiff.div_const _
  have hfc : HasCompactSupport f := by
    simp only [f, div_eq_mul_inv]
    exact b.hasCompactSupport.mul_right
  have hfm : (∫ y, f y ∂μ) = 1 := by
    simp only [f, div_eq_mul_inv, integral_mul_const]
    exact mul_inv_cancel₀ hbpos.ne'
  obtain ⟨s, w, _, _, _, _, hK, hKc, hKs, hKm, hA⟩ :=
    exists_trial_moment_kernel μ n hf hfc hfm
  refine ⟨trialMomentKernel s w f, hK, hKc, hKs, hKm, ?_⟩
  intro m hm hmn A
  simpa only [mul_comm] using hA m hm hmn A

/-- A real smooth unit-mass kernel with support inside the unit ball and moments
canceled through order 800, obtained from a signed sum of dilations. -/
def trialKernel : E → ℝ :=
  (exists_trial_kernel μ 800).choose

/-- The trial kernel is smooth, compactly supported in the unit ball, has mass one,
and cancels all diagonal multilinear moments through order 800. -/
theorem trialKernel_spec :
    ContDiff ℝ ∞ (trialKernel μ) ∧ HasCompactSupport (trialKernel μ) ∧
      tsupport (trialKernel μ) ⊆ Metric.ball 0 1 ∧ (∫ y, trialKernel μ y ∂μ) = 1 ∧
      HasVanishingTrialMoments μ (trialKernel μ) 800 :=
  (exists_trial_kernel μ 800).choose_spec

/-- All Euler iterates are smooth and compactly supported in the unit ball. -/
theorem trialKernel_iterate_support (k : ℕ) :
    ContDiff ℝ ∞ (kernelEulerDerivative^[k] (trialKernel μ)) ∧
      HasCompactSupport (kernelEulerDerivative^[k] (trialKernel μ)) ∧
      tsupport (kernelEulerDerivative^[k] (trialKernel μ)) ⊆ Metric.ball 0 1 := by
  obtain ⟨hK, hKc, hKs, _, _⟩ := trialKernel_spec μ
  obtain ⟨hd, hc⟩ := smooth_compactSupport_iterate_kernelEulerDerivative hK hKc k
  refine ⟨hd, hc, ?_⟩
  clear hd hc
  induction k with
  | zero => exact hKs
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (tsupport_kernelEulerDerivative_subset _).trans ih

/-- All continuous weighted moments of every Euler iterate are integrable. -/
theorem integrable_mul_trialKernel_iterate (k : ℕ) {g : E → ℝ} (hg : Continuous g) :
    Integrable (fun y ↦ (kernelEulerDerivative^[k] (trialKernel μ)) y * g y) μ := by
  obtain ⟨hd, hc, _⟩ := trialKernel_iterate_support μ k
  exact (hd.continuous.mul hg).integrable_of_hasCompactSupport hc.mul_right

/-- Every absolute power moment of every Euler iterate is integrable. -/
theorem integrable_abs_trialKernel_iterate_pow (k m : ℕ) :
    Integrable (fun y ↦ ‖(kernelEulerDerivative^[k] (trialKernel μ)) y‖ * ‖y‖ ^ m) μ := by
  obtain ⟨hd, hc, _⟩ := trialKernel_iterate_support μ k
  exact (hd.continuous.norm.mul (continuous_norm.pow m)).integrable_of_hasCompactSupport
    hc.norm.mul_right

/-- The zeroth Euler iterate has mass one and every positive iterate has mass zero. -/
theorem integral_trialKernel_iterate (k : ℕ) :
    (∫ y, (kernelEulerDerivative^[k] (trialKernel μ)) y ∂μ) = if k = 0 then 1 else 0 := by
  obtain ⟨hK, hKc, _, hmass, _⟩ := trialKernel_spec μ
  by_cases hk : k = 0
  · subst k
    exact hmass
  · rw [ite_eq_right hk]
    exact integral_iterate_kernelEulerDerivative_eq_zero μ hK hKc hk

/-- Every Euler iterate cancels all diagonal multilinear moments through order 800. -/
theorem hasVanishingTrialMoments_trialKernel_iterate (k : ℕ) :
    HasVanishingTrialMoments μ (kernelEulerDerivative^[k] (trialKernel μ)) 800 := by
  obtain ⟨hK, hKc, _, _, hmom⟩ := trialKernel_spec μ
  intro m hm hmn A
  have hA : kernelMoment μ A (trialKernel μ) = 0 := by
    simpa only [kernelMoment, mul_comm] using hmom m hm hmn A
  simpa only [kernelMoment, mul_comm] using
    kernelMoment_iterate_kernelEulerDerivative_eq_zero μ A hK hKc hA k

/-- The 800 moment cancellations give an order-400 error for every Euler iterate
at radius `√H`, after subtracting the iterate's mass times the original input. -/
theorem norm_trialSmooth_trialKernel_iterate_sqrt_sub_le_H_pow_400
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {D H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1) (k : ℕ)
    (hf : ContDiff ℝ (801 : ℕ) f) (hD : ∀ z, ‖iteratedFDeriv ℝ 801 f z‖ ≤ D)
    (x : E) :
    ‖trialSmooth μ (kernelEulerDerivative^[k] (trialKernel μ)) (Real.sqrt H) f x -
        (if k = 0 then 1 else 0 : ℝ) • f x‖ ≤
      (D / (800 ! : ℝ) *
        (∫ y, ‖(kernelEulerDerivative^[k] (trialKernel μ)) y‖ * ‖y‖ ^ (801 : ℕ) ∂μ)) *
        H ^ (400 : ℕ) := by
  obtain ⟨hd, hc, _⟩ := trialKernel_iterate_support μ k
  have hM := integrable_abs_trialKernel_iterate_pow μ k 801
  have hcancel := hasVanishingTrialMoments_trialKernel_iterate μ k
  have h := norm_trialSmooth_sub_mass_smul_le
    (hd.continuous.integrable_of_hasCompactSupport (μ := μ) hc)
    (integral_trialKernel_iterate μ k) hM hcancel hf hD (r := Real.sqrt H) x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg H)] at h
  have hpow : Real.sqrt H ^ (801 : ℕ) ≤ H ^ (400 : ℕ) := by
    calc
      Real.sqrt H ^ (801 : ℕ) ≤ Real.sqrt H ^ (2 * 400 : ℕ) :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hH₁) (by decide)
      _ = H ^ (400 : ℕ) := by rw [pow_mul, Real.sq_sqrt hH]
  exact h.trans (mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (div_nonneg ((norm_nonneg _).trans (hD x)) (Nat.cast_nonneg _))
      (integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))))

/-- The order-400 error persists after spatial differentiation, with an input
derivative bound of order `801 + j`. -/
theorem norm_iteratedFDeriv_trialSmooth_trialKernel_iterate_sqrt_sub_le_H_pow_400
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {D H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1) (k j : ℕ)
    (hf : ContDiff ℝ (801 + j : ℕ) f)
    (hD : ∀ z, ‖iteratedFDeriv ℝ (801 + j) f z‖ ≤ D) (x : E) :
    ‖iteratedFDeriv ℝ j
        (trialSmooth μ (kernelEulerDerivative^[k] (trialKernel μ)) (Real.sqrt H) f) x -
        (if k = 0 then 1 else 0 : ℝ) • iteratedFDeriv ℝ j f x‖ ≤
      (D / (800 ! : ℝ) *
        (∫ y, ‖(kernelEulerDerivative^[k] (trialKernel μ)) y‖ * ‖y‖ ^ (801 : ℕ) ∂μ)) *
        H ^ (400 : ℕ) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨hd, hc, _⟩ := trialKernel_iterate_support μ k
  have hj : ContDiff ℝ j f := hf.of_le (by exact_mod_cast Nat.le_add_left j 801)
  rw [iteratedFDeriv_trialSmooth (hd.continuous.integrable_of_hasCompactSupport hc) hc hj]
  have hf' : ContDiff ℝ (801 : ℕ) (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (by simp only [Nat.cast_add, le_refl])
  exact norm_trialSmooth_trialKernel_iterate_sqrt_sub_le_H_pow_400 μ hH hH₁ k hf'
    (fun z ↦ (norm_iteratedFDeriv_iteratedFDeriv_trial f 801 j z).le.trans (hD z)) x


/-- In positive dimension, the unit-mass trial kernel takes both positive and negative values. -/
theorem trialKernel_changes_sign [Nontrivial E] :
    (∃ y, 0 < trialKernel μ y) ∧ (∃ y, trialKernel μ y < 0) := by
  obtain ⟨hK, hKc, _, hm, hA⟩ := trialKernel_spec μ
  have hpos : ∃ y, 0 < trialKernel μ y := by
    by_contra h
    push Not at h
    have hn : (∫ y, trialKernel μ y ∂μ) ≤ 0 := integral_nonpos h
    linarith
  refine ⟨hpos, ?_⟩
  by_contra h
  push Not at h
  obtain ⟨y, hy, hyK⟩ := (dense_compl_singleton (0 : E)).exists_mem_open
    (isOpen_lt continuous_const hK.continuous) hpos
  have hy0 : y ≠ 0 := hy
  let A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      (fun _ ↦ innerSL ℝ y)
  have hdiag (z : E) : A (fun _ ↦ z) = (innerSL ℝ y z) ^ 2 := by
    simp only [A, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hcy : Continuous (fun z : E ↦ trialKernel μ z * (innerSL ℝ y z) ^ 2) :=
    hK.continuous.mul ((innerSL ℝ y).continuous.pow 2)
  have hyn : (innerSL ℝ y) y ≠ 0 := by
    rw [innerSL_apply_apply]
    exact (real_inner_self_pos.mpr hy0).ne'
  have hp := hcy.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hKc.mul_right (μ := μ) (fun z ↦ mul_nonneg (h z) (sq_nonneg _))
    (mul_ne_zero (show trialKernel μ y ≠ 0 from ne_of_gt hyK) (pow_ne_zero _ hyn))
  have hz := hA 2 (by decide) (by decide) A
  simp only [hdiag] at hz
  linarith


end Haar

section Volume

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- At positive radius, the normalized convolution and translation formulas agree. -/
theorem trialSpatialSmooth_eq_trialSmooth {r : ℝ} (hr : 0 < r) (K f : E → ℝ) :
    trialSpatialSmooth r K f = trialSmooth volume K r f := by
  funext x
  let e := (Homeomorph.subLeft x).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := volume.measurePreserving_sub_left x
  let g := fun z : E ↦ K z * f (x - r • z)
  have hfun (y : E) :
      (r ^ Module.finrank ℝ E)⁻¹ * K (r⁻¹ • (x - y)) * f y =
        (r ^ Module.finrank ℝ E)⁻¹ * g (r⁻¹ • e y) := by
    have hxy : x - r • (r⁻¹ • (x - y)) = y := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_sub_cancel]
    change _ = _ * (K (r⁻¹ • (x - y)) * f (x - r • (r⁻¹ • (x - y))))
    rw [hxy, mul_assoc]
  simp only [trialSpatialSmooth, trialSmooth, smul_eq_mul, hfun, integral_const_mul]
  rw [he.integral_comp' (fun z ↦ g (r⁻¹ • z)),
    Measure.integral_comp_inv_smul_of_nonneg volume g hr.le, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

private theorem trialSpatialSmooth_eq_integral_kernelDilation (K f : E → ℝ) (r : ℝ) (x : E) :
    trialSpatialSmooth r K f x = ∫ y, f (x - y) * kernelDilation K r y := by
  let e := (Homeomorph.subLeft x).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := volume.measurePreserving_sub_left x
  let g := fun y : E ↦ f (x - y) * kernelDilation K r y
  calc
    _ = ∫ y, g (e y) := by
      unfold trialSpatialSmooth
      apply integral_congr_ae
      filter_upwards [] with y
      change _ = f (x - (x - y)) * kernelDilation K r (x - y)
      rw [sub_sub_cancel, kernelDilation, inv_pow, mul_comm (f y)]
    _ = _ := he.integral_comp' g

/-- Logarithmic differentiation in `H` acts on the kernel by half its Euler derivative
when the radius is `√H`. -/
theorem hasDerivAt_trialSpatialSmooth_sqrt {K f : E → ℝ} {H : ℝ} (hH : 0 < H)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) (hf : Continuous f) (x : E) :
    HasDerivAt (fun H ↦ trialSpatialSmooth (Real.sqrt H) K f x)
      ((2 * H)⁻¹ * trialSpatialSmooth (Real.sqrt H) (kernelEulerDerivative K) f x) H := by
  have hr := Real.sqrt_pos.2 hH
  have h := hasDerivAt_integral_kernelDilation volume hK hKc (w := fun y ↦ f (x - y))
    (hf.comp (continuous_const.sub continuous_id)) hr
  have hs := h.comp H (Real.hasDerivAt_sqrt hH.ne')
  have heq (r : ℝ) :
      (∫ y, f (x - y) * (r⁻¹ * kernelDilation (kernelEulerDerivative K) r y)) =
        r⁻¹ * trialSpatialSmooth r (kernelEulerDerivative K) f x := by
    have hmul (y : E) : f (x - y) * (r⁻¹ * kernelDilation (kernelEulerDerivative K) r y) =
        r⁻¹ * (f (x - y) * kernelDilation (kernelEulerDerivative K) r y) :=
      mul_left_comm _ _ _
    simp only [hmul, integral_const_mul, trialSpatialSmooth_eq_integral_kernelDilation]
  rw [heq] at hs
  simp only [Function.comp_def, ← trialSpatialSmooth_eq_integral_kernelDilation] at hs
  convert hs using 1
  have hcoeff : (Real.sqrt H)⁻¹ * (1 / (2 * Real.sqrt H)) = (2 * H)⁻¹ := by
    rw [one_div, ← mul_inv]
    congr 1
    calc
      _ = 2 * (Real.sqrt H) ^ 2 := by ring
      _ = 2 * H := by rw [Real.sq_sqrt hH.le]
  calc
    _ = ((Real.sqrt H)⁻¹ * (1 / (2 * Real.sqrt H))) *
        trialSpatialSmooth (Real.sqrt H) (kernelEulerDerivative K) f x := by rw [hcoeff]
    _ = _ := by ring

/-- Every application of `H ∂/∂H` contributes one half and one Euler derivative of the kernel. -/
theorem iterate_mul_deriv_trialSpatialSmooth_sqrt {K f : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) (hf : Continuous f)
    (k : ℕ) {H : ℝ} (hH : 0 < H) (x : E) :
    ((fun g : ℝ → ℝ ↦ fun h ↦ h * deriv g h)^[k]
        (fun h ↦ trialSpatialSmooth (Real.sqrt h) K f x)) H =
      ((1 / 2 : ℝ) ^ k) *
        trialSpatialSmooth (Real.sqrt H) (kernelEulerDerivative^[k] K) f x := by
  induction k generalizing H with
  | zero => simp
  | succ k ih =>
    obtain ⟨hd, hc⟩ := smooth_compactSupport_iterate_kernelEulerDerivative hK hKc k
    have h := (hasDerivAt_trialSpatialSmooth_sqrt hH hd hc hf x).const_mul ((1 / 2 : ℝ) ^ k)
    have heq :
        ((fun g : ℝ → ℝ ↦ fun h ↦ h * deriv g h)^[k]
          (fun h ↦ trialSpatialSmooth (Real.sqrt h) K f x)) =ᶠ[nhds H]
          fun h ↦ ((1 / 2 : ℝ) ^ k) *
            trialSpatialSmooth (Real.sqrt h) (kernelEulerDerivative^[k] K) f x := by
      filter_upwards [Ioi_mem_nhds hH] with h hh
      exact ih hh
    rw [iterate_succ_apply', heq.deriv_eq, h.deriv, iterate_succ_apply', pow_succ]
    field_simp


end Volume

end NLW
