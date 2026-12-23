module

public import NLW.Statement
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-! # First-moment bounds for convolution commutators -/

public section

namespace NLW

open MeasureTheory
open scoped Convolution ENNReal NNReal SchwartzMap

/-- The commutator of convolution by `K` with pointwise multiplication by `a`. -/
@[expose] noncomputable def kernelCommutator (K a v : Space → ℂ) : Space → ℂ :=
  (K ⋆[ContinuousLinearMap.mul ℂ ℂ] (a * v)) -
    a * (K ⋆[ContinuousLinearMap.mul ℂ ℂ] v)

/-- The norm of a coefficient difference is bounded by the Lipschitz constant times
the length of the convolution shift. -/
private theorem norm_lipschitz_shift_sub_le {a : Space → ℂ} {C : ℝ≥0}
    (ha : LipschitzWith C a) (x z : Space) : ‖a (x - z) - a x‖ ≤ (C : ℝ) * ‖z‖ := by
  simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using ha.dist_le_mul (x - z) x

/-- The commutator is the integral of the coefficient difference against the shifted input.
The bound on the coefficient ensures absolute convergence of the two convolutions for every
output point, even for an input given only as an `L²` function. -/
theorem kernel_commutator_eq_integral (K : 𝓢(Space, ℂ)) {a v : Space → ℂ}
    {C B : ℝ≥0} (ha : LipschitzWith C a) (haB : ∀ x, ‖a x‖ ≤ B)
    (hv : MemLp v 2 volume) (x : Space) :
    kernelCommutator K a v x = ∫ z, K z * (a (x - z) - a x) * v (x - z) := by
  have hav : MemLp (a * v) 2 volume :=
    hv.of_le_mul (ha.continuous.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [Pi.mul_apply, Complex.norm_mul]
        exact mul_le_mul_of_nonneg_right (haB y) (norm_nonneg _))
  have hK : MemLp (K : Space → ℂ) 2 volume := K.memLp 2 (by simp)
  have hmv := Measure.measurePreserving_sub_left (volume : Measure Space) x
  have hvx : Integrable (fun z ↦ K z * v (x - z)) :=
    hK.integrable_mul (hv.comp_measurePreserving hmv)
  have havx : Integrable (fun z ↦ K z * (a (x - z) * v (x - z))) :=
    hK.integrable_mul (hav.comp_measurePreserving hmv)
  simp only [kernelCommutator, Pi.sub_apply, Pi.mul_apply, convolution_mul]
  rw [← integral_const_mul, ← integral_sub havx (hvx.const_mul (a x))]
  exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- A Schwartz kernel has an integrable absolute first moment. -/
theorem integrable_kernel_first_moment (K : 𝓢(Space, ℂ)) :
    Integrable (fun z : Space ↦ ‖z‖ * ‖K z‖) := by
  simpa only [pow_one] using K.integrable_pow_mul volume 1

private theorem aestronglyMeasurable_kernel_commutator (K : 𝓢(Space, ℂ)) {a v : Space → ℂ}
    {C : ℝ≥0} (ha : LipschitzWith C a) (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (kernelCommutator K a v) volume := by
  have hK := K.continuous.aestronglyMeasurable (μ := (volume : Measure Space))
  have ha' := ha.continuous.aestronglyMeasurable (μ := (volume : Measure Space))
  exact (hK.convolution (ContinuousLinearMap.mul ℂ ℂ) (ha'.mul hv)).sub
    (ha'.mul (hK.convolution (ContinuousLinearMap.mul ℂ ℂ) hv))

private theorem lintegral_mul_sq_le {w q : Space → ℝ≥0∞}
    (hw : AEMeasurable w volume) (hq : AEMeasurable q volume) :
    (∫⁻ z, w z * q z) ^ (2 : ℝ) ≤ (∫⁻ z, w z) * ∫⁻ z, w z * q z ^ (2 : ℝ) := by
  have hs (z : Space) : (w z ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w z := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have ht (z : Space) : w z ^ (1 / 2 : ℝ) * w z ^ (1 / 2 : ℝ) = w z := by
    rw [← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, hs]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun z ↦ w z ^ (1 / 2 : ℝ)) (g := fun z ↦ w z ^ (1 / 2 : ℝ) * q z)
    (hw.pow_const _) ((hw.pow_const _).mul hq)
  simp only [Pi.mul_apply, ← mul_assoc, ht, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    hs] at h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).2 at h
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_one] at h

private theorem eLpNorm_two_rpow (f : Space → ℂ) (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)]

/-- Young's inequality for the convolution commutator on `L²`. Any square-integrable
representative can be used, including inputs obtained by sharp frequency localization. -/
theorem eLpNorm_kernel_commutator_le (K : 𝓢(Space, ℂ)) {a v : Space → ℂ}
    {C B : ℝ≥0} (ha : LipschitzWith C a) (haB : ∀ x, ‖a x‖ ≤ B)
    (hv : MemLp v 2 volume) :
    eLpNorm (kernelCommutator K a v) 2 volume ≤
      ENNReal.ofReal ((C : ℝ) * ∫ z : Space, ‖z‖ * ‖K z‖) * eLpNorm v 2 volume := by
  let w : Space → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((C : ℝ) * (‖z‖ * ‖K z‖))
  let q : Space → ℝ≥0∞ := fun x ↦ ‖v x‖ₑ
  have hw : Measurable w :=
    (measurable_const.mul (continuous_norm.mul K.continuous.norm).measurable).ennreal_ofReal
  have hq : AEMeasurable q volume := hv.aestronglyMeasurable.eNorm
  have hshift : QuasiMeasurePreserving (fun p : Space × Space ↦ p.1 - p.2)
      (volume.prod volume) volume :=
    quasiMeasurePreserving_sub_of_right_invariant volume volume
  have hF := aestronglyMeasurable_kernel_commutator K ha hv.aestronglyMeasurable
  have hpoint (x : Space) :
      ‖kernelCommutator K a v x‖ₑ ≤ ∫⁻ z, w z * q (x - z) := by
    rw [kernel_commutator_eq_integral K ha haB hv]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
    have h : ‖K z * (a (x - z) - a x) * v (x - z)‖ ≤
        ((C : ℝ) * (‖z‖ * ‖K z‖)) * ‖v (x - z)‖ := by
      calc
        _ ≤ (‖K z‖ * ((C : ℝ) * ‖z‖)) * ‖v (x - z)‖ := by
          rw [Complex.norm_mul, Complex.norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_lipschitz_shift_sub_le ha x z) (norm_nonneg _))
            (norm_nonneg _)
        _ = _ := by ring
    simpa only [ENNReal.ofReal_mul (mul_nonneg C.coe_nonneg
      (mul_nonneg (norm_nonneg z) (norm_nonneg (K z)))), ofReal_norm, w, q] using ENNReal.ofReal_le_ofReal h
  have hprod : AEMeasurable (Function.uncurry fun (x z : Space) ↦ w z * q (x - z) ^ (2 : ℝ))
      (volume.prod volume) :=
    (hw.comp measurable_snd).aemeasurable.mul ((hq.comp_quasiMeasurePreserving hshift).pow_const _)
  have hmass : (∫⁻ z, w z) = ENNReal.ofReal ((C : ℝ) * ∫ z : Space, ‖z‖ * ‖K z‖) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((integrable_kernel_first_moment K).const_mul C)
      (.of_forall fun z ↦ mul_nonneg C.coe_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
  rw [← hmass, ← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
    eLpNorm_two_rpow _ hF, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    eLpNorm_two_rpow _ hv.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ x, (∫⁻ z, w z) * ∫⁻ z, w z * q (x - z) ^ (2 : ℝ) :=
      lintegral_mono fun x ↦
        (ENNReal.rpow_le_rpow (hpoint x) (by norm_num)).trans
          (lintegral_mul_sq_le hw.aemeasurable
            (hq.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
    _ = (∫⁻ z, w z) ^ (2 : ℝ) * ∫⁻ x, q x ^ (2 : ℝ) := by
      have hsection : AEMeasurable (fun x : Space ↦ ∫⁻ z, w z * q (x - z) ^ (2 : ℝ))
          volume := hprod.lintegral_prod_right'
      have hinner (z : Space) :
          (∫⁻ x, w z * q (x - z) ^ (2 : ℝ)) = w z * ∫⁻ x, q x ^ (2 : ℝ) := by
        have hqz : AEMeasurable (fun x : Space ↦ q (x - z) ^ (2 : ℝ)) volume :=
          (hq.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume z).quasiMeasurePreserving).pow_const _
        rw [lintegral_const_mul'' _ hqz,
          lintegral_sub_right_eq_self (fun x ↦ q x ^ (2 : ℝ))]
      rw [lintegral_const_mul'' _ hsection, lintegral_lintegral_swap hprod]
      simp_rw [hinner]
      rw [lintegral_mul_const'' _ hw.aemeasurable, ← mul_assoc, ← sq, ← ENNReal.rpow_natCast]
      rfl

/-- A Schwartz convolution commutator with a bounded Lipschitz coefficient maps square-integrable
inputs to square-integrable outputs. -/
theorem memLp_kernel_commutator (K : 𝓢(Space, ℂ)) {a v : Space → ℂ}
    {C B : ℝ≥0} (ha : LipschitzWith C a) (haB : ∀ x, ‖a x‖ ≤ B)
    (hv : MemLp v 2 volume) : MemLp (kernelCommutator K a v) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2 <|
    (eLpNorm_kernel_commutator_le K ha haB hv).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top)

/-- The real-valued `L²` norm of the commutator is bounded by the first absolute kernel
moment times the Lipschitz constant and the input norm. -/
theorem lpNorm_kernel_commutator_le (K : 𝓢(Space, ℂ)) {a v : Space → ℂ}
    {C B : ℝ≥0} (ha : LipschitzWith C a) (haB : ∀ x, ‖a x‖ ≤ B)
    (hv : MemLp v 2 volume) :
    lpNorm (kernelCommutator K a v) 2 volume ≤
      ((C : ℝ) * ∫ z : Space, ‖z‖ * ‖K z‖) * lpNorm v 2 volume := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top)
    (eLpNorm_kernel_commutator_le K ha haB hv)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (mul_nonneg C.coe_nonneg (integral_nonneg fun z ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)))] at h
  exact h

/-- Changing the input on a null set leaves the commutator unchanged at every point. -/
theorem kernel_commutator_congr_input (K a : Space → ℂ) {v u : Space → ℂ}
    (hvu : v =ᵐ[volume] u) : kernelCommutator K a v = kernelCommutator K a u := by
  funext x
  simp only [kernelCommutator, Pi.sub_apply, Pi.mul_apply, convolution_mul]
  have hx := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hvu
  congr 1
  · exact integral_congr_ae (hx.mono fun z hz ↦ by
      change v (x - z) = u (x - z) at hz
      simp only [hz])
  · congr 1
    exact integral_congr_ae (hx.mono fun z hz ↦ by
      change v (x - z) = u (x - z) at hz
      simp only [hz])

/-- The commutator acting on Mathlib's `L²` space of complex-valued functions. -/
noncomputable def kernelCommutatorLp (K : 𝓢(Space, ℂ)) {a : Space → ℂ} {C B : ℝ≥0}
    (ha : LipschitzWith C a) (haB : ∀ x, ‖a x‖ ≤ B) (v : Lp ℂ 2 (volume : Measure Space)) :
    Lp ℂ 2 (volume : Measure Space) :=
  (memLp_kernel_commutator K ha haB (Lp.memLp v)).toLp (kernelCommutator K a v)

/-- The bundled commutator is represented by the pointwise convolution commutator. -/
theorem kernel_commutatorLp_coeFn (K : 𝓢(Space, ℂ)) {a : Space → ℂ} {C B : ℝ≥0}
    (ha : LipschitzWith C a) (haB : ∀ x, ‖a x‖ ≤ B) (v : Lp ℂ 2 (volume : Measure Space)) :
    (kernelCommutatorLp K ha haB v : Space → ℂ) =ᵐ[volume] kernelCommutator K a v :=
  MemLp.coeFn_toLp (memLp_kernel_commutator K ha haB (Lp.memLp v))

/-- The `L²` commutator bound for the bundled `Lp` norm. -/
theorem norm_kernel_commutatorLp_le (K : 𝓢(Space, ℂ)) {a : Space → ℂ} {C B : ℝ≥0}
    (ha : LipschitzWith C a) (haB : ∀ x, ‖a x‖ ≤ B) (v : Lp ℂ 2 (volume : Measure Space)) :
    ‖kernelCommutatorLp K ha haB v‖ ≤ ((C : ℝ) * ∫ z : Space, ‖z‖ * ‖K z‖) * ‖v‖ := by
  rw [kernelCommutatorLp, Lp.norm_toLp, Lp.norm_def v]
  exact lpNorm_kernel_commutator_le K ha haB (Lp.memLp v)

/-- The commutator bound for a real coefficient and a complex Schwartz test. -/
theorem lpNorm_kernel_commutator_le_schwartz (K v : 𝓢(Space, ℂ)) {a : Space → ℝ}
    {C B : ℝ≥0} (ha : LipschitzWith C a) (haB : ∀ x, ‖a x‖ ≤ B) :
    lpNorm (kernelCommutator K (fun x ↦ (a x : ℂ)) v) 2 volume ≤
      ((C : ℝ) * ∫ z : Space, ‖z‖ * ‖K z‖) * lpNorm (v : Space → ℂ) 2 volume := by
  have hac : LipschitzWith C (fun x ↦ (a x : ℂ)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    calc
      dist (a x : ℂ) (a y : ℂ) = dist (a x) (a y) := Complex.isometry_ofReal.dist_eq _ _
      _ ≤ (C : ℝ) * dist x y := ha.dist_le_mul x y
  exact lpNorm_kernel_commutator_le K hac
    (fun x ↦ by simpa only [Complex.norm_real] using haB x) (v.memLp 2 (by simp))

end NLW
