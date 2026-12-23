module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Weighted backward Volterra estimates on a time half-line -/

public section

namespace NLW

open Set MeasureTheory
open scoped ENNReal

/-- Backward integration against the unit-rate exponential kernel. -/
@[expose] noncomputable def backwardExpIntegral (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, Real.exp (t - s) * f s

private theorem lintegral_mul_rpow_two_le {μ : Measure ℝ} {w q : ℝ → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hq : AEMeasurable q μ) :
    (∫⁻ s, w s * q s ∂μ) ^ (2 : ℝ) ≤
      (∫⁻ s, w s ∂μ) * ∫⁻ s, w s * q s ^ (2 : ℝ) ∂μ := by
  have hs (s : ℝ) : (w s ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w s := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have ht (s : ℝ) : w s ^ (1 / 2 : ℝ) * w s ^ (1 / 2 : ℝ) = w s := by
    rw [← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, hs]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun s ↦ w s ^ (1 / 2 : ℝ)) (g := fun s ↦ w s ^ (1 / 2 : ℝ) * q s)
    (hw.pow_const _) ((hw.pow_const _).mul hq)
  simp only [Pi.mul_apply, ← mul_assoc, ht,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hs] at h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).2 at h
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_one] at h

private theorem eLpNorm_rpow_two {μ : Measure ℝ} {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ ^ (2 : ℝ) = ∫⁻ t, ‖u t‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hu,
    ENNReal.toReal_ofNat, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)]

private noncomputable def kernel (t s : ℝ) : ℝ :=
  if t < s then Real.exp (t - s) else 0

private theorem measurable_kernel : Measurable (fun p : ℝ × ℝ ↦ kernel p.1 p.2) :=
  ((measurable_fst.sub measurable_snd).exp).ite
    (measurableSet_lt measurable_fst measurable_snd) measurable_const

private theorem measurable_kernel_row (t : ℝ) : Measurable (kernel t) :=
  measurable_kernel.comp (measurable_const.prodMk measurable_id)

private theorem kernel_nonneg (t s : ℝ) : 0 ≤ kernel t s := by
  unfold kernel
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem kernel_le_one (t s : ℝ) : kernel t s ≤ 1 := by
  unfold kernel
  split
  · exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_of_lt ‹t < s›))
  · exact zero_le_one

private theorem row_mass (t : ℝ) : (∫⁻ s, ENNReal.ofReal (kernel t s)) = 1 := by
  have heq : (fun s ↦ ENNReal.ofReal (kernel t s)) =
      (Ioi t).indicator (fun s ↦ ENNReal.ofReal (Real.exp (t - s))) := by
    funext s
    by_cases h : t < s <;> simp [kernel, h]
  have hi : IntegrableOn (fun s ↦ Real.exp (t - s)) (Ioi t) := by
    simpa only [IntegrableOn, sub_eq_add_neg, Real.exp_add] using
      (integrableOn_exp_neg_Ioi t).const_mul (Real.exp t)
  rw [heq, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  simp_rw [sub_eq_add_neg, Real.exp_add, integral_const_mul, integral_exp_neg_Ioi,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

private theorem col_mass_le (s : ℝ) : (∫⁻ t, ENNReal.ofReal (kernel t s)) ≤ 1 := by
  have hi : IntegrableOn (fun t ↦ Real.exp (t - s)) (Iic s) := by
    simpa only [IntegrableOn, sub_eq_add_neg, Real.exp_add] using
      (integrableOn_exp_Iic s).mul_const (Real.exp (-s))
  calc
    _ ≤ ∫⁻ t, (Iic s).indicator (fun t ↦ ENNReal.ofReal (Real.exp (t - s))) t := by
      apply lintegral_mono
      intro t
      by_cases h : t < s
      · simp [kernel, h, h.le]
      · simp [kernel, h]
    _ = 1 := by
      rw [lintegral_indicator measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      simp_rw [sub_eq_add_neg, Real.exp_add, integral_mul_const, integral_exp_Iic,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

private theorem integral_kernel_mul_eq {a t : ℝ} (ht : a ≤ t) (f : ℝ → ℝ) :
    (∫ s in Ioi a, kernel t s * f s) = backwardExpIntegral f t := by
  have heq : (fun s ↦ kernel t s * f s) =
      (Ioi t).indicator (fun s ↦ Real.exp (t - s) * f s) := by
    funext s
    by_cases h : t < s <;> simp [kernel, h]
  rw [heq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset
    (Ioi_subset_Ioi ht)]
  rfl

private theorem memLp_backwardExpIntegral_of_measurable {a : ℝ} {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (volume.restrict (Ioi a))) :
    (∀ t ∈ Ioi a, IntegrableOn (fun s ↦ Real.exp (t - s) * f s) (Ioi t)) ∧
      MemLp (backwardExpIntegral f) 2 (volume.restrict (Ioi a)) ∧
      lpNorm (backwardExpIntegral f) 2 (volume.restrict (Ioi a)) ≤
        lpNorm f 2 (volume.restrict (Ioi a)) := by
  let μ : Measure ℝ := volume.restrict (Ioi a)
  let k (t s : ℝ) := ENNReal.ofReal (kernel t s)
  let q (s : ℝ) := ‖f s‖ₑ
  let S (t : ℝ) := ∫⁻ s, k t s * q s ^ (2 : ℝ) ∂μ
  let u (t : ℝ) := ∫ s, kernel t s * f s ∂μ
  have hk : Measurable (fun p : ℝ × ℝ ↦ k p.1 p.2) := measurable_kernel.ennreal_ofReal
  have hq : Measurable q := hfm.eNorm
  have hS : Measurable (fun p : ℝ × ℝ ↦ k p.1 p.2 * q p.2 ^ (2 : ℝ)) :=
    hk.mul ((hq.comp measurable_snd).pow_const _)
  have hu : AEStronglyMeasurable u μ :=
    (measurable_kernel.mul (hfm.comp measurable_snd)).aestronglyMeasurable.integral_prod_right'
  have hsq (t : ℝ) : (∫⁻ s, k t s * q s ∂μ) ^ (2 : ℝ) ≤ S t := by
    have hrow : (∫⁻ s, k t s ∂μ) ≤ 1 :=
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans (row_mass t).le
    exact (lintegral_mul_rpow_two_le (measurable_kernel_row t).ennreal_ofReal.aemeasurable
      hq.aemeasurable).trans (mul_le_of_le_one_left' hrow)
  have htotal : (∫⁻ t, S t ∂μ) ≤ ∫⁻ s, q s ^ (2 : ℝ) ∂μ := by
    change (∫⁻ t, ∫⁻ s, k t s * q s ^ (2 : ℝ) ∂μ ∂μ) ≤ _
    rw [lintegral_lintegral_swap hS.aemeasurable]
    apply lintegral_mono
    intro s
    change (∫⁻ t, k t s * q s ^ (2 : ℝ) ∂μ) ≤ _
    have hcol : Measurable (fun t ↦ k t s) :=
      hk.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const'' _ hcol.aemeasurable]
    exact mul_le_of_le_one_left' <|
      (lintegral_mono' Measure.restrict_le_self le_rfl).trans (col_mass_le s)
  have habs (t s : ℝ) : ‖kernel t s * f s‖ₑ = k t s * q s := by
    rw [eNorm_mul]
    change ‖kernel t s‖ₑ * q s = _
    rw [← ofReal_norm, Real.norm_of_nonneg (kernel_nonneg t s)]
  have hbound : eLpNorm u 2 μ ≤ eLpNorm f 2 μ := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), eLpNorm_rpow_two hu,
      eLpNorm_rpow_two hf.aestronglyMeasurable]
    refine (lintegral_mono fun t ↦ ?_).trans htotal
    have hpoint := eNorm_integral_le_lintegral_eNorm (μ := μ) (fun s ↦ kernel t s * f s)
    simp only [habs] at hpoint
    exact (ENNReal.rpow_le_rpow hpoint (by norm_num)).trans (hsq t)
  have hmem : MemLp u 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
      (hbound.trans_lt hf.eLpNorm_lt_top)
  have hu_eq : u =ᵐ[μ] backwardExpIntegral f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_kernel_mul_eq (le_of_lt ht) f
  refine ⟨?_, hmem.ae_eq hu_eq, ?_⟩
  · intro t ht
    have hi : Integrable (fun s ↦ kernel t s * f s) μ := by
      refine ⟨((measurable_kernel_row t).mul hfm).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      simp only [habs]
      apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
      refine (hsq t).trans_lt ?_
      calc
        S t ≤ ∫⁻ s, q s ^ (2 : ℝ) ∂μ := by
          apply lintegral_mono
          intro s
          exact mul_le_of_le_one_left' ((ENNReal.ofReal_le_ofReal (kernel_le_one t s)).trans
            ENNReal.ofReal_one.le)
        _ < ⊤ := by
          rw [← eLpNorm_rpow_two hf.aestronglyMeasurable]
          exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top
    have hi' := hi.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (le_of_lt ht))
      (le_refl volume))
    refine hi'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp [kernel, show t < s from hs]
  · change lpNorm (backwardExpIntegral f) 2 μ ≤ lpNorm f 2 μ
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← eLpNorm_congr_ae hu_eq]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top hbound

/-- The backward exponential Volterra integral is defined at every time on the tail and
acts on `L²((a, ∞))` with operator norm at most one. -/
theorem memLp_backwardExpIntegral {a : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi a))) :
    (∀ t ∈ Ioi a, IntegrableOn (fun s ↦ Real.exp (t - s) * f s) (Ioi t)) ∧
      MemLp (backwardExpIntegral f) 2 (volume.restrict (Ioi a)) ∧
      lpNorm (backwardExpIntegral f) 2 (volume.restrict (Ioi a)) ≤
        lpNorm f 2 (volume.restrict (Ioi a)) := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume.restrict (Ioi a)] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg := hf.ae_eq hfg
  obtain ⟨hi, hm, hn⟩ :=
    memLp_backwardExpIntegral_of_measurable hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable hg
  have heq (t : ℝ) (ht : t ∈ Ioi a) :
      (fun s ↦ Real.exp (t - s) * f s) =ᵐ[volume.restrict (Ioi t)]
        (fun s ↦ Real.exp (t - s) * g s) := by
    have he : f =ᵐ[volume.restrict (Ioi t)] g :=
      ae_mono (Measure.restrict_mono (Ioi_subset_Ioi (le_of_lt ht)) (le_refl volume)) hfg
    filter_upwards [he] with s hs
    exact congrArg (Real.exp (t - s) * ·) hs
  have hv : backwardExpIntegral f =ᵐ[volume.restrict (Ioi a)] backwardExpIntegral g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_congr_ae (heq t ht)
  refine ⟨fun t ht ↦ (hi t ht).congr (heq t ht).symm, hm.ae_eq hv.symm, ?_⟩
  change (eLpNorm (backwardExpIntegral f) 2 _).toReal ≤ (eLpNorm f 2 _).toReal
  rwa [eLpNorm_congr_ae hv, eLpNorm_congr_ae hfg]

/-- A lower bound of `C + 1` for the logarithmic derivative of a positive weight
gives pointwise domination of the weighted backward kernel by the unit-rate kernel. -/
theorem weighted_backward_kernel_le {a C : ℝ} {U : ℝ → ℝ}
    (hU : ∀ t ∈ Ioi a, 0 < U t)
    (hd : DifferentiableOn ℝ (fun t ↦ Real.log (U t)) (Ioi a))
    (hslope : ∀ t ∈ Ioi a, C + 1 ≤ deriv (fun t ↦ Real.log (U t)) t)
    {t s : ℝ} (ht : t ∈ Ioi a) (hts : t ≤ s) :
    U t * Real.exp (C * (s - t)) ≤ Real.exp (t - s) * U s := by
  have hs : s ∈ Ioi a := lt_of_lt_of_le ht hts
  have h := (convex_Ioi a).mul_sub_le_image_sub_of_le_deriv hd.continuousOn
    (by rw [isOpen_Ioi.interior_eq]; exact hd)
    (by rw [isOpen_Ioi.interior_eq]; exact hslope) t ht s hs hts
  rw [← Real.exp_log (hU t ht), ← Real.exp_log (hU s hs), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [h]

private theorem continuousOn_of_differentiableOn_log {a : ℝ} {U : ℝ → ℝ}
    (hU : ∀ t ∈ Ioi a, 0 < U t)
    (hd : DifferentiableOn ℝ (fun t ↦ Real.log (U t)) (Ioi a)) :
    ContinuousOn U (Ioi a) :=
  (Real.continuous_exp.comp_continuousOn hd.continuousOn).congr
    fun t ht ↦ (Real.exp_log (hU t ht)).symm

/-- The exponentially growing kernel applied to a nonnegative source is integrable
at each output time on the tail. Multiplication by the time weight bounds it by
the decaying Volterra integral of the weighted source. -/
theorem weighted_backward_integral_le {a C : ℝ} {U g : ℝ → ℝ}
    (hU : ∀ t ∈ Ioi a, 0 < U t)
    (hd : DifferentiableOn ℝ (fun t ↦ Real.log (U t)) (Ioi a))
    (hslope : ∀ t ∈ Ioi a, C + 1 ≤ deriv (fun t ↦ Real.log (U t)) t)
    (hg0 : ∀ t ∈ Ioi a, 0 ≤ g t)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi a)))
    (hg : MemLp (fun t ↦ U t * g t) 2 (volume.restrict (Ioi a)))
    {t : ℝ} (ht : t ∈ Ioi a) :
    IntegrableOn (fun s ↦ Real.exp (C * (s - t)) * g s) (Ioi t) ∧
      U t * (∫ s in Ioi t, Real.exp (C * (s - t)) * g s) ≤
        backwardExpIntegral (fun s ↦ U s * g s) t := by
  have hi := (memLp_backwardExpIntegral hg).1 t ht
  have hpos := hU t ht
  have hm : AEStronglyMeasurable (fun s ↦ Real.exp (C * (s - t)) * g s)
      (volume.restrict (Ioi t)) := by
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (C * (s - t))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
    exact hcont.aestronglyMeasurable.mul
      (hgm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (le_of_lt ht)) (le_refl volume)))
  have hdom : ∀ᵐ s ∂volume.restrict (Ioi t),
      U t * (Real.exp (C * (s - t)) * g s) ≤ Real.exp (t - s) * (U s * g s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (weighted_backward_kernel_le hU hd hslope ht (le_of_lt hs)) (hg0 s (lt_trans ht hs))
  have hi' : IntegrableOn (fun s ↦ U t * (Real.exp (C * (s - t)) * g s)) (Ioi t) := by
    apply hi.mono' (aestronglyMeasurable_const.mul hm)
    filter_upwards [hdom, ae_restrict_mem measurableSet_Ioi] with s hle hs
    change ‖U t * (Real.exp (C * (s - t)) * g s)‖ ≤ _
    rwa [Real.norm_of_nonneg (mul_nonneg hpos.le
      (mul_nonneg (Real.exp_pos _).le (hg0 s (lt_trans ht hs))))]
  have horig : IntegrableOn (fun s ↦ Real.exp (C * (s - t)) * g s) (Ioi t) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpos.ne') _).mp hi'
  refine ⟨horig, ?_⟩
  rw [← integral_const_mul, backwardExpIntegral]
  exact integral_mono_ae hi' hi hdom

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Weighted in-time `L²` estimate for the two terms of a backward wave energy bound.
The inputs can take values in different spatial normed spaces. Each output norm
is bounded by `C` times the weighted source norm, giving the displayed constant
`2 * C` for their sum. -/
theorem weighted_backward_wave_memLp {a C : ℝ} {U : ℝ → ℝ}
    {z : ℝ → E} {v : ℝ → F} {g : ℝ → G}
    (hC : 0 ≤ C) (hU : ∀ t ∈ Ioi a, 0 < U t)
    (hd : DifferentiableOn ℝ (fun t ↦ Real.log (U t)) (Ioi a))
    (hslope : ∀ t ∈ Ioi a, C + 1 ≤ deriv (fun t ↦ Real.log (U t)) t)
    (hz : AEStronglyMeasurable z (volume.restrict (Ioi a)))
    (hv : AEStronglyMeasurable v (volume.restrict (Ioi a)))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi a)))
    (hg : MemLp (fun t ↦ U t • g t) 2 (volume.restrict (Ioi a)))
    (hback : ∀ᵐ t ∂volume.restrict (Ioi a), ‖z t‖ + ‖v t‖ ≤
      C * (∫ s in Ioi t, Real.exp (C * (s - t)) * ‖g s‖)) :
    MemLp (fun t ↦ U t • z t) 2 (volume.restrict (Ioi a)) ∧
      MemLp (fun t ↦ U t • v t) 2 (volume.restrict (Ioi a)) ∧
      lpNorm (fun t ↦ U t • z t) 2 (volume.restrict (Ioi a)) +
        lpNorm (fun t ↦ U t • v t) 2 (volume.restrict (Ioi a)) ≤
        (2 * C) * lpNorm (fun t ↦ U t • g t) 2 (volume.restrict (Ioi a)) := by
  let μ : Measure ℝ := volume.restrict (Ioi a)
  let f (t : ℝ) := U t * ‖g t‖
  have hfnorm : (fun t ↦ ‖U t • g t‖) =ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg (hU t ht).le]
  have hf : MemLp f 2 μ := hg.norm.ae_eq hfnorm
  have hfn : lpNorm f 2 μ = lpNorm (fun t ↦ U t • g t) 2 μ := by
    rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hfnorm, toReal_eLpNorm,
      lpNorm_norm hg.aestronglyMeasurable]
  obtain ⟨_, hK, hKn⟩ := memLp_backwardExpIntegral hf
  have hKC : MemLp (fun t ↦ C * backwardExpIntegral f t) 2 μ := hK.const_smul C
  have hKCn : lpNorm (fun t ↦ C * backwardExpIntegral f t) 2 μ ≤ C * lpNorm f 2 μ := by
    calc
      _ = C * lpNorm (backwardExpIntegral f) 2 μ := by
        change lpNorm (C • backwardExpIntegral f) 2 μ = _
        rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC]
      _ ≤ _ := mul_le_mul_of_nonneg_left hKn hC
  have hUm : AEStronglyMeasurable U μ :=
    (continuousOn_of_differentiableOn_log hU hd).aestronglyMeasurable measurableSet_Ioi
  have hdom : ∀ᵐ t ∂μ, ‖U t • z t‖ + ‖U t • v t‖ ≤ C * backwardExpIntegral f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hback] with t ht hb
    simp only [norm_smul, Real.norm_of_nonneg (hU t ht).le, ← mul_add]
    calc
      _ ≤ U t * (C * ∫ s in Ioi t, Real.exp (C * (s - t)) * ‖g s‖) :=
        mul_le_mul_of_nonneg_left hb (hU t ht).le
      _ = C * (U t * ∫ s in Ioi t, Real.exp (C * (s - t)) * ‖g s‖) := by
        rw [mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (weighted_backward_integral_le hU hd hslope (fun s _ ↦ norm_nonneg (g s))
          hgm.norm hf ht).2 hC
  have hzdom := hdom.mono fun t ht ↦
    (le_add_of_nonneg_right (norm_nonneg (U t • v t))).trans ht
  have hvdom := hdom.mono fun t ht ↦
    (le_add_of_nonneg_left (norm_nonneg (U t • z t))).trans ht
  have hzm := hUm.smul hz
  have hvm := hUm.smul hv
  have hzle : lpNorm (fun t ↦ U t • z t) 2 μ ≤
      lpNorm (fun t ↦ C * backwardExpIntegral f t) 2 μ :=
    ENNReal.toReal_mono hKC.eLpNorm_ne_top (eLpNorm_mono_ae_real hzm hzdom)
  have hvle : lpNorm (fun t ↦ U t • v t) 2 μ ≤
      lpNorm (fun t ↦ C * backwardExpIntegral f t) 2 μ :=
    ENNReal.toReal_mono hKC.eLpNorm_ne_top (eLpNorm_mono_ae_real hvm hvdom)
  refine ⟨hKC.mono' hzm hzdom, hKC.mono' hvm hvdom, ?_⟩
  rw [← hfn]
  calc
    _ ≤ C * lpNorm f 2 μ + C * lpNorm f 2 μ :=
      add_le_add (hzle.trans hKCn) (hvle.trans hKCn)
    _ = _ := by ring

end NLW
