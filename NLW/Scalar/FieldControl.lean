module

public import NLW.Scalar.Thresholds
public import NLW.Scalar.ShiftWeight
public import NLW.Scalar.TimeSobolev
import NLW.Scalar.FieldWeight
import NLW.Scalar.SliceMeasurable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Field bounds from the weighted inverse

The two weighted Fourier slices of the regular inverse proposition control the scaled field
and its time product-rule expression in spatial order-three L².
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal

private theorem memLp_and_lpNorm_le_of_norm_le {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure X} {f : X → E}
    {g : X → F} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : MemLp f p μ ∧ lpNorm f p μ ≤ lpNorm g p μ := by
  refine ⟨hg.mono hf h, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top
    (eLpNorm_mono_ae hf h)

/-- Fixed-time comparison of the order-three multipliers with the two
weights in the regular inverse estimate. -/
theorem fieldControl_weight_le {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ C H lam : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hlam : 1 ≤ lam) (hΔ : ∀ i ∈ levels, 0 ≤ Δ i) :
    let W := thresholdWeightOut levels K Δ F₀ C H lam * thresholdD4 H lam
    Real.exp F₀ * H ^ 20 * lam ^ 3 ≤ W ∧
      Real.exp F₀ * H ^ 20 * lam ^ 3 ≤ (2 * W) * (lam + H⁻¹)⁻¹ := by
  intro W
  have he : Real.exp F₀ ≤ thresholdWeightOut levels K Δ F₀ C H lam := by
    unfold thresholdWeightOut thresholdWeight
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (Finset.sum_nonneg fun i hi =>
      hΔ i (mem_thresholdLevels.mp hi).1))
  have hμ : 0 < lam + H⁻¹ := add_pos (zero_lt_one.trans_le hlam) (inv_pos.mpr hH)
  refine ⟨?_, (le_mul_inv_iff₀ hμ).2 ?_⟩
  · calc
      Real.exp F₀ * H ^ 20 * lam ^ 3 = Real.exp F₀ * (H ^ 20 * lam ^ 3) := mul_assoc ..
      _ ≤ W := mul_le_mul he (scaled_cube_le_d4 hH hH₁ hlam)
        (mul_nonneg (pow_nonneg hH.le _) (pow_nonneg (zero_le_one.trans hlam) _))
        ((Real.exp_pos _).le.trans he)
  · calc
      Real.exp F₀ * H ^ 20 * lam ^ 3 * (lam + H⁻¹) =
          Real.exp F₀ * (H ^ 20 * lam ^ 3 * (lam + H⁻¹)) := by ring
      _ ≤ thresholdWeightOut levels K Δ F₀ C H lam * (2 * d4 H lam) :=
        mul_le_mul he (scaled_cube_mul_add_inv_le_two_d4 hH hH₁ hlam)
          (mul_nonneg (mul_nonneg (pow_nonneg hH.le _)
            (pow_nonneg (zero_le_one.trans hlam) _)) hμ.le) ((Real.exp_pos _).le.trans he)
      _ = 2 * W := by unfold W thresholdD4 d4; ring

private theorem fourierSobolevConstant_nonneg : 0 ≤ fourierSobolevConstant := by
  let B := Metric.ball (0 : Space) 1
  have hB : (volume : Measure Space) B ≠ ∞ := measure_ball_ne_top
  let F := indicatorConstLp (μ := (volume : Measure Space)) 2
    (show MeasurableSet B from Metric.isOpen_ball.measurableSet) hB (1 : ℂ)
  have hF : 0 < ‖F‖ := by
    dsimp only [F]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact Real.rpow_pos_of_pos
      (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space) zero_lt_one).ne' hB) _
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (norm_fourierUnweight_le F)) hF

private theorem fourier_weight_le_and_integrable {φ : Space → ℂ}
    (h : MemLp (fun x => fourierSobolevWeight x • φ x) 2 volume) :
    Integrable φ ∧ lpNorm φ 1 volume ≤
      fourierSobolevConstant * lpNorm (fun x => fourierSobolevWeight x • φ x) 2 volume := by
  obtain ⟨hi, hb⟩ := integrable_fourier_of_ae_weighted h.coeFn_toLp
  refine ⟨hi, ?_⟩
  rw [lpNorm_one_eq_integral_norm hi.aestronglyMeasurable]
  rw [Lp.norm_toLp, toReal_eLpNorm] at hb
  exact hb

private theorem fieldControl_joint_memLp_and_norm
    {m : Measure ℝ} [SFinite m] {U : ℝ → Space → ℂ}
    (hU : Measurable (Function.uncurry U))
    (hs : ∀ᵐ a ∂m, MemLp (U a) 2 volume)
    (h : MemLp (fun a => lpNorm (U a) 2 volume) 2 m) :
    MemLp (Function.uncurry U) 2 (m.prod volume) ∧
      lpNorm (Function.uncurry U) 2 (m.prod volume) =
        lpNorm (fun a => lpNorm (U a) 2 volume) 2 m := by
  have norm_two {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
      {μ : Measure X} {u : X → E} (hu : AEStronglyMeasurable u μ) :
      lpNorm u 2 μ = Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu, Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  let D := fun z : ℝ × Space => ‖U z.1 z.2‖ ^ 2
  have hD : Measurable D := hU.norm.pow_const 2
  have heq : (fun a => ∫ x, ‖D (a, x)‖) =ᵐ[m] fun a => lpNorm (U a) 2 volume ^ 2 := by
    filter_upwards [hs] with a ha
    rw [norm_two ha.aestronglyMeasurable, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp only [D, Real.norm_of_nonneg (sq_nonneg _)]
  have hi : Integrable D (m.prod volume) :=
    (integrable_prod_iff hD.aestronglyMeasurable).2
      ⟨hs.mono (fun _ ha => (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha),
        h.integrable_sq.congr heq.symm⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).2 hi, ?_⟩
  rw [norm_two hU.aestronglyMeasurable, norm_two h.aestronglyMeasurable]
  apply congrArg Real.sqrt
  change (∫ z, D z ∂m.prod volume) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [heq] with a ha
  simpa only [D, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg lpNorm_nonneg] using ha

/-- The actual inverse slice weights control the scaled field and the
product-rule expression for its derivative. The Fourier L¹ slice bounds
give the time L² premise for the nonproduct estimate. -/
theorem fieldControl_memLp_and_lpNorm_le
    {h δ C t : ℝ} {K : ℕ → ℝ} {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}
    {q q' : ℝ → Space → ℂ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hq : Measurable (Function.uncurry q)) (hq' : Measurable (Function.uncurry q')) :
    let m := volume.restrict (Ioi t)
    let H := fun a : ℝ => h * Real.exp (-δ * a)
    let A := fun a : ℝ => Real.exp (100 * δ * a) * H a ^ 20
    let V := fun a (x : Space) =>
      thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a) C (H a)
        (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x)
    let w := fun a x => V a x • q a x
    let w' := fun a x => (V a x * (japaneseBracket x + (H a)⁻¹)⁻¹) • q' a x
    let g := fun a => lpNorm (w a) 2 volume
    let g' := fun a => lpNorm (w' a) 2 volume
    let u := fun a x => (A a * fourierSobolevWeight x) • q a x
    let v := fun a x => (A a * fourierSobolevWeight x) • (q' a x + (80 * δ) • q a x)
    let f := fun a => A a * lpNorm (q a) 1 volume
    let f' := fun a => A a * lpNorm (fun x => q' a x + (80 * δ) • q a x) 1 volume
    (∀ᵐ a ∂m, ∀ i ∈ levels a, 0 ≤ Δ i a) →
    (∀ᵐ a ∂m, MemLp (w a) 2 volume ∧ MemLp (w' a) 2 volume) →
    MemLp g 2 m → MemLp g' 2 m →
    (∀ᵐ a ∂m, Integrable (q a) ∧ MemLp (w a) 2 volume ∧
      MemLp (u a) 2 volume ∧ MemLp (v a) 2 volume) ∧
    MemLp (fun a => lpNorm (u a) 2 volume) 2 m ∧
    lpNorm (fun a => lpNorm (u a) 2 volume) 2 m ≤ lpNorm g 2 m ∧
    MemLp (fun a => lpNorm (v a) 2 volume) 2 m ∧
    lpNorm (fun a => lpNorm (v a) 2 volume) 2 m ≤
      2 * lpNorm g' 2 m + (80 * δ) * lpNorm g 2 m ∧
    MemLp f 2 m ∧ lpNorm f 2 m ≤ fourierSobolevConstant * lpNorm g 2 m ∧
    MemLp f' 2 m ∧ lpNorm f' 2 m ≤
      fourierSobolevConstant * (2 * lpNorm g' 2 m + (80 * δ) * lpNorm g 2 m) ∧
    MemLp (Function.uncurry u) 2 (m.prod volume) ∧
    lpNorm (Function.uncurry u) 2 (m.prod volume) ≤ lpNorm g 2 m ∧
    MemLp (Function.uncurry v) 2 (m.prod volume) ∧
    lpNorm (Function.uncurry v) 2 (m.prod volume) ≤
      2 * lpNorm g' 2 m + (80 * δ) * lpNorm g 2 m := by
  intro m H A V w w' g g' u v f f' hΔ hw hg hg'
  have hA : Continuous A := by dsimp only [A]; fun_prop
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hApos (a : ℝ) : 0 ≤ A a :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (hHpos a).le _)
  have hH₁ (a : ℝ) (ha : 0 ≤ a) : H a ≤ 1 := by
    have he : Real.exp (-δ * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ ha))
    exact (mul_le_of_le_one_right hh.le he).trans hh₁
  have hδ₈₀ : 0 ≤ 80 * δ := mul_nonneg (by norm_num) hδ
  have hlam : Measurable (fun z : ℝ × Space => fourierSobolevWeight z.2) := by
    unfold fourierSobolevWeight
    exact (by fun_prop : Continuous (fun x : Space => (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3)).measurable.comp
      measurable_snd
  have hAu : Measurable (fun z : ℝ × Space => A z.1 * fourierSobolevWeight z.2) :=
    (hA.measurable.comp measurable_fst).mul hlam
  have hqu : Measurable (Function.uncurry (fun a x => q' a x + (80 * δ) • q a x)) :=
    hq'.add ((measurable_const (a := (80 * δ : ℝ))).smul hq)
  have hum : Measurable (Function.uncurry u) := hAu.smul hq
  have hvm : Measurable (Function.uncurry v) := hAu.smul hqu
  have hae : ∀ᵐ a ∂m, a ∈ Ioi t := ae_restrict_mem measurableSet_Ioi
  have hslices : ∀ᵐ a ∂m, Integrable (q a) ∧ MemLp (w a) 2 volume ∧
      MemLp (u a) 2 volume ∧ MemLp (v a) 2 volume ∧
      lpNorm (u a) 2 volume ≤ g a ∧
      lpNorm (v a) 2 volume ≤ 2 * g' a + (80 * δ) * g a ∧
      f a ≤ fourierSobolevConstant * g a ∧
      f' a ≤ fourierSobolevConstant * (2 * g' a + (80 * δ) * g a) := by
    filter_upwards [hae, hΔ, hw] with a ha hΔa hwa
    have hweight (x : Space) :
        A a * fourierSobolevWeight x ≤ V a x ∧
        A a * fourierSobolevWeight x ≤ (2 * V a x) * (japaneseBracket x + (H a)⁻¹)⁻¹ := by
      simpa only [A, V, fourierSobolevWeight, japaneseBracket] using
        (fieldControl_weight_le (K := K) (C := C) (F₀ := 100 * δ * a) (hHpos a)
          (hH₁ a (ht.trans ha.le)) (one_le_japaneseBracket x) hΔa)
    have hscale (x : Space) : 0 ≤ A a * fourierSobolevWeight x :=
      mul_nonneg (hApos a) (fourierSobolevWeight_pos x).le
    have huSlice : MemLp (u a) 2 volume ∧ lpNorm (u a) 2 volume ≤ g a := by
      apply memLp_and_lpNorm_le_of_norm_le (hum.comp measurable_prodMk_left).aestronglyMeasurable
        hwa.1
      exact Eventually.of_forall fun x => by
        change ‖(A a * fourierSobolevWeight x) • q a x‖ ≤ ‖V a x • q a x‖
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hscale x),
          Real.norm_of_nonneg ((hscale x).trans (hweight x).1)]
        exact mul_le_mul_of_nonneg_right (hweight x).1 (norm_nonneg _)
    let r := fun x => (A a * fourierSobolevWeight x) • q' a x
    have hr : MemLp r 2 volume ∧ lpNorm r 2 volume ≤ 2 * g' a := by
      have hrm : Measurable r := (hAu.smul hq').comp measurable_prodMk_left
      have htwo := memLp_and_lpNorm_le_of_norm_le hrm.aestronglyMeasurable
        (hwa.2.const_smul (2 : ℝ)) (Eventually.of_forall fun x => by
          have hle := (hweight x).2
          rw [mul_assoc (2 : ℝ)] at hle
          change ‖(A a * fourierSobolevWeight x) • q' a x‖ ≤
            ‖(2 : ℝ) • (V a x * (japaneseBracket x + (H a)⁻¹)⁻¹) • q' a x‖
          rw [← mul_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hscale x),
            Real.norm_of_nonneg ((hscale x).trans hle)]
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      simpa only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), g']
        using htwo
    have hvEq : v a = r + (80 * δ) • u a := by
      funext x
      change (A a * fourierSobolevWeight x) • (q' a x + (80 * δ) • q a x) =
        r x + (80 * δ) • u a x
      rw [smul_add, smul_comm (A a * fourierSobolevWeight x) (80 * δ)]
    have hv : MemLp (v a) 2 volume ∧ lpNorm (v a) 2 volume ≤ 2 * g' a + (80 * δ) * g a := by
      rw [hvEq]
      refine ⟨hr.1.add (huSlice.1.const_smul _), (lpNorm_add_le hr.1 (by norm_num)).trans ?_⟩
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hδ₈₀]
      exact add_le_add hr.2 (mul_le_mul_of_nonneg_left huSlice.2 hδ₈₀)
    have hQ : Integrable (q a) := by
      have hne : A a ≠ 0 := (mul_pos (Real.exp_pos _) (pow_pos (hHpos a) _)).ne'
      refine (integrable_smul_iff hne (q a)).1 ?_
      exact (fourier_weight_le_and_integrable (φ := fun x => A a • q a x)
        (by simpa only [smul_smul, mul_comm (fourierSobolevWeight _), u] using huSlice.1)).1
    have hfbound : f a ≤ fourierSobolevConstant * g a := by
      have hfspace := (fourier_weight_le_and_integrable (φ := fun x => A a • q a x)
        (by simpa only [smul_smul, mul_comm (fourierSobolevWeight _), u] using huSlice.1)).2
      change lpNorm (A a • q a) 1 volume ≤ fourierSobolevConstant * _ at hfspace
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (hApos a)] at hfspace
      rw [show (fun x => fourierSobolevWeight x • A a • q a x) = u a by
        funext x; rw [smul_smul, mul_comm]] at hfspace
      exact hfspace.trans (mul_le_mul_of_nonneg_left huSlice.2 fourierSobolevConstant_nonneg)
    have hf'bound : f' a ≤ fourierSobolevConstant * (2 * g' a + (80 * δ) * g a) := by
      have hfspace := (fourier_weight_le_and_integrable
        (φ := fun x => A a • (q' a x + (80 * δ) • q a x))
        (by simpa only [smul_smul, mul_comm (fourierSobolevWeight _), v] using hv.1)).2
      change lpNorm (A a • (fun x => q' a x + (80 * δ) • q a x)) 1 volume ≤
        fourierSobolevConstant * _ at hfspace
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (hApos a)] at hfspace
      rw [show (fun x => fourierSobolevWeight x • A a • (q' a x + (80 * δ) • q a x)) = v a by
        funext x; rw [smul_smul, mul_comm]] at hfspace
      exact hfspace.trans (mul_le_mul_of_nonneg_left hv.2 fourierSobolevConstant_nonneg)
    exact ⟨hQ, hwa.1, huSlice.1, hv.1, huSlice.2, hv.2, hfbound, hf'bound⟩
  have hbound (b c : ℝ → ℝ) (hb : Measurable b) (hc : MemLp c 2 m)
      (hn : ∀ a, 0 ≤ b a) (hle : ∀ᵐ a ∂m, b a ≤ c a) :
      MemLp b 2 m ∧ lpNorm b 2 m ≤ lpNorm c 2 m :=
    memLp_and_lpNorm_le_of_norm_le hb.aestronglyMeasurable hc
      (hle.mono fun a ha => by rw [Real.norm_of_nonneg (hn a)]; exact ha.trans (le_abs_self _))
  have hsum : MemLp (fun a => 2 * g' a + (80 * δ) * g a) 2 m :=
    (hg'.const_smul (2 : ℝ)).add (hg.const_smul (80 * δ))
  have hsumnorm : lpNorm (fun a => 2 * g' a + (80 * δ) * g a) 2 m ≤
      2 * lpNorm g' 2 m + (80 * δ) * lpNorm g 2 m := by
    change lpNorm ((2 : ℝ) • g' + (80 * δ) • g) 2 m ≤ _
    simpa only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hδ₈₀,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
      (lpNorm_add_le (hg'.const_smul (2 : ℝ)) (g := (80 * δ) • g) (by norm_num))
  obtain ⟨huMem, huNorm⟩ := hbound _ _ (measurable_lpNorm_slice hum 2) hg
    (fun _ => lpNorm_nonneg) (hslices.mono fun _ ha => ha.2.2.2.2.1)
  obtain ⟨hvMem, hvNorm⟩ := hbound _ _ (measurable_lpNorm_slice hvm 2) hsum
    (fun _ => lpNorm_nonneg) (hslices.mono fun _ ha => ha.2.2.2.2.2.1)
  have hC₃ := fourierSobolevConstant_nonneg
  obtain ⟨hfMem, hfNorm⟩ := hbound f (fourierSobolevConstant • g) (hA.measurable.mul (measurable_lpNorm_slice hq 1))
    (hg.const_smul fourierSobolevConstant) (fun a => mul_nonneg (hApos a) lpNorm_nonneg)
    (hslices.mono fun _ ha => ha.2.2.2.2.2.2.1)
  obtain ⟨hf'Mem, hf'Norm⟩ := hbound f' (fourierSobolevConstant • (fun a => 2 * g' a + (80 * δ) * g a))
    (hA.measurable.mul (measurable_lpNorm_slice hqu 1))
    (hsum.const_smul fourierSobolevConstant) (fun a => mul_nonneg (hApos a) lpNorm_nonneg)
    (hslices.mono fun _ ha => ha.2.2.2.2.2.2.2)
  obtain ⟨huJoint, huEq⟩ := fieldControl_joint_memLp_and_norm hum
    (hslices.mono fun _ ha => ha.2.2.1) huMem
  obtain ⟨hvJoint, hvEq⟩ := fieldControl_joint_memLp_and_norm hvm
    (hslices.mono fun _ ha => ha.2.2.2.1) hvMem
  refine ⟨hslices.mono (fun _ ha => ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩),
    huMem, huNorm, hvMem, hvNorm.trans hsumnorm, hfMem, ?_, hf'Mem, ?_,
    huJoint, huEq.trans_le huNorm, hvJoint, hvEq.trans_le (hvNorm.trans hsumnorm)⟩
  · simpa only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC₃] using hfNorm
  · refine hf'Norm.trans ?_
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC₃]
    exact mul_le_mul_of_nonneg_left hsumnorm hC₃


private theorem intervalIntegral_eq_sub_of_ae_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : ℝ → E} {s t : ℝ}
    (hF : AbsolutelyContinuousOnInterval F s t)
    (hG : IntervalIntegrable G volume s t)
    (hderiv : ∀ᵐ a, a ∈ uIcc s t → HasDerivAt F (G a) a) :
    F t - F s = ∫ a in s..t, G a := by
  let d := F t - F s - ∫ a in s..t, G a
  obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ d
  have hcomp := L.lipschitzWith.comp_absolutelyContinuousOnInterval hF
  have hscalar : (∫ a in s..t, L (G a)) = L (F t) - L (F s) := by
    change _ = (L ∘ F) t - (L ∘ F) s
    rw [← hcomp.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderiv] with a ha hmem
    exact (L.hasFDerivAt.comp_hasDerivAt a (ha (uIoc_subset_uIcc hmem))).deriv.symm
  have hz : L d = 0 := by
    dsimp only [d]
    rw [map_sub, map_sub, ← L.intervalIntegral_comp_comm hG, hscalar, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (hL.symm.trans hz))

/-- Differentiating the time scaling gives the coefficient 80δ. -/
theorem hasDerivAt_fieldControl_scale (h δ a : ℝ) :
    HasDerivAt (fun b : ℝ => Real.exp (100 * δ * b) * (h * Real.exp (-δ * b)) ^ 20)
      ((80 * δ) * (Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ 20)) a := by
  have hscale (b : ℝ) : Real.exp (100 * δ * b) * (h * Real.exp (-δ * b)) ^ 20 =
      h ^ 20 * Real.exp ((80 * δ) * b) := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
    congr 2
    norm_num
    ring
  simp_rw [hscale]
  have hlin : HasDerivAt (fun b : ℝ => (80 * δ) * b) (80 * δ) a := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id a).const_mul (80 * δ)
  convert hlin.exp.const_mul (h ^ 20) using 1
  ring

/-- The essential supremum in the field estimate of Section 9.4. The spatial L² representatives of
the unscaled order-three Fourier field and its weak time derivative satisfy local absolute
continuity and the almost-everywhere derivative identity. -/
theorem fieldControl_ae_fourierL1_le
    {h δ C t : ℝ} {K : ℕ → ℝ} {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}
    {q q' : ℝ → Space → ℂ} {Q Q' : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hq : Measurable (Function.uncurry q)) (hq' : Measurable (Function.uncurry q'))
    (hAC : ∀ s r, t ≤ s → s ≤ r → AbsolutelyContinuousOnInterval Q s r)
    (hderiv : ∀ᵐ a ∂volume.restrict (Ioi t), HasDerivAt Q (Q' a) a)
    (hQ : AEStronglyMeasurable Q (volume.restrict (Ioi t)))
    (hQ' : AEStronglyMeasurable Q' (volume.restrict (Ioi t)))
    (hrep : ∀ᵐ a ∂volume.restrict (Ioi t),
      Q a =ᵐ[volume] fun x => fourierSobolevWeight x • q a x)
    (hrep' : ∀ᵐ a ∂volume.restrict (Ioi t),
      Q' a =ᵐ[volume] fun x => fourierSobolevWeight x • q' a x) :
    let m := volume.restrict (Ioi t)
    let H := fun a : ℝ => h * Real.exp (-δ * a)
    let A := fun a : ℝ => Real.exp (100 * δ * a) * H a ^ 20
    let V := fun a (x : Space) =>
      thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a) C (H a)
        (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x)
    let w := fun a x => V a x • q a x
    let w' := fun a x => (V a x * (japaneseBracket x + (H a)⁻¹)⁻¹) • q' a x
    let g := fun a => lpNorm (w a) 2 volume
    let g' := fun a => lpNorm (w' a) 2 volume
    let f := fun a => A a * lpNorm (q a) 1 volume
    (∀ᵐ a ∂m, ∀ i ∈ levels a, 0 ≤ Δ i a) →
    (∀ᵐ a ∂m, MemLp (w a) 2 volume ∧ MemLp (w' a) 2 volume) →
    MemLp g 2 m → MemLp g' 2 m →
    (∀ᵐ a ∂m, Integrable (q a) ∧ MemLp (w a) 2 volume) ∧
    MemLp f 2 m ∧ lpNorm f 2 m ≤ fourierSobolevConstant * lpNorm g 2 m ∧
    MemLp f ∞ m ∧
    lpNorm f ∞ m ≤ fourierSobolevConstant *
      ((1 + 80 * δ) * lpNorm g 2 m + 2 * lpNorm g' 2 m) ∧
    (∀ᵐ a ∂m, f a ≤ fourierSobolevConstant *
      ((1 + 80 * δ) * lpNorm g 2 m + 2 * lpNorm g' 2 m)) := by
  intro m H A V w w' g g' f hΔ hw hg hg'
  obtain ⟨hslice, huMem, huBound, hvMem, hvBound, hfMem, hfBound, _, _⟩ :=
    fieldControl_memLp_and_lpNorm_le hh hh₁ hδ ht hq hq' hΔ hw hg hg'
  let F := fun a => A a • Q a
  let G := fun a => A a • (Q' a + (80 * δ) • Q a)
  have hA : ContDiff ℝ 1 A := by dsimp only [A, H]; fun_prop
  have hFm : AEStronglyMeasurable F m := hA.continuous.measurable.aestronglyMeasurable.smul hQ
  have hGm : AEStronglyMeasurable G m :=
    hA.continuous.measurable.aestronglyMeasurable.smul (hQ'.add (show AEStronglyMeasurable (fun a => (80 * δ) • Q a) m from
      hQ.const_smul (80 * δ)))
  let u := fun a x => (A a * fourierSobolevWeight x) • q a x
  let v := fun a x => (A a * fourierSobolevWeight x) • (q' a x + (80 * δ) • q a x)
  have hFrep : ∀ᵐ a ∂m, F a =ᵐ[volume] u a := by
    filter_upwards [hrep] with a ha
    filter_upwards [Lp.coeFn_smul (A a) (Q a), ha] with x hx hqx
    simpa only [Pi.smul_apply, hqx, smul_smul] using hx
  have hGrep : ∀ᵐ a ∂m, G a =ᵐ[volume] v a := by
    filter_upwards [hrep, hrep'] with a ha ha'
    filter_upwards [Lp.coeFn_smul (A a) (Q' a + (80 * δ) • Q a),
      Lp.coeFn_add (Q' a) ((80 * δ) • Q a), Lp.coeFn_smul (80 * δ) (Q a), ha, ha']
      with x hx hadd hsmul hqx hq'x
    change (A a • (Q' a + (80 * δ) • Q a)) x = v a x
    rw [hx, Pi.smul_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hqx, hq'x,
      smul_comm (80 * δ) (fourierSobolevWeight x), ← smul_add, smul_smul]
  have hnorm {P : ℝ → Lp ℂ 2 (volume : Measure Space)} {p : ℝ → Space → ℂ}
      (hp : ∀ᵐ a ∂m, P a =ᵐ[volume] p a) :
      (fun a => ‖P a‖) =ᵐ[m] fun a => lpNorm (p a) 2 volume := by
    filter_upwards [hp] with a ha
    rw [Lp.norm_def, eLpNorm_congr_ae ha, toReal_eLpNorm]
  have hFn := hnorm hFrep
  have hGn := hnorm hGrep
  have hF : MemLp F 2 m := (memLp_norm_iff hFm).1 (huMem.ae_eq hFn.symm)
  have hG : MemLp G 2 m := (memLp_norm_iff hGm).1 (hvMem.ae_eq hGn.symm)
  have hm : m = volume.restrict (Ici t) := restrict_Ioi_eq_restrict_Ici
  have hprimitive : ∀ s r, t ≤ s → s ≤ r → F r - F s = ∫ a in s..r, G a := by
    intro s r hs hsr
    have hsub : Ioc s r ⊆ Ioi t := fun _ ha => hs.trans_lt ha.1
    have hGI : IntervalIntegrable G volume s r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsr).2
        ((hG.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num))
    have hae := (ae_restrict_iff' measurableSet_Ioi).1 hderiv
    have hne : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ t := Measure.ae_ne volume t
    apply intervalIntegral_eq_sub_of_ae_hasDerivAt (hA.contDiffOn.absolutelyContinuousOnInterval.smul
      (hAC s r hs hsr)) hGI
    simp only [uIcc_of_le hsr]
    filter_upwards [hae, hne] with a ha hne hmem
    have hda := ha (lt_of_le_of_ne (hs.trans hmem.1) hne.symm)
    convert (hasDerivAt_fieldControl_scale h δ a).smul hda using 1
    change A a • (Q' a + (80 * δ) • Q a) = A a • Q' a + ((80 * δ) * A a) • Q a
    rw [smul_add, smul_smul, mul_comm (A a)]
  have htime (P : ℝ → Lp ℂ 2 (volume : Measure Space)) (hP : MemLp P 2 m) :
      Real.sqrt (∫ a in Ici t, ‖P a‖ ^ 2) = lpNorm P 2 m := by
    rw [← hm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hP.aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  have hFnorm : lpNorm F 2 m ≤ lpNorm g 2 m := by
    rw [← lpNorm_norm hFm, ← toReal_eLpNorm, eLpNorm_congr_ae hFn, toReal_eLpNorm]
    exact huBound
  have hGnorm : lpNorm G 2 m ≤ 2 * lpNorm g' 2 m + (80 * δ) * lpNorm g 2 m := by
    rw [← lpNorm_norm hGm, ← toReal_eLpNorm, eLpNorm_congr_ae hGn, toReal_eLpNorm]
    exact hvBound
  have hSup : ∀ᵐ a ∂m, f a ≤ fourierSobolevConstant *
      ((1 + 80 * δ) * lpNorm g 2 m + 2 * lpNorm g' 2 m) := by
    have hae : ∀ᵐ a ∂m, a ∈ Ioi t := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hae, hFrep] with a ha hpa
    have hweighted : F a =ᵐ[volume] fun x => fourierSobolevWeight x • (A a • q a x) := by
      simpa only [smul_smul, mul_comm (fourierSobolevWeight _), u] using hpa
    obtain ⟨hI, hb⟩ := integrable_fourier_of_ae_weighted hweighted
    have hAnon : 0 ≤ A a := mul_nonneg (Real.exp_pos _).le (by positivity)
    rw [← lpNorm_one_eq_integral_norm hI.aestronglyMeasurable] at hb
    change lpNorm (A a • q a) 1 volume ≤ _ at hb
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hAnon] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ fourierSobolevConstant_nonneg)
    have hSb := norm_le_timeSobolev_of_intervalIntegral (hm ▸ hF) (hm ▸ hG) hprimitive
      (show t ≤ a from ha.le)
    rw [htime F hF, htime G hG] at hSb
    exact hSb.trans ((add_le_add hFnorm hGnorm).trans_eq (by ring))
  have hfnonneg (a : ℝ) : 0 ≤ f a :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) lpNorm_nonneg
  have hfTop : MemLp f ∞ m := by
    apply memLp_top_of_bound (show AEStronglyMeasurable f m from hfMem.aestronglyMeasurable)
      (fourierSobolevConstant * ((1 + 80 * δ) * lpNorm g 2 m + 2 * lpNorm g' 2 m))
    exact hSup.mono fun a ha => (Real.norm_of_nonneg (hfnonneg a)).trans_le ha
  refine ⟨hslice.mono (fun _ ha => ⟨ha.1, ha.2.1⟩), hfMem, hfBound, hfTop, ?_, hSup⟩
  rw [← toReal_eLpNorm, eLpNorm_exponent_top hfTop.aestronglyMeasurable]
  have hC : 0 ≤ fourierSobolevConstant *
      ((1 + 80 * δ) * lpNorm g 2 m + 2 * lpNorm g' 2 m) :=
    mul_nonneg fourierSobolevConstant_nonneg
      (add_nonneg (mul_nonneg (by positivity) lpNorm_nonneg) (mul_nonneg (by norm_num) lpNorm_nonneg))
  rw [← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (hSup.mono fun a ha =>
      (Real.norm_of_nonneg (hfnonneg a)).trans_le ha))

end NLW
