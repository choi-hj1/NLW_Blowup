module

public import NLW.Scalar.TrialKernel
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-! # Periodic trial coefficients and mixed derivative bounds

Translation smoothing preserves every additive period of the input. Mixed estimates
split the derivatives between the input and the dilated kernel.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every additive period of a function is a period of its full derivative tensor. -/
theorem periodic_iteratedFDeriv {f : E → F} {a : E} (ha : Periodic f a) (n : ℕ) :
    Periodic (iteratedFDeriv ℝ n f) a := by
  intro x
  rw [← iteratedFDeriv_comp_add_right]
  exact congrArg (fun g => iteratedFDeriv ℝ n g x) ha.funext

section Translation

variable [MeasurableSpace E] {μ : Measure E}

/-- Translation smoothing of a global lift preserves each additive period, for
any kernel and radius. -/
theorem periodic_trialSmooth {f : E → F} {a : E} (ha : Periodic f a)
    (K : E → ℝ) (r : ℝ) :
    Periodic (trialSmooth μ K r f) a := by
  intro x
  unfold trialSmooth
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change K y • f (x + a - r • y) = K y • f (x - r • y)
    rw [add_sub_right_comm, ha]

/-- All spatial derivative tensors of smoothing by an Euler iterate preserve the
additive periods of the input. -/
theorem periodic_iteratedFDeriv_trialSmooth_kernelEuler {f : E → F} {a : E}
    (ha : Periodic f a) (K : E → ℝ) (r : ℝ) (j n : ℕ) :
    Periodic (iteratedFDeriv ℝ n
      (trialSmooth μ (kernelEulerDerivative^[j] K) r f)) a :=
  periodic_iteratedFDeriv (periodic_trialSmooth ha _ _) n

end Translation

section Haar

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem trialSmooth_eq_dilated_convolution {r : ℝ} (hr : 0 < r)
    (K : E → ℝ) (f : E → F) :
    trialSmooth μ K r f = f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip, μ] kernelDilation K r := by
  funext x
  let e := (Homeomorph.subLeft x).toMeasurableEquiv
  have he : MeasurePreserving e μ μ := μ.measurePreserving_sub_left x
  let g (z : E) := K z • f (x - r • z)
  symm
  calc
    _ = ∫ y, r⁻¹ ^ Module.finrank ℝ E • g (r⁻¹ • e y) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change (r⁻¹ ^ Module.finrank ℝ E * K (r⁻¹ • (x - y))) • f y =
          r⁻¹ ^ Module.finrank ℝ E • (K (r⁻¹ • (x - y)) • f (x - r • (r⁻¹ • (x - y))))
        rw [smul_smul r, mul_inv_cancel₀ hr.ne', one_smul, sub_sub_cancel, smul_smul]
    _ = trialSmooth μ K r f x := by
      rw [integral_smul,
        he.integral_comp' (fun z => g (r⁻¹ • z)),
        Measure.integral_comp_inv_smul_of_nonneg μ g hr.le,
        smul_smul, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_smul]
      rfl

private theorem iteratedFDeriv_trial_convolution {K : E → ℝ} {f : E → F}
    (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K)
    (hf : LocallyIntegrable f μ) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun x => ∫ y, K (x - y) • f y ∂μ) x =
      ∫ y, (iteratedFDeriv ℝ n K (x - y)).smulRight (f y) ∂μ := by
  induction n generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let e := (continuousMultilinearCurryFin0 ℝ E F).symm
    change e (∫ y, K (x - y) • f y ∂μ) = _
    have he := e.toContinuousLinearEquiv.integral_comp_comm (μ := μ)
      (fun y : E => K (x - y) • f y)
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at he
    rw [← he]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      ext m
      simp only [e, continuousMultilinearCurryFin0_symm_apply,
        iteratedFDeriv_zero_apply, ContinuousMultilinearMap.smulRight_apply,
        ContinuousMultilinearMap.uncurry0_apply]
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext ih]
    let L := (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => E) F).flip
    have hn : ContDiff ℝ 1 (iteratedFDeriv ℝ n K) := hK.iteratedFDeriv_right (by simp)
    have hd := ((hcK.iteratedFDeriv (𝕜 := ℝ) n).hasFDerivAt_convolution_right L hf hn x).fderiv
    change fderiv ℝ (fun z => ∫ y, (iteratedFDeriv ℝ n K (z - y)).smulRight (f y) ∂μ) x =
      ∫ y, L.precompR E (f y) (fderiv ℝ (iteratedFDeriv ℝ n K) (x - y)) ∂μ at hd
    rw [hd]
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
    change e.symm _ = _
    apply e.injective
    have he := ContinuousLinearEquiv.integral_comp_comm (μ := μ) (𝕜 := ℝ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
      e.toContinuousLinearEquiv
      (fun y : E => (iteratedFDeriv ℝ (n + 1) K (x - y)).smulRight (f y))
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at he
    rw [e.apply_symm_apply, ← he]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      rw [fderiv_iteratedFDeriv]
      ext v m
      rfl

/-- At positive radius, a smooth compactly supported kernel smooths continuous
Banach-valued inputs on any finite-dimensional real normed space. -/
theorem contDiff_trialSmooth_of_pos {r : ℝ} (hr : 0 < r)
    {K : E → ℝ} {f : E → F} (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K)
    (hf : Continuous f) : ContDiff ℝ ∞ (trialSmooth μ K r f) := by
  rw [trialSmooth_eq_dilated_convolution hr]
  exact (hasCompactSupport_kernelDilation hcK hr.ne').contDiff_convolution_right _
    (hf.locallyIntegrable (μ := μ)) (contDiff_kernelDilation hK r)

/-- The all-order bound for Banach-valued translation smoothing. Its constant
uses the integral norm of the undilated kernel derivative. -/
theorem norm_iteratedFDeriv_trialSmooth_le_of_bound {r : ℝ} (hr : 0 < r)
    {K : E → ℝ} {f : E → F} (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K)
    (hf : Continuous f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (trialSmooth μ K r f) x‖ ≤
      r⁻¹ ^ n * (∫ z, ‖iteratedFDeriv ℝ n K z‖ ∂μ) * B := by
  let g (z : E) := ‖iteratedFDeriv ℝ n K z‖
  have hg : Integrable g μ :=
    ((hK.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
      (hcK.iteratedFDeriv (𝕜 := ℝ) n)).norm
  let e := (Homeomorph.subLeft x).toMeasurableEquiv
  have he : MeasurePreserving e μ μ := μ.measurePreserving_sub_left x
  have hg' : Integrable (fun y => g (r⁻¹ • (x - y))) μ :=
    he.integrable_comp_of_integrable (hg.comp_smul (inv_ne_zero hr.ne'))
  have hscale : (∫ y, g (r⁻¹ • (x - y)) ∂μ) = r ^ Module.finrank ℝ E * ∫ z, g z ∂μ := by
    change (∫ y, g (r⁻¹ • e y) ∂μ) = _
    rw [he.integral_comp' (fun z => g (r⁻¹ • z)),
      Measure.integral_comp_inv_smul_of_nonneg μ g hr.le, smul_eq_mul]
  have hdim : 0 < r ^ Module.finrank ℝ E := pow_pos hr _
  have hn : 0 ≤ r⁻¹ ^ n := pow_nonneg (inv_nonneg.mpr hr.le) _
  have hKn : ContDiff ℝ n K := hK.of_le (by simp)
  have hcomp : ContDiff ℝ n (fun z => K (r⁻¹ • z)) :=
    hKn.comp (contDiff_id.const_smul _)
  have hdilation (z : E) :
      iteratedFDeriv ℝ n (kernelDilation K r) z =
        (r ^ Module.finrank ℝ E)⁻¹ • (r⁻¹ ^ n • iteratedFDeriv ℝ n K (r⁻¹ • z)) := by
    change iteratedFDeriv ℝ n (fun z => (r⁻¹ ^ Module.finrank ℝ E) • K (r⁻¹ • z)) z = _
    rw [iteratedFDeriv_const_smul_apply' hcomp.contDiffAt,
      iteratedFDeriv_comp_const_smul _ hKn, inv_pow r (Module.finrank ℝ E)]
  rw [trialSmooth_eq_dilated_convolution hr]
  change ‖iteratedFDeriv ℝ n (fun x => ∫ y, kernelDilation K r (x - y) • f y ∂μ) x‖ ≤ _
  rw [iteratedFDeriv_trial_convolution (contDiff_kernelDilation hK r)
    (hasCompactSupport_kernelDilation hcK hr.ne') (hf.locallyIntegrable (μ := μ))]
  calc
    _ ≤ ∫ y, B * ((r ^ Module.finrank ℝ E)⁻¹ * (r⁻¹ ^ n * g (r⁻¹ • (x - y)))) ∂μ := by
      apply norm_integral_le_of_norm_le (((hg'.const_mul _).const_mul _).const_mul _)
      filter_upwards [] with y
      rw [ContinuousMultilinearMap.norm_smulRight, hdilation, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hdim.le), Real.norm_of_nonneg hn, mul_comm _ ‖f y‖]
      exact mul_le_mul_of_nonneg_right (hB y)
        (mul_nonneg (inv_nonneg.mpr hdim.le) (mul_nonneg hn (norm_nonneg _)))
    _ = r⁻¹ ^ n * (∫ z, g z ∂μ) * B := by
      simp only [integral_const_mul, hscale]
      calc
        _ = r⁻¹ ^ n * (((r ^ Module.finrank ℝ E)⁻¹ * r ^ Module.finrank ℝ E) *
              ∫ z, g z ∂μ) * B := by ring
        _ = _ := by rw [inv_mul_cancel₀ hdim.ne', one_mul]

/-- In a derivative of order `n + k` at radius `√H`, move `k` derivatives
to the input and `n` to the kernel. Only the latter cost inverse powers of the radius. -/
theorem norm_iteratedFDeriv_trialSmooth_sqrt_add_le {H : ℝ} (hH : 0 < H)
    {K : E → ℝ} {f : E → F} (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K)
    (n k : ℕ) (hf : ContDiff ℝ k f) {B : ℝ}
    (hB : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ B) (x : E) :
    ‖iteratedFDeriv ℝ (n + k) (trialSmooth μ K (Real.sqrt H) f) x‖ ≤
      H ^ (-(n : ℝ) / 2) * (∫ z, ‖iteratedFDeriv ℝ n K z‖ ∂μ) * B := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [← norm_iteratedFDeriv_iteratedFDeriv_trial,
    funext (iteratedFDeriv_trialSmooth
      (hK.continuous.integrable_of_hasCompactSupport hcK) hcK hf)]
  have h := norm_iteratedFDeriv_trialSmooth_le_of_bound (μ := μ) (Real.sqrt_pos.2 hH)
    hK hcK (hf.continuous_iteratedFDeriv le_rfl) hB n x
  have hpow : (Real.sqrt H)⁻¹ ^ n = H ^ (-(n : ℝ) / 2) := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hH.le,
      ← Real.rpow_neg hH.le]
    congr 1
    ring
  rwa [hpow] at h

/-- The mixed estimate holds after any number of kernel Euler derivatives, using
the same input derivative order and radius loss. -/
theorem norm_iteratedFDeriv_trialSmooth_kernelEuler_sqrt_add_le {H : ℝ} (hH : 0 < H)
    {K : E → ℝ} {f : E → F} (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K)
    (j n k : ℕ) (hf : ContDiff ℝ k f) {B : ℝ}
    (hB : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ B) (x : E) :
    ‖iteratedFDeriv ℝ (n + k)
        (trialSmooth μ (kernelEulerDerivative^[j] K) (Real.sqrt H) f) x‖ ≤
      H ^ (-(n : ℝ) / 2) *
        (∫ z, ‖iteratedFDeriv ℝ n (kernelEulerDerivative^[j] K) z‖ ∂μ) * B := by
  obtain ⟨hd, hc⟩ := smooth_compactSupport_iterate_kernelEulerDerivative hK hcK j
  exact norm_iteratedFDeriv_trialSmooth_sqrt_add_le hH hd hc n k hf hB x

end Haar

section Scalar

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- The normalized scalar convolution and its spatial derivatives preserve every
period of the input at positive radius. -/
theorem periodic_iteratedFDeriv_trialSpatialSmooth {r : ℝ} (hr : 0 < r)
    {f : G → ℝ} {a : G} (ha : Periodic f a) (K : G → ℝ) (n : ℕ) :
    Periodic (iteratedFDeriv ℝ n (trialSpatialSmooth r K f)) a := by
  rw [trialSpatialSmooth_eq_trialSmooth hr]
  exact periodic_iteratedFDeriv (periodic_trialSmooth ha K r) n

private theorem trialSpatialSmooth_log_iterate_eq {K f : G → ℝ} (hK : ContDiff ℝ ∞ K)
    (hcK : HasCompactSupport K) (hf : Continuous f) (j : ℕ) {H : ℝ} (hH : 0 < H) :
    (fun x => ((fun g : ℝ → ℝ => fun h => h * deriv g h)^[j]
      (fun h => trialSpatialSmooth (Real.sqrt h) K f x)) H) =
      fun x => (1 / 2 : ℝ) ^ j *
        trialSmooth volume (kernelEulerDerivative^[j] K) (Real.sqrt H) f x := by
  rw [← trialSpatialSmooth_eq_trialSmooth (Real.sqrt_pos.2 hH)]
  exact funext (iterate_mul_deriv_trialSpatialSmooth_sqrt hK hcK hf j hH)

/-- Spatial differentiation after logarithmic scale differentiation preserves every
additive period of the coefficient. -/
theorem periodic_iteratedFDeriv_trialSpatialSmooth_log_iterate {K f : G → ℝ}
    (hK : ContDiff ℝ ∞ K) (hcK : HasCompactSupport K) (hf : Continuous f)
    {a : G} (ha : Periodic f a) (j n : ℕ) {H : ℝ} (hH : 0 < H) :
    Periodic (iteratedFDeriv ℝ n (fun x =>
      ((fun g : ℝ → ℝ => fun h => h * deriv g h)^[j]
        (fun h => trialSpatialSmooth (Real.sqrt h) K f x)) H)) a := by
  rw [trialSpatialSmooth_log_iterate_eq hK hcK hf j hH]
  exact periodic_iteratedFDeriv
    ((periodic_trialSmooth ha (kernelEulerDerivative^[j] K) (Real.sqrt H)).comp
      (fun z => (1 / 2 : ℝ) ^ j * z)) n

/-- For the signed trial kernel, `j` logarithmic scale derivatives and `k`
additional argument derivatives leave only the `n`-derivative radius loss. -/
theorem norm_iteratedFDeriv_trialSpatialSmooth_log_iterate_add_le
    {f : G → ℝ} {H : ℝ} (hH : 0 < H) (j n k : ℕ)
    (hf : ContDiff ℝ k f) {B : ℝ} (hB : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ B) (x : G) :
    ‖iteratedFDeriv ℝ (n + k) (fun x =>
      ((fun g : ℝ → ℝ => fun h => h * deriv g h)^[j]
        (fun h => trialSpatialSmooth (Real.sqrt h) (trialKernel volume) f x)) H) x‖ ≤
      (1 / 2 : ℝ) ^ j * (H ^ (-(n : ℝ) / 2) *
        (∫ z : G, ‖iteratedFDeriv ℝ n (kernelEulerDerivative^[j] (trialKernel volume)) z‖) * B) := by
  obtain ⟨hK, hcK, _, _, _⟩ := trialKernel_spec (volume : Measure G)
  obtain ⟨hd, hc, _⟩ := trialKernel_iterate_support (volume : Measure G) j
  have hs : ContDiff ℝ (n + k : ℕ)
      (trialSmooth volume (kernelEulerDerivative^[j] (trialKernel volume)) (Real.sqrt H) f) :=
    (contDiff_trialSmooth_of_pos (Real.sqrt_pos.2 hH) hd hc hf.continuous).of_le (by simp)
  rw [trialSpatialSmooth_log_iterate_eq hK hcK hf.continuous j hH]
  change ‖iteratedFDeriv ℝ (n + k) (fun z => (1 / 2 : ℝ) ^ j •
    trialSmooth volume (kernelEulerDerivative^[j] (trialKernel volume)) (Real.sqrt H) f z) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hs.contDiffAt, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_trialSmooth_sqrt_add_le (μ := volume) hH hd hc n k hf hB x)
    (pow_nonneg (by norm_num) _)

/-- For every spatial order `n`, a single kernel constant controls all splits of
at most 200 additional derivatives between the coefficient and the logarithmic scale. -/
theorem exists_trialSpatialSmooth_log_iterate_bound_200 (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : G → ℝ} {H : ℝ}, 0 < H →
        ∀ j k : ℕ, j + k ≤ 200 → ContDiff ℝ k f →
          ∀ {B : ℝ}, (∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ B) → ∀ x : G,
            ‖iteratedFDeriv ℝ (n + k) (fun x =>
              ((fun g : ℝ → ℝ => fun h => h * deriv g h)^[j]
                (fun h => trialSpatialSmooth (Real.sqrt h) (trialKernel volume) f x)) H) x‖ ≤
              H ^ (-(n : ℝ) / 2) * C * B := by
  let c (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j *
    ∫ z : G, ‖iteratedFDeriv ℝ n (kernelEulerDerivative^[j] (trialKernel volume)) z‖
  have hc (j : ℕ) : 0 ≤ c j :=
    mul_nonneg (pow_nonneg (by norm_num) _) (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨∑ j ∈ Finset.range 201, c j, Finset.sum_nonneg (fun j _ => hc j), ?_⟩
  intro f H hH j k hjk hf B hB x
  have hj : j ∈ Finset.range 201 :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_right j k).trans hjk))
  have hsum : c j ≤ ∑ i ∈ Finset.range 201, c i :=
    Finset.single_le_sum (fun i _ => hc i) hj
  calc
    _ ≤ (1 / 2 : ℝ) ^ j * (H ^ (-(n : ℝ) / 2) *
        (∫ z : G, ‖iteratedFDeriv ℝ n (kernelEulerDerivative^[j] (trialKernel volume)) z‖) * B) :=
      norm_iteratedFDeriv_trialSpatialSmooth_log_iterate_add_le hH j n k hf hB x
    _ = H ^ (-(n : ℝ) / 2) * c j * B := by dsimp [c]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hH.le _))
      ((norm_nonneg _).trans (hB x))

end Scalar

end NLW
