module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dilation derivatives of smoothing kernels

The Euler derivative preserves smoothness, compact support, and each moment
cancellation. A homogeneous moment of degree `m` is multiplied by `m`
under one Euler derivative.
-/

public section

open Set Function Filter MeasureTheory
open scoped Topology ContDiff

namespace NLW

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mass-normalized dilation of a scalar kernel at radius `r`. -/
@[expose] def kernelDilation (K : E → ℝ) (r : ℝ) (x : E) : ℝ :=
  r⁻¹ ^ Module.finrank ℝ E * K (r⁻¹ • x)

/-- Unit-radius dilation leaves the kernel unchanged. -/
@[simp] theorem kernelDilation_one (K : E → ℝ) : kernelDilation K 1 = K := by
  funext x
  simp only [kernelDilation, inv_one, one_pow, one_smul, one_mul]

/-- The Euler derivative of a mass-normalized dilation at unit radius. -/
@[expose] def kernelEulerDerivative (K : E → ℝ) (x : E) : ℝ :=
  -(Module.finrank ℝ E : ℝ) * K x - fderiv ℝ K x x

/-- The Euler derivative of a smooth kernel is smooth. -/
theorem contDiff_kernelEulerDerivative {K : E → ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (kernelEulerDerivative K) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ K) :=
    hK.fderiv_right (by simp)
  exact (contDiff_const.mul hK).sub (hd.clm_apply contDiff_id)

/-- The Euler derivative vanishes outside the topological support of the kernel. -/
theorem tsupport_kernelEulerDerivative_subset (K : E → ℝ) :
    tsupport (kernelEulerDerivative K) ⊆ tsupport K := by
  apply closure_minimal _ (isClosed_tsupport K)
  intro x hx
  by_contra h
  have hK : K x = 0 := by
    by_contra hn
    exact h (subset_tsupport K hn)
  have hd : fderiv ℝ K x = 0 := by
    by_contra hn
    exact h (tsupport_fderiv_subset ℝ (subset_tsupport (fderiv ℝ K) hn))
  exact hx (by simp [kernelEulerDerivative, hK, hd])

/-- The Euler derivative of a compactly supported kernel has compact support. -/
theorem hasCompactSupport_kernelEulerDerivative {K : E → ℝ} (hK : HasCompactSupport K) :
    HasCompactSupport (kernelEulerDerivative K) :=
  hK.of_isClosed_subset (isClosed_tsupport _) (tsupport_kernelEulerDerivative_subset K)

/-- The dilation of a compactly supported kernel has compact support at every nonzero radius. -/
theorem hasCompactSupport_kernelDilation {K : E → ℝ} (hK : HasCompactSupport K)
    {r : ℝ} (hr : r ≠ 0) : HasCompactSupport (kernelDilation K r) :=
  (hK.comp_smul (inv_ne_zero hr)).mul_left

/-- Dilation at a fixed radius preserves smoothness in the space variable. -/
theorem contDiff_kernelDilation {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (r : ℝ) :
    ContDiff ℝ ∞ (kernelDilation K r) :=
  contDiff_const.mul (hK.comp (contDiff_const_smul r⁻¹))

/-- The pointwise radius derivative of the normalized dilation is the dilated Euler derivative
divided by the radius. -/
theorem hasDerivAt_kernelDilation {K : E → ℝ} (hK : Differentiable ℝ K)
    {r : ℝ} (hr : r ≠ 0) (x : E) :
    HasDerivAt (fun s ↦ kernelDilation K s x)
      (r⁻¹ * kernelDilation (kernelEulerDerivative K) r x) r := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ Module.finrank ℝ E)
      (-(Module.finrank ℝ E : ℝ) * (r⁻¹ ^ Module.finrank ℝ E * r⁻¹)) r := by
    simpa only [sub_eq_add_neg, zpow_add₀ hr, zpow_neg, zpow_natCast, zpow_one, inv_pow,
      Int.cast_neg, Int.cast_natCast] using
      (hasDerivAt_zpow (-(Module.finrank ℝ E : ℤ)) r (Or.inl hr))
  have hv : HasDerivAt (fun s : ℝ ↦ s⁻¹ • x) ((-r⁻¹) • (r⁻¹ • x)) r := by
    rw [smul_smul, neg_mul, ← pow_two, inv_pow]
    exact (hasDerivAt_inv hr).smul_const x
  have hc := HasFDerivAt.comp_hasDerivAt r (hK (r⁻¹ • x)).hasFDerivAt hv
  convert hpow.mul hc using 1
  · rfl
  · simp only [kernelDilation, kernelEulerDerivative, Function.comp_apply, map_smul, smul_eq_mul]
    ring

/-- Every iterated Euler derivative of a smooth compactly supported kernel is smooth and
compactly supported. -/
theorem smooth_compactSupport_iterate_kernelEulerDerivative {K : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) (n : ℕ) :
    ContDiff ℝ ∞ (kernelEulerDerivative^[n] K) ∧
      HasCompactSupport (kernelEulerDerivative^[n] K) := by
  induction n with
  | zero => exact ⟨hK, hKc⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ⟨contDiff_kernelEulerDerivative ih.1, hasCompactSupport_kernelEulerDerivative ih.2⟩

private theorem continuousOn_kernelDilation_prod {K : E → ℝ} (hK : Continuous K)
    {s : Set (ℝ × E)} (hs : ∀ p ∈ s, p.1 ≠ 0) :
    ContinuousOn (fun p : ℝ × E ↦ kernelDilation K p.1 p.2) s := by
  have hi := continuous_fst.continuousOn.inv₀ hs
  exact (hi.pow _).mul (hK.comp_continuousOn (hi.smul continuous_snd.continuousOn))

variable [MeasurableSpace E] [BorelSpace E]

/-- The derivative of a continuous weighted integral of dilated kernels can be taken under
the integral. Locally in the radius, the Euler derivative integrands share a compact support. -/
theorem hasDerivAt_integral_kernelDilation (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    {w : E → ℝ} (hw : Continuous w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ ∫ x, w x * kernelDilation K s x ∂μ)
      (∫ x, w x * (r⁻¹ * kernelDilation (kernelEulerDerivative K) r x) ∂μ) r := by
  classical
  let I := Icc (r / 2) (2 * r)
  have hI : I ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hpos : ∀ t ∈ I, 0 < t := fun t ht ↦ (half_pos hr).trans_le ht.1
  let L := kernelEulerDerivative K
  have hLc : HasCompactSupport L := hasCompactSupport_kernelEulerDerivative hKc
  have hL : Continuous L := (contDiff_kernelEulerDerivative hK).continuous
  let C := (fun p : ℝ × E ↦ p.1 • p.2) '' (I ×ˢ tsupport L)
  have hC : IsCompact C := (isCompact_Icc.prod hLc).image (by fun_prop)
  let F := fun t x ↦ w x * kernelDilation K t x
  let G := fun t x ↦ w x * (t⁻¹ * kernelDilation L t x)
  have hne : ∀ p ∈ I ×ˢ C, (p : ℝ × E).1 ≠ 0 := fun p hp ↦ (hpos p.1 hp.1).ne'
  have hG : ContinuousOn (fun p : ℝ × E ↦ G p.1 p.2) (I ×ˢ C) :=
    (hw.comp continuous_snd).continuousOn.mul
      ((continuous_fst.continuousOn.inv₀ hne).mul (continuousOn_kernelDilation_prod hL hne))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn hG
  have hzero : ∀ t ∈ I, ∀ x ∉ C, G t x = 0 := by
    intro t ht x hx
    have hLzero : L (t⁻¹ • x) = 0 := by
      by_contra hn
      apply hx
      refine ⟨(t, t⁻¹ • x), ⟨ht, subset_tsupport L hn⟩, ?_⟩
      change t • (t⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ (hpos t ht).ne', one_smul]
    simp [G, kernelDilation, hLzero]
  have hFc (t : ℝ) : Continuous (F t) :=
    hw.mul (continuous_const.mul (hK.continuous.comp (continuous_const.smul continuous_id)))
  have hGc (t : ℝ) : Continuous (G t) :=
    hw.mul (continuous_const.mul
      (continuous_const.mul (hL.comp (continuous_const.smul continuous_id))))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := G)
    (bound := C.indicator (fun _ ↦ B)) hI
    (Eventually.of_forall fun t ↦ (hFc t).aestronglyMeasurable)
    ((hFc r).integrable_of_hasCompactSupport (hasCompactSupport_kernelDilation hKc hr.ne').mul_left)
    (hGc r).aestronglyMeasurable ?_
    ((integrableOn_const hC.measure_ne_top).integrable_indicator hC.isClosed.measurableSet) ?_).2
  · exact ae_of_all μ fun x t ht ↦ by
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]
        exact hB (t, x) ⟨ht, hx⟩
      · rw [indicator_of_notMem hx, hzero t ht x hx, norm_zero]
  · exact ae_of_all μ fun x t ht ↦
      (hasDerivAt_kernelDilation (hK.differentiable (by simp)) (hpos t ht).ne' x).const_mul (w x)

variable (μ : Measure E)

/-- The degree-`m` moment given by evaluating a real multilinear form on the diagonal. -/
@[expose] def kernelMoment {m : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ)
    (K : E → ℝ) : ℝ :=
  ∫ x, A (fun _ ↦ x) * K x ∂μ

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- The degree-`m` moment of a normalized dilation scales by the `m`th power of its radius. -/
theorem kernelMoment_kernelDilation {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ) (K : E → ℝ)
    {r : ℝ} (hr : 0 < r) :
    kernelMoment μ A (kernelDilation K r) = r ^ m * kernelMoment μ A K := by
  have hA (x : E) : A (fun _ ↦ x) = r ^ m * A (fun _ ↦ r⁻¹ • x) := by
    simpa only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      (A.map_smul_univ (fun _ ↦ r) (fun _ ↦ r⁻¹ • x))
  let f := fun x : E ↦ A (fun _ ↦ x) * K x
  have heq (x : E) : A (fun _ ↦ x) * kernelDilation K r x =
      (r ^ m * r⁻¹ ^ Module.finrank ℝ E) * f (r⁻¹ • x) := by
    rw [hA x]
    simp only [f, kernelDilation]
    ring
  simp_rw [kernelMoment, heq]
  rw [integral_const_mul, μ.integral_comp_inv_smul_of_nonneg f hr.le]
  simp only [smul_eq_mul, inv_pow]
  calc
    _ = r ^ m * ((r ^ Module.finrank ℝ E)⁻¹ * r ^ Module.finrank ℝ E) *
        (∫ x, f x ∂μ) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]

/-- Each Euler derivative multiplies a degree-`m` moment by `m`, including the mass
moment at degree zero. -/
theorem kernelMoment_kernelEulerDerivative {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ)
    {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) :
    kernelMoment μ A (kernelEulerDerivative K) = (m : ℝ) * kernelMoment μ A K := by
  have hw : Continuous (fun x : E ↦ A (fun _ ↦ x)) :=
    A.cont.comp (continuous_pi fun _ ↦ continuous_id)
  have h := hasDerivAt_integral_kernelDilation μ hK hKc hw zero_lt_one
  have h₁ : HasDerivAt (fun r ↦ kernelMoment μ A (kernelDilation K r))
      (kernelMoment μ A (kernelEulerDerivative K)) 1 := by
    simpa only [kernelMoment, kernelDilation_one, inv_one, one_mul] using h
  have h₂ : HasDerivAt (fun r : ℝ ↦ r ^ m * kernelMoment μ A K)
      ((m : ℝ) * kernelMoment μ A K) 1 := by
    simpa only [one_pow, mul_one] using
      ((hasDerivAt_pow m (1 : ℝ)).mul_const (kernelMoment μ A K))
  apply h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
  exact kernelMoment_kernelDilation μ A K hr

/-- Every iterated Euler derivative multiplies a homogeneous moment by the corresponding
power of its degree. Positive iterations annihilate the mass, and every iteration preserves
each vanishing multilinear moment. -/
theorem kernelMoment_iterate_kernelEulerDerivative {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ)
    {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) (n : ℕ) :
    kernelMoment μ A (kernelEulerDerivative^[n] K) =
      (m : ℝ) ^ n * kernelMoment μ A K := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hs, hc⟩ := smooth_compactSupport_iterate_kernelEulerDerivative hK hKc n
    rw [iterate_succ_apply', kernelMoment_kernelEulerDerivative μ A hs hc, ih, pow_succ',
      mul_assoc]

/-- A zero homogeneous moment stays zero under every iterated Euler derivative. -/
theorem kernelMoment_iterate_kernelEulerDerivative_eq_zero {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ)
    {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hA : kernelMoment μ A K = 0) (n : ℕ) :
    kernelMoment μ A (kernelEulerDerivative^[n] K) = 0 := by
  rw [kernelMoment_iterate_kernelEulerDerivative μ A hK hKc, hA, mul_zero]

/-- Every positive iteration of the Euler derivative annihilates the kernel's integral. -/
theorem integral_iterate_kernelEulerDerivative_eq_zero {K : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) {n : ℕ} (hn : n ≠ 0) :
    (∫ x, (kernelEulerDerivative^[n] K) x ∂μ) = 0 := by
  let A : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) ℝ :=
    ContinuousMultilinearMap.constOfIsEmpty ℝ _ 1
  simpa [kernelMoment, A, zero_pow hn] using
    kernelMoment_iterate_kernelEulerDerivative μ A hK hKc n

end

end NLW
