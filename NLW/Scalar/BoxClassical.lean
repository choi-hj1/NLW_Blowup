module

public import NLW.Scalar.BoxWeak

import NLW.Scalar.BoxMollifier
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Classical regularity from continuous weak partial derivatives

A compact cutoff reduces the local statement to a global weak identity. Smooth
convolutions satisfy the corresponding classical identity, and the locally uniform
limits of their values and derivatives give the Fréchet derivative.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Topology

local notation "Coordinates" => Fin 4 → ℝ

/-- Assemble the coordinate coefficients of a real differential. -/
noncomputable def boxDifferential : Coordinates →L[ℝ] (Coordinates →L[ℝ] ℝ) :=
  ∑ i : Fin 4, (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

/-- The assembled differential pairs its argument with the coordinate coefficients. -/
theorem boxDifferential_apply (a h : Coordinates) :
    boxDifferential a h = ∑ i, h i * a i := by
  classical
  simp [boxDifferential, smul_eq_mul, mul_comm]

/-- The value of the differential on a coordinate vector is its corresponding coefficient. -/
@[simp] theorem boxDifferential_single (a : Coordinates) (i : Fin 4) :
    boxDifferential a (Pi.single i 1) = a i := by
  classical
  rw [boxDifferential_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem fderiv_eq_boxDifferential {f : Coordinates → ℝ} (x : Coordinates) :
    fderiv ℝ f x = boxDifferential (fun i ↦ boxPartial i f x) := by
  ext h
  conv_lhs => rw [← Finset.univ_sum_single h, map_sum]
  rw [boxDifferential_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hsingle : Pi.single i (h i) = h i • Pi.single i (1 : ℝ) := by
    calc
      _ = Pi.single i (h i • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = _ := Pi.single_smul' i (h i) (1 : ℝ)
  rw [hsingle]
  rw [map_smul]
  rfl

private theorem boxPartial_convolution {u v ρ : Coordinates → ℝ} {i : Fin 4}
    (h : HasWeakPartialOn univ i u v) (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hu : LocallyIntegrable u volume) (x : Coordinates) :
    boxPartial i (ρ ⋆ u) x = (ρ ⋆ v) x := by
  let φ : Coordinates → ℝ := fun y ↦ ρ (x - y)
  have hφ : ContDiff ℝ ∞ φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hd (y : Coordinates) : boxPartial i φ y = -boxPartial i ρ (x - y) := by
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have hcomp := ((hρ.differentiable (by simp) (x - y)).hasFDerivAt).comp y hsub
    simp [boxPartial, show fderiv ℝ φ y = _ from hcomp.fderiv]
  have ht := h.test hφ hφc (subset_univ _)
  calc
    boxPartial i (ρ ⋆ u) x = ∫ y, boxPartial i ρ y * u (x - y) :=
      fderiv_box_convolution (hρ.of_le (by simp)) hc hu x _
    _ = ∫ y, boxPartial i ρ (x - y) * u y := by
      rw [← integral_sub_left_eq_self (fun y ↦ boxPartial i ρ y * u (x - y)) volume x]
      simp only [sub_sub_self]
    _ = -(∫ y, u y * boxPartial i φ y) := by
      simp only [hd, mul_neg, integral_neg, neg_neg, mul_comm]
    _ = ∫ y, v y * φ y := by rw [ht, neg_neg]
    _ = (ρ ⋆ v) x := by
      rw [convolution_lsmul_swap]
      simp [φ, smul_eq_mul, mul_comm]

private theorem hasFDerivAt_of_global_weak_partials
    {u : Coordinates → ℝ} {v : Fin 4 → Coordinates → ℝ}
    (hu : Continuous u) (hv : ∀ i, Continuous (v i))
    (hw : ∀ i, HasWeakPartialOn univ i u (v i)) (x : Coordinates) :
    HasFDerivAt u (boxDifferential (fun i ↦ v i x)) x := by
  obtain ⟨ρ, hρ, _, hlim⟩ := exists_box_mollifier_approximation
  have hvlim : TendstoLocallyUniformly (fun j y i ↦ (ρ j ⋆ v i) y)
      (fun y i ↦ v i y) atTop := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcoord (i : Fin 4) := Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp (hlim (v i) (hv i)) K hK) ε hε
    filter_upwards [eventually_all.mpr hcoord] with j hj y hy
    exact (dist_pi_lt_iff hε).mpr (fun i ↦ hj i y hy)
  have hdu := boxDifferential.uniformContinuous.comp_tendstoLocallyUniformly hvlim
  have hfu := (hlim u hu).tendstoLocallyUniformlyOn (s := univ)
  apply hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    hdu.tendstoLocallyUniformlyOn _ (fun y hy ↦ hfu.tendsto_at hy) (mem_univ x)
  intro j y _
  have h := (contDiff_box_convolution (hρ j).1 (hρ j).2.1 hu.locallyIntegrable).differentiable
    (by simp) y
  have he (i : Fin 4) := boxPartial_convolution (hw i) (hρ j).1 (hρ j).2.1 hu.locallyIntegrable y
  simpa only [Function.comp_apply, ← he, ← fderiv_eq_boxDifferential] using h.hasFDerivAt

variable {Ω : Set Coordinates} {u : Coordinates → ℝ} {v : Fin 4 → Coordinates → ℝ}

private theorem continuous_cutoff_product {a f : Coordinates → ℝ}
    (hΩ : IsOpen Ω) (ha : Continuous a) (hs : tsupport a ⊆ Ω) (hf : ContinuousOn f Ω) :
    Continuous (fun x ↦ a x * f x) :=
  (ha.continuousOn.mul hf).continuous_of_tsupport_subset hΩ (tsupport_mul_subset_left.trans hs)

/-- Continuous weak coordinate derivatives on an open set determine the Fréchet derivative. -/
theorem hasFDerivAt_of_continuous_weak_partials (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hv : ∀ i, ContinuousOn (v i) Ω) (hw : ∀ i, HasWeakPartialOn Ω i u (v i))
    {x : Coordinates} (hx : x ∈ Ω) :
    HasFDerivAt u (boxDifferential (fun i ↦ v i x)) x := by
  obtain ⟨V, hV, hxV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := x)) hΩ
      (singleton_subset_iff.mpr hx)
  obtain ⟨W, hW, hVW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hVc hΩ hVΩ
  obtain ⟨a, ha, _, hsa, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ENat)) hW isClosed_closure hVW
  have hsupp : tsupport a = closure W := congrArg closure hsa
  have hac : HasCompactSupport a := show IsCompact (tsupport a) from hsupp ▸ hWc
  have haΩ : tsupport a ⊆ Ω := hsupp ▸ hWΩ
  have hax : a =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
    Filter.Eventually.mono (hV.mem_nhds (hxV (mem_singleton x))) fun y hy ↦
      (hOne y).mp (subset_closure hy)
  have hap (i : Fin 4) : boxPartial i a x = 0 := by
    rw [boxPartial, hax.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
    rfl
  have hcu := continuous_cutoff_product hΩ ha.continuous haΩ hu
  have hcv (i : Fin 4) : Continuous (fun y ↦ a y * v i y + boxPartial i a y * u y) :=
    (continuous_cutoff_product hΩ ha.continuous haΩ (hv i)).add
      (continuous_cutoff_product hΩ (continuous_boxPartial ha i)
        ((tsupport_boxPartial_subset i a).trans haΩ) hu)
  have h := hasFDerivAt_of_global_weak_partials hcu hcv (fun i ↦ (hw i).cutoff ha hac haΩ) x
  have he : (fun y ↦ a y * u y) =ᶠ[𝓝 x] u :=
    hax.mono fun y hy ↦ by simp only [hy, one_mul]
  simpa only [hax.eq_of_nhds, hap, one_mul, zero_mul, add_zero] using h.congr_of_eventuallyEq he.symm

/-- The Fréchet derivative acts by the sum of the weak partials weighted by the increments. -/
theorem fderiv_apply_of_continuous_weak_partials (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hv : ∀ i, ContinuousOn (v i) Ω) (hw : ∀ i, HasWeakPartialOn Ω i u (v i))
    {x : Coordinates} (hx : x ∈ Ω) (h : Coordinates) :
    fderiv ℝ u x h = ∑ i, h i * v i x := by
  rw [(hasFDerivAt_of_continuous_weak_partials hΩ hu hv hw hx).fderiv, boxDifferential_apply]

/-- Each continuous weak partial derivative equals the corresponding classical coordinate
derivative pointwise in the open domain. -/
theorem boxPartial_eq_of_continuous_weak_partials (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hv : ∀ i, ContinuousOn (v i) Ω) (hw : ∀ i, HasWeakPartialOn Ω i u (v i))
    (i : Fin 4) :
    EqOn (boxPartial i u) (v i) Ω := by
  intro x hx
  rw [boxPartial, (hasFDerivAt_of_continuous_weak_partials hΩ hu hv hw hx).fderiv,
    boxDifferential_single]

/-- If the continuous weak partials are (C^n), then the original function is (C^{n+1}). -/
theorem contDiffOn_succ_of_weak_partials (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hw : ∀ i, HasWeakPartialOn Ω i u (v i)) {n : ℕ}
    (hv : ∀ i, ContDiffOn ℝ n (v i) Ω) :
    ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) u Ω := by
  have hd x hx := hasFDerivAt_of_continuous_weak_partials hΩ hu
    (fun i ↦ (hv i).continuousOn) hw (x := x) hx
  apply (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mpr
  refine ⟨fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact (boxDifferential.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hv)).congr
    (fun x hx ↦ (hd x hx).fderiv)

/-- A continuous function with continuous weak coordinate derivatives is (C^1). -/
theorem contDiffOn_one_of_continuous_weak_partials (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hv : ∀ i, ContinuousOn (v i) Ω) (hw : ∀ i, HasWeakPartialOn Ω i u (v i)) :
    ContDiffOn ℝ 1 u Ω :=
  contDiffOn_succ_of_weak_partials (n := 0) hΩ hu hw
    (fun i ↦ contDiffOn_zero.mpr (hv i))

/-- A continuous family of iterated weak partials indexed in differentiation order
by coordinate lists gives a smooth function at the empty list. -/
theorem contDiffOn_top_of_continuous_weak_partial_family (hΩ : IsOpen Ω)
    {f : List (Fin 4) → Coordinates → ℝ} (hc : ∀ is, ContinuousOn (f is) Ω)
    (hw : ∀ is i, HasWeakPartialOn Ω i (f is) (f (is ++ [i]))) :
    ContDiffOn ℝ ∞ (f []) Ω := by
  have hn (n : ℕ) : ∀ is, ContDiffOn ℝ n (f is) Ω := by
    induction n with
    | zero => exact fun is ↦ contDiffOn_zero.mpr (hc is)
    | succ n ih =>
      intro is
      simpa only [Nat.cast_succ] using
        (contDiffOn_succ_of_weak_partials (n := n) hΩ (hc is) (hw is)
          (fun i ↦ ih (is ++ [i])))
  exact contDiffOn_infty.mpr (fun n ↦ hn n [])

end NLW
