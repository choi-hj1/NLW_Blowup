module

public import NLW.Scalar.JoinRoughSpacetime
public import NLW.Scalar.WeightedFourierPhysical
public import NLW.Scalar.TemporalLocal

import NLW.Scalar.BackwardTestCoordinates
import NLW.Scalar.JoinLocalizedDecay
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Physical weak velocity from temporal Fourier coordinates

Test the absolutely continuous order-minus-two representative against the
order-two inverse Fourier coordinates of a smooth compact spacetime test.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "bw[" j "]" => (fun ξ : Space ↦ ((japaneseBracket ξ ^ (j : ℤ) : ℝ) : ℂ))

private theorem ac_prod {E : Type*} [PseudoMetricSpace E] {u w : ℝ → E} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (u t, w t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hu hw ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hw (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun (n, I) hI hl ↦ ?_⟩
  have hU := h₁ (n, I) hI (hl.trans_le (min_le_left _ _))
  have hW := h₂ (n, I) hI (hl.trans_le (min_le_right _ _))
  calc
    _ ≤ (∑ i ∈ Finset.range n, dist (u (I i).1) (u (I i).2)) +
        (∑ i ∈ Finset.range n, dist (w (I i).1) (w (I i).2)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ max_le_add_of_nonneg dist_nonneg dist_nonneg
    _ < ε := by linarith only [hU, hW]

private theorem inner_dist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {C D : ℝ} {x y : E × E} (hx : ‖x.1‖ ≤ C) (hy : ‖y.2‖ ≤ D) :
    dist ⟪x.1, x.2⟫_ℂ ⟪y.1, y.2⟫_ℂ ≤ (C + D) * dist x y := by
  have hdx : ‖x.1 - y.1‖ ≤ dist x y :=
    (dist_eq_norm _ _).symm.le.trans (le_max_left _ _)
  have hdy : ‖x.2 - y.2‖ ≤ dist x y :=
    (dist_eq_norm _ _).symm.le.trans (le_max_right _ _)
  have he : ⟪x.1, x.2⟫_ℂ - ⟪y.1, y.2⟫_ℂ =
      ⟪x.1, x.2 - y.2⟫_ℂ + ⟪x.1 - y.1, y.2⟫_ℂ := by
    rw [inner_sub_right, inner_sub_left]
    abel
  rw [dist_eq_norm, he]
  calc
    _ ≤ ‖x.1‖ * ‖x.2 - y.2‖ + ‖x.1 - y.1‖ * ‖y.2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _)
        (norm_inner_le_norm (𝕜 := ℂ) _ _))
    _ ≤ C * dist x y + dist x y * D :=
      add_le_add (mul_le_mul hx hdy (norm_nonneg _) ((norm_nonneg _).trans hx))
        (mul_le_mul hdx hy (norm_nonneg _) dist_nonneg)
    _ = (C + D) * dist x y := by ring

private theorem ac_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u w : ℝ → E} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪u t, w t⟫_ℂ) a b := by
  obtain ⟨C, hC⟩ := hu.exists_bound
  obtain ⟨D, hD⟩ := hw.exists_bound
  let R : ℝ≥0 := ⟨max 0 (C + D), le_max_left _ _⟩
  let B : Set (E × E) := {p | ‖p.1‖ ≤ C ∧ ‖p.2‖ ≤ D}
  let P : E × E → ℂ := fun p ↦ ⟪p.1, p.2⟫_ℂ
  have hLip : LipschitzOnWith R P B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change ‖x.1‖ ≤ C ∧ ‖x.2‖ ≤ D at hx
    change ‖y.1‖ ≤ C ∧ ‖y.2‖ ≤ D at hy
    change dist ⟪x.1, x.2⟫_ℂ ⟪y.1, y.2⟫_ℂ ≤ max 0 (C + D) * dist x y
    exact (inner_dist_le (x := x) (y := y) hx.1 hy.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 (C + D)) dist_nonneg)
  let p : ℝ → E × E := fun t ↦ (u t, w t)
  have hp : MapsTo p (uIcc a b) B := fun t ht ↦ ⟨hC t ht, hD t ht⟩
  have hac : AbsolutelyContinuousOnInterval p a b := ac_prod hu hw
  change AbsolutelyContinuousOnInterval (P ∘ p) a b
  exact hLip.comp_absolutelyContinuousOnInterval hp hac

private theorem integral_eq_zero_of_ac_hasDerivAt {a b : ℝ} (hab : a ≤ b)
    {u du : ℝ → ℂ} (hu : AbsolutelyContinuousOnInterval u a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt u (du t) t)
    (hi : IntegrableOn du (Ioc a b)) (ha : u a = 0) (hb : u b = 0) :
    ∫ t in Ioc a b, du t = 0 := by
  apply Complex.ext
  · have hac := Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hu
    have h := hac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hab] at h
    change Complex.reCLM (∫ t in Ioc a b, du t) = _
    rw [← Complex.reCLM.integral_comp_comm hi]
    calc
      _ = ∫ t in Ioc a b, deriv (fun s ↦ (u s).re) t :=
        integral_congr_ae (hd.mono fun t ht ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht).deriv.symm)
      _ = 0 := by simpa [Function.comp_def, ha, hb] using h
  · have hac := Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hu
    have h := hac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hab] at h
    change Complex.imCLM (∫ t in Ioc a b, du t) = _
    rw [← Complex.imCLM.integral_comp_comm hi]
    calc
      _ = ∫ t in Ioc a b, deriv (fun s ↦ (u s).im) t :=
        integral_congr_ae (hd.mono fun t ht ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht).deriv.symm)
      _ = 0 := by simpa [Function.comp_def, ha, hb] using h

private def reflectSpace : ST ≃L[ℝ] ST :=
  ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    (ContinuousLinearEquiv.neg ℝ)

private def reflectedTest (f : Tests) : Tests :=
  ⟨f.val ∘ reflectSpace, f.property.1.comp reflectSpace.contDiff,
    f.property.2.comp_homeomorph reflectSpace.toHomeomorph⟩

private def conjLp : L² →L[ℝ] L² :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 dx

private def chartTest (j : ℤ) (f : Tests) (t : ℝ) : L² :=
  conjLp (backwardTestCoordinates j (reflectedTest f).property.1 (reflectedTest f).property.2 t)

private theorem chartTest_ae (j : ℤ) (f : Tests) (t : ℝ) :
    chartTest j f t =ᵐ[dx] fun ξ ↦ star (bw[j] ξ * joinSpacetimeFourierTest f (t, ξ)) := by
  let r := reflectedTest f
  have h : (𝓕 (backwardTestSlice r.property.1 r.property.2 t) : 𝓢(Space, ℂ)) =
      𝓕⁻ (joinSpatialTestSlice f t) := by
    ext ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg]
    have he : (backwardTestSlice r.property.1 r.property.2 t : Space → ℂ) =
        fun x ↦ joinSpatialTestSlice f t (-x) := by
      funext x
      rw [backwardTestSlice_apply, joinSpatialTestSlice_apply]
      rfl
    rw [he]
  refine (Complex.conjCLE.toContinuousLinearMap.coeFn_compLp' _).trans ?_
  filter_upwards [backwardTestCoordinates_ae j r.property.1 r.property.2 t] with ξ hξ
  change star (backwardTestCoordinates j r.property.1 r.property.2 t ξ) = _
  rw [hξ, h, Complex.real_smul]
  rfl

private theorem coordinates_congr {p q : ST → ℂ} (h : p = q)
    (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q) (t : ℝ) :
    backwardTestCoordinates 2 hp hc t = backwardTestCoordinates 2 hq hqc t := by
  subst q
  rfl

private theorem chartTest_deriv (f : Tests) (t : ℝ) :
    HasDerivAt (chartTest 2 f) (chartTest 2 (spacetimeTestDt f) t) t := by
  let r := reflectedTest f
  have h : backwardTestTimeDeriv r.val = (reflectedTest (spacetimeTestDt f)).val := by
    funext z
    change fderiv ℝ (f.val ∘ reflectSpace) z (1, 0) =
      fderiv ℝ f.val (reflectSpace z) (1, 0)
    rw [fderiv_comp z (f.property.1.differentiable (by simp) _) reflectSpace.differentiableAt,
      ContinuousLinearMap.comp_apply, reflectSpace.fderiv]
    congr 1
    change ((1 : ℝ), -(0 : Space)) = (1, 0)
    rw [neg_zero]
  have hd := hasDerivAt_backwardTestCoordinates 2 r.property.1 r.property.2 t
  have he : backwardTestCoordinates 2 (contDiff_backwardTestTimeDeriv r.property.1)
      (hasCompactSupport_backwardTestTimeDeriv r.property.2) t =
      backwardTestCoordinates 2 (reflectedTest (spacetimeTestDt f)).property.1
        (reflectedTest (spacetimeTestDt f)).property.2 t :=
    coordinates_congr h _ _ _ _ t
  rw [he] at hd
  exact conjLp.hasFDerivAt.comp_hasDerivAt t hd

private theorem chartTest_contDiff (f : Tests) : ContDiff ℝ 1 (chartTest 2 f) :=
  conjLp.contDiff.comp
    (contDiff_one_backwardTestCoordinates 2 (reflectedTest f).property.1 (reflectedTest f).property.2)

private theorem fourierTest_eq_zero (f : Tests) {t : ℝ}
    (ht : t ∉ Prod.fst '' tsupport f.val) (ξ : Space) :
    joinSpacetimeFourierTest f (t, ξ) = 0 := by
  have hs : joinSpatialTestSlice f t = 0 := by
    ext x
    change f.val (t, x) = 0
    exact image_eq_zero_of_notMem_tsupport fun h ↦ ht ⟨(t, x), h, rfl⟩
  simp only [joinSpacetimeFourierTest, hs, fourierInv_zero, zero_apply]

private theorem chartTest_eq_zero (f : Tests) {t : ℝ}
    (ht : t ∉ Prod.fst '' tsupport f.val) : chartTest 2 f t = 0 := by
  apply Lp.ext
  filter_upwards [chartTest_ae 2 f t, Lp.coeFn_zero ℂ 2 dx] with ξ hξ hz
  rw [hξ, hz, fourierTest_eq_zero f ht, mul_zero, star_zero, Pi.zero_apply]

private theorem integrable_test_profile {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) {W : ST → ℂ}
    (hW : MemLp (fun z ↦ bw[s] z.2 * W z) 2 (ν.prod dx)) (f : Tests) :
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * W z) (ν.prod dx) := by
  refine ((memLp_joinSpacetimeFourierTest (ν := ν) (-s) f).integrable_mul hW).congr
    (.of_forall fun z ↦ ?_)
  change (bw[-s] z.2 * joinSpacetimeFourierTest f z) * (bw[s] z.2 * W z) = _
  have hb : bw[-s] z.2 * bw[s] z.2 = 1 := by
    rw [← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos z.2).ne', neg_add_cancel,
      zpow_zero, Complex.ofReal_one]
  rw [mul_mul_mul_comm, hb, one_mul]

private theorem inner_chartTest_eq_integral {a : ℝ} {U : ℝ → L²} {W : ST → ℂ}
    (hU : ∀ᵐ t ∂ν[a], U t =ᵐ[dx] fun ξ ↦ bw[-2] ξ * W (t, ξ)) (f : Tests) :
    (fun t ↦ ⟪chartTest 2 f t, U t⟫_ℂ) =ᵐ[ν[a]]
      fun t ↦ ∫ ξ, joinSpacetimeFourierTest f (t, ξ) * W (t, ξ) := by
  filter_upwards [hU] with t ht
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [chartTest_ae 2 f t, ht] with ξ hf h
  rw [hf, h, RCLike.inner_apply']
  change star (star (bw[2] ξ * joinSpacetimeFourierTest f (t, ξ))) *
    (bw[-2] ξ * W (t, ξ)) = _
  rw [star_star]
  have hb : bw[2] ξ * bw[-2] ξ = 1 := by
    rw [← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos ξ).ne', add_neg_cancel,
      zpow_zero, Complex.ofReal_one]
  rw [mul_mul_mul_comm, hb, one_mul]

/-- The absolutely continuous order-minus-two representative and its derivative
give the weak time identity for every smooth compact spacetime test on the open
tail. The two bilinear Fourier integrands are absolutely integrable. -/
theorem temporal_join_fourier_weak_velocity {a : ℝ} {W V : ST → ℂ}
    {G v : ℝ → L²}
    (hW : MemLp W 2 (sourceTailMeasure a))
    (hV : MemLp (fun z ↦ bw[-1] z.2 * V z) 2 (sourceTailMeasure a))
    (hG : ∀ᵐ t ∂ν[a], G t =ᵐ[dx] fun ξ ↦ bw[-2] ξ * W (t, ξ))
    (hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun ξ ↦ bw[-2] ξ * V (t, ξ))
    (hAC : ∀ b, a ≤ b → AbsolutelyContinuousOnInterval G a b)
    (hDeriv : ∀ᵐ t ∂ν[a], HasDerivAt G (v t) t)
    (f : Tests) (hf : Prod.fst '' tsupport f.val ⊆ Ioi a) :
    Integrable (fun z ↦ joinSpacetimeFourierTest (spacetimeTestDt f) z * W z) (sourceTailMeasure a) ∧
    Integrable (fun z ↦ joinSpacetimeFourierTest f z * V z) (sourceTailMeasure a) ∧
      (∫ z, joinSpacetimeFourierTest (spacetimeTestDt f) z * W z ∂sourceTailMeasure a) =
        -(∫ z, joinSpacetimeFourierTest f z * V z ∂sourceTailMeasure a) := by
  let q := spacetimeTestDt f
  have hq : Prod.fst '' tsupport q.val ⊆ Prod.fst '' tsupport f.val :=
    image_mono (tsupport_spacetimeDt_subset f.val)
  have hW₀ : MemLp (fun z ↦ bw[0] z.2 * W z) 2 (sourceTailMeasure a) := by
    simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hW
  have hWi := integrable_test_profile (ν := ν[a]) 0 hW₀ q
  have hVi := integrable_test_profile (ν := ν[a]) (-1) hV f
  refine ⟨hWi, hVi, ?_⟩
  let L := fun t ↦ ⟪chartTest 2 q t, G t⟫_ℂ
  let R := fun t ↦ ⟪chartTest 2 f t, v t⟫_ℂ
  have hL := inner_chartTest_eq_integral hG q
  have hR := inner_chartTest_eq_integral hv f
  have hiL : Integrable L ν[a] := hWi.integral_prod_left.congr hL.symm
  have hiR : Integrable R ν[a] := hVi.integral_prod_left.congr hR.symm
  have hT := f.property.2.image (continuous_fst : Continuous (Prod.fst : ST → ℝ))
  obtain ⟨b₀, hb₀⟩ := hT.bddAbove
  let b := max a b₀ + 1
  have hab : a ≤ b := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hTb : ∀ t ∈ Prod.fst '' tsupport f.val, t < b := fun t ht ↦
    (hb₀ ht).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))
  have hsub : Ioc a b ⊆ Ioi a := fun _ ht ↦ ht.1
  have hle : (volume : Measure ℝ).restrict (Ioc a b) ≤ ν[a] :=
    Measure.restrict_mono_set _ hsub
  have hz (t : ℝ) (ht : t ∉ Prod.fst '' tsupport f.val) : (R + L) t = 0 := by
    change ⟪chartTest 2 f t, v t⟫_ℂ + ⟪chartTest 2 q t, G t⟫_ℂ = 0
    rw [chartTest_eq_zero f ht, chartTest_eq_zero q (fun hh ↦ ht (hq hh)),
      inner_zero_left, inner_zero_left, add_zero]
  have hzero : ∫ t in Ioc a b, (R + L) t = 0 := by
    apply integral_eq_zero_of_ac_hasDerivAt hab
      (ac_inner (chartTest_contDiff f).contDiffOn.absolutelyContinuousOnInterval (hAC b hab))
    · filter_upwards [ae_mono hle hDeriv] with t ht
      exact (chartTest_deriv f t).inner ℂ ht
    · exact (hiR.add hiL).mono_measure hle
    · rw [chartTest_eq_zero f (fun hh ↦ lt_irrefl _ (hf hh)), inner_zero_left]
    · rw [chartTest_eq_zero f (fun hh ↦ lt_irrefl _ (hTb _ hh)), inner_zero_left]
  have he := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    measurableSet_Ioi hsub (f := R + L) (fun t ht ↦ hz t (fun h ↦ ht.2 ⟨hf h, (hTb _ h).le⟩))
  rw [← he, Pi.add_def, integral_add hiR hiL] at hzero
  have hweak : (∫ t, L t ∂ν[a]) = -(∫ t, R t ∂ν[a]) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  rw [sourceTailMeasure, integral_prod _ hWi, integral_prod _ hVi]
  exact (integral_congr_ae hL).symm.trans (hweak.trans (congrArg Neg.neg (integral_congr_ae hR)))

private theorem ae_joint_slice {ν : Measure ℝ} [SFinite ν] {U : ST → ℂ}
    (hU : MemLp U 2 (ν.prod dx)) :
    ∀ᵐ t ∂ν, jointSpatialSlice U t =ᵐ[dx] fun ξ ↦ U (t, ξ) := by
  have hi := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).1 hU
  filter_upwards [hU.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with t hm ht
  exact jointSpatialSlice_ae ((memLp_two_iff_integrable_sq_norm hm).2 ht)

private theorem field_slice_test (U : L²) (f : Tests) (t : ℝ) :
    (𝓕⁻ (U : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t) =
      ∫ ξ, joinSpacetimeFourierTest f (t, ξ) * U ξ := by
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  rfl

/-- The physical velocity defined by the order-minus-one slices has the same
action as the Fourier pairing used by the spatial join. This holds for finite
compact time windows and for the full tail. -/
theorem temporal_join_velocity_test {ν : Measure ℝ} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {V : ST → ℂ} {g : ℝ → L²}
    (hV : MemLp (fun z ↦ bw[-1] z.2 * V z) 2 (ν.prod dx))
    (hg : ∀ᵐ t ∂ν, g t =ᵐ[dx] fun ξ ↦ bw[-1] ξ * V (t, ξ))
    (f : Tests) :
    Integrable (fun t ↦ physicalHnegOneSlice (g t) (joinSpatialTestSlice f t)) ν ∧
    (∫ t, physicalHnegOneSlice (g t) (joinSpatialTestSlice f t) ∂ν) =
      joinRoughSpacetimePairing (-1) hV f := by
  have hi := integrable_test_profile (-1) hV f
  have he : (fun t ↦ physicalHnegOneSlice (g t) (joinSpatialTestSlice f t)) =ᵐ[ν]
      fun t ↦ ∫ ξ, joinSpacetimeFourierTest f (t, ξ) * V (t, ξ) := by
    filter_upwards [hg] with t ht
    have hreal : Function.HasTemperateGrowth (japaneseBracket : Space → ℝ) := by
      have heq : (japaneseBracket : Space → ℝ) =
          fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
        funext ξ
        rw [japaneseBracket, Real.sqrt_eq_rpow]
      rw [heq]
      exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (1 / 2)
    have hcomplex : Function.HasTemperateGrowth (fun ξ : Space ↦ (japaneseBracket ξ : ℂ)) :=
      Complex.hasTemperateGrowth_ofReal.comp hreal
    rw [physicalHnegOneSlice, TemperedDistribution.fourierInv_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [ht] with ξ hξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hcomplex, hξ, smul_eq_mul]
    change ((japaneseBracket ξ : ℂ) * joinSpacetimeFourierTest f (t, ξ)) *
      (bw[-1] ξ * V (t, ξ)) = _
    have hc : bw[1] ξ * bw[-1] ξ = 1 := by
      rw [← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos ξ).ne', add_neg_cancel,
        zpow_zero, Complex.ofReal_one]
    simp only [zpow_one] at hc
    rw [mul_mul_mul_comm, hc, one_mul]
  exact ⟨hi.integral_prod_left.congr he.symm, (integral_congr_ae he).trans (integral_prod _ hi).symm⟩

/-- Restrict the scheduled velocity pairing to a time window inside the
starting tail. The resulting Fourier pairing uses the window measure of the
spatial spectral join. -/
theorem temporal_join_velocity_test_on_window {a : ℝ} {T : Set ℝ} (hT : T ⊆ Ioi a)
    {V : ST → ℂ} {g : ℝ → L²}
    (hV : MemLp (fun z ↦ bw[-1] z.2 * V z) 2 (sourceTailMeasure a))
    (hg : ∀ᵐ t ∂ν[a], g t =ᵐ[dx] fun ξ ↦ bw[-1] ξ * V (t, ξ))
    (f : Tests) :
    let ν := (volume : Measure ℝ).restrict T
    let hv := hV.mono_measure (Measure.prod_mono (Measure.restrict_mono_set volume hT) le_rfl)
    Integrable (fun t ↦ physicalHnegOneSlice (g t) (joinSpatialTestSlice f t)) ν ∧
    (∫ t, physicalHnegOneSlice (g t) (joinSpatialTestSlice f t) ∂ν) =
      joinRoughSpacetimePairing (-1) hv f := by
  intro ν hv
  exact temporal_join_velocity_test hv (ae_mono (Measure.restrict_mono_set volume hT) hg) f

/-- Joint inverse Plancherel gives the function and slice representatives
required by the mixed join in the same Fourier convention as the temporal
estimate. -/
theorem exists_temporal_join_physical_field {a : ℝ} {W : ST → ℂ}
    (hW : MemLp W 2 (sourceTailMeasure a)) :
    ∃ (w : ST → ℂ) (u : ℝ → L²), Measurable w ∧ MemLp w 2 (sourceTailMeasure a) ∧
      (∀ᵐ t ∂ν[a], u t =ᵐ[dx] fun x ↦ w (t, x)) ∧
      (∀ᵐ t ∂ν[a], (𝓕 (u t) : L²) =ᵐ[dx] fun ξ ↦ W (t, ξ)) := by
  let F := hW.toLp W
  let U := jointInverseFourier ν[a] F
  let w := (Lp.aestronglyMeasurable U).mk U
  have he : U =ᵐ[sourceTailMeasure a] w := (Lp.aestronglyMeasurable U).ae_eq_mk
  have hU := ae_jointSpatialSlice_jointInverseFourier F
  refine ⟨w, jointSpatialSlice U, (Lp.aestronglyMeasurable U).stronglyMeasurable_mk.measurable,
    (Lp.memLp U).ae_eq he, ?_, ?_⟩
  · filter_upwards [ae_joint_slice (Lp.memLp U), ae_ae_eq_curry_of_prod he] with t ht h
    exact ht.trans h
  · filter_upwards [hU, ae_joint_slice (Lp.memLp F), ae_ae_eq_curry_of_prod hW.coeFn_toLp]
      with t hUt hFt hF
    rw [hUt, fourier_fourierInv_eq]
    exact hFt.trans hF

private theorem field_test_integral {a : ℝ} {W : ST → ℂ} {U : ℝ → L²}
    (hW : MemLp W 2 (sourceTailMeasure a))
    (hU : ∀ᵐ t ∂ν[a], U t =ᵐ[dx] fun ξ ↦ W (t, ξ)) (f : Tests) :
    Integrable (fun t ↦ (𝓕⁻ (U t : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t)) ν[a] ∧
    (∫ t in Ioi a, (𝓕⁻ (U t : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t)) =
      ∫ z, joinSpacetimeFourierTest f z * W z ∂sourceTailMeasure a := by
  have h₀ : MemLp (fun z ↦ bw[0] z.2 * W z) 2 (sourceTailMeasure a) := by
    simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hW
  have hi := integrable_test_profile (ν := ν[a]) 0 h₀ f
  have he : (fun t ↦ (𝓕⁻ (U t : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t)) =ᵐ[ν[a]]
      fun t ↦ ∫ ξ, joinSpacetimeFourierTest f (t, ξ) * W (t, ξ) := by
    filter_upwards [hU] with t ht
    rw [field_slice_test]
    exact integral_congr_ae (ht.mono fun ξ hξ ↦ congrArg (joinSpacetimeFourierTest f (t, ξ) * ·) hξ)
  exact ⟨hi.integral_prod_left.congr he.symm, (integral_congr_ae he).trans (integral_prod _ hi).symm⟩

/-- The physical field and velocity satisfy the weak identity used by the low
join and, with a joint inverse Fourier representative, by the mixed join.
Both time pairings and the ordinary physical field integrand are integrable. -/
theorem temporal_join_physical_weak_velocity {a : ℝ} {W V w : ST → ℂ}
    {G v u : ℝ → L²}
    (hW : MemLp W 2 (sourceTailMeasure a))
    (hV : MemLp (fun z ↦ bw[-1] z.2 * V z) 2 (sourceTailMeasure a))
    (hG : G =ᵐ[ν[a]] jointSpatialSlice (temporalHnegTwoProfile W))
    (hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun ξ ↦ temporalHnegTwoProfile V (t, ξ))
    (hAC : ∀ b, a ≤ b → AbsolutelyContinuousOnInterval G a b)
    (hDeriv : ∀ᵐ t ∂ν[a], HasDerivAt G (v t) t)
    (hw : MemLp w 2 (sourceTailMeasure a))
    (hu : ∀ᵐ t ∂ν[a], u t =ᵐ[dx] fun x ↦ w (t, x))
    (huF : ∀ᵐ t ∂ν[a], (𝓕 (u t) : L²) =ᵐ[dx] fun ξ ↦ W (t, ξ)) :
    let g := jointSpatialSlice (fun z ↦ bw[-1] z.2 * V z)
    let U := fun t ↦ (𝓕 (u t) : L²)
    (∀ᵐ t ∂ν[a], g t =ᵐ[dx] fun ξ ↦ bw[-1] ξ * V (t, ξ)) ∧
    (∀ f : Tests,
      Integrable (fun t ↦ (𝓕⁻ (U t : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t)) ν[a] ∧
      Integrable (fun t ↦ physicalHnegOneSlice (g t) (joinSpatialTestSlice f t)) ν[a] ∧
      Integrable (fun z ↦ w z * f.val z) (sourceTailMeasure a) ∧
      (∫ z, w z * f.val z ∂sourceTailMeasure a) =
        ∫ t in Ioi a, (𝓕⁻ (U t : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t)) ∧
    ∀ f : Tests, Prod.fst '' tsupport f.val ⊆ Ioi a →
      ((∫ t in Ioi a, (𝓕⁻ (U t : 𝓢'(Space, ℂ)))
          (joinSpatialTestSlice (spacetimeTestDt f) t)) =
          -(∫ t in Ioi a, physicalHnegOneSlice (g t) (joinSpatialTestSlice f t))) ∧
      (∫ z, w z * (spacetimeTestDt f).val z ∂sourceTailMeasure a) =
        -(∫ t in Ioi a, physicalHnegOneSlice (g t) (joinSpatialTestSlice f t)) := by
  intro g U
  have hg := ae_joint_slice (ν := ν[a]) hV
  have hW₂ : MemLp (temporalHnegTwoProfile W) 2 (sourceTailMeasure a) := by
    have hm : Continuous (fun z : ST ↦ (japaneseBracket z.2 ^ (2 : ℕ))⁻¹) :=
      ((lipschitzWith_japaneseBracket.continuous.comp continuous_snd).pow 2).inv₀
        (fun z ↦ pow_ne_zero _ (japaneseBracket_pos z.2).ne')
    refine hW.of_le (hm.aestronglyMeasurable.smul hW.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    rw [temporalHnegTwoProfile, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (one_le_pow₀ (one_le_japaneseBracket _) : 1 ≤ japaneseBracket z.2 ^ (2 : ℕ)))
  have hG₂ : ∀ᵐ t ∂ν[a], G t =ᵐ[dx] fun ξ ↦ bw[-2] ξ * W (t, ξ) := by
    filter_upwards [hG, ae_joint_slice (ν := ν[a]) hW₂] with t h ht
    rw [h]
    simpa only [temporalHnegTwoProfile, zpow_neg, zpow_ofNat, Complex.real_smul] using ht
  have hv₂ : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun ξ ↦ bw[-2] ξ * V (t, ξ) := by
    simpa only [temporalHnegTwoProfile, zpow_neg, zpow_ofNat, Complex.real_smul] using hv
  have htests (f : Tests) :
      Integrable (fun t ↦ (𝓕⁻ (U t : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t)) ν[a] ∧
      Integrable (fun t ↦ physicalHnegOneSlice (g t) (joinSpatialTestSlice f t)) ν[a] ∧
      Integrable (fun z ↦ w z * f.val z) (sourceTailMeasure a) ∧
      (∫ z, w z * f.val z ∂sourceTailMeasure a) =
        ∫ t in Ioi a, (𝓕⁻ (U t : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t) := by
    have hf : MemLp f.val 2 (ν[a].prod dx) :=
      f.property.1.continuous.memLp_of_hasCompactSupport f.property.2
    have hi : Integrable (fun z ↦ w z * f.val z) (ν[a].prod dx) := hw.integrable_mul hf
    refine ⟨(field_test_integral hW huF f).1, (temporal_join_velocity_test hV hg f).1, hi, ?_⟩
    rw [sourceTailMeasure, integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [hu] with t ht
    change (∫ x, w (t, x) * f.val (t, x)) =
      (𝓕⁻ ((𝓕 (u t) : L²) : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t)
    rw [← Lp.fourier_toTemperedDistribution_eq, fourierInv_fourier_eq,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (ht.mono fun x hx ↦ by
      change w (t, x) * f.val (t, x) = joinSpatialTestSlice f t x • u t x
      rw [smul_eq_mul, hx, joinSpatialTestSlice_apply, mul_comm])
  refine ⟨hg, htests, fun f hf ↦ ?_⟩
  have he : (∫ t in Ioi a, (𝓕⁻ (U t : 𝓢'(Space, ℂ)))
      (joinSpatialTestSlice (spacetimeTestDt f) t)) =
      -(∫ t in Ioi a, physicalHnegOneSlice (g t) (joinSpatialTestSlice f t)) := by
    rw [(field_test_integral hW huF (spacetimeTestDt f)).2,
      (temporal_join_velocity_test hV hg f).2]
    exact (temporal_join_fourier_weak_velocity hW hV hG₂ hv₂ hAC hDeriv f hf).2.2
  exact ⟨he, (htests (spacetimeTestDt f)).2.2.2.trans he⟩

/-- Remove the scheduled weight at threshold twice the base threshold.
The resulting field has order zero and the velocity has order minus one on
the whole open tail. The field only needs the weighted membership supplied
by the temporal estimate. -/
theorem temporal_scheduled_join_memLp {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {W V : ST → ℂ} (hVm : Measurable V)
    (hW : MemLp (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 0 W)
      2 (sourceTailMeasure a))
    (hV : MemLp (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 1 V)
      2 (sourceTailMeasure a)) :
    MemLp W 2 (sourceTailMeasure a) ∧
    MemLp (fun z ↦ bw[-1] z.2 * V z) 2 (sourceTailMeasure a) := by
  constructor
  · let weight := fun z : ST ↦
      smoothScheduleWeight hSchedule t K (100 * δ) h δ (2 * C_b) z.1 (japaneseBracket z.2)
    obtain ⟨hm, hp⟩ := measurable_pos_smooth_schedule_thresholdWeight ht hSchedule K
      (100 * δ) h δ (2 * C_b)
    change Measurable weight at hm
    change ∀ z, 0 < weight z at hp
    have he : sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 0 W =
        fun z ↦ weight z • W z := by
      funext z
      simp only [weight, sourceTemporalWeightedProfile, pow_zero, mul_one]
    have hweighted : MemLp (fun z ↦ weight z • W z) 2 (sourceTailMeasure a) := he ▸ hW
    have hmW : AEStronglyMeasurable W (sourceTailMeasure a) :=
      (hm.inv.aestronglyMeasurable.smul hweighted.aestronglyMeasurable).congr
        (.of_forall fun z ↦ inv_smul_smul₀ (hp z).ne' (W z))
    apply hweighted.of_le hmW
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := a)))] with z hz
    have hω : 1 ≤ weight z :=
      (smoothScheduleWeight_mem_Icc hSchedule ht (mul_nonneg (by norm_num) hδ)
        hδ (ha.trans hz.le)).1
    change ‖W z‖ ≤ ‖weight z • W z‖
    rw [norm_smul, Real.norm_of_nonneg (hp z).le]
    exact le_mul_of_one_le_left (norm_nonneg _) hω
  · simpa only [zpow_neg, zpow_one, Complex.real_smul] using
      memLp_join_localized_velocity hSchedule ht hh hδ ha hVm hV

/-- Decode the weighted field and velocity returned by the scheduled temporal
estimate. The reconstructed slices furnish the low and mixed weak time
identities, and the raw velocity has the Bessel-weighted membership used in
the spatial bracket. -/
theorem exists_temporal_scheduled_join_velocity
    {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {W V : ST → ℂ} {G v : ℝ → L²} (hVm : Measurable V)
    (hW : MemLp (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 0 W)
      2 (sourceTailMeasure a))
    (hV : MemLp (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 1 V)
      2 (sourceTailMeasure a))
    (hG : G =ᵐ[ν[a]] jointSpatialSlice (temporalHnegTwoProfile W))
    (hv : ∀ᵐ t ∂ν[a], v t =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V (t, ξ))
    (hAC : ∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval G l r)
    (hDeriv : ∀ᵐ t ∂ν[a], HasDerivAt G (v t) t) :
    let P := fun z : ST ↦ bw[-1] z.2 * V z
    MemLp W 2 (sourceTailMeasure a) ∧ MemLp P 2 (sourceTailMeasure a) ∧
    ∃ (w : ST → ℂ) (u g : ℝ → L²),
      let U := fun t ↦ (𝓕 (u t) : L²)
      Measurable w ∧ MemLp w 2 (sourceTailMeasure a) ∧
      (∀ᵐ t ∂ν[a], u t =ᵐ[dx] fun x ↦ w (t, x)) ∧
      (∀ᵐ t ∂ν[a], U t =ᵐ[dx] fun ξ ↦ W (t, ξ)) ∧
      (∀ᵐ t ∂ν[a], g t =ᵐ[dx] fun ξ ↦ P (t, ξ)) ∧
      (∀ f : Tests,
        Integrable (fun t ↦ (𝓕⁻ (U t : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t)) ν[a] ∧
        Integrable (fun t ↦ physicalHnegOneSlice (g t) (joinSpatialTestSlice f t)) ν[a] ∧
        Integrable (fun z ↦ w z * f.val z) (sourceTailMeasure a)) ∧
      ∀ f : Tests, Prod.fst '' tsupport f.val ⊆ Ioi a →
        ((∫ t in Ioi a, (𝓕⁻ (U t : 𝓢'(Space, ℂ)))
            (joinSpatialTestSlice (spacetimeTestDt f) t)) =
            -(∫ t in Ioi a, physicalHnegOneSlice (g t) (joinSpatialTestSlice f t))) ∧
        (∫ z, w z * (spacetimeTestDt f).val z ∂sourceTailMeasure a) =
          -(∫ t in Ioi a, physicalHnegOneSlice (g t) (joinSpatialTestSlice f t)) := by
  intro P
  obtain ⟨hW₀, hV₁⟩ := temporal_scheduled_join_memLp hSchedule ht hh hδ ha hVm hW hV
  obtain ⟨w, u, hwm, hw, hu, huF⟩ := exists_temporal_join_physical_field hW₀
  obtain ⟨hg, htests, hweak⟩ := temporal_join_physical_weak_velocity hW₀ hV₁ hG hv
    (fun b hb ↦ hAC a b le_rfl hb) hDeriv hw hu huF
  refine ⟨hW₀, hV₁, w, u, jointSpatialSlice P, hwm, hw, hu, huF, hg, ?_, hweak⟩
  intro f
  obtain ⟨hU, hg, hw, _⟩ := htests f
  exact ⟨hU, hg, hw⟩

end NLW
