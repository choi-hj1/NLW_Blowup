module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Ring

/-! # An integrated energy inequality on three-dimensional Euclidean space -/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace NLW

local notation "𝕏" => EuclideanSpace ℝ (Fin 3)

private theorem continuous_slice {f : ℝ → 𝕏 → ℝ} {s : Set ℝ}
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ (Set.univ : Set 𝕏)))
    {t : ℝ} (ht : t ∈ s) : Continuous (f t) :=
  continuousOn_univ.mp (hf.uncurry_left t ht)

private theorem integrable_slice {f : 𝕏 → ℝ} {K : Set 𝕏}
    (hf : Continuous f) (hK : IsCompact K) (hzero : ∀ x ∉ K, f x = 0) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK (fun x hx ↦
      by_contradiction fun h ↦ (mem_support.mp hx) (hzero x h)))

/-- Time differentiation commutes with spatial integration when the density and its time
derivative are jointly continuous and supported in one compact spatial set. -/
theorem hasDerivAt_spatial_integral {a d t : ℝ} {K : Set 𝕏} {e q : ℝ → 𝕏 → ℝ}
    (ht : t ∈ Ioo a d) (hK : IsCompact K)
    (he : ContinuousOn (Function.uncurry e) (Icc a d ×ˢ (Set.univ : Set 𝕏)))
    (hq : ContinuousOn (Function.uncurry q) (Icc a d ×ˢ (Set.univ : Set 𝕏)))
    (heK : ∀ s ∈ Ioo a d, ∀ x ∉ K, e s x = 0)
    (hqK : ∀ s ∈ Ioo a d, ∀ x ∉ K, q s x = 0)
    (hderiv : ∀ s ∈ Ioo a d, ∀ x, HasDerivAt (e · x) (q s x) s) :
    HasDerivAt (fun s ↦ ∫ x, e s x) (∫ x, q t x) t := by
  have hqn : ContinuousOn (fun z : ℝ × 𝕏 ↦ ‖q z.1 z.2‖) (Icc a d ×ˢ K) :=
    (continuous_norm.comp_continuousOn hq).mono (prod_mono_right (subset_univ K))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).bddAbove_image hqn
  have htime : Ioo a d ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hei : ∀ s ∈ Ioo a d, Integrable (e s) := fun s hs ↦
    integrable_slice (continuous_slice he (Ioo_subset_Icc_self hs)) hK (heK s hs)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := K.indicator (fun _ ↦ B)) htime
    (eventually_of_mem htime fun s hs ↦ (hei s hs).aestronglyMeasurable) (hei t ht)
    (continuous_slice hq (Ioo_subset_Icc_self ht)).aestronglyMeasurable ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x s hs ↦ by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have hz : (s, x) ∈ Icc a d ×ˢ K := ⟨Ioo_subset_Icc_self hs, hx⟩
        exact mem_upperBounds.mp hB _ (mem_image_of_mem _ hz)
      · simp only [indicator_of_notMem hx, hqK s hs x hx, norm_zero, le_refl]
  · exact (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  · exact Eventually.of_forall fun x s hs ↦ hderiv s hs x

/-- The spatial integral of the directional derivative of a differentiable, compactly
supported scalar field vanishes when the derivative is integrable. -/
theorem integral_directional_derivative_eq_zero {f : 𝕏 → ℝ} (v : 𝕏)
    (hf : Differentiable ℝ f) (hfc : HasCompactSupport f)
    (hfi : Integrable (fun x ↦ fderiv ℝ f x v)) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  have hconst : Differentiable ℝ (fun _ : 𝕏 ↦ (1 : ℝ)) := differentiable_const 1
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ ↦ 1) (g := f) (v := v) (μ := volume)
      (by simpa only [fderiv_const_apply, zero_apply, zero_mul, Pi.zero_def] using
        (integrable_zero 𝕏 ℝ volume))
      (by simpa only [one_mul] using hfi)
      (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport hfc)
      (fun x _ ↦ hconst x) (fun x _ ↦ hf x))

/-- A compactly supported continuously differentiable flux has integrable directional
derivatives. -/
theorem integrable_directional_derivative {f : 𝕏 → ℝ} (v : 𝕏)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (fun x ↦ fderiv ℝ f x v) :=
  ((hf.continuous_fderiv_apply one_ne_zero).comp
    (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ v)

private theorem spatial_integral_le_of_divergence {C : ℝ} {e q : 𝕏 → ℝ}
    {F : Fin 3 → 𝕏 → ℝ} (he : Integrable e) (hq : Integrable q)
    (hF : ∀ i, Differentiable ℝ (F i)) (hFK : ∀ i, HasCompactSupport (F i))
    (hFi : ∀ i, Integrable
      (fun x ↦ fderiv ℝ (F i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)))
    (hineq : ∀ x, q x ≤
      (∑ i, fderiv ℝ (F i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) + C * e x) :
    (∫ x, q x) ≤ C * ∫ x, e x := by
  have hdivi : Integrable (fun x ↦
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hFi i
  have hdiv : (∫ x, ∑ i, fderiv ℝ (F i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hFi i)]
    apply Finset.sum_eq_zero
    exact fun i _ ↦ integral_directional_derivative_eq_zero _ (hF i) (hFK i) (hFi i)
  calc
    (∫ x, q x) ≤ ∫ x, (∑ i, fderiv ℝ (F i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) +
        C * e x :=
      integral_mono hq (hdivi.add (he.const_mul C)) hineq
    _ = C * ∫ x, e x := by
      rw [integral_add hdivi (he.const_mul C), hdiv, zero_add, integral_const_mul]

/-- A nonnegative density that starts at zero and obeys a differential inequality
with a divergence flux and a linear growth term vanishes on the time interval.
The flux is given by its scalar components in the standard orthonormal basis.
The larger interval supplies open time neighborhoods for differentiating the spatial integral. -/
theorem weighted_energy_eq_zero {a b d C : ℝ} {K : Set 𝕏} {e q : ℝ → 𝕏 → ℝ}
    (F : ℝ → Fin 3 → 𝕏 → ℝ) (ha : a < 0) (hd : b < d) (hK : IsCompact K)
    (he : ContinuousOn (Function.uncurry e) (Icc a d ×ˢ (Set.univ : Set 𝕏)))
    (hq : ContinuousOn (Function.uncurry q) (Icc a d ×ˢ (Set.univ : Set 𝕏)))
    (heK : ∀ t ∈ Ioo a d, ∀ x ∉ K, e t x = 0)
    (hqK : ∀ t ∈ Ioo a d, ∀ x ∉ K, q t x = 0)
    (hderiv : ∀ t ∈ Ioo a d, ∀ x, HasDerivAt (e · x) (q t x) t)
    (hF : ∀ t ∈ Ico 0 b, ∀ i, Differentiable ℝ (F t i))
    (hFK : ∀ t ∈ Ico 0 b, ∀ i, HasCompactSupport (F t i))
    (hFi : ∀ t ∈ Ico 0 b, ∀ i, Integrable
      (fun x ↦ fderiv ℝ (F t i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)))
    (hnonneg : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ e t x)
    (hinit : ∀ x, e 0 x = 0)
    (hineq : ∀ t ∈ Ico 0 b, ∀ x,
      q t x ≤ (∑ i, fderiv ℝ (F t i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) + C * e t x) :
    ∀ t ∈ Icc 0 b, ∀ x, e t x = 0 := by
  let E : ℝ → ℝ := fun t ↦ ∫ x, e t x
  have hsub : Icc (0 : ℝ) b ⊆ Ioo a d := fun _ ht ↦
    ⟨ha.trans_le ht.1, ht.2.trans_lt hd⟩
  have hEderiv : ∀ t ∈ Icc 0 b, HasDerivAt E (∫ x, q t x) t :=
    fun _ ht ↦ hasDerivAt_spatial_integral (hsub ht) hK he hq heK hqK hderiv
  have hinitE : E 0 = 0 := by simp only [E, hinit, integral_zero]
  have hEi : ∀ t ∈ Icc 0 b, Integrable (e t) := fun t ht ↦
    integrable_slice (continuous_slice he (Ioo_subset_Icc_self (hsub ht))) hK (heK t (hsub ht))
  have hdiff : ∀ t ∈ Ico (0 : ℝ) b, (∫ x, q t x) ≤ C * E t := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have hqi : Integrable (q t) :=
      integrable_slice (continuous_slice hq (Ioo_subset_Icc_self (hsub ht'))) hK (hqK t (hsub ht'))
    exact spatial_integral_le_of_divergence (hEi t ht') hqi (hF t ht) (hFK t ht)
      (hFi t ht) (hineq t ht)
  have hEbound : ∀ t ∈ Icc (0 : ℝ) b, E t ≤ gronwallBound 0 C 0 (t - 0) := by
    apply le_gronwallBound_of_liminf_deriv_right_le (f' := fun t ↦ ∫ x, q t x)
    · exact fun t ht ↦ (hEderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht _ hr ↦
        (hEderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt.liminf_right_slope_le hr
    · exact hinitE.le
    · simpa only [add_zero] using hdiff
  intro t ht x
  have hEzero : E t = 0 :=
    le_antisymm ((gronwallBound_ε0_δ0 C (t - 0)) ▸ hEbound t ht)
      (integral_nonneg (hnonneg t ht))
  have hae := (integral_eq_zero_iff_of_nonneg (hnonneg t ht) (hEi t ht)).mp hEzero
  exact congrFun (((continuous_slice he (Ioo_subset_Icc_self (hsub ht))).ae_eq_iff_eq
    volume continuous_zero).mp hae) x

/-- A nonnegative compactly supported density satisfying the divergence and growth
inequality on the interior of a finite time interval vanishes if it starts at zero.
Joint continuity on the closed cylinder suffices at both time endpoints. -/
theorem weighted_energy_eq_zero_of_interior {b C : ℝ} {K : Set 𝕏} {e q : ℝ → 𝕏 → ℝ}
    (F : ℝ → Fin 3 → 𝕏 → ℝ) (hK : IsCompact K)
    (he : ContinuousOn (Function.uncurry e) (Icc 0 b ×ˢ (Set.univ : Set 𝕏)))
    (hq : ContinuousOn (Function.uncurry q) (Icc 0 b ×ˢ (Set.univ : Set 𝕏)))
    (heK : ∀ t ∈ Icc 0 b, ∀ x ∉ K, e t x = 0)
    (hqK : ∀ t ∈ Icc 0 b, ∀ x ∉ K, q t x = 0)
    (hderiv : ∀ t ∈ Ioo 0 b, ∀ x, HasDerivAt (e · x) (q t x) t)
    (hF : ∀ t ∈ Ioo 0 b, ∀ i, Differentiable ℝ (F t i))
    (hFK : ∀ t ∈ Ioo 0 b, ∀ i, HasCompactSupport (F t i))
    (hFi : ∀ t ∈ Ioo 0 b, ∀ i, Integrable
      (fun x ↦ fderiv ℝ (F t i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)))
    (hnonneg : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ e t x)
    (hinit : ∀ x, e 0 x = 0)
    (hineq : ∀ t ∈ Ioo 0 b, ∀ x,
      q t x ≤ (∑ i, fderiv ℝ (F t i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) + C * e t x) :
    ∀ t ∈ Icc 0 b, ∀ x, e t x = 0 := by
  let E : ℝ → ℝ := fun t ↦ ∫ x, e t x
  have hEcont : ContinuousOn E (Icc 0 b) :=
    continuousOn_integral_of_compact_support hK he (fun t x ht hx ↦ heK t ht x hx)
  have hEderiv (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt E (∫ x, q t x) t :=
    hasDerivAt_spatial_integral ht hK he hq (fun s hs ↦ heK s (Ioo_subset_Icc_self hs))
      (fun s hs ↦ hqK s (Ioo_subset_Icc_self hs)) hderiv
  have hEi (t : ℝ) (ht : t ∈ Icc 0 b) : Integrable (e t) :=
    integrable_slice (continuous_slice he ht) hK (heK t ht)
  have hdiff (t : ℝ) (ht : t ∈ Ioo 0 b) : (∫ x, q t x) ≤ C * E t := by
    have ht' := Ioo_subset_Icc_self ht
    have hqi := integrable_slice (continuous_slice hq ht') hK (hqK t ht')
    exact spatial_integral_le_of_divergence (hEi t ht') hqi (hF t ht) (hFK t ht)
      (hFi t ht) (hineq t ht)
  have hanti : AntitoneOn (fun t ↦ Real.exp (-C * t) * E t) (Icc 0 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
      (f' := fun t ↦ Real.exp (-C * t) * (-C) * E t + Real.exp (-C * t) * (∫ x, q t x))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hEcont) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-C * s))
          (Real.exp (-C * t) * (-C)) t := by
        simpa only [mul_one, id_eq] using ((hasDerivAt_id t).const_mul (-C)).exp
      exact (hexp.mul (hEderiv t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      calc
        Real.exp (-C * t) * (-C) * E t + Real.exp (-C * t) * (∫ x, q t x) =
            Real.exp (-C * t) * ((∫ x, q t x) - C * E t) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hdiff t ht))
  intro t ht x
  have hinitE : E 0 = 0 := by simp only [E, hinit, integral_zero]
  have hEzero : E t = 0 := by
    have hprod : Real.exp (-C * t) * E t ≤ 0 := by
      simpa only [hinitE, mul_zero] using hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    exact le_antisymm (nonpos_of_mul_nonpos_right hprod (Real.exp_pos _))
      (integral_nonneg (hnonneg t ht))
  have hae := (integral_eq_zero_iff_of_nonneg (hnonneg t ht) (hEi t ht)).mp hEzero
  exact congrFun (((continuous_slice he ht).ae_eq_iff_eq volume continuous_zero).mp hae) x

end NLW

end
