module

public import NLW.Radial.PrincipalSmallFamily
public import NLW.Radial.PrincipalSmallGeometry

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiplication by the density on `L²`

Proposition 5.7, step 1 of the proof (the conjugation by `ρ_c ^ (1 / 2)`), and Lemma B.1(iii). When
the density and its inverse are bounded, the multiplications by them are bounded operators, and
their derivatives along the flows are given by the logarithmic derivatives of the density. These two
bounds are only used to define the conjugated averages; the estimates depend on the logarithmic
derivatives.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace NLW

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Multiplications by uniformly bounded functions tending to zero at every point
tend to zero strongly. -/
theorem tendsto_smallMul_zero {β : Type*} {l : Filter β} [l.IsCountablyGenerated]
    {g : β → X → ℝ} {C : ℝ} (hg : ∀ t, SmallBounded (g t) C)
    (h : ∀ x, Tendsto (fun t => g t x) l (𝓝 0)) (u : Lp ℝ 2 μ) :
    Tendsto (fun t => smallMul μ (hg t) u) l (𝓝 0) := by
  have hn (t : β) : ‖smallMul μ (hg t) u‖ ^ 2 = ∫ x, (g t x * u x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [smallMul_ae (hg t) u] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hm : Measurable u := (Lp.stronglyMeasurable u).measurable
  have h₁ : Tendsto (fun t => ∫ x, (g t x * u x) ^ 2 ∂μ) l (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C ^ 2 * (u x) ^ 2)
      (Eventually.of_forall fun t =>
        (((hg t).measurable.mul hm).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun x => ?_)
      ((Lp.memLp u).integrable_sq.const_mul _) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hg t).bound x) 2
    · simpa only [zero_mul, zero_pow two_ne_zero] using ((h x).mul_const (u x)).pow 2
  rw [integral_zero] at h₁
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h₂ := h₁.sqrt
  rw [Real.sqrt_zero] at h₂
  refine h₂.congr fun t => ?_
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

variable [TopologicalSpace X] [BorelSpace X] [R1Space X] [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop]

/-- The product rule on `L²` for a bounded coefficient with a bounded derivative along
the orbits. -/
theorem hasDerivAt_smallMul (φ : SmallPointFlow X μ) {a a' : X → ℝ} {C C' : ℝ}
    (ha : SmallBounded a C) (ha' : SmallBounded a' C')
    (hd : ∀ x t, HasDerivAt (fun t => a (φ.map t x)) (a' (φ.map t x)) t) {u v : Lp ℝ 2 μ}
    (hu : HasDerivAt (fun t => φ.lpFlow.act t u) v 0) :
    HasDerivAt (fun t => φ.lpFlow.act t (smallMul μ ha u))
      (smallMul μ ha v + smallMul μ ha' u) 0 := by
  have hφ (t : ℝ) : Measurable (φ.map t) := (φ.measurePreserving t).measurable
  have hat (t : ℝ) : SmallBounded (fun x => a (φ.map t x)) C :=
    ⟨ha.measurable.comp (hφ t), fun x => ha.bound _⟩
  have hlip (t : ℝ) (x : X) : |a (φ.map t x) - a x| ≤ C' * |t| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
      (fun s _ => (hd x s).hasDerivWithinAt) (fun s _ => ha'.bound (φ.map s x)) convex_univ
      (mem_univ 0) (mem_univ t)
    rwa [φ.map_zero, sub_zero] at h
  let g : ℝ → X → ℝ := fun t x => t⁻¹ * (a (φ.map t x) - a x) - a' x
  have hg (t : ℝ) : SmallBounded (g t) (2 * C') := by
    refine ⟨(((ha.measurable.comp (hφ t)).sub ha.measurable).const_mul _).sub ha'.measurable,
      fun x => ?_⟩
    have hC : 0 ≤ C' := (abs_nonneg _).trans (ha'.bound x)
    have h₁ : |t⁻¹ * (a (φ.map t x) - a x)| ≤ C' := by
      rcases eq_or_ne t 0 with rfl | ht
      · rwa [inv_zero, zero_mul, abs_zero]
      · rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 ht), mul_comm]
        exact hlip t x
    exact (abs_sub _ _).trans ((add_le_add h₁ (ha'.bound x)).trans_eq (two_mul C').symm)
  have hg₀ (x : X) : Tendsto (fun t => g t x) (𝓝[≠] 0) (𝓝 0) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.1 (hd x 0)
    simp only [zero_add, φ.map_zero, smul_eq_mul] at h
    simpa only [sub_self] using h.sub_const (a' x)
  have hu' := hasDerivAt_iff_tendsto_slope_zero.1 hu
  simp only [zero_add, φ.lpFlow.act_zero] at hu'
  have hact (t : ℝ) (w : Lp ℝ 2 μ) :
      φ.lpFlow.act t (smallMul μ ha w) = smallMul μ (hat t) (φ.lpFlow.act t w) := by
    apply Lp.ext
    filter_upwards [φ.lpFlow_ae t (smallMul μ ha w), smallMul_ae (hat t) (φ.lpFlow.act t w),
      φ.lpFlow_ae t w, (φ.measurePreserving t).quasiMeasurePreserving.ae_eq_comp (smallMul_ae ha w)]
      with x h₁ h₂ h₃ h₄
    rw [h₂, h₃]
    exact h₁.trans h₄
  have hsplit (t : ℝ) (w : Lp ℝ 2 μ) : t⁻¹ • (smallMul μ (hat t) w - smallMul μ ha w) =
      smallMul μ (hg t) w + smallMul μ ha' w := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul t⁻¹ (smallMul μ (hat t) w - smallMul μ ha w),
      Lp.coeFn_sub (smallMul μ (hat t) w) (smallMul μ ha w), smallMul_ae (hat t) w,
      smallMul_ae ha w, Lp.coeFn_add (smallMul μ (hg t) w) (smallMul μ ha' w),
      smallMul_ae (hg t) w, smallMul_ae ha' w] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, h₅, Pi.add_apply, h₆, h₇, smul_eq_mul]
    ring
  refine hasDerivAt_iff_tendsto_slope_zero.2 ?_
  simp only [zero_add, φ.lpFlow.act_zero]
  have hC₀ : 0 ≤ max C 0 := le_max_right _ _
  have h₁ : Tendsto (fun t : ℝ => smallMul μ (hat t) (t⁻¹ • (φ.lpFlow.act t u - u) - v))
      (𝓝[≠] 0) (𝓝 0) := by
    have h₂ := (tendsto_iff_norm_sub_tendsto_zero.1 hu').const_mul (max C 0)
    rw [mul_zero] at h₂
    refine squeeze_zero_norm (fun t => ?_) h₂
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_smallMul_le (μ := μ)
      ⟨(hat t).1, fun x => ((hat t).2 x).trans (le_max_left _ _)⟩ hC₀) _
  have h₂ : Tendsto (fun t : ℝ => t • (smallMul μ (hg t) v + smallMul μ ha' v))
      (𝓝[≠] 0) (𝓝 0) := by
    have h₃ := (tendsto_smallMul_zero hg hg₀ v).add_const (smallMul μ ha' v)
    have h₄ : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul] using h₄.smul h₃
  have h₃ := ((h₁.add h₂).add (tendsto_smallMul_zero hg hg₀ u)).add_const
    (smallMul μ ha v + smallMul μ ha' u)
  simp only [add_zero, zero_add] at h₃
  refine h₃.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h₄ : t • (smallMul μ (hg t) v + smallMul μ ha' v) =
      smallMul μ (hat t) v - smallMul μ ha v := by
    rw [← hsplit, smul_inv_smul₀ ht]
  have h₅ : smallMul μ (hg t) u = t⁻¹ • (smallMul μ (hat t) u - smallMul μ ha u) -
      smallMul μ ha' u := by rw [hsplit, add_sub_cancel_right]
  rw [h₄, h₅, hact, map_sub, map_smul, map_sub]
  simp only [smul_sub]
  abel

variable {ι : Type*} (G : SmallGeometry ι X μ) {C C' : ℝ}

/-- The multiplications by the density and its inverse. -/
theorem SmallGeometry.smallDensity (hG : 0 ≤ G.bound) (hpos : ∀ x, 0 < G.density x)
    (hω : SmallBounded G.density C) (hω' : SmallBounded (fun x => (G.density x)⁻¹) C') :
    SmallDensity G.frame (smallMul μ hω) (smallMul μ hω') := by
  have hprod {a : X → ℝ} {D : ℝ} (ha : SmallBounded a D) (i : ι) :
      SmallBounded (fun x => G.logDeriv i x * a x) (G.bound * D) :=
    ⟨(G.bounded i).measurable.mul ha.measurable, fun x => by
      rw [abs_mul]
      exact mul_le_mul ((G.bounded i).bound x) (ha.bound x) (abs_nonneg _) hG⟩
  have hneg {a : X → ℝ} {D : ℝ} (ha : SmallBounded a D) (i : ι) :
      SmallBounded (fun x => -(G.logDeriv i x * a x)) (G.bound * D) :=
    ⟨(hprod ha i).measurable.neg, fun x => by
      rw [abs_neg]
      exact (hprod ha i).bound x⟩
  refine ⟨smallMul_symm hω, smallMul_symm hω', fun i u v hu => ?_, fun i u v hu => ?_,
    fun i u => smallMul_comm hω (G.bounded i) u, fun i u => smallMul_comm hω' (G.bounded i) u⟩
  · refine (hasDerivAt_smallMul (G.flow i) hω (hprod hω i) (G.hasDerivAt_density i)
      hu).congr_deriv ?_
    congr 1
    apply Lp.ext
    filter_upwards [smallMul_ae (hprod hω i) u, smallMul_ae (G.bounded i) (smallMul μ hω u),
      smallMul_ae hω u] with x h₁ h₂ h₃
    change _ = smallMul μ (G.bounded i) (smallMul μ hω u) x
    rw [h₁, h₂, h₃, mul_assoc]
  · have hd (x : X) (t : ℝ) : HasDerivAt (fun t => (G.density ((G.flow i).map t x))⁻¹)
        (-(G.logDeriv i ((G.flow i).map t x) * (G.density ((G.flow i).map t x))⁻¹)) t := by
      have h := (hpos ((G.flow i).map t x)).ne'
      refine ((G.hasDerivAt_density i x t).fun_inv h).congr_deriv ?_
      field_simp
    refine (hasDerivAt_smallMul (G.flow i) hω' (hneg hω' i) hd hu).congr_deriv ?_
    rw [sub_eq_add_neg]
    congr 1
    apply Lp.ext
    filter_upwards [smallMul_ae (hneg hω' i) u, Lp.coeFn_neg (G.frame.weight i (smallMul μ hω' u)),
      smallMul_ae (G.bounded i) (smallMul μ hω' u), smallMul_ae hω' u] with x h₁ h₂ h₃ h₄
    have h₅ : G.frame.weight i (smallMul μ hω' u) x =
        G.logDeriv i x * smallMul μ hω' u x := h₃
    rw [h₁, h₂, Pi.neg_apply, h₅, h₄, neg_mul, mul_assoc]

omit [TopologicalSpace X] [BorelSpace X] [R1Space X] [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] in
/-- Conjugation by the density changes the composition with a measure-preserving map
by the relative change of the density. -/
theorem norm_smallMul_comp_sub_le {g : X → X} (hg : MeasurePreserving g μ μ) {a b : X → ℝ}
    (ha : SmallBounded a C) (hb : SmallBounded b C') {L : ℝ}
    (h : ∀ x, |a x * b (g x) - 1| ≤ L) (u : Lp ℝ 2 μ) :
    ‖smallMul μ ha (Lp.compMeasurePreservingₗᵢ ℝ g hg (smallMul μ hb u)) -
      Lp.compMeasurePreservingₗᵢ ℝ g hg u‖ ≤ L * ‖u‖ := by
  let T := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ g hg
  have hc : ∀ᵐ x ∂μ, ‖(smallMul μ ha (T (smallMul μ hb u)) - T u) x‖ ≤ L * ‖T u x‖ := by
    filter_upwards [Lp.coeFn_sub (smallMul μ ha (T (smallMul μ hb u))) (T u),
      smallMul_ae ha (T (smallMul μ hb u)), Lp.coeFn_compMeasurePreserving (smallMul μ hb u) hg,
      Lp.coeFn_compMeasurePreserving u hg, hg.quasiMeasurePreserving.ae_eq_comp (smallMul_ae hb u)]
      with x h₁ h₂ h₃ h₄ h₅
    have h₆ : T (smallMul μ hb u) x = b (g x) * u (g x) := h₃.trans h₅
    have h₇ : T u x = u (g x) := h₄
    rw [h₁, Pi.sub_apply, h₂, h₆, h₇, show a x * (b (g x) * u (g x)) - u (g x) =
      (a x * b (g x) - 1) * u (g x) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
  have := Lp.norm_le_mul_norm_of_ae_le_mul hc
  rwa [T.norm_map] at this

end NLW
