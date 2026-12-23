module

public import NLW.Scalar.SingleBandExclusion
import NLW.Scalar.AxisCrossing
import NLW.Scalar.OrientedGrowth
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Growth along controlled torus rays in a positive band

The controlled field determines the integrated magnitude law for absolutely
continuous paths in the band. Pointwise regional estimates and a Cartesian
velocity cone give oriented control growth and exclude stationary measures.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

private theorem ac_comp_of_contDiffAt_on_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {f : E → ℝ} {a b : ℝ}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hf : ∀ q ∈ x '' uIcc a b, ContDiffAt ℝ 1 f q) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (x t)) a b := by
  have hloc : LocallyLipschitzOn (x '' uIcc a b) f := by
    intro q hq
    obtain ⟨L, W, hW, hL⟩ := (hf q hq).exists_lipschitzOnWith
    exact ⟨L, W, mem_nhdsWithin_of_mem_nhds hW, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hx.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The logarithmic magnitude of an admissible torus ray has the controlled
rate almost everywhere and is absolutely continuous on each compact interval. -/
theorem torus_band_log_magnitude_ac_and_ae_hasDerivAt
    {K U : Set (TorusRayPhase E)} {k m : TorusRayPhase E → ℝ} {freq : ℝ × ℝ}
    {δ M C : ℝ} {x : ℝ → TorusRayPhase E} {v : ℝ → ℝ}
    (hpath : single_band_admissible_path K k M C (torusRayVelocity k m freq δ) x v)
    (hU : IsOpen U) (hKU : K ⊆ U) (hk : ContDiffOn ℝ 1 k U) (hm : ContDiffOn ℝ 1 m U)
    (hkh : torus_ray_pos_homogeneous k) :
    (∀ a b, AbsolutelyContinuousOnInterval (fun s ↦ Real.log (k (x s))) a b) ∧
      ∀ᵐ s ∂volume, HasDerivAt (fun t ↦ Real.log (k (x t)))
        ((δ + torusRayError k m freq (x s)) * v s) s := by
  obtain ⟨hx, hmag, _, hac, hd, _⟩ := hpath
  have hnear (t : ℝ) : U ∈ 𝓝 (x t) := hU.mem_nhds (hKU (hx (mem_univ t)))
  have hpos (t : ℝ) : 0 < k (x t) := zero_lt_one.trans_le (hmag t).1
  constructor
  · intro a b
    apply ac_comp_of_contDiffAt_on_image (f := fun q ↦ Real.log (k q)) (hac a b)
    rintro _ ⟨t, _, rfl⟩
    exact (hk.contDiffAt (hnear t)).log (hpos t).ne'
  · filter_upwards [hd] with t ht
    exact (hasDerivAt_torus_ray_magnitude_log freq hkh
      ((hk.contDiffAt (hnear t)).differentiableAt one_ne_zero)
      ((hm.contDiffAt (hnear t)).differentiableAt one_ne_zero) (hpos t) ht).2

/-- The integral of the actual logarithmic rate equals the logarithm of the
endpoint magnitude ratio, for either order of the endpoints. -/
theorem torus_band_log_magnitude_ratio_eq_integral
    {K U : Set (TorusRayPhase E)} {k m : TorusRayPhase E → ℝ} {freq : ℝ × ℝ}
    {δ M C : ℝ} {x : ℝ → TorusRayPhase E} {v : ℝ → ℝ}
    (hpath : single_band_admissible_path K k M C (torusRayVelocity k m freq δ) x v)
    (hU : IsOpen U) (hKU : K ⊆ U) (hk : ContDiffOn ℝ 1 k U) (hm : ContDiffOn ℝ 1 m U)
    (hkh : torus_ray_pos_homogeneous k) (a b : ℝ) :
    Real.log (k (x b) / k (x a)) =
      ∫ s in a..b, (δ + torusRayError k m freq (x s)) * v s := by
  obtain ⟨hac, hd⟩ := torus_band_log_magnitude_ac_and_ae_hasDerivAt hpath hU hKU hk hm hkh
  have hpos (t : ℝ) : 0 < k (x t) := zero_lt_one.trans_le (hpath.2.1 t).1
  rw [Real.log_div (hpos b).ne' (hpos a).ne', ← (hac a b).integral_deriv_eq_sub]
  exact intervalIntegral.integral_congr_ae (hd.mono fun _ ht _ ↦ ht.deriv)

/-- Magnitude evolves by the exponential of the integrated controlled rate. -/
theorem torus_band_magnitude_eq_mul_exp
    {K U : Set (TorusRayPhase E)} {k m : TorusRayPhase E → ℝ} {freq : ℝ × ℝ}
    {δ M C : ℝ} {x : ℝ → TorusRayPhase E} {v : ℝ → ℝ}
    (hpath : single_band_admissible_path K k M C (torusRayVelocity k m freq δ) x v)
    (hU : IsOpen U) (hKU : K ⊆ U) (hk : ContDiffOn ℝ 1 k U) (hm : ContDiffOn ℝ 1 m U)
    (hkh : torus_ray_pos_homogeneous k) (a b : ℝ) :
    k (x b) = k (x a) * Real.exp (∫ s in a..b, (δ + torusRayError k m freq (x s)) * v s) := by
  have hpos (t : ℝ) : 0 < k (x t) := zero_lt_one.trans_le (hpath.2.1 t).1
  rw [← torus_band_log_magnitude_ratio_eq_integral hpath hU hKU hk hm hkh a b,
    Real.exp_log (div_pos (hpos b) (hpos a)), mul_div_cancel₀ _ (hpos a).ne']


/-- Pointwise orientation, escape, and primitive estimates in Cartesian torus
coordinates. The position component vanishes at the center. Near it the
velocity cone and the Cartesian formula for the cosine control crossings.
The remaining estimates concern the vector field on the indicated regions
and hold for every allowed control. -/
structure TorusBandGeometry (K : Set (TorusRayPhase E))
    (Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E) (C : ℝ) where
  /-- Radial direction cosine, defined off the center. -/
  cosine : TorusRayPhase E → ℝ
  /-- Radial escape coordinate, defined off the center. -/
  escape : TorusRayPhase E → ℝ
  /-- Bounded signed-time primitive on the region above the escape threshold. -/
  primitive : TorusRayPhase E → ℝ
  /-- Neighborhood in which the Cartesian crossing estimates apply. -/
  axisNeighborhood : Set (TorusRayPhase E)
  /-- Unit covector direction in Cartesian coordinates near the center. -/
  axisDirection : TorusRayPhase E → E
  /-- Reference speed for the Cartesian cone estimate. -/
  axisSpeed : TorusRayPhase E → ℝ → ℝ
  /-- Half-width of the band of near-tangential orientations. -/
  n₀ : ℝ
  /-- Minimum slope of the cosine within the orientation band. -/
  γ : ℝ
  /-- Threshold for the low-speed escape region. -/
  c₄ : ℝ
  /-- Lower bound of the escape coordinate. -/
  escapeLower : ℝ
  /-- Absolute bound of the primitive on the oriented escape region. -/
  primitiveBound : ℝ
  /-- Positive lower bound for the reference speed in the crossing region. -/
  speedLower : ℝ
  /-- Relative error in the Cartesian velocity cone. -/
  coneError : ℝ
  n₀_pos : 0 < n₀
  γ_pos : 0 < γ
  speedLower_pos : 0 < speedLower
  cone_narrow : n₀ * (1 + coneError) < 1 - coneError
  axis_open : IsOpen axisNeighborhood
  axis_mem : ∀ q ∈ K, q.2.1 = 0 → q ∈ axisNeighborhood
  direction_continuousAt : ∀ q ∈ K, q.2.1 = 0 → ContinuousAt axisDirection q
  direction_unit : ∀ q ∈ K, q ∈ axisNeighborhood → ‖axisDirection q‖ = 1
  cosine_eq_cartesian : ∀ q ∈ K, q ∈ axisNeighborhood → q.2.1 ≠ 0 →
    cosine q = ⟪axisDirection q, q.2.1⟫_ℝ / ‖q.2.1‖
  axis_cone : ∀ q ∈ K, q ∈ axisNeighborhood → ∀ w, |w| ≤ C →
    speedLower ≤ axisSpeed q w ∧
      ‖(Z q w).2.1 - axisSpeed q w • axisDirection q‖ ≤ coneError * axisSpeed q w
  cosine_smooth : ∀ q ∈ K, q.2.1 ≠ 0 → ContDiffAt ℝ 1 cosine q
  escape_smooth : ∀ q ∈ K, q.2.1 ≠ 0 → ContDiffAt ℝ 1 escape q
  primitive_smooth : ∀ q ∈ K, q.2.1 ≠ 0 → ContDiffAt ℝ 1 primitive q
  escape_lower : ∀ q ∈ K, q.2.1 ≠ 0 → escapeLower ≤ escape q
  primitive_bound : ∀ q ∈ K, q.2.1 ≠ 0 → n₀ ≤ |cosine q| → c₄ ≤ escape q →
    |primitive q| ≤ primitiveBound
  cosine_slope : ∀ q ∈ K, q.2.1 ≠ 0 → ∀ w, |w| ≤ C → |cosine q| ≤ n₀ →
    γ ≤ fderiv ℝ cosine q (Z q w)
  escape_slope : ∀ q ∈ K, q.2.1 ≠ 0 → ∀ w, |w| ≤ C → escape q ≤ c₄ →
    (n₀ ≤ cosine q → n₀ / 2 ≤ fderiv ℝ escape q (Z q w)) ∧
      (cosine q ≤ -n₀ → fderiv ℝ escape q (Z q w) ≤ -(n₀ / 2))
  primitive_slope : ∀ q ∈ K, q.2.1 ≠ 0 → ∀ w, |w| ≤ C → c₄ < escape q →
    (n₀ ≤ cosine q → n₀ / 2 ≤ fderiv ℝ primitive q (Z q w) + w) ∧
      (cosine q ≤ -n₀ → fderiv ℝ primitive q (Z q w) + w ≤ -(n₀ / 2))

omit [FiniteDimensional ℝ E] in
/-- Regional vector-field estimates give positive oriented control growth for
every admissible path. The center crossing signs and the time derivatives of
the regional coordinates follow from the path equation. -/
theorem TorusBandGeometry.positive_oriented_control_liminf
    {K : Set (TorusRayPhase E)} {Z : TorusRayPhase E → ℝ →ᵃ[ℝ] TorusRayPhase E}
    {C : ℝ} (g : TorusBandGeometry K Z C)
    {k : TorusRayPhase E → ℝ} {M : ℝ} {x : ℝ → TorusRayPhase E} {v : ℝ → ℝ}
    (hpath : single_band_admissible_path K k M C Z x v) :
    0 < liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop := by
  obtain ⟨hx, _, hv, hac, hd, hvb⟩ := hpath
  have hK (t : ℝ) : x t ∈ K := hx (mem_univ t)
  have hcont : Continuous x := by
    rw [continuous_iff_continuousAt]
    intro t
    have hl : t - 1 < t := sub_lt_self _ zero_lt_one
    have hr : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
    have hab : t - 1 ≤ t + 1 := (hl.trans hr).le
    exact ((hac (t - 1) (t + 1)).continuousOn.mono (by rw [uIcc_of_le hab])).continuousAt
      (Icc_mem_nhds hl hr)
  let centers : Set ℝ := {t | (x t).2.1 = 0}
  have hclosed : IsClosed centers :=
    isClosed_eq (continuous_fst.comp (continuous_snd.comp hcont)) continuous_const
  have hAC {f : TorusRayPhase E → ℝ}
      (hf : ∀ q ∈ K, q.2.1 ≠ 0 → ContDiffAt ℝ 1 f q) :
      ∀ a b, a ≤ b → Icc a b ⊆ centersᶜ →
        AbsolutelyContinuousOnInterval (fun t ↦ f (x t)) a b := by
    intro a b hab hoff
    apply ac_comp_of_contDiffAt_on_image (hac a b)
    rintro _ ⟨t, ht, rfl⟩
    rw [uIcc_of_le hab] at ht
    exact hf _ (hK t) (hoff ht)
  have hDeriv {f : TorusRayPhase E → ℝ}
      (hf : ∀ q ∈ K, q.2.1 ≠ 0 → ContDiffAt ℝ 1 f q) :
      ∀ᵐ t ∂volume, t ∉ centers →
        deriv (fun s ↦ f (x s)) t = fderiv ℝ f (x t) (Z (x t) (v t)) := by
    filter_upwards [hd] with t ht hOff
    exact (((hf _ (hK t) hOff).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t ht).deriv
  have hcross (z : ℝ) (hz : z ∈ centers) :
      (∃ l < z, ∀ t ∈ Ioo l z, g.cosine (x t) ≤ -g.n₀) ∧
      (∃ r > z, ∀ t ∈ Ioo z r, g.n₀ ≤ g.cosine (x t)) := by
    have hnear : x ⁻¹' g.axisNeighborhood ∈ 𝓝 z :=
      (g.axis_open.preimage hcont).mem_nhds (g.axis_mem _ (hK z) hz)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
    let a := z - ε / 2
    let b := z + ε / 2
    have haz : a < z := sub_lt_self _ (half_pos hε)
    have hzb : z < b := lt_add_of_pos_right _ (half_pos hε)
    have haxis (t : ℝ) (ht : t ∈ Icc a b) : x t ∈ g.axisNeighborhood := by
      apply hball
      have h₁ : z - ε / 2 ≤ t := ht.1
      have h₂ : t ≤ z + ε / 2 := ht.2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hε, h₁], by linarith only [hε, h₂]⟩
    let P : TorusRayPhase E →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ TorusPhase (E × E))
    have hPos : AbsolutelyContinuousOnInterval (fun t ↦ (x t).2.1) a b :=
      P.lipschitzWith.comp_absolutelyContinuousOnInterval (hac a b)
    have hVel : ∀ᵐ t ∂volume, t ∈ Icc a b →
        HasDerivAt (fun s ↦ (x s).2.1) (Z (x t) (v t)).2.1 t ∧
          g.speedLower ≤ g.axisSpeed (x t) (v t) ∧
          ‖(Z (x t) (v t)).2.1 - g.axisSpeed (x t) (v t) • g.axisDirection (x t)‖ ≤
            g.coneError * g.axisSpeed (x t) (v t) := by
      filter_upwards [hd, hvb] with t ht hvt htI
      exact ⟨P.hasFDerivAt.comp_hasDerivAt t ht, g.axis_cone _ (hK t) (haxis t htI) _ hvt⟩
    obtain ⟨l, hl, r, hr, hleft, hright⟩ := ray_axis_crossing haz hzb hPos hz
      (((g.direction_continuousAt _ (hK z) hz).comp hcont.continuousAt).continuousWithinAt)
      (fun t ht ↦ g.direction_unit _ (hK t) (haxis t ht))
      g.speedLower_pos g.n₀_pos g.cone_narrow hVel
    refine ⟨⟨max l a, max_lt hl haz, ?_⟩, ⟨min r b, lt_min hr hzb, ?_⟩⟩
    · intro t ht
      obtain ⟨hoff, hcos⟩ := hleft t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
      rw [g.cosine_eq_cartesian _ (hK t)
        (haxis t ⟨(le_max_right _ _).trans ht.1.le, (ht.2.trans hzb).le⟩) hoff]
      exact hcos
    · intro t ht
      obtain ⟨hoff, hcos⟩ := hright t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      rw [g.cosine_eq_cartesian _ (hK t)
        (haxis t ⟨(haz.trans ht.1).le, ht.2.le.trans (min_le_right _ _)⟩) hoff]
      exact hcos
  have hSlope : ∀ᵐ t ∂volume, t ∉ centers → |g.cosine (x t)| ≤ g.n₀ →
      g.γ ≤ deriv (fun s ↦ g.cosine (x s)) t := by
    filter_upwards [hDeriv g.cosine_smooth, hvb] with t ht hvt hOff hn
    rw [ht hOff]
    exact g.cosine_slope _ (hK t) hOff _ hvt hn
  have hEscape : ∀ᵐ t ∂volume, t ∉ centers → g.escape (x t) ≤ g.c₄ →
      (g.n₀ ≤ g.cosine (x t) → g.n₀ / 2 ≤ deriv (fun s ↦ g.escape (x s)) t) ∧
      (g.cosine (x t) ≤ -g.n₀ → deriv (fun s ↦ g.escape (x s)) t ≤ -(g.n₀ / 2)) := by
    filter_upwards [hDeriv g.escape_smooth, hvb] with t ht hvt hOff hlow
    rw [ht hOff]
    exact g.escape_slope _ (hK t) hOff _ hvt hlow
  have hPrimitive : ∀ᵐ t ∂volume, t ∉ centers → g.c₄ < g.escape (x t) →
      (g.n₀ ≤ g.cosine (x t) → g.n₀ / 2 ≤ deriv (fun s ↦ g.primitive (x s)) t + v t) ∧
      (g.cosine (x t) ≤ -g.n₀ → deriv (fun s ↦ g.primitive (x s)) t + v t ≤ -(g.n₀ / 2)) := by
    filter_upwards [hDeriv g.primitive_smooth, hvb] with t ht hvt hOff hhigh
    rw [ht hOff]
    exact g.primitive_slope _ (hK t) hOff _ hvt hhigh
  rcases oriented_control_liminf_of_center_jumps
      (n := fun t ↦ g.cosine (x t)) (escape := fun t ↦ g.escape (x t))
      (Fplus := fun t ↦ g.primitive (x t)) (Fminus := fun t ↦ g.primitive (x t))
      g.n₀_pos g.γ_pos hclosed (hAC g.cosine_smooth) hSlope
      (fun t ht ↦ (hcross t ht).1) (fun t ht ↦ (hcross t ht).2)
      (hAC g.escape_smooth) (fun t ht ↦ g.escape_lower _ (hK t) ht)
      (hEscape.mono fun _ ht hoff hn he ↦ (ht hoff he).1 hn)
      (hEscape.mono fun _ ht hoff hn he ↦ (ht hoff he).2 hn)
      (hAC g.primitive_smooth) (hAC g.primitive_smooth)
      (fun t ht hn he ↦ g.primitive_bound _ (hK t) ht (hn.trans (le_abs_self _)) he)
      (fun t ht hn he ↦ g.primitive_bound _ (hK t) ht ((show g.n₀ ≤ -g.cosine (x t) from by simpa only [neg_neg] using neg_le_neg hn).trans (neg_le_abs _)) he)
      (hPrimitive.mono fun _ ht hoff hn he ↦ (ht hoff he).1 hn)
      (hPrimitive.mono fun _ ht hoff hn he ↦ (ht hoff he).2 hn)
      hv.aemeasurable hvb with hfuture | hpast
  · exact Or.inl ((half_pos g.n₀_pos).trans_le hfuture.2)
  · exact Or.inr ((half_pos g.n₀_pos).trans_le hpast.2)


/-- Pulling back a band path by the inverse covector dilation preserves its
control and transports the path equation to the original concentration set.
Here the magnitude test on the original set is the rescaled Hamiltonian. -/
theorem single_band_admissible_path_of_torusRayFiberScale
    {K U : Set (TorusRayPhase E)} {k m : TorusRayPhase E → ℝ} {freq : ℝ × ℝ}
    {r δ M C : ℝ} (hr : 0 < r) {x : ℝ → TorusRayPhase E} {v : ℝ → ℝ}
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : ContDiffOn ℝ 1 k U) (hm : ContDiffOn ℝ 1 m U)
    (hpath : single_band_admissible_path (torusRayFiberScaleEquiv r hr.ne' '' K) k M C
      (torusRayVelocity k m freq δ) x v) :
    single_band_admissible_path K (fun q ↦ r * k q) M C (torusRayVelocity k m freq δ)
      (fun t ↦ (torusRayFiberScaleEquiv r hr.ne').symm (x t)) v := by
  let D : TorusRayPhase E ≃L[ℝ] TorusRayPhase E := torusRayFiberScaleEquiv r hr.ne'
  obtain ⟨hx, hmag, hv, hac, hd, hvb⟩ := hpath
  have hK (t : ℝ) : D.symm (x t) ∈ K := by
    obtain ⟨q, hq, heq⟩ := hx (mem_univ t)
    change D q = x t at heq
    rwa [← heq, D.symm_apply_apply]
  refine ⟨fun t _ ↦ hK t, ?_, hv,
    fun a b ↦ D.symm.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hac a b), ?_, hvb⟩
  · intro t
    change r * k (D.symm (x t)) ∈ Icc 1 M
    have h := hkh r hr (D.symm (x t))
    change k (D (D.symm (x t))) = r * k (D.symm (x t)) at h
    rw [D.apply_symm_apply] at h
    rw [← h]
    exact hmag t
  · filter_upwards [hd] with t ht
    have hnear := hU.mem_nhds (hKU (hK t))
    have hconj := (torus_ray_velocity_error_fiberScale freq δ (v t) (D.symm (x t)) hr hkh hmh
      ((hk.contDiffAt hnear).differentiableAt one_ne_zero)
      ((hm.contDiffAt hnear).differentiableAt one_ne_zero)).1
    change torusRayVelocity k m freq δ (D (D.symm (x t))) (v t) =
      D (torusRayVelocity k m freq δ (D.symm (x t)) (v t)) at hconj
    rw [D.apply_symm_apply] at hconj
    have hchain := D.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht
    change HasDerivAt (fun s ↦ D.symm (x s))
      (D.symm (torusRayVelocity k m freq δ (x t) (v t))) t at hchain
    rwa [hconj, D.symm_apply_apply] at hchain

variable [MeasurableSpace E] [BorelSpace E]

/-- The original single-band stationary measure vanishes under pointwise
regional geometry on its concentration set. The covector dilation transports
the admissible path back to the same field and control on that set. -/
theorem measure_eq_zero_of_torus_ray_band_stationarity_of_geometry
    {μ : Measure (TorusRayPhase E)} [IsFiniteMeasure μ]
    {u k m : TorusRayPhase E → ℝ} {K U : Set (TorusRayPhase E)}
    {n M₀ M C c δ : ℝ} (freq : ℝ × ℝ)
    (hn : 0 < n) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hmag : ∀ q ∈ K, k q ∈ Icc n (n * M₀)) (hM : M₀ ≤ M)
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : ContDiffOn ℝ 1 k U) (hm : ContDiffOn ℝ 1 m U) (ha : 0 < 2 * c - δ)
    (hμ : ∀ᵐ q ∂μ, q ∈ K) (hu : AEMeasurable u μ) (hub : ∀ᵐ q ∂μ, |u q| ≤ C)
    (hweak : ∀ f : TorusRayPhase E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ q, stationaryIntegrand (fun y ↦ torusRayVelocity k m freq δ y (u y))
        (fun y ↦ (2 * c + torusRayError k m freq y) * u y) f q ∂μ) = 0)
    (g : TorusBandGeometry K (torusRayVelocity k m freq δ) C) :
    μ = 0 := by
  apply measure_eq_zero_of_torus_ray_band_stationarity freq hn hK hU hKU hmag hM
    hkh hmh hk hm ha hμ hu hub hweak
  intro x v hpath
  exact g.positive_oriented_control_liminf
    (single_band_admissible_path_of_torusRayFiberScale (inv_pos.mpr hn)
      hU hKU hkh hmh hk hm hpath)

end NLW
