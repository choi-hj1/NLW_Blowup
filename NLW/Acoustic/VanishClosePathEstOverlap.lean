module

public import NLW.Acoustic.VanishClosePathEstMotion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The overlap of the core and the outer chart

Sections 7.5 and 7.6: the comparison of the two cosines and of the two primitives on the overlap of
the core and the outer chart.

On the overlap the gradient of the outer coordinate is a positive multiple of the radial
direction plus twice the angular part of the correction. In the inverse metric that part has
length `O(√α ε B)`, so the core and the outer cosine differ by at most `8 √α ε B`.

* `GraphJoinPlateauLimitSymbols.abs_pathCosine_sub_le_of_split`: the comparison of cosines.
* `outer_gradient_split`: the splitting of the gradient of the outer coordinate.
* `glued_overlap_cosine_le`: the comparison for the frozen symbols of the glued base.
* `exists_abs_fderiv_coreWeight_le`: the derivative of the cutoff along a ray.
* `glued_overlap_primitive_le`: the comparison of the two primitives.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Base" => TorusPhase × Space
local notation "RayT" => TorusRayPhase Space

/-- If the gradient of `H₁` is a positive multiple of `e` and the gradient of `H₂` is a
nonnegative multiple of `e` plus a vector of length at most `κ` in the inverse metric, the two
cosines differ by at most `4 κ`, provided that the gradient of `H₂` has length at least `1 / 2`. -/
theorem GraphJoinPlateauLimitSymbols.abs_pathCosine_sub_le_of_split {R : ℝ}
    (L : GraphJoinPlateauLimitSymbols R) {q : RayT} (hθ : q.1 ∈ torusPhaseSet)
    (hy : q.2.1 ∈ closedBall (0 : Space) R) (hζ : q.2.2 ≠ 0)
    (hsym : ∀ u v, ⟪L.b (L.p₀, q.1, q.2.1) u, v⟫_ℝ = ⟪u, L.b (L.p₀, q.1, q.2.1) v⟫_ℝ)
    {H₁ H₂ : Base → ℝ} {e z : Space} {c l κ : ℝ} (hc : 0 < c) (hl : 0 ≤ l) (hκ : 0 ≤ κ)
    (he : e ≠ 0) (h₁ : pathGradient H₁ (q.1, q.2.1) = c • e)
    (h₂ : pathGradient H₂ (q.1, q.2.1) = l • e + z)
    (hz : ⟪L.b (L.p₀, q.1, q.2.1) z, z⟫_ℝ ≤ κ ^ 2)
    (hlen : 1 / 2 ≤ Real.sqrt (L.pathGradientSq H₂ (q.1, q.2.1))) :
    |L.pathCosine H₁ q - L.pathCosine H₂ q| ≤ 4 * κ := by
  set T := L.b (L.p₀, q.1, q.2.1) with hT
  have hQe : 0 < ⟪T e, e⟫_ℝ := L.inner_metric_pos hθ hy he
  have hQζ : 0 < ⟪T q.2.2, q.2.2⟫_ℝ := L.inner_metric_pos hθ hy hζ
  have hk : 0 < L.k q := graph_hamiltonianK_pos hQζ
  have hk₂ : L.k q ^ 2 = ⟪T q.2.2, q.2.2⟫_ℝ := Real.sq_sqrt hQζ.le
  set S := Real.sqrt ⟪T e, e⟫_ℝ with hS
  have hS₀ : 0 < S := Real.sqrt_pos.mpr hQe
  have hS₂ : S ^ 2 = ⟪T e, e⟫_ℝ := Real.sq_sqrt hQe.le
  set X := Real.sqrt (L.pathGradientSq H₂ (q.1, q.2.1)) with hX
  have hX₀ : 0 < X := lt_of_lt_of_le one_half_pos hlen
  have hX₂ : X ^ 2 = l ^ 2 * S ^ 2 + 2 * l * ⟪T e, z⟫_ℝ + ⟪T z, z⟫_ℝ := by
    have h0 : 0 < L.pathGradientSq H₂ (q.1, q.2.1) := Real.sqrt_pos.mp hX₀
    rw [hX, Real.sq_sqrt h0.le, pathGradientSq, h₂, ← hT, hS₂]
    have hs : ⟪T z, e⟫_ℝ = ⟪T e, z⟫_ℝ := by rw [hsym, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hs]
    ring
  have hzκ : ⟪T e, z⟫_ℝ ^ 2 ≤ (S * κ) ^ 2 := by
    rw [mul_pow, hS₂]
    exact (L.inner_metric_sq_le hθ hy hsym e z).trans (mul_le_mul_of_nonneg_left hz hQe.le)
  have hez : |⟪T e, z⟫_ℝ| ≤ S * κ := abs_le_of_sq_le_sq hzκ (mul_nonneg hS₀.le hκ)
  have ha : |⟪T q.2.2, e⟫_ℝ| ≤ L.k q * S := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hk.le hS₀.le)
    rw [mul_pow, hk₂, hS₂]
    exact L.inner_metric_sq_le hθ hy hsym q.2.2 e
  have hd : |⟪T q.2.2, z⟫_ℝ| ≤ L.k q * κ := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hk.le hκ)
    rw [mul_pow, hk₂]
    exact (L.inner_metric_sq_le hθ hy hsym q.2.2 z).trans (mul_le_mul_of_nonneg_left hz hQζ.le)
  -- the length of the gradient of `H₂` against its radial part
  have hQz : 0 ≤ ⟪T z, z⟫_ℝ := by
    by_cases h : z = 0
    · rw [h, inner_zero_right]
    · exact (L.inner_metric_pos hθ hy h).le
  set σ := Real.sqrt ⟪T z, z⟫_ℝ with hσ
  have hσ₂ : σ ^ 2 = ⟪T z, z⟫_ℝ := Real.sq_sqrt hQz
  have hσ₀ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσκ : σ ≤ κ := Real.sqrt_le_iff.mpr ⟨hκ, hz⟩
  have hezσ : |⟪T e, z⟫_ℝ| ≤ S * σ := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hS₀.le hσ₀)
    rw [mul_pow, hS₂, hσ₂]
    exact L.inner_metric_sq_le hθ hy hsym e z
  have hez' := abs_le.mp hezσ
  have hup : X ≤ l * S + σ := by
    refine (sq_le_sq₀ hX₀.le (by positivity)).mp ?_
    have h := mul_le_mul_of_nonneg_left hez'.2 (mul_nonneg zero_le_two hl)
    rw [hX₂, ← hσ₂]
    linarith only [h, show (l * S + σ) ^ 2 = l ^ 2 * S ^ 2 + 2 * l * (S * σ) + σ ^ 2 by ring]
  have hlow : l * S ≤ X + σ := by
    have h := mul_le_mul_of_nonneg_left hez'.1 (mul_nonneg zero_le_two hl)
    have h2 : (l * S - σ) ^ 2 ≤ X ^ 2 := by
      rw [hX₂, ← hσ₂]
      linarith only [h, show (l * S - σ) ^ 2 = l ^ 2 * S ^ 2 + 2 * l * -(S * σ) + σ ^ 2 by ring]
    linarith only [(abs_le.mp (abs_le_of_sq_le_sq h2 hX₀.le)).2]
  have hdiff : |l * S - X| ≤ κ :=
    abs_le.mpr ⟨by linarith only [hup, hσκ], by linarith only [hlow, hσκ]⟩
  have hc₁ : L.pathCosine H₁ q = ⟪T q.2.2, e⟫_ℝ / (L.k q * S) := by
    rw [pathCosine, pathGradientSq, h₁, ← hT, map_smul, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c),
      Real.sqrt_mul_self hc.le, ← hS]
    have := hS₀.ne'
    have := hk.ne'
    have := hc.ne'
    field_simp
  have hc₂ : L.pathCosine H₂ q = (l * ⟪T q.2.2, e⟫_ℝ + ⟪T q.2.2, z⟫_ℝ) / (L.k q * X) := by
    rw [pathCosine, ← hX, h₂, ← hT, inner_add_right, real_inner_smul_right]
  have e₁ : L.pathCosine H₁ q - L.pathCosine H₂ q =
      -((⟪T q.2.2, e⟫_ℝ / (L.k q * S)) * (l * S - X) + ⟪T q.2.2, z⟫_ℝ / L.k q) / X := by
    rw [hc₁, hc₂]
    have := hS₀.ne'
    have := hk.ne'
    have := hX₀.ne'
    field_simp
    ring
  rw [e₁, abs_div, abs_neg, abs_of_pos hX₀, div_le_iff₀ hX₀]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_div, abs_of_pos hk, abs_of_pos (mul_pos hk hS₀)]
  have h3 : |⟪T q.2.2, e⟫_ℝ| / (L.k q * S) * |l * S - X| ≤ 1 * κ :=
    mul_le_mul (div_le_one_of_le₀ ha (mul_pos hk hS₀).le) hdiff (abs_nonneg _) zero_le_one
  have h4 : |⟪T q.2.2, z⟫_ℝ| / L.k q ≤ κ := (div_le_iff₀ hk).mpr (by linarith only [hd])
  have h5 := mul_le_mul_of_nonneg_left hlen (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hκ)
  linarith only [h3, h4, h5]

/-- The gradient of the outer coordinate at a point with radial component `V < 1` and squared
angular component `O`: a nonnegative multiple of the position plus a vector whose square in the
inverse metric is `4 w² (O / N) (1 + O / N)`, where `N = 1 - V² - O`. -/
theorem outer_gradient_split {w V O : ℝ} {p y : Space} (hy : y ≠ 0) (hy₁ : ‖y‖ < 1)
    (hA : ⟪p, y⟫_ℝ = ‖y‖ * (V - ‖y‖) / (1 - ‖y‖ ^ 2))
    (hN : pathJetRadicand p y * (1 - ‖y‖ ^ 2) = 1 - (V ^ 2 + O)) (hN₀ : 0 < 1 - (V ^ 2 + O))
    (hO : 0 ≤ O) :
    ∃ l : ℝ, 0 ≤ l ∧ ∃ z : Space, pathOuterGradient p y = l • y + z ∧
      ⟪pathJetMetric w p y z, z⟫_ℝ =
        4 * w ^ 2 * (O / (1 - (V ^ 2 + O))) * (1 + O / (1 - (V ^ 2 + O))) := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hs : 0 < 1 - ‖y‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.le hy₁ two_ne_zero)
  have hV : V < 1 := by
    have h : V ^ 2 < 1 ^ 2 := by linarith only [hN₀, hO]
    exact (abs_lt.mp (abs_lt_of_sq_lt_sq h zero_le_one)).2
  have hr' := hr.ne'
  have hs' := hs.ne'
  have h1 : 1 + ‖y‖ ≠ 0 := by positivity
  set A := ⟪p, y⟫_ℝ with hAdef
  let z : Space := (-2 : ℝ) • (p - (A / ‖y‖ ^ 2) • y)
  refine ⟨2 * ((1 + ‖y‖)⁻¹ * ‖y‖⁻¹) - 2 * (A / ‖y‖ ^ 2), ?_, z, ?_, ?_⟩
  · have e : 2 * ((1 + ‖y‖)⁻¹ * ‖y‖⁻¹) - 2 * (A / ‖y‖ ^ 2) =
        2 * (1 - V) / ((1 - ‖y‖ ^ 2) * ‖y‖) := by
      rw [hA]
      field_simp
      ring
    rw [e]
    exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hV.le)) (mul_pos hs hr).le
  · change (2 * ((1 + ‖y‖)⁻¹ * ‖y‖⁻¹)) • y - (2 : ℝ) • p =
      _ + (-2 : ℝ) • (p - (A / ‖y‖ ^ 2) • y)
    module
  · have hrad : pathJetRadicand p y = (1 - (V ^ 2 + O)) / (1 - ‖y‖ ^ 2) :=
      (eq_div_iff hs').mpr hN
    have hpp : ‖p‖ ^ 2 - A ^ 2 / ‖y‖ ^ 2 = O / (1 - ‖y‖ ^ 2) := by
      have h : ‖p‖ ^ 2 = (1 - A) ^ 2 - (1 - (V ^ 2 + O)) / (1 - ‖y‖ ^ 2) := by
        rw [← hrad, pathJetRadicand]
        ring
      rw [h, hA]
      field_simp
      ring
    have hyz : ⟪y, z⟫_ℝ = 0 := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm p y, ← hAdef]
      field_simp
      ring
    have hpz : ⟪p, z⟫_ℝ = -2 * (O / (1 - ‖y‖ ^ 2)) := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← hAdef, ← hpp]
      ring
    have hzz : ‖z‖ ^ 2 = 4 * (O / (1 - ‖y‖ ^ 2)) := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪(-2 : ℝ) • (p - (A / ‖y‖ ^ 2) • y), z⟫_ℝ = _
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hyz, hpz]
      ring
    rw [inner_pathJetMetric_self, inner_pathJetDrift, hyz, hpz, hzz, hrad]
    have hN' := hN₀.ne'
    field_simp
    ring

/-- The derivative of the smooth step is bounded. -/
theorem exists_abs_deriv_step_le : ∃ S ≥ (0 : ℝ), ∀ t, |deriv Real.smoothTransition t| ≤ S := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 S, le_max_left _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hS t ht).trans (le_max_right _ _)
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp (show ¬(0 ≤ t ∧ t ≤ 1) from ht) with h | h
      · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (not_le.mp h)] with s hs
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        rw [e.deriv_eq, deriv_const]
      · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (not_le.mp h)] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [e.deriv_eq, deriv_const]
    rw [h0, abs_zero]
    exact le_max_left _ _

/-- The derivative of the cutoff between the core and the outer chart in a direction, in terms
of the derivative of the hyperbolic radius in the same direction. -/
theorem exists_abs_fderiv_coreWeight_le : ∃ S ≥ (0 : ℝ), ∀ (a b : ℝ), a < b → ∀ (q Z : RayT),
    q.2.1 ≠ 0 → a ≤ ‖q.2.1‖ → 0 ≤ a → ‖q.2.1‖ < 1 → ∀ D : ℝ,
      |fderiv ℝ graphBandHyperbolicRadius q Z| ≤ D →
        |fderiv ℝ (graphBandCoreWeight a b) q Z| ≤ S * ((1 - a ^ 2) / (b - a)) * D := by
  obtain ⟨S, hS₀, hS⟩ := exists_abs_deriv_step_le
  refine ⟨S, hS₀, fun a b hab q Z hq ha ha₀ hq₁ D hD ↦ ?_⟩
  have hab' : 0 < b - a := sub_pos.mpr hab
  have hm : 0 < 1 - ‖q.2.1‖ := sub_pos.mpr hq₁
  have hp : 0 < 1 + ‖q.2.1‖ := by positivity
  have hs : 0 < 1 - ‖q.2.1‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hq₁ two_ne_zero)
  have hn := ((graph_band_radius_regular hq).1.differentiableAt (by simp)).hasFDerivAt
  set N := fderiv ℝ (fun q : RayT ↦ ‖q.2.1‖) q with hN
  have hφ : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t)) / 2) (1 - ‖q.2.1‖ ^ 2)⁻¹
      ‖q.2.1‖ := by
    have h := (((((hasDerivAt_id' ‖q.2.1‖).const_add 1).div
      ((hasDerivAt_id' ‖q.2.1‖).const_sub 1) hm.ne').log (div_pos hp hm).ne').div_const 2)
    refine h.congr_deriv ?_
    have h1 := hm.ne'
    have h2 := hp.ne'
    rw [show (1 - ‖q.2.1‖ ^ 2 : ℝ) = (1 - ‖q.2.1‖) * (1 + ‖q.2.1‖) by ring]
    simp only [Pi.div_apply]
    field_simp
    ring
  have hΞ : fderiv ℝ graphBandHyperbolicRadius q Z = (1 - ‖q.2.1‖ ^ 2)⁻¹ * N Z := by
    have h := hφ.comp_hasFDerivAt q hn
    change HasFDerivAt graphBandHyperbolicRadius _ q at h
    rw [h.fderiv]
    rfl
  have hχd : HasDerivAt (fun t : ℝ ↦ Real.smoothTransition ((b - t) / (b - a)))
      (deriv Real.smoothTransition ((b - ‖q.2.1‖) / (b - a)) * (-1 / (b - a))) ‖q.2.1‖ :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt).comp
      ‖q.2.1‖ (((hasDerivAt_id' ‖q.2.1‖).const_sub b).div_const (b - a))
  have hW : fderiv ℝ (graphBandCoreWeight a b) q Z =
      deriv Real.smoothTransition ((b - ‖q.2.1‖) / (b - a)) * (-1 / (b - a)) * N Z := by
    have h := hχd.comp_hasFDerivAt q hn
    change HasFDerivAt (graphBandCoreWeight a b) _ q at h
    rw [h.fderiv]
    rfl
  have hNZ : |N Z| ≤ (1 - a ^ 2) * D := by
    have e : N Z = (1 - ‖q.2.1‖ ^ 2) * fderiv ℝ graphBandHyperbolicRadius q Z := by
      rw [hΞ, mul_inv_cancel_left₀ hs.ne']
    rw [e, abs_mul, abs_of_pos hs]
    have h := pow_le_pow_left₀ ha₀ ha 2
    exact mul_le_mul (by linarith only [h]) hD (abs_nonneg _) (by linarith only [h, hs])
  rw [hW, abs_mul, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hab']
  calc _ ≤ S * (1 / (b - a)) * ((1 - a ^ 2) * D) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hS _) (by positivity)) hNZ (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- Between the null coordinates `K` and `3 K / 4` the width of the overlap is comparable to the
distance of the overlap to the cone. -/
theorem overlap_width_ratio_le {α L K : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    let a := interiorSimilarityRadius α L K
    let b := interiorSimilarityRadius α L (3 * K / 4)
    a < b ∧ (1 - a ^ 2) / (b - a) ≤ 8 := by
  intro a b
  set s := α * L * K with hs
  have hs₀ : 0 < s := by positivity
  have ha : a = (1 - s) / (1 + s) := rfl
  have hb : b = (1 - 3 / 4 * s) / (1 + 3 / 4 * s) := by
    change (1 - α * L * (3 * K / 4)) / (1 + α * L * (3 * K / 4)) = _
    rw [show α * L * (3 * K / 4) = 3 / 4 * s by rw [hs]; ring]
  have h1 : 1 + s ≠ 0 := by positivity
  have h2 : 1 + 3 / 4 * s ≠ 0 := by positivity
  have hba : b - a = s / 2 / ((1 + s) * (1 + 3 / 4 * s)) := by
    rw [ha, hb, div_sub_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) (mul_ne_zero h1 h2)]
    ring
  have h1a : 1 - a ^ 2 = 4 * s / (1 + s) ^ 2 := by
    rw [ha]
    field_simp
    ring
  have hpos : 0 < b - a := by rw [hba]; positivity
  refine ⟨sub_pos.mp hpos, ?_⟩
  rw [div_le_iff₀ hpos, h1a, hba, div_le_iff₀ (by positivity)]
  have e : 8 * (s / 2 / ((1 + s) * (1 + 3 / 4 * s))) * (1 + s) ^ 2 =
      4 * s * ((1 + s) / (1 + 3 / 4 * s)) := by
    field_simp
    ring
  rw [e]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [hs₀]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

section Frozen

variable (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 ≤ η)
  (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))

/-- The comparison of the core and the outer cosine on the overlap, for the frozen symbols of the
glued base: the difference is at most `8 √α ε B`. The bound on the clock of the outer coordinate
is `glued_outer_clock_le`. -/
theorem glued_overlap_cosine_le (R : ℝ) (hRq : R ≤ q)
    {α L K ε B b : ℝ} {g : ℝ → ℝ} {fb : Angles × Space → ℝ} {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hsmall : ε * B ≤ 1 / 6) (hg : ContDiff ℝ 2 g)
    (hgap : ∀ ξ ≥ 0, α ≤ 1 - deriv g ξ ^ 2)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hb : b < interiorSimilarityRadius α L (K / 2))
    (hbudget : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ b →
      let f := fun z : ST ↦ fb (z.1 • rate + θ, z.2)
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ f (0, x) ∧
      ‖hyperboloidDualVector x (gradient (fun u ↦ f (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ f (0, x) (1, 0)| ≤ B)
    {x : RayT} (hp : x.1 ∈ torusPhaseSet) (hx : x.2.1 ∈ closedBall (0 : Space) R)
    (hx₀ : x.2.1 ≠ 0) (hxb : ‖x.2.1‖ ≤ b) (hζ : x.2.2 ≠ 0) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
    let ro := pathOuterCoordinate (pathFrozenPhase eG L₁ L₂ base corr)
    |Ls.pathClock ro (x.1, x.2.1) - 1| ≤ 1 / 2 →
      |Ls.pathCosine pathCoreCoordinate x - Ls.pathCosine ro x| ≤ 8 * (Real.sqrt α * (ε * B)) := by
  intro Ls ro hclock
  have hxr := hxb.trans_lt hb
  have hx₁ : ‖x.2.1‖ < 1 := hxr.trans (interiorSimilarityRadius_lt_one hα hL (half_pos hK))
  have hxq : x.2.1 ∈ closedBall (0 : Space) q := closedBall_subset_closedBall hRq hx
  have hs : 0 < 1 - ‖x.2.1‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hx₁ two_ne_zero)
  obtain ⟨θ, h⟩ := graphJoinFrozenSymbols_exists_jet eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf
    h₁ h₂ hgeom R hp
  obtain ⟨-, -, -, -, hbm, -, hfx⟩ := h _ hxq
  obtain ⟨hψ, hslope, hgrad⟩ := glued_interior_jet_eq eG rate hf hbase hα hL hK hscale hmatch hxr θ
  obtain ⟨hd, hsp, ht⟩ := hbudget θ x.2.1 hxb
  obtain ⟨V, O, hA, hN, hV, hO₀, hO, hw⟩ := interior_jet_components hx₀ hx₁ hα.le hε hB hg hd hsp
    ht hψ
  rw [← hgrad] at hA hN
  rw [← hslope] at hw
  set w := phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, x.2.1) with hwdef
  set p := gradient (fun z ↦ (base ∘ eG.symm) (θ, z)) x.2.1 with hpdef
  set ξ := Real.log ((1 + ‖x.2.1‖) / (1 - ‖x.2.1‖)) / 2 with hξdef
  have hξ : 0 ≤ ξ := vanishCloseHyperbolic_nonneg (norm_nonneg _) hx₁
  have hgapξ := hgap ξ hξ
  have hεB : 0 ≤ ε * B := mul_nonneg hε hB
  have hTτ : α * ε / 2 * B ≤ ε * B / 2 * (1 - deriv g ξ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hgapξ (div_nonneg hεB zero_le_two)
    linarith only [h]
  obtain ⟨hNlo, -, -⟩ := core_scalar_bounds (hα.trans_le hgapξ) (by positivity) hTτ
    (by linarith only [hsmall]) hV hO₀ hO hw
  have hN₁ : 3 / 4 * α ≤ 1 - (V ^ 2 + O) := by linarith only [hNlo, hgapξ]
  have hN₀ : 0 < 1 - (V ^ 2 + O) := by linarith only [hN₁, hα]
  obtain ⟨l, hl, z, hsplit, hz⟩ := outer_gradient_split (w := w) hx₀ hx₁ hA hN hN₀ hO₀
  -- the size of the angular part
  set κ := O / (1 - (V ^ 2 + O)) with hκ
  have hκ₀ : 0 ≤ κ := div_nonneg hO₀ hN₀.le
  have hE₂ : (ε * B) ^ 2 ≤ 1 / 36 := by
    have h := pow_le_pow_left₀ hεB hsmall 2
    norm_num at h ⊢
    exact h
  have hκ₁ : κ ≤ α * (ε * B) ^ 2 / 3 := by
    rw [hκ, div_le_iff₀ hN₀]
    have h := mul_le_mul_of_nonneg_left hN₁ (show 0 ≤ α * (ε * B) ^ 2 / 3 by positivity)
    refine hO.trans (le_trans (le_of_eq ?_) h)
    ring
  have hκ₂ : κ ≤ 1 / 108 := by
    have h := mul_le_mul hα₁ hE₂ (sq_nonneg _) zero_le_one
    linarith only [hκ₁, h]
  have hw₂ : w ^ 2 ≤ 3 / 2 := by
    have hT₁ : α * ε / 2 * B ≤ 1 / 12 := by
      have h := mul_le_mul hα₁ hsmall hεB zero_le_one
      linarith only [h]
    have hw' := abs_le.mp (hw.trans hT₁)
    have h : |w| ≤ 13 / 12 := abs_le.mpr ⟨by linarith only [hw'.1], by linarith only [hw'.2]⟩
    have h2 := pow_le_pow_left₀ (abs_nonneg w) h 2
    rw [sq_abs] at h2
    norm_num at h2
    linarith only [h2]
  have hzκ : ⟪Ls.b (Ls.p₀, x.1, x.2.1) z, z⟫_ℝ ≤ (2 * (Real.sqrt α * (ε * B))) ^ 2 := by
    rw [hbm z, hz, mul_pow, mul_pow, Real.sq_sqrt hα.le]
    have h3 : 4 * w ^ 2 * κ * (1 + κ) ≤ 6 * κ * (109 / 108) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hw₂]) hκ₀)
        (by linarith only [hκ₂]) (by positivity) (by positivity)
    have h4 : 0 ≤ α * (ε * B) ^ 2 := by positivity
    linarith only [h3, hκ₁, h4]
  have hro := hasFDerivAt_pathOuterCoordinate (f := pathFrozenPhase eG L₁ L₂ base corr)
    (z := (x.1, x.2.1)) hx₀ ((contDiff_pathFrozenPhase eG hf h₁ h₂).differentiable (by simp) _)
  obtain ⟨θ', h'⟩ := frozen_outer_clock_and_length eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf
    h₁ h₂ hgeom R hp
  have hlen : 1 / 2 ≤ Real.sqrt (Ls.pathGradientSq ro (x.1, x.2.1)) := by
    have hc := abs_le.mp hclock
    rw [show Ls.pathGradientSq ro (x.1, x.2.1) = _ from (h' _ hxq hx₀).2.1,
      Real.sqrt_sq (show 0 ≤ 2 - Ls.pathClock ro (x.1, x.2.1) by linarith only [hc.2])]
    change 1 / 2 ≤ 2 - Ls.pathClock ro (x.1, x.2.1)
    linarith only [hc.2]
  have hgo : GraphJoinPlateauLimitSymbols.pathGradient ro (x.1, x.2.1) = l • x.2.1 + z := by
    rw [← hsplit]
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [GraphJoinPlateauLimitSymbols.inner_pathGradient, hro.2, hfx, pathOuterGradient,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hgc : GraphJoinPlateauLimitSymbols.pathGradient pathCoreCoordinate (x.1, x.2.1) =
      ((1 - ‖x.2.1‖ ^ 2)⁻¹ * ‖x.2.1‖⁻¹) • x.2.1 := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [GraphJoinPlateauLimitSymbols.inner_pathGradient,
      (hasFDerivAt_pathCoreCoordinate (z := (x.1, x.2.1)) hx₀ hx₁).2, real_inner_smul_left]
    ring
  have hmain := Ls.abs_pathCosine_sub_le_of_split hp hx hζ
    (graphJoinFrozenSymbols_metric_symm eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R
      hp hxq) (mul_pos (inv_pos.mpr hs) (inv_pos.mpr (norm_pos_iff.mpr hx₀))) hl
    (show 0 ≤ 2 * (Real.sqrt α * (ε * B)) by positivity) hx₀ hgc hgo hzκ hlen
  exact hmain.trans (le_of_eq (by ring))

include h₁ h₂ in
/-- Over each torus point the frozen phase is a centered slice of the base. -/
theorem exists_pathFrozenPhase_eq (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {p : TorusPhase}
    (hp : p ∈ torusPhaseSet) :
    ∃ θ : Angles, ∀ y, pathFrozenPhase eG L₁ L₂ base corr (p, y) = (base ∘ eG.symm) (θ, y) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  obtain ⟨θ, hθ⟩ := graph_frozen_base_centered_orbit
    (F := graphJoinTorusPhase eG L₁ L₂ base corr) (base := base ∘ eG.symm) (rate := (0 : ℝ × ℝ))
    (ν := (2 * Real.pi / L₁, 2 * Real.pi / L₂)) (div_ne_zero hpi hL₁) (div_ne_zero hpi hL₂)
    (fun θ x ↦ by
      rw [graphJoinTorusPhase_sin_cos hL₁ hL₂ h₁ h₂, graph_high_radius_phase_zero]
      rfl) p hp
  refine ⟨θ, fun y ↦ ?_⟩
  have h := hθ ((0 : ℝ), y)
  rw [graph_signed_torus_orbit_zero] at h
  rw [pathFrozenPhase, h, graphTrialBallSlowSlice, zero_smul, zero_add]

include h₁ h₂ in
/-- The comparison of the core primitive, matched at `x₀` to `2 (ξ - g)`, with the outer
coordinate on the overlap. The error consists of the square of `1 - v_b` and of the size `B₀` of
the ball correction, with `e₀ = α ε B₀ / 2`. -/
theorem glued_overlap_primitive_le (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0)
    {α L K ε B₀ Bv a b c x₀ : ℝ} {g : ℝ → ℝ} {fb : Angles × Space → ℝ}
    {Gc : Angles × ℝ × Space → ℝ}
    (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (hε : 0 ≤ ε)
    (hg : ContDiff ℝ 2 g)
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (ha : 0 ≤ a) (hb : b < interiorSimilarityRadius α L (K / 2)) (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hx₀ : x₀ ∈ Icc (vanishCloseHyperbolic a) (vanishCloseHyperbolic b))
    (hpos : ∀ ξ ∈ Icc (vanishCloseHyperbolic a) (vanishCloseHyperbolic b), 1 / 2 ≤ deriv g ξ)
    (hclose : ∀ ξ ∈ Icc (vanishCloseHyperbolic a) (vanishCloseHyperbolic b),
      |1 - deriv g ξ| ≤ Bv * α)
    (hsize : ∀ θ : Angles, ∀ y : Space, a ≤ ‖y‖ → ‖y‖ ≤ b →
      |fb (θ, similarityToHyperboloid y)| ≤ B₀)
    {x : RayT} (hp : x.1 ∈ torusPhaseSet) (hx : ‖x.2.1‖ ∈ Icc a b) :
    |graphRayCorePrimitive (deriv g) c x₀ (2 * (x₀ - g x₀)) (vanishCloseHyperbolic ‖x.2.1‖) -
        graphBandOuterPrimitive (pathFrozenPhase eG L₁ L₂ base corr) x| ≤
      (2 * Bv ^ 2 * (vanishCloseHyperbolic b - vanishCloseHyperbolic a) + 2) *
        (α ^ 2 + α * ε * B₀ / 2) := by
  have hb₁ : b < 1 := hb.trans (interiorSimilarityRadius_lt_one hα hL (half_pos hK))
  have hx₁ : ‖x.2.1‖ < 1 := hx.2.trans_lt hb₁
  obtain ⟨θ, hθ⟩ := exists_pathFrozenPhase_eq eG h₁ h₂ hL₁ hL₂ hp
  have hm : 0 < 1 - ‖x.2.1‖ := sub_pos.mpr hx₁
  have hpl : 0 < 1 + ‖x.2.1‖ := by positivity
  set ξ := vanishCloseHyperbolic ‖x.2.1‖ with hξ
  have hval : (base ∘ eG.symm) (θ, x.2.1) =
      g ξ + (α * ε / 2) * fb (θ, similarityToHyperboloid x.2.1) +
        Real.log (1 - ‖x.2.1‖ ^ 2) / 2 := by
    have h := (glued_slice_eventuallyEq_interior (a := 0) hα hL hK hscale (0 : Angles) θ hmatch
      (hx.2.trans_lt hb)).eq_of_nhds
    rw [← hbase, graphTrialBallSlowSlice, smul_zero, zero_add] at h
    rw [h]
    change g (Real.arsinh ‖similarityToHyperboloid x.2.1‖) +
      (α * ε / 2) * fb ((0 : ℝ) • (0 : Angles) + θ, similarityToHyperboloid x.2.1) + _ = _
    rw [arsinh_norm_similarityToHyperboloid hx₁, smul_zero, zero_add]
    rfl
  have hr : 2 * (ξ - g ξ) - graphBandOuterPrimitive (pathFrozenPhase eG L₁ L₂ base corr) x =
      α * ε * fb (θ, similarityToHyperboloid x.2.1) := by
    rw [graphBandOuterPrimitive, hθ, hval, hξ, vanishCloseHyperbolic,
      Real.log_div hpl.ne' hm.ne', show (1 - ‖x.2.1‖ ^ 2 : ℝ) = (1 - ‖x.2.1‖) * (1 + ‖x.2.1‖) by
        ring, Real.log_mul hm.ne' hpl.ne']
    ring
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  refine abs_graph_ray_core_primitive_sub_outer_le (G := fun s ↦ 2 * (s - g s))
    (hg.continuous_deriv (by norm_num)) hc hc' hx₀
    ⟨vanishCloseHyperbolic_mono ha hx.1 hx₁,
      vanishCloseHyperbolic_mono (norm_nonneg _) hx.2 hb₁⟩
    (fun s _ ↦ (((hasDerivAt_id' s).sub (hgd s).hasDerivAt).const_mul 2).hasDerivWithinAt)
    hpos hclose ?_
  rw [hr, abs_mul, abs_of_nonneg (mul_nonneg hα.le hε)]
  have h := mul_le_mul_of_nonneg_left (hsize θ x.2.1 hx.1 hx.2) (mul_nonneg hα.le hε)
  linarith only [h]

end Frozen

end NLW
