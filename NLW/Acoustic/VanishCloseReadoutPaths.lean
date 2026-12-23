module

public import NLW.Acoustic.VanishCloseReadoutAxis
public import NLW.Acoustic.GraphGluedPacketBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Class (i) path geometry from estimates on the field

Proposition 7.1, class (i) with `C_p ≤ M`, for the limiting symbols and for all measurable controls
bounded by `C₀`.

The regional path estimates are assembled from inequalities at single states of the box: the radial
motion in the core and in the outer chart, the slope of the two direction cosines where they are
small, and their comparison on the overlap. In the packet region `κ ≤ 2` the slope has no sign at
single states, so there the input is the conclusion of Lemma 7.5 on complete paths.

* `VanishClosePathEstimates`: these estimates on a box.
* `vanishCloseControlledBoxGeometry_of_estimates`: the class (i) geometry on the box.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space

variable {R : ℝ}

/-- The torus states over the box of magnitudes `[lo, hi]`. -/
@[expose] def vanishCloseTorusBox (L : GraphJoinPlateauLimitSymbols R) (lo hi : ℝ) : Set RayT :=
  logFaceRayToTorus L.k '' vanishCloseRayBox R lo hi

/-- A state over a box with positive magnitudes has phase on the torus, position in the
closed ball and nonzero covector. -/
theorem vanishCloseTorusBox_base {L : GraphJoinPlateauLimitSymbols R} {lo hi : ℝ} (hlo : 0 < lo)
    {q : RayT} (hq : q ∈ vanishCloseTorusBox L lo hi) :
    q.1 ∈ torusPhaseSet ∧ q.2.1 ∈ closedBall (0 : Space) R ∧ q.2.2 ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := hq
  have h := mem_vanishCloseRayBox.mp hx
  have hk : 0 < L.k (resolvedRayUnit (logFaceRayToResolved x)) :=
    graph_hamiltonianK_pos (L.metric_pos_box hx)
  have hn : (logFaceRayToResolved x).2.2.2 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp h.2.2.2]; exact one_ne_zero)
  exact ⟨h.1, h.2.1, smul_ne_zero (div_pos (hlo.trans_le
    (vanishCloseRayBox_magnitude hx).1) hk).ne' hn⟩

/-- The hyperbolic radius of a similarity radius. -/
@[expose] def vanishCloseHyperbolic (r : ℝ) : ℝ := Real.log ((1 + r) / (1 - r)) / 2

theorem vanishCloseHyperbolic_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    vanishCloseHyperbolic r ≤ vanishCloseHyperbolic s := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs
  have h2 : 0 < 1 - r := sub_pos.mpr (hrs.trans_lt hs)
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) zero_le_two
  exact div_le_div₀ (by linarith only [hr, hrs]) (by linarith only [hrs]) h1
    (by linarith only [hrs])

theorem vanishCloseHyperbolic_nonneg {r : ℝ} (hr : 0 ≤ r) (h : r < 1) :
    0 ≤ vanishCloseHyperbolic r := by
  have h0 := vanishCloseHyperbolic_mono le_rfl hr h
  rwa [vanishCloseHyperbolic, add_zero, sub_zero, div_one, Real.log_one, zero_div] at h0

/-- Proposition 7.1, class (i): the estimates behind the path average, on the states over a box and
for controls bounded by `C₀`. The core cosine `nc` and the outer cosine `no` are joined between the
similarity radii `a < b`; `vb` is the radial speed of the reference core graph as a function of the
hyperbolic radius and `c` is the threshold `n₀ / (4 C₀)` of Section 7.6, reached at hyperbolic
radius `ξ₀`. The set `packet` contains the states with `κ ≤ 2`. -/
structure VanishClosePathEstimates (L : GraphJoinPlateauLimitSymbols R) (δ C₀ lo hi : ℝ)
    (f : TorusPhase × Space → ℝ) (vb : ℝ → ℝ) (nc no : RayT → ℝ) (packet : Set RayT)
    (α a b c ξ₀ n₀ : ℝ) where
  /-- Error of the core motion. -/
  E : ℝ
  /-- Error of the outer motion. -/
  Eo : ℝ
  /-- Slope of the core cosine. -/
  γ₀ : ℝ
  /-- Slope of both cosines on the scale `1 / α`. -/
  γ : ℝ
  /-- Distance of the two cosines on the overlap. -/
  Δ : ℝ
  Cχ : ℝ
  Cm : ℝ
  B : ℝ
  e₀ : ℝ
  x₀ : ℝ
  F₀ : ℝ
  /-- Opening of the cone at the center, a larger opening, the distance of `nc` to the
  Cartesian cosine near the axis, and the radius on which that holds. -/
  e : ℝ
  e' : ℝ
  τ : ℝ
  ρ : ℝ
  smooth_phase : ContDiff ℝ 1 f
  continuous_speed : Continuous vb
  α_pos : 0 < α
  a_pos : 0 < a
  a_lt : a < b
  b_lt : b < 1
  c_pos : 0 < c
  c_lt : c < 1
  n₀_pos : 0 < n₀
  γ₀_pos : 0 < γ₀
  γ_pos : 0 < γ
  Δ_nonneg : 0 ≤ Δ
  Cχ_nonneg : 0 ≤ Cχ
  threshold : ξ₀ < vanishCloseHyperbolic a
  speed_low : ∀ ξ, 0 ≤ ξ → ξ ≤ ξ₀ → vb ξ ∈ Icc 0 c
  speed_high : ∀ ξ, ξ₀ < ξ → ξ ≤ vanishCloseHyperbolic b → vb ξ ∈ Icc c 1
  low_budget : C₀ * c + E ≤ n₀ / 2
  core_budget : E / c ≤ n₀ / 2
  outer_budget : Eo ≤ n₀ / 2
  patch_budget : rayPrimitivePatchError Cχ Cm B α e₀ (E / c) Eo ≤ n₀ / 2
  cosine_budget : Cχ * Δ ≤ γ / 2
  regular_core : ∀ q ∈ vanishCloseTorusBox L lo hi, q.2.1 ≠ 0 → ‖q.2.1‖ ≤ b → ContDiffAt ℝ 1 nc q
  regular_outer : ∀ q ∈ vanishCloseTorusBox L lo hi, a ≤ ‖q.2.1‖ → ContDiffAt ℝ 1 no q
  /-- The first equation of (7.25). -/
  core_motion : ∀ q ∈ vanishCloseTorusBox L lo hi, q.2.1 ≠ 0 → ‖q.2.1‖ ≤ b → ∀ v, |v| ≤ C₀ →
    |(1 - vb (vanishCloseHyperbolic ‖q.2.1‖) ^ 2) * fderiv ℝ graphBandHyperbolicRadius q
      (torusRayVelocity L.k L.mom L.Ω δ q v) -
        (nc q - v * vb (vanishCloseHyperbolic ‖q.2.1‖))| ≤ E
  /-- The first equation of (7.12). -/
  outer_motion : ∀ q ∈ vanishCloseTorusBox L lo hi, a ≤ ‖q.2.1‖ → ∀ v, |v| ≤ C₀ →
    |fderiv ℝ (graphBandOuterPrimitive f) q (torusRayVelocity L.k L.mom L.Ω δ q v) + v - no q| ≤ Eo
  core_slope : ∀ q ∈ vanishCloseTorusBox L lo hi, q.2.1 ≠ 0 → ‖q.2.1‖ ≤ b → ∀ v, |v| ≤ C₀ →
    |nc q| ≤ n₀ + Δ → γ₀ ≤ fderiv ℝ nc q (torusRayVelocity L.k L.mom L.Ω δ q v)
  core_slope_overlap : ∀ q ∈ vanishCloseTorusBox L lo hi, ‖q.2.1‖ ∈ Icc a b → ∀ v, |v| ≤ C₀ →
    |nc q| ≤ n₀ + Δ → γ / α ≤ fderiv ℝ nc q (torusRayVelocity L.k L.mom L.Ω δ q v)
  outer_slope : ∀ q ∈ vanishCloseTorusBox L lo hi, a ≤ ‖q.2.1‖ → q ∉ packet → ∀ v, |v| ≤ C₀ →
    |no q| ≤ n₀ + Δ → γ / α ≤ fderiv ℝ no q (torusRayVelocity L.k L.mom L.Ω δ q v)
  overlap_speed : ∀ q ∈ vanishCloseTorusBox L lo hi, ‖q.2.1‖ ∈ Icc a b →
    1 / 2 ≤ vb (vanishCloseHyperbolic ‖q.2.1‖) ∧
      |1 - vb (vanishCloseHyperbolic ‖q.2.1‖)| ≤ B * α ∧ |nc q| ≤ 1 ∧ |nc q - no q| ≤ Δ
  overlap_primitive : ∀ q ∈ vanishCloseTorusBox L lo hi, ‖q.2.1‖ ∈ Icc a b →
    |graphRayCorePrimitive vb c x₀ F₀ (vanishCloseHyperbolic ‖q.2.1‖) -
      graphBandOuterPrimitive f q| ≤ Cm * (α ^ 2 + e₀)
  overlap_cutoff : ∀ q ∈ vanishCloseTorusBox L lo hi, ‖q.2.1‖ ∈ Icc a b → ∀ v, |v| ≤ C₀ →
    |fderiv ℝ (graphBandCoreWeight a b) q (torusRayVelocity L.k L.mom L.Ω δ q v)| ≤ Cχ / α
  packet_outer : ∀ q ∈ packet, b < ‖q.2.1‖
  /-- Lemma 7.5 for the complete paths over the box. -/
  tangency : ∀ (Cp : ℝ) (y : ℝ → RayT) (v : ℝ → ℝ),
    single_band_admissible_path (vanishCloseTorusBox L lo hi) (fun q ↦ L.k q / lo) Cp C₀
      (torusRayVelocity L.k L.mom L.Ω δ) y v → ∀ t, y t ∈ packet → n₀ < |no (y t)|
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ a
  τ_nonneg : 0 ≤ τ
  cone_lt : e < e'
  cone_budget : (n₀ + τ) * (1 + e') < 1 - e'
  cone : ∀ θ ∈ torusPhaseSet, ∀ ξ : Space, ‖ξ‖ = 1 → ∀ v : ℝ, |v| ≤ C₀ →
    ‖(torusRayVelocity L.k L.mom L.Ω δ (θ, 0, ξ) v).2.1 - ξ‖ ≤ e
  axis_cosine : ∀ q ∈ vanishCloseTorusBox L lo hi, q.2.1 ≠ 0 → ‖q.2.1‖ < ρ →
    |nc q - graphBandCartesianCosine q| ≤ τ

/-- Proposition 7.1, class (i) with `C_p ≤ M`: the estimates of `VanishClosePathEstimates` give the
regional path geometry on the box for every measurable control bounded by `C₀`. The jumps at the
axis, the absolute continuity and the bounds of the coordinates, the slope of the joined cosine and
the slopes of the escape coordinate and of the joined primitive are proved. -/
theorem vanishCloseControlledBoxGeometry_of_estimates (L : GraphJoinPlateauLimitSymbols R)
    (hR : 0 ≤ R) {δ C₀ lo hi : ℝ} (hlo : 0 < lo) {f : TorusPhase × Space → ℝ} {vb : ℝ → ℝ}
    {nc no : RayT → ℝ} {packet : Set RayT} {α a b c ξ₀ n₀ : ℝ}
    (D : VanishClosePathEstimates L δ C₀ lo hi f vb nc no packet α a b c ξ₀ n₀) :
    vanishCloseControlledBoxGeometry L δ C₀ lo hi := by
  intro Cp y v hy
  let S := vanishCloseTorusBox L lo hi
  let Z := torusRayVelocity L.k L.mom L.Ω δ
  have hyS (t : ℝ) : y t ∈ S := hy.1 (mem_univ t)
  have hbase (t : ℝ) := vanishCloseTorusBox_base hlo (hyS t)
  let H := vanishCloseHyperbolic a + 1
  have hH : ξ₀ < H := D.threshold.trans (lt_add_one _)
  have hH₀ : 0 ≤ H := add_nonneg (vanishCloseHyperbolic_nonneg D.a_pos.le (D.a_lt.trans D.b_lt))
    zero_le_one
  let n := graphBandPatch a b nc no ∘ y
  let escape := graphBandPatch a b graphBandHyperbolicRadius (fun _ ↦ H) ∘ y
  let P := graphBandPatch a b (graphRayCorePrimitive vb c D.x₀ D.F₀ ∘ graphBandHyperbolicRadius)
    (graphBandOuterPrimitive f) ∘ y
  obtain ⟨hclosed, hac, BP, hBP⟩ := graph_band_patched_coordinate_regular_fields
    (x₀ := D.x₀) (F₀ := D.F₀) hy.2.2.2.1 (fun t ↦ ⟨(hbase t).1, (hbase t).2.1⟩)
    D.smooth_phase D.continuous_speed D.c_pos D.a_lt D.b_lt hH₀
    (fun t h₀ hb ↦ D.regular_core _ (hyS t) h₀ hb) (fun t _ ha ↦ D.regular_outer _ (hyS t) ha)
  have hyc : Continuous y := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have h₁ : t - 1 < t := sub_lt_self _ zero_lt_one
    have h₂ : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
    have h := (hy.2.2.2.1 (t - 1) (t + 1)).continuousOn
    rw [uIcc_of_le (h₁.trans h₂).le] at h
    exact h.continuousAt (Icc_mem_nhds h₁ h₂)
  have hnR : Continuous fun s ↦ ‖(y s).2.1‖ := hyc.snd.fst.norm
  -- jumps at the axis
  have hjump := (L.axis_jumps hR D.cone_lt (add_pos_of_pos_of_nonneg D.n₀_pos D.τ_nonneg)
    D.cone_budget D.ρ_pos D.cone (fun q hq ↦ ⟨(vanishCloseTorusBox_base hlo hq).1,
      (vanishCloseTorusBox_base hlo hq).2.2⟩) hy (N := n) (fun t h₀ hr ↦ by
        change |graphBandPatch a b nc no (y t) - _| ≤ _
        rw [graph_band_patch_eq_inner D.a_lt (hr.le.trans D.ρ_le)]
        exact D.axis_cosine _ (hyS t) h₀ hr)).2
  simp only [add_sub_cancel_right] at hjump
  -- derivatives along the path
  have hchain {g : RayT → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 1 g (y t))
      (hd : HasDerivAt y (Z (y t) (v t)) t) :
      HasDerivAt (g ∘ y) (fderiv ℝ g (y t) (Z (y t) (v t))) t :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
  have hξreg (t : ℝ) (h₀ : (y t).2.1 ≠ 0) (hb : ‖(y t).2.1‖ ≤ b) :
      ContDiffAt ℝ 1 graphBandHyperbolicRadius (y t) :=
    contDiffAt_graph_band_hyperbolic_radius h₀ (hb.trans_lt D.b_lt)
  have hoff {t : ℝ} (ha : a ≤ ‖(y t).2.1‖) : (y t).2.1 ≠ 0 :=
    norm_pos_iff.mp (D.a_pos.trans_le ha)
  have hWreg (t : ℝ) (ha : a ≤ ‖(y t).2.1‖) : ContDiffAt ℝ 1 (graphBandCoreWeight a b) (y t) :=
    Real.smoothTransition.contDiffAt.comp (y t)
      ((contDiffAt_const.sub (graph_band_radius_regular (hoff ha)).1).div_const _)
  -- slope of the joined cosine
  let γf := min D.γ₀ (D.γ / 2 / α)
  have hγf : 0 < γf := lt_min D.γ₀_pos (div_pos (half_pos D.γ_pos) D.α_pos)
  have hγle : D.γ / 2 / α ≤ D.γ / α :=
    div_le_div_of_nonneg_right (half_le_self D.γ_pos.le) D.α_pos.le
  have hslope : ∀ᵐ t ∂volume, t ∉ {t | (y t).2.1 = 0} → |n t| ≤ n₀ → γf ≤ deriv n t := by
    filter_upwards [hy.2.2.2.2.1, hy.2.2.2.2.2] with t hd hv h₀ hn
    have hle : n₀ ≤ n₀ + D.Δ := le_add_of_nonneg_right D.Δ_nonneg
    rcases lt_or_ge ‖(y t).2.1‖ a with ha | ha
    · have heq : n =ᶠ[𝓝 t] nc ∘ y := by
        filter_upwards [hnR.continuousAt.eventually (Iio_mem_nhds ha)] with s hs
        exact graph_band_patch_eq_inner D.a_lt (le_of_lt hs)
      have hb := (ha.trans D.a_lt).le
      rw [heq.deriv_eq, (hchain (D.regular_core _ (hyS t) h₀ hb) hd).deriv]
      rw [heq.eq_of_nhds] at hn
      exact (min_le_left _ _).trans (D.core_slope _ (hyS t) h₀ hb _ hv (hn.trans hle))
    rcases lt_or_ge b ‖(y t).2.1‖ with hb | hb
    · have heq : n =ᶠ[𝓝 t] no ∘ y := by
        filter_upwards [hnR.continuousAt.eventually (Ioi_mem_nhds hb)] with s hs
        exact graph_band_patch_eq_outer D.a_lt (le_of_lt hs)
      rw [heq.deriv_eq, (hchain (D.regular_outer _ (hyS t) ha) hd).deriv]
      rw [heq.eq_of_nhds] at hn
      have hp : y t ∉ packet := fun hp ↦ (D.tangency Cp y v hy t hp).not_ge hn
      exact (min_le_right _ _).trans
        (hγle.trans (D.outer_slope _ (hyS t) ha hp _ hv (hn.trans hle)))
    · have hp : y t ∉ packet := fun hp ↦ (D.packet_outer _ hp).not_ge hb
      have hc := hchain (D.regular_core _ (hyS t) (hoff ha) hb) hd
      have ho := hchain (D.regular_outer _ (hyS t) ha) hd
      have hw := hchain (hWreg t ha) hd
      refine (min_le_right _ _).trans (graph_band_patched_cosine_deriv_ge_on_overlap
        D.α_pos D.Cχ_nonneg D.Δ_nonneg D.cosine_budget hw.differentiableAt ?_ hc.differentiableAt
        ho.differentiableAt (D.overlap_speed _ (hyS t) ⟨ha, hb⟩).2.2.2 (fun h ↦ ?_) (fun h ↦ ?_) hn)
      · rw [hw.deriv]
        exact D.overlap_cutoff _ (hyS t) ⟨ha, hb⟩ _ hv
      · rw [hc.deriv]
        exact D.core_slope_overlap _ (hyS t) ⟨ha, hb⟩ _ hv h
      · rw [ho.deriv]
        exact D.outer_slope _ (hyS t) ha hp _ hv h
  -- slope of the escape coordinate
  have hescape : ∀ᵐ t ∂volume, (y t).2.1 ≠ 0 → escape t ≤ ξ₀ →
      (n₀ ≤ n t → n₀ / 2 ≤ deriv escape t) ∧ (n t ≤ -n₀ → deriv escape t ≤ -(n₀ / 2)) := by
    refine ae_graph_band_patched_escape_slope (vb := fun t ↦ vb (vanishCloseHyperbolic ‖(y t).2.1‖))
      (E := D.E) hyc D.a_pos.le D.a_lt D.b_lt hH D.threshold D.n₀_pos D.low_budget hy.2.2.2.2.2 ?_
    filter_upwards [hy.2.2.2.2.1, hy.2.2.2.2.2] with t hd hv h₀ ha hξ
    have hb := (ha.trans D.a_lt).le
    have hlow := D.speed_low _ (vanishCloseHyperbolic_nonneg (norm_nonneg (y t).2.1)
      (hb.trans_lt D.b_lt)) hξ
    refine ⟨hlow, ?_, ?_⟩
    · have h := pow_le_pow_left₀ hlow.1 hlow.2 2
      have h' : c ^ 2 < 1 := pow_lt_one₀ D.c_pos.le D.c_lt two_ne_zero
      linarith only [h, h']
    · have hn : n t = nc (y t) := graph_band_patch_eq_inner D.a_lt ha.le
      rw [(hchain (hξreg t h₀ hb) hd).deriv, hn]
      exact D.core_motion _ (hyS t) h₀ hb _ hv
  -- slope of the joined primitive
  have hprim : ∀ᵐ t ∂volume, (y t).2.1 ≠ 0 → ξ₀ < escape t →
      (n₀ ≤ n t → n₀ / 2 ≤ deriv P t + v t) ∧ (n t ≤ -n₀ → deriv P t + v t ≤ -(n₀ / 2)) := by
    filter_upwards [hy.2.2.2.2.1, hy.2.2.2.2.2] with t hd hv h₀ hesc
    refine graph_band_patched_primitive_slope (E := D.E) (Eouter := D.Eo) (α := α) (B := D.B)
      (Cχ := D.Cχ) (Cm := D.Cm) (e₀ := D.e₀) D.a_lt D.c_pos D.n₀_pos D.continuous_speed
      D.core_budget D.outer_budget D.patch_budget hyc.continuousAt ?_ ?_ ?_
    · intro hb
      have hξ := hchain (hξreg t h₀ hb) hd
      have hgt : ξ₀ < vanishCloseHyperbolic ‖(y t).2.1‖ := by
        rcases lt_or_ge ‖(y t).2.1‖ a with ha | ha
        · have h : escape t = graphBandHyperbolicRadius (y t) :=
            graph_band_patch_eq_inner D.a_lt ha.le
          rw [h] at hesc
          exact hesc
        · exact D.threshold.trans_le
            (vanishCloseHyperbolic_mono D.a_pos.le ha (hb.trans_lt D.b_lt))
      refine ⟨hξ.differentiableAt.hasDerivAt, D.speed_high _ hgt
        (vanishCloseHyperbolic_mono (norm_nonneg _) hb D.b_lt), ?_⟩
      rw [hξ.deriv]
      exact D.core_motion _ (hyS t) h₀ hb _ hv
    · intro ha
      have hr := hchain ((graph_band_outer_primitive_regular D.smooth_phase 0).1 _ h₀) hd
      refine ⟨hr.differentiableAt, ?_⟩
      rw [hr.deriv]
      exact D.outer_motion _ (hyS t) ha _ hv
    · intro hab
      have hw := hchain (hWreg t hab.1) hd
      obtain ⟨h1, h2, h3, -⟩ := D.overlap_speed _ (hyS t) hab
      refine ⟨hw.differentiableAt, ?_, h1, h2, h3, D.overlap_primitive _ (hyS t) hab⟩
      rw [hw.deriv]
      exact D.overlap_cutoff _ (hyS t) hab _ hv
  exact ⟨n, escape, P, n₀, γf, ξ₀, 0, BP, D.n₀_pos, hγf, hclosed, hac, hjump, hBP, hslope,
    hescape.mono fun _ h h₀ ↦ h h₀, hprim.mono fun _ h h₀ ↦ h h₀⟩

end NLW
