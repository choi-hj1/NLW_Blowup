module

public import NLW.Acoustic.VanishCloseReadoutControl
public import NLW.Acoustic.VanishCloseHighFaceRays

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The two path inputs at high frequency

Proposition 7.1, class (i), and (7.5), for the limiting symbols over the closed ball of radius `R`.

* `vanishCloseClassOneGeometry`: class (i) with the numerical threshold `M`. The magnitude is at
  least one and bounded by an arbitrary constant of the path, the control is bounded by `C₀`, and
  it is one fixed sign on every time interval with magnitude above `M`.
* `vanishCloseNullLineGrowth`: on an interval with one fixed sign the logarithm of the magnitude
  grows at least like `(1 + δ) |t - s| - C` in the direction of decreasing `a`.
* `vanishCloseClassOneGeometry.controlledBoxGeometry`: class (i) contains the paths over a box with
  magnitude ratio at most `M` and arbitrary controls bounded by `C₀`.
* `vanishCloseNullLineGrowth_of_nullArcs`: the growth follows from the physical coordinates
  `HighPhysicalNullArc` of the fixed-sign arcs.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space

variable {R : ℝ}

/-- The torus states with phase on the torus and position in the closed ball of radius `R`. -/
@[expose] def vanishCloseTorusRegion (R : ℝ) : Set RayT :=
  {q | q.1 ∈ torusPhaseSet ∧ q.2.1 ∈ closedBall (0 : Space) R}

/-- Proposition 7.1, class (i): complete paths of (7.2) over the closed ball with `1 ≤ k ≤ C_p` for
some finite `C_p`, control bounded by `C₀`, and control identically `1` or identically `-1` on each
connected interval where `k > M`. The conclusion is the regional form of (7.3), see
`rayPathRegionalEstimates.positive_oriented_control_liminf`. -/
@[expose] def vanishCloseClassOneGeometry (L : GraphJoinPlateauLimitSymbols R) (δ C₀ M : ℝ) :
    Prop :=
  ∀ (Cp : ℝ) (y : ℝ → RayT) (v : ℝ → ℝ),
    single_band_admissible_path (vanishCloseTorusRegion R) L.k Cp C₀
      (torusRayVelocity L.k L.mom L.Ω δ) y v →
    rayFixedSignAbove (L.k ∘ y) v M →
    ∃ (n escape P : ℝ → ℝ) (n₀ γ c₄ Bescape BP : ℝ),
      rayPathRegionalEstimates {t | (y t).2.1 = 0} n escape P v n₀ γ c₄ Bescape BP

/-- (7.5), in the form used in step 3 of the proof of Proposition 8.1: along an arc of (7.2) over
the closed ball with positive magnitude and control identically `σ = ±1`, traversed in the direction
of decreasing `a`, the logarithm of the magnitude grows by at least `(1 + δ) |t - s| - C`. -/
@[expose] def vanishCloseNullLineGrowth (L : GraphJoinPlateauLimitSymbols R) (δ C : ℝ) : Prop :=
  ∀ (y : ℝ → RayT) (s t σ : ℝ), (σ = 1 ∨ σ = -1) → σ * (t - s) = |t - s| →
    MapsTo y (uIcc s t) (vanishCloseTorusRegion R) → (∀ u ∈ uIcc s t, 0 < L.k (y u)) →
    AbsolutelyContinuousOnInterval y s t →
    (∀ᵐ u ∂volume.restrict (uIcc s t),
      HasDerivAt y (torusRayVelocity L.k L.mom L.Ω δ (y u) σ) u) →
    (1 + δ) * |t - s| - C ≤ Real.log (L.k (y t) / L.k (y s))

variable {L : GraphJoinPlateauLimitSymbols R} {δ C₀ M : ℝ}

theorem GraphJoinPlateauLimitSymbols.continuous_k (L : GraphJoinPlateauLimitSymbols R) :
    Continuous L.k := by
  have hb : Continuous fun q : RayT ↦ L.b (L.p₀, q.1, q.2.1) :=
    L.smooth_metric.continuous.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd.fst))
  exact Real.continuous_sqrt.comp ((hb.clm_apply continuous_snd.snd).inner continuous_snd.snd)

/-- Class (i) for controls bounded by `C₀` contains class (i) for smaller controls. -/
theorem vanishCloseClassOneGeometry.mono (h : vanishCloseClassOneGeometry L δ C₀ M) {C₁ : ℝ}
    (hC : C₁ ≤ C₀) : vanishCloseClassOneGeometry L δ C₁ M :=
  fun Cp y v hy ↦ h Cp y v ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1,
    hy.2.2.2.2.2.mono fun _ ht ↦ ht.trans hC⟩

/-- Class (i) of Proposition 7.1 contains, after division of the covectors by `lo`, the complete
paths over the box of magnitudes `[lo, hi]` with `hi ≤ M lo` and arbitrary controls bounded by `C₀`:
the fixed-sign condition is empty there. -/
theorem vanishCloseClassOneGeometry.controlledBoxGeometry
    (h : vanishCloseClassOneGeometry L δ C₀ M) {lo hi : ℝ} (hlo : 0 < lo) (hhi : hi ≤ M * lo) :
    vanishCloseControlledBoxGeometry L δ C₀ lo hi := by
  intro Cp y v ⟨hbox, hmag, hv, hac, hd, hvb⟩
  have hkh := graph_hamiltonianK_pos_homogeneous fun u ↦ L.b (L.p₀, u)
  have hmh := graph_hamiltonianM_pos_homogeneous fun u ↦ L.B (L.p₀, u)
  let D : RayT →L[ℝ] RayT := torusRayFiberScale lo⁻¹
  have hscale (t : ℝ) : L.k (D (y t)) = L.k (y t) / lo :=
    (hkh lo⁻¹ (inv_pos.mpr hlo) (y t)).trans (div_eq_inv_mul _ _).symm
  have hpos (t : ℝ) : 0 < L.k (y t) :=
    (div_pos_iff_of_pos_right hlo).mp (zero_lt_one.trans_le (hmag t).1)
  have hb₀ : ContDiff ℝ 2 fun u : TorusPhase × Space ↦ L.b (L.p₀, u) :=
    L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ 2 fun u : TorusPhase × Space ↦ L.B (L.p₀, u) :=
    L.smooth_drift.comp (contDiff_const.prodMk contDiff_id)
  refine h Cp (fun t ↦ D (y t)) v ⟨fun t _ ↦ ?_, fun t ↦ (hscale t).symm ▸ hmag t, hv,
    fun a b ↦ D.lipschitzWith.comp_absolutelyContinuousOnInterval (hac a b), ?_, hvb⟩ ?_
  · obtain ⟨x, hx, hxy⟩ := hbox (mem_univ t)
    have hm := mem_vanishCloseRayBox.mp hx
    change D (y t) ∈ vanishCloseTorusRegion R
    rw [← hxy]
    exact ⟨hm.1, hm.2.1⟩
  · filter_upwards [hd] with t ht
    have hk : DifferentiableAt ℝ L.k (y t) :=
      (contDiffAt_graph_hamiltonianK hb₀.contDiffAt
        (Real.sqrt_pos.mp (hpos t))).differentiableAt (by norm_num)
    have hm : DifferentiableAt ℝ L.mom (y t) :=
      (contDiffAt_graph_hamiltonianM hB₀.contDiffAt).differentiableAt (by norm_num)
    have hconj := (torus_ray_velocity_error_fiberScale L.Ω δ (v t) (y t) (inv_pos.mpr hlo)
      hkh hmh hk hm).1
    simp only [torusRayFiberScaleEquiv_apply] at hconj
    exact (D.hasFDerivAt.comp_hasDerivAt t ht).congr_deriv hconj.symm
  · intro I _ hI
    have hIe : I = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      have hl := hI t ht
      obtain ⟨x, hx, hxy⟩ := hbox (mem_univ t)
      simp only [Function.comp_apply, hscale] at hl
      rw [← hxy, L.k_logFaceRayToTorus_box hlo hx, lt_div_iff₀ hlo] at hl
      exact ((vanishCloseRayBox_magnitude hx).2.trans hhi).not_gt hl
    rw [hIe, Measure.restrict_empty]
    exact Or.inl (ae_zero.symm ▸ Filter.eventually_bot)

/-- Class (i) with controls bounded by one, in the form used for the compact high rays. -/
theorem vanishCloseClassOneGeometry.torusBandPathGeometry
    (h : vanishCloseClassOneGeometry L δ 1 M) :
    torusBandPathGeometry (vanishCloseTorusRegion R) L.k (torusRayVelocity L.k L.mom L.Ω δ) M :=
  h

/-- (7.5): the physical coordinates of the fixed-sign arcs, with constants `c₁ ≤ C₁` for the phase
graph and the two null derivatives, give the logarithmic growth with error `2 log (C₁ / c₁)`. -/
theorem vanishCloseNullLineGrowth_of_nullArcs {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hcC : c₁ ≤ C₁)
    (harc : ∀ (y : ℝ → RayT) (s t σ : ℝ), s ≠ t → (σ = 1 ∨ σ = -1) →
      MapsTo y (uIcc s t) (vanishCloseTorusRegion R) → (∀ u ∈ uIcc s t, 0 < L.k (y u)) →
      AbsolutelyContinuousOnInterval y s t →
      (∀ᵐ u ∂volume.restrict (uIcc s t),
        HasDerivAt y (torusRayVelocity L.k L.mom L.Ω δ (y u) σ) u) →
      Nonempty (HighPhysicalNullArc (fun u ↦ L.k (y u)) s t σ δ c₁ C₁)) :
    vanishCloseNullLineGrowth L δ (2 * Real.log (C₁ / c₁)) := by
  intro y s t σ hσ hdir hy hpos hac hd
  by_cases hst : s = t
  · subst t
    have hn := Real.log_nonneg ((one_le_div hc₁).mpr hcC)
    rw [sub_self, abs_zero, mul_zero, zero_sub, div_self (hpos s left_mem_uIcc).ne', Real.log_one]
    linarith only [hn]
  · obtain ⟨p⟩ := harc y s t σ hst hσ hy hpos hac hd
    exact high_log_comparison_of_physical_arc hdir p.position_ac p.covector_ac
      p.timeCovector_ne p.covector_deriv p.covector_null p.position_deriv p.phase_ac
      p.phase_deriv p.timeDerivative_continuousOn p.gradient_continuousOn
      (L.continuous_k.comp_continuousOn hac.continuousOn)
      p.magnitude_pairing hc₁ hcC p.timelike_lower p.timelike_upper p.phase_bound

end NLW
