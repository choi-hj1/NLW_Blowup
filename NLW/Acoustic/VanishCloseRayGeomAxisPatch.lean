module

public import NLW.Acoustic.VanishCloseRayGeomUnit
public import NLW.Acoustic.VanishCloseReadoutAxis
public import NLW.Acoustic.GraphGluedPacketBounds

import NLW.Acoustic.VanishCloseRayGeomAxisSlope
import NLW.Acoustic.VanishCloseRayGeomSlope
import NLW.Acoustic.VanishClosePathEstOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The direction cosine near the axis

Lemma 7.6. The core cosine is close to the Cartesian cosine of the direction near the axis, but not
equal to it. The two are joined between the radii `ρ₁ / 2` and `ρ₁`. Both increase at a rate
comparable to `1 / ρ₁` there, so the join increases as well if their distance is small,
independently of `ρ₁`.

* `RayGeomAxisFields`: the properties of the core cosine near the axis.
* `rayGeomAxisCosine`: the joined cosine.
* `exists_axis_patch`: its properties for small `ρ₁`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space

variable {R : ℝ}

/-- The core cosine near the axis: the cone of directions of motion at the center, the distance to
the Cartesian cosine, and the slope. -/
structure RayGeomAxisFields (S : GraphJoinPlateauLimitSymbols R) (δ C₀ : ℝ) (nc : RayT → ℝ)
    (e n₁ τ ρ : ℝ) : Prop where
  ρ_pos : 0 < ρ
  cone : ∀ θ ∈ torusPhaseSet, ∀ ξ : Space, ‖ξ‖ = 1 → ∀ v : ℝ, |v| ≤ C₀ →
    ‖(torusRayVelocity S.k S.mom S.Ω δ (θ, 0, ξ) v).2.1 - ξ‖ ≤ e
  regular : ∀ x : RayT, x.1 ∈ torusPhaseSet → x.2.1 ∈ closedBall (0 : Space) R → x.2.1 ≠ 0 →
    x.2.2 ≠ 0 → ‖x.2.1‖ < ρ → ContDiffAt ℝ 1 nc x
  close : ∀ x : RayT, x.1 ∈ torusPhaseSet → x.2.1 ≠ 0 → x.2.2 ≠ 0 → ‖x.2.1‖ < ρ →
    |nc x - graphBandCartesianCosine x| ≤ τ
  slope : ∀ x : RayT, x.1 ∈ torusPhaseSet → x.2.1 ∈ closedBall (0 : Space) R → x.2.1 ≠ 0 →
    x.2.2 ≠ 0 → ‖x.2.1‖ < ρ → ∀ v : ℝ, |v| ≤ C₀ → |nc x| ≤ n₁ →
      (‖x.2.1‖⁻¹ - 2) / 8 ≤ fderiv ℝ nc x (torusRayVelocity S.k S.mom S.Ω δ x v)

/-- The joined cosine near the axis. -/
@[expose] def rayGeomAxisCosine (ρ₁ : ℝ) (nc : RayT → ℝ) : RayT → ℝ :=
  graphBandPatch (ρ₁ / 2) ρ₁ graphBandCartesianCosine nc

/-- The Cartesian cosine is regular off the axis. -/
theorem contDiffAt_cartesianCosine {x : RayT} (hy : x.2.1 ≠ 0) (hζ : x.2.2 ≠ 0) :
    ContDiffAt ℝ 1 graphBandCartesianCosine x := by
  have h₁ : ContDiffAt ℝ 1 graphBandAxisDirection x :=
    ((contDiffAt_snd.snd.norm ℝ hζ).inv (norm_ne_zero_iff.mpr hζ)).smul contDiffAt_snd.snd
  exact (h₁.inner ℝ contDiffAt_snd.fst).div (contDiffAt_snd.fst.norm ℝ hy)
    (norm_ne_zero_iff.mpr hy)

/-- The cutoff between two radii is regular off the axis. -/
theorem contDiffAt_coreWeight (a b : ℝ) {x : RayT} (hy : x.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (graphBandCoreWeight a b) x :=
  Real.smoothTransition.contDiffAt.comp x
    ((contDiffAt_const.sub (contDiffAt_snd.fst.norm ℝ hy)).div_const _)

variable {S : GraphJoinPlateauLimitSymbols R} {δ C₀ e n₁ τ ρ : ℝ} {nc : RayT → ℝ}

/-- The Cartesian cosine and the cutoff along the ray field at a unit direction near the axis. -/
private theorem cartesian_along {ρ₁ F S₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hS₁ : ∀ t, |deriv Real.smoothTransition t| ≤ S₁) {q : RayR} (hu : ‖q.2.2.2‖ = 1)
    (hy : q.2.1 ≠ 0) {v : ℝ} {Γ : ℝ → RayT} (hΓ₀ : Γ 0 = resolvedRayUnit q)
    (dΓ : HasDerivAt Γ (torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit q) v) 0)
    (hcone : ‖(torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit q) v).2.1 - q.2.2.2‖ ≤ 1 / 8)
    (hF : ‖(resolvedRayVelocity S.k S.mom S.Ω δ q v).2.2.2‖ ≤ F) :
    (|graphBandCartesianCosine (resolvedRayUnit q)| ≤ 1 / 2 →
      1 / (2 * ‖q.2.1‖) - F ≤ deriv (graphBandCartesianCosine ∘ Γ) 0) ∧
    |deriv (graphBandCoreWeight (ρ₁ / 2) ρ₁ ∘ Γ) 0| ≤ 3 * S₁ / ρ₁ := by
  set Z := torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit q) v with hZ
  set u := q.2.2.2 with hudef
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hyn : 0 < ‖q.2.1‖ := norm_pos_iff.mpr hy
  have dY : HasDerivAt (fun t ↦ (Γ t).2.1) Z.2.1 0 := dΓ.snd.fst
  have dζ : HasDerivAt (fun t ↦ (Γ t).2.2) Z.2.2 0 := dΓ.snd.snd
  have hY₀ : (Γ 0).2.1 = q.2.1 := by rw [hΓ₀]; rfl
  have hζ₀ : (Γ 0).2.2 = u := by rw [hΓ₀]; rfl
  have hS₀ : 0 ≤ S₁ := (abs_nonneg _).trans (hS₁ 0)
  constructor
  · intro hn
    -- the unit direction
    have dn : HasDerivAt (fun t ↦ ‖(Γ t).2.2‖) ⟪u, Z.2.2⟫_ℝ 0 := by
      have h := dζ.norm_sq.sqrt (by rw [hζ₀, hu]; norm_num)
      have e₁ : (fun t ↦ √(‖(Γ t).2.2‖ ^ 2)) = fun t ↦ ‖(Γ t).2.2‖ :=
        funext fun t ↦ Real.sqrt_sq (norm_nonneg _)
      rw [e₁, hζ₀, Real.sqrt_sq (norm_nonneg _), hu] at h
      exact h.congr_deriv (by ring)
    have dU : HasDerivAt (fun t ↦ graphBandAxisDirection (Γ t))
        (resolvedRayVelocity S.k S.mom S.Ω δ q v).2.2.2 0 := by
      have h := (dn.fun_inv (by rw [hζ₀, hu]; exact one_ne_zero)).fun_smul dζ
      rw [hζ₀, hu] at h
      refine h.congr_deriv ?_
      change (1 : ℝ)⁻¹ • Z.2.2 + (-⟪u, Z.2.2⟫_ℝ / 1 ^ 2) • u = Z.2.2 - ⟪u, Z.2.2⟫_ℝ • u
      rw [inv_one, one_smul, one_pow, div_one, neg_smul, sub_eq_add_neg]
    have hU₀ : graphBandAxisDirection (Γ 0) = u := by
      rw [graphBandAxisDirection, hζ₀, hu, inv_one, one_smul]
    have hc : graphBandCartesianCosine (resolvedRayUnit q) = ⟪u, q.2.1⟫_ℝ / ‖q.2.1‖ := by
      rw [graphBandCartesianCosine, ← hΓ₀, hU₀, hY₀]
    rw [hc] at hn
    obtain ⟨d, hd, hdl⟩ := cartesian_cosine_slope dY dU hY₀ hU₀ hy hu hcone hF hn
    have h : deriv (graphBandCartesianCosine ∘ Γ) 0 = d := HasDerivAt.deriv hd
    rw [h]
    exact hdl
  · have dn : HasDerivAt (fun t ↦ ‖(Γ t).2.1‖) (⟪q.2.1, Z.2.1⟫_ℝ / ‖q.2.1‖) 0 := by
      have h := dY.norm_sq.sqrt (by rw [hY₀]; positivity)
      have e₁ : (fun t ↦ √(‖(Γ t).2.1‖ ^ 2)) = fun t ↦ ‖(Γ t).2.1‖ :=
        funext fun t ↦ Real.sqrt_sq (norm_nonneg _)
      rw [e₁, hY₀, Real.sqrt_sq hyn.le] at h
      refine h.congr_deriv ?_
      field_simp
    have hsm := (Real.smoothTransition.contDiffAt (n := 1)
      (x := (ρ₁ - ‖(Γ 0).2.1‖) / (ρ₁ - ρ₁ / 2))).differentiableAt (by simp)
    have h := hsm.hasDerivAt.comp (0 : ℝ) ((dn.const_sub ρ₁).div_const (ρ₁ - ρ₁ / 2))
    have h' : deriv (graphBandCoreWeight (ρ₁ / 2) ρ₁ ∘ Γ) 0 = _ := HasDerivAt.deriv h
    rw [h', abs_mul, abs_div, abs_neg, abs_div, abs_of_pos hyn,
      abs_of_pos (by linarith only [hρ₁] : 0 < ρ₁ - ρ₁ / 2)]
    have hspeed : |⟪q.2.1, Z.2.1⟫_ℝ| / ‖q.2.1‖ ≤ 9 / 8 := by
      rw [div_le_iff₀ hyn]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h₂ : ‖Z.2.1‖ ≤ 9 / 8 := by
        have := norm_add_le (Z.2.1 - u) u
        rw [sub_add_cancel, hu] at this
        linarith only [this, hcone]
      rw [mul_comm]
      gcongr
    calc |deriv Real.smoothTransition ((ρ₁ - ‖(Γ 0).2.1‖) / (ρ₁ - ρ₁ / 2))| *
          (|⟪q.2.1, Z.2.1⟫_ℝ| / ‖q.2.1‖ / (ρ₁ - ρ₁ / 2)) ≤ S₁ * (9 / 8 / (ρ₁ - ρ₁ / 2)) := by
          have h₃ : 0 < ρ₁ - ρ₁ / 2 := by linarith only [hρ₁]
          gcongr
          exact hS₁ _
      _ = 9 / 4 * S₁ / ρ₁ := by
        field_simp
        norm_num
        ring
      _ ≤ 3 * S₁ / ρ₁ := by gcongr; norm_num

/-- The slope of the joined cosine from the slopes of its two branches at one point. -/
private theorem axis_slope_of_branches {ρ₁ F S₁ n₀ : ℝ} {x Z : RayT} {Γ : ℝ → RayT} (hρ₁ : 0 < ρ₁)
    (l₄ : ρ₁ ≤ 1 / 32) (l₅ : ρ₁ ≤ 1 / (4 * (F + 1))) (hF₀ : 0 ≤ F) (hS₀ : 0 ≤ S₁) (hτ : 0 ≤ τ)
    (hτ₀ : τ ≤ 1 / (96 * (S₁ + 1))) (hn₂ : n₀ + τ ≤ 1 / 2) (hy : x.2.1 ≠ 0) (hqρ : ‖x.2.1‖ ≤ ρ₁)
    (hΓ₀ : Γ 0 = x) (dΓ : HasDerivAt Γ Z 0) (hrk : ContDiffAt ℝ 1 graphBandCartesianCosine x)
    (hrc : ContDiffAt ℝ 1 nc x) (hcl : |nc x - graphBandCartesianCosine x| ≤ τ)
    (hcart : |graphBandCartesianCosine x| ≤ 1 / 2 →
      1 / (2 * ‖x.2.1‖) - F ≤ deriv (graphBandCartesianCosine ∘ Γ) 0)
    (hcut : |deriv (graphBandCoreWeight (ρ₁ / 2) ρ₁ ∘ Γ) 0| ≤ 3 * S₁ / ρ₁)
    (hslope : |nc x| ≤ n₀ + τ → (‖x.2.1‖⁻¹ - 2) / 8 ≤ fderiv ℝ nc x Z)
    (hn : |rayGeomAxisCosine ρ₁ nc x| ≤ n₀) :
    1 ≤ fderiv ℝ (rayGeomAxisCosine ρ₁ nc) x Z := by
  have hhalf : ρ₁ / 2 < ρ₁ := half_lt_self hρ₁
  have hyn : 0 < ‖x.2.1‖ := norm_pos_iff.mpr hy
  have hreg : ContDiffAt ℝ 1 (rayGeomAxisCosine ρ₁ nc) x :=
    contDiffAt_graph_band_patch hhalf hy (fun _ ↦ hrk) (fun _ ↦ hrc)
  have chain {G : RayT → ℝ} (hG : DifferentiableAt ℝ G x) :
      HasDerivAt (G ∘ Γ) (fderiv ℝ G x Z) 0 := by
    have h := hG.hasFDerivAt
    rw [← hΓ₀] at h
    have h' := h.comp_hasDerivAt (0 : ℝ) dΓ
    rwa [hΓ₀] at h'
  have dc := chain (hrc.differentiableAt (by simp))
  have dk := chain (hrk.differentiableAt (by simp))
  have dw := chain ((contDiffAt_coreWeight (ρ₁ / 2) ρ₁ (x := x) hy).differentiableAt (by simp))
  have dj := chain (hreg.differentiableAt (by simp))
  have hcart₁ : |graphBandCartesianCosine x| ≤ 1 / 2 →
      1 / 16 / ρ₁ ≤ deriv (graphBandCartesianCosine ∘ Γ) 0 := by
    intro h
    refine le_trans ?_ (hcart h)
    have h₁ : 1 / (2 * ρ₁) ≤ 1 / (2 * ‖x.2.1‖) := by gcongr
    have h₂ : F ≤ 1 / (4 * ρ₁) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at l₅
      linarith only [l₅, hρ₁]
    have e₁ : 1 / (2 * ρ₁) = 2 * (1 / (4 * ρ₁)) := by field_simp; norm_num
    have e₂ : 1 / 16 / ρ₁ ≤ 1 / (4 * ρ₁) := by
      rw [div_div]
      gcongr
      norm_num
    linarith only [h₁, h₂, e₁, e₂]
  have hone : 1 ≤ 1 / 16 / 2 / ρ₁ := by
    rw [le_div_iff₀ hρ₁]
    linarith only [l₄]
  rw [← dj.deriv]
  rcases lt_or_ge ‖x.2.1‖ (ρ₁ / 2) with hlow | hlow
  · -- the Cartesian region
    have hc : ContinuousAt (fun t ↦ ‖(Γ t).2.1‖) 0 := (HasDerivAt.continuousAt dΓ).snd.fst.norm
    have hev₁ : rayGeomAxisCosine ρ₁ nc ∘ Γ =ᶠ[𝓝 0] graphBandCartesianCosine ∘ Γ := by
      filter_upwards [hc.eventually (Iio_mem_nhds (by
        change ‖(Γ 0).2.1‖ < ρ₁ / 2
        rw [hΓ₀]
        exact hlow))] with t ht
      exact graph_band_patch_eq_inner hhalf (le_of_lt ht)
    have h₁ : graphBandCartesianCosine x = rayGeomAxisCosine ρ₁ nc x :=
      (graph_band_patch_eq_inner hhalf hlow.le).symm
    rw [hev₁.deriv_eq]
    refine le_trans ?_ (hcart₁ (by rw [h₁]; linarith only [hn, hn₂, hτ]))
    exact hone.trans (div_le_div_of_nonneg_right (by norm_num) hρ₁.le)
  · have hsmall : 3 * S₁ * τ ≤ 1 / 16 / 2 := by
      have h₁ : τ * (96 * (S₁ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hτ₀
      linarith only [h₁, hτ]
    have h := graph_band_patched_cosine_deriv_ge_on_overlap (y := Γ) (t := 0) (α := ρ₁)
      (nc := graphBandCartesianCosine) (no := nc) (a := ρ₁ / 2) (b := ρ₁) (n₀ := n₀) (Δ := τ)
      (Cχ := 3 * S₁) (γ := 1 / 16) hρ₁ (by positivity) hτ hsmall dw.differentiableAt hcut
      dk.differentiableAt dc.differentiableAt (by rw [hΓ₀, abs_sub_comm]; exact hcl)
      (by rw [hΓ₀]; exact fun h ↦ hcart₁ (h.trans hn₂)) (by
        rw [hΓ₀, dc.deriv]
        intro h
        refine le_trans ?_ (hslope h)
        have h₁ : ρ₁⁻¹ ≤ ‖x.2.1‖⁻¹ := inv_anti₀ hyn hqρ
        have h₂ : 4 ≤ ρ₁⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) hρ₁]
          linarith only [l₄]
        change _ ≤ (‖x.2.1‖⁻¹ - 2) / 8
        rw [div_eq_mul_inv]
        linarith only [h₁, h₂]) (by rw [hΓ₀]; exact hn)
    exact hone.trans h

/-- **The orientation near the axis** (Lemma 7.6): there is a numerical bound `τ₀` for the distance
of the two cosines, such that for a small radius `ρ₁` the joined cosine has slope at least one where
its absolute value is at most `n₀`, the base velocity is close to the direction, and the joined
cosine is close to the Cartesian one. -/
theorem exists_axis_patch : ∃ τ₀ > 0, ∀ {R : ℝ} {S : GraphJoinPlateauLimitSymbols R}
    {δ C₀ e e' n₀ n₁ τ ρ : ℝ} {nc : RayT → ℝ}, RayGeomAxisFields S δ C₀ nc e n₁ τ ρ → 0 ≤ R →
    e < e' → e' ≤ 1 / 8 → 0 ≤ τ → τ ≤ τ₀ → n₀ + τ ≤ n₁ → n₀ + τ ≤ 1 / 2 → ∀ ρ' > 0,
    ∃ ρ₁ > 0, ρ₁ < ρ ∧ ρ₁ ≤ ρ' ∧ ∀ N : ℝ, ∀ q ∈ vanishCloseLowStates S N, ‖q.2.1‖ ≤ ρ₁ →
      (∀ v : ℝ, |v| ≤ C₀ → ‖(torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit q) v).2.1 -
        q.2.2.2‖ ≤ e') ∧
      (q.2.1 ≠ 0 → |rayGeomAxisCosine ρ₁ nc (resolvedRayUnit q) -
          graphBandCartesianCosine (resolvedRayUnit q)| ≤ τ ∧
        ContDiffAt ℝ 1 (rayGeomAxisCosine ρ₁ nc) (resolvedRayUnit q) ∧
        ∀ v : ℝ, |v| ≤ C₀ → |rayGeomAxisCosine ρ₁ nc (resolvedRayUnit q)| ≤ n₀ →
          1 ≤ fderiv ℝ (rayGeomAxisCosine ρ₁ nc) (resolvedRayUnit q)
            (torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit q) v)) := by
  obtain ⟨S₁, hS₀, hS₁⟩ := exists_abs_deriv_step_le
  refine ⟨1 / (96 * (S₁ + 1)), by positivity, ?_⟩
  intro R S δ C₀ e e' n₀ n₁ τ ρ nc hA hR hee' he' hτ hτ₀ hn₁ hn₂ ρ' hρ'
  obtain ⟨A, hAo, hAmem, hAcone⟩ := S.exists_axis_cone hR hee' hA.cone
  obtain ⟨F, hF₀, hF⟩ := exists_direction_speed_le S δ C₀
  -- a uniform neighborhood of the axis
  have hcomp : IsCompact (torusPhaseSet ×ˢ sphere (0 : Space) 1) :=
    isCompact_torusPhaseSet.prod (isCompact_sphere _ _)
  have hev : ∀ᶠ y : Space in 𝓝 0, ∀ z ∈ torusPhaseSet ×ˢ sphere (0 : Space) 1,
      ((z.1, y, z.2) : RayT) ∈ A := by
    refine hcomp.eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have hc : Continuous fun w : Space × (TorusPhase × Space) ↦ ((w.2.1, w.1, w.2.2) : RayT) := by
      fun_prop
    have hz₀ : ((z.1, (0 : Space), z.2) : RayT) ∈ A := hAmem _ hz.1 rfl
      (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz.2]; exact one_ne_zero))
    exact hc.continuousAt.eventually (hAo.mem_nhds hz₀)
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let ρ₁ := min (min (ρ / 2) ρ') (min (ρ₂ / 2) (min (1 / 32) (1 / (4 * (F + 1)))))
  have hρ₁ : 0 < ρ₁ := lt_min (lt_min (half_pos hA.ρ_pos) hρ')
    (lt_min (half_pos hρ₂) (lt_min (by norm_num) (by positivity)))
  have l₁ : ρ₁ ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : ρ₁ ≤ ρ' := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : ρ₁ ≤ ρ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have l₄ : ρ₁ ≤ 1 / 32 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have l₅ : ρ₁ ≤ 1 / (4 * (F + 1)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hlt : ρ₁ < ρ := l₁.trans_lt (half_lt_self hA.ρ_pos)
  have hhalf : ρ₁ / 2 < ρ₁ := half_lt_self hρ₁
  refine ⟨ρ₁, hρ₁, hlt, l₂, fun N q hq hqρ ↦ ?_⟩
  have hu : ‖q.2.2.2‖ = 1 := hq.1.2.2
  have hu₀ : q.2.2.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hqA : resolvedRayUnit q ∈ A := hball (y := q.2.1) (by
    rw [dist_zero_right]
    linarith only [hqρ, l₃, hρ₂]) (q.1, q.2.2.2) ⟨hq.1.1, mem_sphere_zero_iff_norm.mpr hu⟩
  have hcone : ∀ v : ℝ, |v| ≤ C₀ →
      ‖(torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit q) v).2.1 - q.2.2.2‖ ≤ e' := by
    intro v hv
    have h := (hAcone _ hqA).2 v hv
    have e₁ : graphBandAxisDirection (resolvedRayUnit q) = q.2.2.2 := by
      change ‖q.2.2.2‖⁻¹ • q.2.2.2 = _
      rw [hu, inv_one, one_smul]
    rwa [e₁] at h
  refine ⟨hcone, fun hy ↦ ?_⟩
  set x := resolvedRayUnit q with hx
  have hxρ : ‖x.2.1‖ < ρ := hqρ.trans_lt hlt
  have hyn : 0 < ‖q.2.1‖ := norm_pos_iff.mpr hy
  have hcl := hA.close x hq.1.1 hy hu₀ hxρ
  have hrc := hA.regular x hq.1.1 hq.2.1 hy hu₀ hxρ
  have hrk := contDiffAt_cartesianCosine (x := x) hy hu₀
  have hreg : ContDiffAt ℝ 1 (rayGeomAxisCosine ρ₁ nc) x :=
    contDiffAt_graph_band_patch hhalf hy (fun _ ↦ hrk) (fun _ ↦ hrc)
  refine ⟨?_, hreg, fun v hv hn ↦ ?_⟩
  · -- the distance to the Cartesian cosine
    set w := graphBandCoreWeight (ρ₁ / 2) ρ₁ x
    have hw₀ : 0 ≤ w := Real.smoothTransition.nonneg _
    have hw₁ : w ≤ 1 := Real.smoothTransition.le_one _
    have e₁ : rayGeomAxisCosine ρ₁ nc x - graphBandCartesianCosine x =
        (1 - w) * (nc x - graphBandCartesianCosine x) := by
      change nc x + w * (graphBandCartesianCosine x - nc x) - _ = _
      ring
    rw [e₁, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw₁)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hw₀])).trans hcl
  · obtain ⟨Γ, hΓ₀, -, dΓ⟩ := exists_rayGeom_curve S δ v (x := x) hq.1.1
    obtain ⟨hcart, hcut⟩ := cartesian_along (S := S) (δ := δ) hρ₁ hS₁ hu hy hΓ₀ dΓ
      ((hcone v hv).trans he') (hF N q hq v hv)
    exact axis_slope_of_branches hρ₁ l₄ l₅ hF₀ hS₀ hτ hτ₀ hn₂ hy hqρ hΓ₀ dΓ hrk hrc hcl hcart hcut
      (fun h ↦ hA.slope x hq.1.1 hq.2.1 hy hu₀ hxρ v hv (h.trans hn₁)) hn

end NLW
