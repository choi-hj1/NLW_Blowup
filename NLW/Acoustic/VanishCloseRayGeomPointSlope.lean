module

public import NLW.Acoustic.VanishCloseRayGeomFields
public import NLW.Acoustic.VanishCloseRayGeomAxisPatch

import NLW.Acoustic.VanishCloseRayGeomSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slopes of the joined coordinates at a state

Sections 7.5 and 7.6, at one state and for one control. The joined cosine, the escape coordinate and
the primitive have the signs of their derivatives used along the paths. For class (ii) these
statements are needed pointwise, on the unit directions of the low states.

* `RayGeomPathFields.cosine_slope_at`, `RayGeomPathFields.escape_slope_at`,
  `RayGeomPathFields.primitive_slope_at`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space

variable {R : ℝ}

/-- The derivative of a function along a curve through a state. -/
private theorem chain_curve {x Z : RayT} {Γ : ℝ → RayT} (hΓ₀ : Γ 0 = x) (dΓ : HasDerivAt Γ Z 0)
    {G : RayT → ℝ} (hG : DifferentiableAt ℝ G x) : HasDerivAt (G ∘ Γ) (fderiv ℝ G x Z) 0 := by
  have h := hG.hasFDerivAt
  rw [← hΓ₀] at h
  have h' := h.comp_hasDerivAt (0 : ℝ) dΓ
  rwa [hΓ₀] at h'

variable {L : GraphJoinPlateauLimitSymbols R} {δ C₀ lo hi : ℝ} {f : TorusPhase × Space → ℝ}
  {vb : ℝ → ℝ} {nc no : RayT → ℝ} {packet : Set RayT} {α a b c ξ₀ n₀ : ℝ}
  (D : RayGeomPathFields L δ C₀ lo hi f vb nc no packet α a b c ξ₀ n₀) (hlo : 0 < lo)
  {x : RayT} (hx : x ∈ vanishCloseTorusBox L lo hi) (hx₀ : x.2.1 ≠ 0) {v : ℝ} (hv : |v| ≤ C₀)
include D hx hv

/-- The orientation: the joined cosine increases where its absolute value is at most `n₀`, if the
state is not tangent in the packet region. -/
theorem RayGeomPathFields.cosine_slope_at (hlo : 0 < lo) (hx₀ : x.2.1 ≠ 0)
    (htan : x ∈ packet → n₀ < |no x|) (hn : |graphBandPatch a b nc no x| ≤ n₀) :
    min D.γ₀ (D.γ / 2 / α) ≤ fderiv ℝ (graphBandPatch a b nc no) x
      (torusRayVelocity L.k L.mom L.Ω δ x v) := by
  have hbase := vanishCloseTorusBox_base hlo hx
  obtain ⟨Γ, hΓ₀, -, dΓ⟩ := exists_rayGeom_curve L δ v hbase.1
  have hle : n₀ ≤ n₀ + D.Δ := le_add_of_nonneg_right D.Δ_nonneg
  have hγle : D.γ / 2 / α ≤ D.γ / α :=
    div_le_div_of_nonneg_right (half_le_self D.γ_pos.le) D.α_pos.le
  have hreg : ContDiffAt ℝ 1 (graphBandPatch a b nc no) x :=
    contDiffAt_graph_band_patch D.a_lt hx₀ (fun hb ↦ D.regular_core x hx hx₀ hb)
      (fun ha ↦ D.regular_outer x hx ha)
  have hcn : ContinuousAt (fun z : RayT ↦ ‖z.2.1‖) x := continuous_snd.fst.norm.continuousAt
  rcases lt_or_ge ‖x.2.1‖ a with ha | ha
  · have heq : graphBandPatch a b nc no =ᶠ[𝓝 x] nc := by
      filter_upwards [hcn.eventually (Iio_mem_nhds ha)] with z hz
      exact graph_band_patch_eq_inner D.a_lt (le_of_lt hz)
    rw [heq.fderiv_eq]
    rw [heq.eq_of_nhds] at hn
    exact (min_le_left _ _).trans
      (D.core_slope x hx hx₀ (ha.trans D.a_lt).le v hv (hn.trans hle))
  rcases lt_or_ge b ‖x.2.1‖ with hb | hb
  · have heq : graphBandPatch a b nc no =ᶠ[𝓝 x] no := by
      filter_upwards [hcn.eventually (Ioi_mem_nhds hb)] with z hz
      exact graph_band_patch_eq_outer D.a_lt (le_of_lt hz)
    rw [heq.fderiv_eq]
    rw [heq.eq_of_nhds] at hn
    have hp : x ∉ packet := fun hp ↦ (htan hp).not_ge hn
    exact (min_le_right _ _).trans (hγle.trans (D.outer_slope x hx ha hp v hv (hn.trans hle)))
  · have hp : x ∉ packet := fun hp ↦ (D.packet_outer _ hp).not_ge hb
    have dc := chain_curve hΓ₀ dΓ ((D.regular_core x hx hx₀ hb).differentiableAt (by simp))
    have dk := chain_curve hΓ₀ dΓ ((D.regular_outer x hx ha).differentiableAt (by simp))
    have dw := chain_curve hΓ₀ dΓ
      ((contDiffAt_coreWeight a b hx₀).differentiableAt (by simp))
    have dj := chain_curve hΓ₀ dΓ (hreg.differentiableAt (by simp))
    refine (min_le_right _ _).trans ?_
    have h := graph_band_patched_cosine_deriv_ge_on_overlap (y := Γ) (t := 0) (nc := nc) (no := no)
      (n₀ := n₀) (α := α) (γ := D.γ) D.α_pos D.Cχ_nonneg D.Δ_nonneg D.cosine_budget
      dw.differentiableAt (by rw [dw.deriv]; exact D.overlap_cutoff x hx ⟨ha, hb⟩ v hv)
      dc.differentiableAt dk.differentiableAt
      (by rw [hΓ₀]; exact (D.overlap_speed x hx ⟨ha, hb⟩).2.2.2)
      (by rw [hΓ₀, dc.deriv]; exact D.core_slope_overlap x hx ⟨ha, hb⟩ v hv)
      (by rw [hΓ₀, dk.deriv]; exact D.outer_slope x hx ha hp v hv) (by rw [hΓ₀]; exact hn)
    rwa [dj.deriv] at h

/-- The escape below the threshold: the hyperbolic radius moves with the sign of the core cosine. -/
theorem RayGeomPathFields.escape_slope_at (hlo : 0 < lo) (hx₀ : x.2.1 ≠ 0) (ha : ‖x.2.1‖ < a)
    (hξ : graphBandHyperbolicRadius x ≤ ξ₀) :
    (n₀ ≤ nc x → n₀ / 2 ≤ fderiv ℝ graphBandHyperbolicRadius x
        (torusRayVelocity L.k L.mom L.Ω δ x v)) ∧
      (nc x ≤ -n₀ → fderiv ℝ graphBandHyperbolicRadius x
        (torusRayVelocity L.k L.mom L.Ω δ x v) ≤ -(n₀ / 2)) := by
  have hb := (ha.trans D.a_lt).le
  have hm := D.core_motion x hx hx₀ hb v hv
  set d := fderiv ℝ graphBandHyperbolicRadius x (torusRayVelocity L.k L.mom L.Ω δ x v)
  set u := vb (vanishCloseHyperbolic ‖x.2.1‖)
  have hlow : u ∈ Icc 0 c := D.speed_low _ (vanishCloseHyperbolic_nonneg (norm_nonneg x.2.1)
    (hb.trans_lt D.b_lt)) hξ
  have hu₂ : u ^ 2 < 1 := (pow_le_pow_left₀ hlow.1 hlow.2 2).trans_lt
    (pow_lt_one₀ D.c_pos.le D.c_lt two_ne_zero)
  have hvu : |v * u| ≤ C₀ * c := by
    rw [abs_mul, abs_of_nonneg hlow.1]
    exact mul_le_mul hv hlow.2 hlow.1 ((abs_nonneg v).trans hv)
  obtain ⟨m₁, m₂⟩ := abs_le.mp hm
  obtain ⟨u₁, u₂⟩ := abs_le.mp hvu
  have hbud := D.low_budget
  have hn₀ := D.n₀_pos
  have hfac : (1 - u ^ 2) * (n₀ / 2) ≤ n₀ / 2 :=
    mul_le_of_le_one_left (half_pos hn₀).le (by linarith only [sq_nonneg u])
  have hpos : 0 < 1 - u ^ 2 := by linarith only [hu₂]
  constructor
  · intro hn
    refine le_of_mul_le_mul_left ?_ hpos
    linarith only [hn, m₁, u₂, hbud, hfac]
  · intro hn
    refine le_of_mul_le_mul_left ?_ hpos
    linarith only [hn, m₂, u₁, hbud, hfac]

/-- The primitive above the threshold: `F' + v` has the sign of the joined cosine. -/
theorem RayGeomPathFields.primitive_slope_at (hlo : 0 < lo) (hx₀ : x.2.1 ≠ 0)
    (hesc : ‖x.2.1‖ ≤ b → ξ₀ < graphBandHyperbolicRadius x) :
    let P := graphBandPatch a b (graphRayCorePrimitive vb c D.x₀ D.F₀ ∘ graphBandHyperbolicRadius)
      (graphBandOuterPrimitive f)
    ContDiffAt ℝ 1 P x →
    (n₀ ≤ graphBandPatch a b nc no x →
      n₀ / 2 ≤ fderiv ℝ P x (torusRayVelocity L.k L.mom L.Ω δ x v) + v) ∧
      (graphBandPatch a b nc no x ≤ -n₀ →
        fderiv ℝ P x (torusRayVelocity L.k L.mom L.Ω δ x v) + v ≤ -(n₀ / 2)) := by
  intro P hP
  have hbase := vanishCloseTorusBox_base hlo hx
  obtain ⟨Γ, hΓ₀, -, dΓ⟩ := exists_rayGeom_curve L δ v hbase.1
  have dP := chain_curve hΓ₀ dΓ (hP.differentiableAt (by simp))
  have h := graph_band_patched_primitive_slope (y := Γ) (t := 0) (f := f) (vb := vb) (nc := nc)
    (no := no) (x₀ := D.x₀) (F₀ := D.F₀) (v := v) (E := D.E) (Eouter := D.Eo) (α := α) (B := D.B)
    (Cχ := D.Cχ) (Cm := D.Cm) (e₀ := D.e₀) D.a_lt D.c_pos D.n₀_pos D.continuous_speed
    D.core_budget D.outer_budget D.patch_budget (HasDerivAt.continuousAt dΓ) ?_ ?_ ?_
  · dsimp only at h
    rw [hΓ₀, dP.deriv] at h
    exact h
  · rw [hΓ₀]
    intro hb
    have hξ := chain_curve hΓ₀ dΓ ((contDiffAt_graph_band_hyperbolic_radius hx₀
      (hb.trans_lt D.b_lt)).differentiableAt (by simp))
    have hξ₀ : (graphBandHyperbolicRadius ∘ Γ) 0 = vanishCloseHyperbolic ‖x.2.1‖ := by
      change graphBandHyperbolicRadius (Γ 0) = _
      rw [hΓ₀]
      rfl
    dsimp only
    rw [hξ₀, hξ.deriv]
    refine ⟨hξ, D.speed_high _ (hesc hb)
      (vanishCloseHyperbolic_mono (norm_nonneg _) hb D.b_lt), ?_⟩
    exact D.core_motion x hx hx₀ hb v hv
  · rw [hΓ₀]
    intro ha
    have hr := chain_curve hΓ₀ dΓ
      (((graph_band_outer_primitive_regular D.smooth_phase 0).1 x hx₀).differentiableAt (by simp))
    refine ⟨hr.differentiableAt, ?_⟩
    rw [hr.deriv]
    exact D.outer_motion x hx ha v hv
  · rw [hΓ₀]
    intro hab
    have hw := chain_curve hΓ₀ dΓ ((contDiffAt_coreWeight a b hx₀).differentiableAt (by simp))
    obtain ⟨h1, h2, h3, -⟩ := D.overlap_speed x hx hab
    refine ⟨hw.differentiableAt, ?_, h1, h2, h3, D.overlap_primitive x hx hab⟩
    rw [hw.deriv]
    exact D.overlap_cutoff x hx hab v hv

end NLW
