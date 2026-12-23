module

public import NLW.Angular.ZonalLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact spherical cap masses and null equidistance sets -/

public section

open MeasureTheory Metric Set

namespace NLW

/-- The mass of a measurable set pulled back by unit-axis projection is
half its Lebesgue measure inside the projection interval. -/
theorem sphereProb_preimage_inner_eq (u : Space) (hu : ‖u‖ = 1) {s : Set ℝ}
    (hs : MeasurableSet s) :
    sphereProb ((fun w : UnitSphere => inner ℝ u (w : Space)) ⁻¹' s) =
      ENNReal.ofReal (1 / 2) * volume (s ∩ Icc (-1 : ℝ) 1) := by
  have hπ : Continuous (fun w : UnitSphere => inner ℝ u (w : Space)) :=
    (innerSL ℝ u).continuous.comp continuous_subtypeVal
  rw [← Measure.map_apply hπ.measurable hs, map_inner_sphereProb_eq_uniform u hu,
    smul_apply, smul_eq_mul, Measure.restrict_apply hs]

/-- Squared chordal distance on the unit sphere is twice one minus the inner product. -/
theorem unitSphere_dist_sq_eq_two_sub_two_inner (x w : UnitSphere) :
    dist w x ^ 2 = 2 - 2 * inner ℝ (x : Space) (w : Space) := by
  have hx : ‖(x : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  change dist (w : Space) (x : Space) ^ 2 = _
  rw [dist_comm, dist_eq_norm, norm_sub_sq_real, hx, hw]
  ring

private theorem cap_mass_toReal (r : ℝ) :
    (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 - (1 - r ^ 2 / 2))).toReal = r ^ 2 / 4 := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by linarith only [sq_nonneg r])]
  ring

/-- An open chordal ball of radius between zero and two has normalized area `r² / 4`. -/
theorem sphereProb_real_ball_eq_sq_div_four (x : UnitSphere) {r : ℝ} (hr : 0 ≤ r)
    (hr₂ : r ≤ 2) : sphereProb.real (ball x r) = r ^ 2 / 4 := by
  have hx : ‖(x : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  let c := 1 - r ^ 2 / 2
  have hc : -1 ≤ c := by
    have hsq := (sq_le_sq₀ hr (by norm_num : (0 : ℝ) ≤ 2)).mpr hr₂
    dsimp only [c]
    linarith only [hsq]
  have hball : ball x r = (fun w : UnitSphere => inner ℝ (x : Space) (w : Space)) ⁻¹' Ioi c := by
    ext w
    change dist w x < r ↔ c < inner ℝ (x : Space) (w : Space)
    rw [← sq_lt_sq₀ dist_nonneg hr, unitSphere_dist_sq_eq_two_sub_two_inner]
    dsimp only [c]
    constructor <;> intro h <;> linarith only [h]
  have hinter : Ioi c ∩ Icc (-1 : ℝ) 1 = Ioc c 1 := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, hc.trans hz.1.le, hz.2⟩⟩
  rw [measureReal_def, hball, sphereProb_preimage_inner_eq (x : Space) hx measurableSet_Ioi,
    hinter, Real.volume_Ioc]
  exact cap_mass_toReal r

/-- A closed chordal ball of radius between zero and two has normalized area `r² / 4`. -/
theorem sphereProb_real_closedBall_eq_sq_div_four (x : UnitSphere) {r : ℝ} (hr : 0 ≤ r)
    (hr₂ : r ≤ 2) : sphereProb.real (closedBall x r) = r ^ 2 / 4 := by
  have hx : ‖(x : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  let c := 1 - r ^ 2 / 2
  have hc : -1 ≤ c := by
    have hsq := (sq_le_sq₀ hr (by norm_num : (0 : ℝ) ≤ 2)).mpr hr₂
    dsimp only [c]
    linarith only [hsq]
  have hball : closedBall x r =
      (fun w : UnitSphere => inner ℝ (x : Space) (w : Space)) ⁻¹' Ici c := by
    ext w
    change dist w x ≤ r ↔ c ≤ inner ℝ (x : Space) (w : Space)
    rw [← sq_le_sq₀ dist_nonneg hr, unitSphere_dist_sq_eq_two_sub_two_inner]
    dsimp only [c]
    constructor <;> intro h <;> linarith only [h]
  have hinter : Ici c ∩ Icc (-1 : ℝ) 1 = Icc c 1 := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2⟩, fun hz => ⟨hz.1, hc.trans hz.1, hz.2⟩⟩
  rw [measureReal_def, hball, sphereProb_preimage_inner_eq (x : Space) hx measurableSet_Ici,
    hinter, Real.volume_Icc]
  exact cap_mass_toReal r

/-- Every level set of projection onto a nonzero axis has zero sphere measure. -/
theorem sphereProb_inner_level_eq_zero (u : Space) (hu : u ≠ 0) (c : ℝ) :
    sphereProb {w : UnitSphere | inner ℝ u (w : Space) = c} = 0 := by
  let e := ‖u‖⁻¹ • u
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hpre : ((fun w : UnitSphere => inner ℝ e (w : Space)) ⁻¹' {‖u‖⁻¹ * c}) =
      {w : UnitSphere | inner ℝ u (w : Space) = c} := by
    ext w
    change inner ℝ e (w : Space) = ‖u‖⁻¹ * c ↔ inner ℝ u (w : Space) = c
    rw [show inner ℝ e (w : Space) = ‖u‖⁻¹ * inner ℝ u (w : Space) from real_inner_smul_left ..]
    exact mul_right_inj' (inv_ne_zero hn.ne')
  rw [← hpre, sphereProb_preimage_inner_eq e he (measurableSet_singleton _)]
  rw [measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]

/-- The perpendicular great circle of any nonzero axis is null. -/
theorem sphereProb_perpendicular_eq_zero (u : Space) (hu : u ≠ 0) :
    sphereProb {w : UnitSphere | inner ℝ u (w : Space) = 0} = 0 :=
  sphereProb_inner_level_eq_zero u hu 0

/-- Distinct sphere centers have a null equidistance set. -/
theorem sphereProb_equidistant_eq_zero {x y : UnitSphere} (hxy : x ≠ y) :
    sphereProb {w : UnitSphere | dist w x = dist w y} = 0 := by
  have hne : (x : Space) - (y : Space) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hxy (Subtype.ext h))
  have hset : {w : UnitSphere | dist w x = dist w y} =
      {w : UnitSphere | inner ℝ ((x : Space) - (y : Space)) (w : Space) = 0} := by
    ext w
    change dist w x = dist w y ↔ inner ℝ ((x : Space) - (y : Space)) (w : Space) = 0
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, unitSphere_dist_sq_eq_two_sub_two_inner,
      unitSphere_dist_sq_eq_two_sub_two_inner, inner_sub_left]
    constructor <;> intro h <;> linarith only [h]
  rw [hset]
  exact sphereProb_perpendicular_eq_zero _ hne

end NLW
