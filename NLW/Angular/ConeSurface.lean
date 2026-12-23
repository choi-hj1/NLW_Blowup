module

public import NLW.Angular.SphereExtension
public import NLW.Angular.FrameChart

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Unit cone integrals and normalized spherical measure -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace NLW

/-- Radial normalization is measurable on the entire ambient space. -/
theorem measurable_sphereNormalize : Measurable sphereNormalize := by
  classical
  have h : Measurable (fun x : Space => (sphereNormalize x : Space)) := by
    have hrad : Measurable (fun x : Space => ‖x‖⁻¹ • x) :=
      measurable_norm.inv.smul measurable_id
    have heq : (fun x : Space => (sphereNormalize x : Space)) =
        ({0} : Set Space).piecewise (fun _ => EuclideanSpace.basisFun (Fin 3) ℝ 0)
          (fun x => ‖x‖⁻¹ • x) := by
      funext x
      by_cases hx : x = 0
      · subst x
        rw [piecewise_eq_of_mem _ _ _ (mem_singleton _), coe_sphereNormalize_zero]
      · rw [piecewise_eq_of_notMem _ _ _ hx, coe_sphereNormalize_of_ne_zero hx]
    rw [heq]
    exact measurable_const.piecewise (measurableSet_singleton (0 : Space)) hrad
  exact h.subtype_mk

/-- Normalization recovers the angular point on every positive ray. -/
theorem sphereNormalize_pos_smul (w : UnitSphere) {r : ℝ} (hr : 0 < r) :
    sphereNormalize (r • (w : Space)) = w := by
  have hn : ‖r • (w : Space)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp w.property, mul_one]
  have hne : r • (w : Space) ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  apply Subtype.ext
  rw [coe_sphereNormalize_of_ne_zero hne, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem normalization_preimage_inter_punctured_ball (s : Set UnitSphere) :
    sphereNormalize ⁻¹' s ∩ {x : Space | 0 < ‖x‖ ∧ ‖x‖ < 1} =
      Ioo (0 : ℝ) 1 • (Subtype.val '' s) := by
  ext x
  constructor
  · rintro ⟨hx, hpos, hlt⟩
    refine ⟨‖x‖, ⟨hpos, hlt⟩, (sphereNormalize x : Space), ⟨sphereNormalize x, hx, rfl⟩, ?_⟩
    change ‖x‖ • (sphereNormalize x : Space) = x
    rw [coe_sphereNormalize_of_ne_zero (norm_pos_iff.mp hpos), smul_smul,
      mul_inv_cancel₀ hpos.ne', one_smul]
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
    have hn : ‖r • (w : Space)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, mem_sphere_zero_iff_norm.mp w.property, mul_one]
    exact ⟨by simpa only [mem_preimage, sphereNormalize_pos_smul w hr.1] using hw,
      by rw [mem_ofPred_eq, hn]; exact hr⟩

/-- The punctured unit ball pushes forward to spherical probability scaled by the unit ball volume. -/
theorem map_sphereNormalize_unitBall :
    Measure.map sphereNormalize ((volume : Measure Space).restrict {x | 0 < ‖x‖ ∧ ‖x‖ < 1}) =
      volume (Metric.ball (0 : Space) 1) • sphereProb := by
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space, finrank_euclideanSpace]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_sphereNormalize hs,
    Measure.restrict_apply (measurable_sphereNormalize hs),
    normalization_preimage_inter_punctured_ball]
  have hmass := (volume : Measure Space).toSphere_apply' hs
  rw [hdim] at hmass
  have huniv := (volume : Measure Space).toSphere_apply_univ
  rw [hdim] at huniv
  have hvol0 : (volume : Measure Space) (Metric.ball 0 1) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero _ (Metric.nonempty_ball.mpr zero_lt_one)
  have hvoltop : (volume : Measure Space) (Metric.ball 0 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  rw [sphereProb, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, huniv, hmass,
    ENNReal.mul_inv (by simp) (by simp)]
  let v := (volume : Measure Space) (Metric.ball 0 1)
  let a := (volume : Measure Space) (Ioo (0 : ℝ) 1 • (Subtype.val '' s))
  change a = v * ((3 : ℝ≥0∞)⁻¹ * v⁻¹ * (3 * a))
  calc
    a = (v * v⁻¹) * ((3 : ℝ≥0∞)⁻¹ * 3) * a := by
      rw [ENNReal.mul_inv_cancel hvol0 hvoltop,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, one_mul]
    _ = _ := by ac_rfl

private theorem measurableSet_positive_frame_coordinate (e : Space ≃ₗᵢ[ℝ] Space) :
    MeasurableSet {x : Space | 0 < e x 2} := by
  have h : Continuous (fun x : Space => x 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  exact measurableSet_lt measurable_const (h.comp e.continuous).measurable

/-- Restricting the volume cone to positive last coordinate in an orthogonal frame restricts
its radial pushforward to the corresponding open hemisphere. -/
theorem map_sphereNormalize_frameCone (e : Space ≃ₗᵢ[ℝ] Space) :
    Measure.map sphereNormalize ((volume : Measure Space).restrict
      {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ 0 < e x 2}) =
      volume (Metric.ball (0 : Space) 1) • sphereProb.restrict {w | 0 < e (w : Space) 2} := by
  have hs : MeasurableSet {w : UnitSphere | 0 < e (w : Space) 2} :=
    measurable_subtypeVal (measurableSet_positive_frame_coordinate e)
  rw [← Measure.restrict_smul, ← map_sphereNormalize_unitBall,
    Measure.restrict_map measurable_sphereNormalize hs, Measure.restrict_restrict
      (measurable_sphereNormalize hs)]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨hpos, hlt, hcoord⟩
    refine ⟨?_, hpos, hlt⟩
    rw [coe_sphereNormalize_of_ne_zero (norm_pos_iff.mp hpos), map_smul]
    change 0 < ‖x‖⁻¹ * e x 2
    exact mul_pos (inv_pos.mpr hpos) hcoord
  · rintro ⟨hcoord, hpos, hlt⟩
    refine ⟨hpos, hlt, ?_⟩
    rw [coe_sphereNormalize_of_ne_zero (norm_pos_iff.mp hpos), map_smul] at hcoord
    change 0 < ‖x‖⁻¹ * e x 2 at hcoord
    exact pos_of_mul_pos_right hcoord (inv_nonneg.mpr hpos.le)

private theorem integral_space_gaussian :
    (∫ x : Space, Real.exp (-‖x‖ ^ 2)) = Real.sqrt Real.pi ^ 3 := by
  calc
    _ = ∫ x : Fin 3 → ℝ, Real.exp (-‖WithLp.toLp 2 x‖ ^ 2) :=
      ((PiLp.volume_preserving_toLp (Fin 3)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding _).symm
    _ = ∫ x : Fin 3 → ℝ, ∏ i, Real.exp (-(x i) ^ 2) := by
      congr 1
      funext x
      rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ = _ := by
      rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-x ^ 2))]
      simpa only [neg_one_mul, div_one, Fintype.card_fin] using
        congrArg (fun y : ℝ => y ^ 3) (integral_gaussian 1)

private theorem integral_radial_gaussian :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-r ^ 2)) = Real.sqrt Real.pi / 4 := by
  have h := integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ => Real.exp (-y) * y ^ (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 2)
  have hfun : (∫ r in Ioi (0 : ℝ),
      (2 * r ^ ((2 : ℝ) - 1)) • (Real.exp (-(r ^ (2 : ℝ))) * (r ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) =
      ∫ r in Ioi (0 : ℝ), 2 * (r ^ 2 * Real.exp (-r ^ 2)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : 0 ≤ r := (mem_Ioi.mp hr).le
    dsimp only
    rw [← Real.rpow_mul hr', show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul]
    ring
  change (∫ r in Ioi (0 : ℝ),
      (2 * r ^ ((2 : ℝ) - 1)) • (Real.exp (-(r ^ (2 : ℝ))) * (r ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) =
      ∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ (1 / 2 : ℝ) at h
  rw [hfun, integral_const_mul,
    ← show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3 / 2),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq] at h
  linarith only [h]

/-- The Euclidean unit ball in the ambient space has volume `4 * π / 3`. -/
theorem volume_space_unitBall :
    volume (Metric.ball (0 : Space) 1) = ENNReal.ofReal (4 * Real.pi / 3) := by
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space, finrank_euclideanSpace]
  have h := integral_fun_norm_addHaar (volume : Measure Space) (fun r => Real.exp (-r ^ 2))
  rw [integral_space_gaussian, hdim] at h
  norm_num only [Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    integral_radial_gaussian] at h
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hvol : (volume : Measure Space).real (Metric.ball 0 1) = 4 * Real.pi / 3 := by
    apply mul_right_cancel₀ hsqrt
    calc
      _ = (4 / 3 : ℝ) * (3 * ((volume : Measure Space).real (Metric.ball 0 1) *
          (Real.sqrt Real.pi / 4))) := by ring
      _ = _ := by rw [← h, pow_succ, Real.sq_sqrt Real.pi_nonneg]; ring
  rw [← hvol, ofReal_measureReal measure_ball_lt_top.ne]

/-- The volume integral of a nonnegative measurable angular test over the frame cone is
`4 * π / 3` times its spherical probability integral over the corresponding hemisphere. -/
theorem lintegral_indicator_frameCone (e : Space ≃ₗᵢ[ℝ] Space)
    {f : UnitSphere → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Space, {y : Space | 0 < ‖y‖ ∧ ‖y‖ < 1 ∧ 0 < e y 2}.indicator
      (fun y => f (sphereNormalize y)) x) =
      ENNReal.ofReal (4 * Real.pi / 3) *
        ∫⁻ w in {w : UnitSphere | 0 < e (w : Space) 2}, f w ∂sphereProb := by
  have hs : MeasurableSet {x : Space | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ 0 < e x 2} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      ((measurableSet_lt measurable_norm measurable_const).inter
        (measurableSet_positive_frame_coordinate e))
  rw [lintegral_indicator hs, ← lintegral_map hf measurable_sphereNormalize,
    map_sphereNormalize_frameCone, volume_space_unitBall, lintegral_smul_measure, smul_eq_mul]

/-- The last-coordinate cone recovers the spherical probability integral on the open north hemisphere. -/
theorem lintegral_indicator_northCone {f : UnitSphere → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Space, {y : Space | 0 < ‖y‖ ∧ ‖y‖ < 1 ∧ 0 < y 2}.indicator
      (fun y => f (sphereNormalize y)) x) =
      ENNReal.ofReal (4 * Real.pi / 3) *
        ∫⁻ w in {w : UnitSphere | 0 < (w : Space) 2}, f w ∂sphereProb :=
  lintegral_indicator_frameCone (LinearIsometryEquiv.refl ℝ Space) hf

/-- In the frame centered at `p`, the cone integral recovers the probability integral over
the hemisphere having positive inner product with `p`. -/
theorem lintegral_indicator_centeredCone (p : UnitSphere)
    {f : UnitSphere → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Space, {y : Space | 0 < ‖y‖ ∧ ‖y‖ < 1 ∧
      0 < (sphereFrame p) y 2}.indicator (fun y => f (sphereNormalize y)) x) =
      ENNReal.ofReal (4 * Real.pi / 3) *
        ∫⁻ w in {w : UnitSphere | 0 < inner ℝ (w : Space) (p : Space)}, f w ∂sphereProb := by
  simpa only [sphereFrame_vertical_eq_inner] using lintegral_indicator_frameCone (sphereFrame p) hf

/-- Rotating a frame hemisphere to the north hemisphere transports the test by the
inverse frame, with no change in spherical probability. -/
theorem lintegral_frameHemisphere_eq_north (e : Space ≃ₗᵢ[ℝ] Space)
    {f : UnitSphere → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in {w : UnitSphere | 0 < e (w : Space) 2}, f w ∂sphereProb) =
      ∫⁻ w in {w : UnitSphere | 0 < (w : Space) 2}, f (sphereMap e.symm w) ∂sphereProb := by
  have he := measurePreserving_sphereMap e.symm
  have hs : MeasurableSet {w : UnitSphere | 0 < e (w : Space) 2} :=
    measurable_subtypeVal (measurableSet_positive_frame_coordinate e)
  have hpre :
      sphereMap e.symm ⁻¹' {w : UnitSphere | 0 < e (w : Space) 2} =
        {w : UnitSphere | 0 < (w : Space) 2} := by
    ext w
    change (0 < e (e.symm (w : Space)) 2) ↔ (0 < (w : Space) 2)
    rw [e.apply_symm_apply]
  calc
    _ = ∫⁻ w in {w : UnitSphere | 0 < e (w : Space) 2}, f w
        ∂(Measure.map (sphereMap e.symm) sphereProb) := by rw [he.map_eq]
    _ = _ := by
      rw [Measure.restrict_map he.measurable hs, hpre, lintegral_map hf he.measurable]

end NLW
