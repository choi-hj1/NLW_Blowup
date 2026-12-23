module

public import NLW.Radial.Residual
import NLW.Radial.Joint
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Ring

/-! # A radial branch with uniform smoothness in the parameter and radius -/

public section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

private theorem mem_ball_parameter_prod_zero_iff {P E : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup E] {x : P} {y c : E} {r : ℝ} :
    (x, y) ∈ ball ((0 : P), c) r ↔ ‖x‖ < r ∧ ‖y - c‖ < r := by
  rw [Metric.mem_ball, Prod.dist_eq]
  change max (dist x (0 : P)) (dist y c) < r ↔ _
  rw [dist_zero_right, dist_eq_norm, max_lt_iff]

/-- If at parameter zero the equation is translation by `c`, a smooth local
implicit branch through `c` is unique among nearby zeros. -/
theorem exists_smooth_implicit_of_identity_with_parameters {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : P × E → E}
    (hF : ContDiff ℝ ∞ F) (c : E) (h0 : ∀ y : E, F (0, y) = y - c) :
    ∃ u : P → E, u 0 = c ∧ (∀ᶠ x in 𝓝 (0 : P), ContDiffAt ℝ ∞ u x) ∧
      ∃ ε > 0, ∀ x : P, ‖x‖ < ε →
        F (x, u x) = 0 ∧ ∀ y : E, ‖y - c‖ < ε → F (x, y) = 0 → u x = y := by
  have hbase : F (0, c) = 0 := (h0 c).trans (sub_self c)
  let i := ContinuousLinearMap.inr ℝ P E
  have hD : fderiv ℝ F ((0 : P), c) ∘L i = ContinuousLinearMap.id ℝ E := by
    have hcomp : HasFDerivAt (fun y : E => F (0, y)) (fderiv ℝ F (0, c) ∘L i) c :=
      (hF.differentiable (by simp) (0, c)).hasFDerivAt.comp c i.hasFDerivAt
    rw [funext h0] at hcomp
    exact hcomp.fderiv.symm.trans (hasFDerivAt_sub_const (𝕜 := ℝ) c).fderiv
  have hinv : (fderiv ℝ F ((0 : P), c) ∘L i).IsInvertible := by
    rw [hD]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have horder : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hAt : ContDiffAt ℝ ∞ F ((0 : P), c) := hF.contDiffAt
  let u := hAt.implicitFunction horder hinv
  have hu0 : u 0 = c := hAt.implicitFunction_apply_self horder hinv
  have hucont : ContinuousAt u 0 := (hAt.contDiffAt_implicitFunction horder hinv).continuousAt
  have hroot : ∀ᶠ x in 𝓝 (0 : P), F (x, u x) = 0 :=
    (hAt.eventually_apply_implicitFunction horder hinv).mono fun _ hx => hx.trans hbase
  have huniq : ∀ᶠ z in 𝓝 ((0 : P), c), F z = 0 ↔ u z.1 = z.2 :=
    (hAt.eventually_apply_eq_iff_implicitFunction horder hinv).mono fun _ hz => hbase ▸ hz
  obtain ⟨ε₁, hε₁, hrootBall⟩ := Metric.mem_nhds_iff.mp hroot
  obtain ⟨ε₂, hε₂, huniqBall⟩ := Metric.mem_nhds_iff.mp huniq
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hlocal (x : P) (hx : ‖x‖ < ε) :
      F (x, u x) = 0 ∧ ∀ y : E, ‖y - c‖ < ε → F (x, y) = 0 → u x = y := by
    refine ⟨hrootBall ?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_zero_right] using hx.trans_le (min_le_left ε₁ ε₂)
    · intro y hy hf
      have hxy : (x, y) ∈ ball ((0 : P), c) ε₂ := mem_ball_parameter_prod_zero_iff.mpr
        ⟨hx.trans_le (min_le_right ε₁ ε₂), hy.trans_le (min_le_right ε₁ ε₂)⟩
      exact (huniqBall hxy).mp hf
  have hpair : Tendsto (fun x : P => (x, u x)) (𝓝 0) (𝓝 ((0 : P), c)) := by
    rw [← hu0]
    exact (continuous_id.continuousAt.prodMk hucont).tendsto
  have hpartial : Continuous (fun z : P × E => fderiv ℝ F z ∘L i) :=
    ((ContinuousLinearMap.compL ℝ E (P × E) E).flip i).continuous.comp (hF.continuous_fderiv horder)
  have hclose : ∀ᶠ x in 𝓝 (0 : P), (x, u x) ∈ ball ((0 : P), c) ε :=
    hpair.eventually (ball_mem_nhds _ hε)
  have hinvertible : ∀ᶠ x in 𝓝 (0 : P), (fderiv ℝ F (x, u x) ∘L i).IsInvertible :=
    (hpartial.continuousAt.tendsto.comp hpair).eventually hinv.eventually_nhds
  refine ⟨u, hu0, ?_, ε, hε, hlocal⟩
  filter_upwards [hclose, hinvertible] with x hx hxi
  have hxsmall : ‖x‖ < ε := (mem_ball_parameter_prod_zero_iff.mp hx).1
  have hxAt : ContDiffAt ℝ ∞ F (x, u x) := hF.contDiffAt
  let v := hxAt.implicitFunction horder hxi
  have hvx : v x = u x := hxAt.implicitFunction_apply_self horder hxi
  have hv : ContDiffAt ℝ ∞ v x := hxAt.contDiffAt_implicitFunction horder hxi
  have hvroot : ∀ᶠ y in 𝓝 x, F (y, v y) = 0 :=
    (hxAt.eventually_apply_implicitFunction horder hxi).mono fun _ hy => hy.trans (hlocal x hxsmall).1
  have hvpair : Tendsto (fun y : P => (y, v y)) (𝓝 x) (𝓝 (x, u x)) := by
    rw [← hvx]
    exact (continuous_id.continuousAt.prodMk hv.continuousAt).tendsto
  have hvclose : ∀ᶠ y in 𝓝 x, (y, v y) ∈ ball ((0 : P), c) ε :=
    hvpair.eventually (isOpen_ball.mem_nhds hx)
  apply hv.congr_of_eventuallyEq
  filter_upwards [hvclose, hvroot] with y hy hyroot
  obtain ⟨hy₁, hy₂⟩ := mem_ball_parameter_prod_zero_iff.mp hy
  exact (hlocal y hy₁).2 (v y) hy₂ hyroot

/-- The two real parameters and the displacement from the base density can
all be taken in neighborhoods of the same radius. -/
theorem exists_smooth_implicit_of_identity_two_parameters {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : (ℝ × ℝ) × E → E}
    (hF : ContDiff ℝ ∞ F) (c : E) (h0 : ∀ y : E, F ((0, 0), y) = y - c) :
    ∃ u : ℝ × ℝ → E, u (0, 0) = c ∧ (∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ ∞ u q) ∧
      ∃ ε > 0, ∀ a x : ℝ, |a| < ε → |x| < ε →
        F ((a, x), u (a, x)) = 0 ∧ ∀ y : E, ‖y - c‖ < ε → F ((a, x), y) = 0 → u (a, x) = y := by
  obtain ⟨u, hu0, hu, ε, hε, hroot⟩ := exists_smooth_implicit_of_identity_with_parameters hF c h0
  refine ⟨u, hu0, hu, ε, hε, fun a x ha hx => hroot (a, x) ?_⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
  exact ⟨ha, hx⟩

private theorem dilation_preserves_center_bound (s : unitInterval) (f : C(unitInterval, ℝ)) (a : ℝ) :
    ‖radialDilate s f - ContinuousMap.const unitInterval a‖ ≤ ‖f - ContinuousMap.const unitInterval a‖ := by
  have hconst : radialDilate s (ContinuousMap.const unitInterval a) = ContinuousMap.const unitInterval a := by
    ext x
    simp only [radialDilate_apply, ContinuousMap.const_apply]
  have he : radialDilate s (f - ContinuousMap.const unitInterval a) =
      radialDilate s f - ContinuousMap.const unitInterval a := by rw [map_sub, hconst]
  rw [← he]
  exact ((radialDilate s).le_opNorm _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_radialDilate_le s)
      (norm_nonneg (f - ContinuousMap.const unitInterval a)))

/-- The local radial density is jointly smooth in the parameter and radius, and
one positive radius works for the residual, evenness and every radial dilation. -/
theorem exists_uniform_local_radial_family :
    ∃ d : ℝ, 0 < d ∧ ∃ y : ℝ × ℝ → C(unitInterval, ℝ),
      ContDiffOn ℝ ∞ y (Ioo (-d) d ×ˢ Ioo (-d) d) ∧
      (∀ α : ℝ, |α| < d → y (α, 0) = ContinuousMap.const unitInterval (2 * (1 - α))) ∧
      ∀ α x : ℝ, |α| < d → |x| < d →
        radialResidual α (x, y (α, x)) = 0 ∧ y (α, -x) = y (α, x) ∧
        ∀ s : unitInterval, y (α, x * (s : ℝ)) = radialDilate s (y (α, x)) := by
  let c := ContinuousMap.const unitInterval (2 : ℝ)
  have hbase (f : C(unitInterval, ℝ)) : radialResidual 0 (0, f) = f - c := by
    simpa only [sub_zero, mul_one, c] using radialResidual_zero 0 f
  obtain ⟨y, hy0, hsmooth, ε, hε, hroot⟩ :=
    exists_smooth_implicit_of_identity_two_parameters contDiff_joint_radialResidual c hbase
  have hsmooth0 : ContDiffAt ℝ ∞ y ((0 : ℝ), (0 : ℝ)) := mem_of_mem_nhds hsmooth
  have hnorm : ContinuousAt (fun q : ℝ × ℝ => ‖y q - c‖) ((0 : ℝ), (0 : ℝ)) :=
    (hsmooth0.continuousAt.sub continuousAt_const).norm
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ‖y q - c‖ < ε :=
    hnorm.eventually_lt continuousAt_const (by simpa only [hy0, sub_self, norm_zero] using hε)
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp (hsmooth.and hnear)
  let d := min r (ε / 2)
  have hd : 0 < d := lt_min hr (half_pos hε)
  have hsmall {a : ℝ} (ha : |a| < d) : |a| < ε :=
    (ha.trans_le (min_le_right r (ε / 2))).trans (half_lt_self hε)
  have hnear' {α x : ℝ} (hα : |α| < d) (hx : |x| < d) :
      ContDiffAt ℝ ∞ y (α, x) ∧ ‖y (α, x) - c‖ < ε := by
    apply hlocal
    change dist (α, x) (0 : ℝ × ℝ) < r
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hα.trans_le (min_le_left _ _), hx.trans_le (min_le_left _ _)⟩
  refine ⟨d, hd, y, ?_, ?_, ?_⟩
  · rintro ⟨α, x⟩ hq
    exact (hnear' (abs_lt.mpr hq.1) (abs_lt.mpr hq.2)).1.contDiffWithinAt
  · intro α hα
    let f := ContinuousMap.const unitInterval (2 * (1 - α))
    have hbound : ‖f - c‖ ≤ 2 * |α| := by
      refine (ContinuousMap.norm_le _ (mul_nonneg zero_le_two (abs_nonneg _))).mpr fun t => ?_
      simp only [f, c, sub_apply, ContinuousMap.const_apply, Real.norm_eq_abs]
      rw [show 2 * (1 - α) - 2 = -2 * α by ring, abs_mul]
      norm_num
    have hαε : 2 * |α| < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ zero_lt_two).mp (hα.trans_le (min_le_right _ _))
    refine (hroot α 0 (hsmall hα) (by simpa only [abs_zero] using hε)).2 f
      (hbound.trans_lt hαε) ?_
    rw [radialResidual_zero]
    exact sub_self f
  · intro α x hα hx
    have hrootx := hroot α x (hsmall hα) (hsmall hx)
    refine ⟨hrootx.1, ?_, ?_⟩
    · have hneg : |-x| < d := by simpa only [abs_neg] using hx
      have hzero : radialResidual α (x, y (α, -x)) = 0 := by
        rw [← radialResidual_neg α x]
        exact (hroot α (-x) (hsmall hα) (hsmall hneg)).1
      exact (hrootx.2 _ (hnear' hα hneg).2 hzero).symm
    · intro s
      have hscaled : |x * (s : ℝ)| < d := by
        rw [abs_mul, abs_of_nonneg s.property.1]
        exact (mul_le_of_le_one_right (abs_nonneg x) s.property.2).trans_lt hx
      refine (hroot α _ (hsmall hα) (hsmall hscaled)).2 _ ?_ ?_
      · exact (dilation_preserves_center_bound s (y (α, x)) 2).trans_lt (hnear' hα hx).2
      · rw [radialResidual_dilate, hrootx.1, map_zero]

end NLW

end
