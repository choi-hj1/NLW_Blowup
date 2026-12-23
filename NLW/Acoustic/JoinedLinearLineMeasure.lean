module

public import NLW.Acoustic.JoinedLinearLineField
public import NLW.Acoustic.JoinedLinearShiftedVolume
public import NLW.Radial.JoinedLinearDefsNorm
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The measures of the physical representation

Proposition 5.3(ii): the comparison of the norms at fixed parameters. The measure of the physical
representation is Lebesgue measure on a period cell of the two angles times the unit ball. On the
shell between the interface and the unit sphere it is comparable, for functions which are periodic
in the angles, with the measure of the outer interval; the time translation preserves the integral
over the period cell. Inside the interface it is comparable with the measure of the ball of Section
5.1, with weight one.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell

namespace LineChart

variable {q : JoinedParams} (c : LineChart q)

/-- The physical shell between the interface and the unit sphere. -/
@[expose] noncomputable def lineShell : Set Cell := {y | ‖y.2‖ ∈ Ioc (c.rad q.right) 1}

/-- The physical ball inside the interface. -/
@[expose] noncomputable def lineCore : Set Cell := {y | ‖y.2‖ ≤ c.rad q.right}

theorem measurableSet_lineShell : MeasurableSet c.lineShell := measurable_snd.norm measurableSet_Ioc

theorem measurableSet_lineCore : MeasurableSet c.lineCore := measurable_snd.norm measurableSet_Iic

private theorem hasDerivAt_rad (x : ℝ) : HasDerivAt c.rad (deriv c.rad x) x :=
  (c.contDiff_rad.differentiable (by simp) x).hasDerivAt

private theorem rad_image : c.rad '' Ico q.left q.right = Ioc (c.rad q.right) 1 := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c.strictAnti_rad hx.2, ?_⟩
    rw [← c.rad_left]
    exact c.strictAnti_rad.antitone hx.1
  · intro hr
    refine ⟨c.inv r, ⟨c.strictAnti_rad.le_iff_ge.1 ?_, c.strictAnti_rad.lt_iff_gt.1 ?_⟩, c.rad_inv r⟩
    · rw [c.rad_inv, c.rad_left]
      exact hr.2
    · rw [c.rad_inv]
      exact hr.1

private theorem lintegral_rad_image (g : ℝ → ℝ≥0∞) : ∫⁻ r in Ioc (c.rad q.right) 1, g r =
    ∫⁻ x in Ico q.left q.right, ENNReal.ofReal |deriv c.rad x| * g (c.rad x) := by
  rw [← c.rad_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ico
    (fun x _ => (c.hasDerivAt_rad x).hasDerivWithinAt) c.strictAnti_rad.injective.injOn]

private theorem rad_pos_of_le {x : ℝ} (hx : x ≤ q.right) : 0 < c.rad x :=
  (c.rad_mem q.right_mem_overlap).1.trans_le (c.strictAnti_rad.antitone hx)

private theorem exists_rate_bounds : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ico q.left q.right,
    |deriv c.rad x| * c.rad x ^ 2 ≤ C * q.S ^ 2 ∧
      q.S ^ 2 ≤ C * (|deriv c.rad x| * c.rad x ^ 2) := by
  have hS := pow_pos q.S_pos 2
  have hd : Continuous (deriv c.rad) := (contDiff_infty_iff_deriv.mp c.contDiff_rad).2.continuous
  have hf : Continuous fun x => |deriv c.rad x| * c.rad x ^ 2 :=
    hd.abs.mul (c.contDiff_rad.continuous.pow 2)
  have hpos (x : ℝ) (hx : x ≤ q.right) : 0 < |deriv c.rad x| * c.rad x ^ 2 :=
    mul_pos (abs_pos.2 (c.deriv_rad_ne x)) (pow_pos (c.rad_pos_of_le hx) 2)
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := q.left) (b := q.right)).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := q.left) (b := q.right)).exists_bound_of_continuousOn
    (hf.continuousOn.inv₀ fun x hx => (hpos x hx.2).ne')
  refine ⟨max 1 (max (C₁ / q.S ^ 2) (C₂ * q.S ^ 2)), lt_max_of_lt_left one_pos, fun x hx => ?_⟩
  have hx' : x ∈ Icc q.left q.right := ⟨hx.1, hx.2.le⟩
  have hp := hpos x hx'.2
  constructor
  · rw [← div_le_iff₀ hS]
    exact (div_le_div_of_nonneg_right ((le_abs_self _).trans (hC₁ x hx')) hS.le).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have h₁ : 1 ≤ C₂ * (|deriv c.rad x| * c.rad x ^ 2) := by
      have h₂ := (le_abs_self _).trans (hC₂ x hx')
      rwa [Pi.inv_apply, inv_le_iff_one_le_mul₀ hp] at h₂
    calc q.S ^ 2 = 1 * q.S ^ 2 := (one_mul _).symm
      _ ≤ C₂ * (|deriv c.rad x| * c.rad x ^ 2) * q.S ^ 2 := mul_le_mul_of_nonneg_right h₁ hS.le
      _ = C₂ * q.S ^ 2 * (|deriv c.rad x| * c.rad x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hp.le

private theorem lintegral_translate {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ r s, g (r + 1, s) = g (r, s) ∧ g (r, s + 1) = g (r, s)) (v : ℝ × ℝ) :
    ∫⁻ Θ, g (Θ + v) ∂smallTorusMeasure = ∫⁻ Θ, g Θ ∂smallTorusMeasure :=
  lintegral_smallTorusMeasure_add hg (fun r s => (h r s).1) (fun r s => (h r s).2) v

/-- The integral over the outer interval does not see its right endpoint. -/
private theorem lintegral_outer_eq (h : Outer → ℝ≥0∞) : ∫⁻ z, h z ∂q.outerMeasure none =
    ∫⁻ z in {z : Outer | z.1 ∈ Ico q.left q.right}, h z ∂q.outerMeasure none := by
  have hI : MeasurableSet {z : Outer | z.1 ∈ Ico q.left q.right} := measurable_fst measurableSet_Ico
  rw [← lintegral_indicator hI]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ z ∂q.outerMeasure none, z.1 ≠ q.right := by
    have h₁ : q.outerMeasure none ≪ (volume : Measure ℝ).prod (smallCellMeasure q.S) :=
      (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
    have h₂ : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ q.right :=
      compl_mem_ae_iff.2 (measure_singleton q.right)
    exact h₁.ae_le (Measure.quasiMeasurePreserving_fst.ae h₂)
  filter_upwards [q.ae_outerMeasure none, hne] with z hz hz'
  exact (indicator_of_mem (show z ∈ {z : Outer | z.1 ∈ Ico q.left q.right} from
    ⟨hz.1.1, lt_of_le_of_ne hz.1.2 hz'⟩) h).symm

/-- The integral over the shell in the outer variables. -/
private theorem lintegral_shell {h : Cell → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ y in c.lineShell, h y ∂joinedCellVolume =
      ∫⁻ w : UnitSphere, ∫⁻ x in Ico q.left q.right, ENNReal.ofReal (|deriv c.rad x| * c.rad x ^ 2) *
        ∫⁻ Θ, h (Θ, c.rad x • (w : Space)) ∂smallTorusMeasure ∂volume
          ∂(volume : Measure Space).toSphere := by
  rw [lineShell, lintegral_cell_shell (c.rad_mem q.right_mem_overlap).1.le hm]
  refine lintegral_congr fun w => ?_
  rw [c.lintegral_rad_image]
  refine setLIntegral_congr_fun measurableSet_Ico fun x _ => ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

/-- The integral over the outer interval of a periodic function of the physical point. -/
private theorem lintegral_outerPoint {h : Cell → ℝ≥0∞} (hm : Measurable h)
    (hper : IsCellPeriodic fun (y : Space) Θ => h (Θ, y)) :
    ∫⁻ z, h (c.outerPoint z) ∂q.outerMeasure none =
      ∫⁻ w : UnitSphere, ENNReal.ofReal (q.S ^ 2) * ∫⁻ x in Ico q.left q.right,
        ∫⁻ Θ, h (Θ, c.rad x • (w : Space)) ∂smallTorusMeasure ∂volume
          ∂(volume : Measure Space).toSphere := by
  rw [lintegral_outer_eq]
  refine (q.lintegral_outerMeasure_none measurableSet_Ico Ico_subset_Icc_self
    (hm.comp c.contDiff_outerPoint.continuous.measurable)).trans ?_
  refine lintegral_congr fun w => congrArg _ (lintegral_congr fun x => ?_)
  exact lintegral_translate (g := fun Θ => h (Θ, c.rad x • (w : Space)))
    (hm.comp (measurable_id.prodMk measurable_const)) (hper (c.rad x • (w : Space)))
      (c.phase x • q.Ω)

/-- On the shell the physical integral of a periodic function is bounded by the integral over the
outer interval. -/
theorem exists_lintegral_shell_le : ∃ C : ℝ, 0 < C ∧ ∀ h : Cell → ℝ≥0∞, Measurable h →
    IsCellPeriodic (fun (y : Space) Θ => h (Θ, y)) →
      ∫⁻ y in c.lineShell, h y ∂joinedCellVolume ≤
        ENNReal.ofReal C * ∫⁻ z, h (c.outerPoint z) ∂q.outerMeasure none := by
  obtain ⟨C, hC, hr⟩ := c.exists_rate_bounds
  refine ⟨C, hC, fun h hm hper => ?_⟩
  rw [c.lintegral_shell hm, c.lintegral_outerPoint hm hper,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_Ico fun x hx =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (hr x hx).1) _

/-- The integral over the outer interval of a periodic function of the physical point is bounded by
the physical integral over the shell. -/
theorem exists_lintegral_outerPoint_le : ∃ C : ℝ, 0 < C ∧ ∀ h : Cell → ℝ≥0∞, Measurable h →
    IsCellPeriodic (fun (y : Space) Θ => h (Θ, y)) →
      ∫⁻ z, h (c.outerPoint z) ∂q.outerMeasure none ≤
        ENNReal.ofReal C * ∫⁻ y in c.lineShell, h y ∂joinedCellVolume := by
  obtain ⟨C, hC, hr⟩ := c.exists_rate_bounds
  refine ⟨C, hC, fun h hm hper => ?_⟩
  rw [c.lintegral_shell hm, c.lintegral_outerPoint hm hper,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hr x hx).2) _

end LineChart

section Core

/-- The image of the volume of a set under a map with a differentiable left inverse near a compact
set is bounded by a multiple of the volume of that set. -/
private theorem exists_map_restrict_le {f g : Space → Space} {S T : Set Space} (hf : Measurable f)
    (hT : IsCompact T) (hmaps : MapsTo f S T) (hgf : ∀ x ∈ S, g (f x) = x)
    (hg : ∀ y ∈ T, ContDiffAt ℝ 1 g y) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ((volume : Measure Space).restrict S).map f ≤ C • (volume : Measure Space).restrict T := by
  have hc : ContinuousOn (fun y => |(fderiv ℝ g y).det|) T := fun y hy =>
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hg y hy).continuousAt_fderiv one_ne_zero)).abs).continuousWithinAt
  obtain ⟨J, hJ⟩ := hT.exists_bound_of_continuousOn hc
  refine ⟨ENNReal.ofReal J, ENNReal.ofReal_ne_top, Measure.le_iff.mpr fun A hA => ?_⟩
  rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA), _root_.smul_apply,
    Measure.restrict_apply hA, smul_eq_mul]
  have hsub : f ⁻¹' A ∩ S ⊆ g '' (A ∩ T) := fun x hx => ⟨f x, ⟨hx.1, hmaps hx.2⟩, hgf x hx.2⟩
  refine (measure_mono hsub).trans ((addHaar_image_le_lintegral_abs_det_fderiv volume
    (hA.inter hT.measurableSet) (f' := fderiv ℝ g) fun y hy =>
      ((hg y hy.2).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt).trans ?_)
  refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal J) measurable_const fun y hy =>
    ENNReal.ofReal_le_ofReal ?_).trans_eq (setLIntegral_const _ _)
  exact (le_abs_self _).trans (hJ y hy.2)

/-- A change of the spatial variable in an integral over a period cell. -/
private theorem lintegral_space_le {f : Space → Space} {ν ν' : Measure Space} [SFinite ν]
    [SFinite ν'] {C : ℝ≥0∞} (hf : Measurable f) (h : ν.map f ≤ C • ν') {g : Cell → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ y, g (y.1, f y.2) ∂smallTorusMeasure.prod ν ≤
      C * ∫⁻ y, g y ∂smallTorusMeasure.prod ν' := by
  have hm : Measurable fun y : Cell => g (y.1, f y.2) :=
    hg.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hg.aemeasurable,
    ← lintegral_const_mul _ hg.lintegral_prod_right']
  refine lintegral_mono fun Θ => ?_
  have hΘ : Measurable fun Y : Space => g (Θ, Y) := hg.comp measurable_prodMk_left
  rw [← lintegral_map hΘ hf]
  refine (lintegral_mono' h le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]

variable {q : JoinedParams} (c : LineChart q)

/-- The ball of Section 5.1 is the physical ball inside the interface. -/
private theorem mem_closedBall_iff (Y : Space) : Y ∈ hyperbolicChartClosedBall 0 q.xiCut ↔
    ‖(joinedHyperboloidTime Y)⁻¹ • Y‖ ≤ c.rad q.right := by
  have h₁ : ‖(joinedHyperboloidTime Y)⁻¹ • Y‖ = Real.tanh (Real.arsinh ‖Y‖) :=
    norm_lineBallPoint ((0, 0), Y)
  have h₂ : q.xi q.right = q.xiCut := by
    rw [JoinedParams.xi, JoinedParams.kappa_eq_of_mem
      (q.overlap_subset_clampInterval q.right_mem_overlap), JoinedParams.right,
      mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
    rfl
  rw [h₁, c.rad_eq _ q.right_mem_overlap, h₂, line_strictMono_tanh.le_iff_le]
  change hyperbolicChartDist Y 0 ≤ q.xiCut ↔ _
  rw [hyperbolicChartDist, joinedHyperboloidBoost_zero]

private theorem ballMeasure_none : q.ballMeasure none = smallTorusMeasure.prod
    (hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 q.xiCut)) := by
  change Measure.withDensity _ (fun _ => ENNReal.ofReal (1 : ℝ)) = _
  rw [ENNReal.ofReal_one]
  exact withDensity_one

private theorem restrict_core : joinedCellVolume.restrict c.lineCore =
    smallTorusMeasure.prod ((volume : Measure Space).restrict {y | ‖y‖ ≤ c.rad q.right}) := by
  have h : c.lineCore = univ ×ˢ {y : Space | ‖y‖ ≤ c.rad q.right} := by
    ext y
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  rw [h, joinedCellVolume, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem isCompact_core : IsCompact {y : Space | ‖y‖ ≤ c.rad q.right} := by
  have h : {y : Space | ‖y‖ ≤ c.rad q.right} = Metric.closedBall 0 (c.rad q.right) := by
    ext y
    exact mem_closedBall_zero_iff.symm
  rw [h]
  exact isCompact_closedBall _ _

private theorem time_smooth : ContDiff ℝ ∞ fun Y : Space => (joinedHyperboloidTime Y)⁻¹ • Y :=
  (contDiff_joinedHyperboloidTime.inv fun Y => (joinedHyperboloidTime_pos Y).ne').smul contDiff_id

private theorem inverse_smooth {y : Space} (hy : ‖y‖ < 1) :
    ContDiffAt ℝ ∞ (fun y : Space => (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y) y := by
  have h := (contDiffAt_lineBallInverse (p := ((0, 0), y)) hy).comp y
    (contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ ∞ (fun y : Space => (((0, 0), y) : Cell)) y)
  exact contDiffAt_snd.comp y h

/-- The integral over the ball of Section 5.1 of a function of the physical point is bounded by the
physical integral inside the interface. -/
theorem LineChart.exists_lintegral_ballPoint_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Cell → ℝ≥0∞, Measurable h →
    ∫⁻ y, h (lineBallPoint y) ∂q.ballMeasure none ≤ C * ∫⁻ p in c.lineCore, h p ∂joinedCellVolume := by
  have hr := (c.rad_mem q.right_mem_overlap).2
  obtain ⟨C, hC, hle⟩ := exists_map_restrict_le (S := hyperbolicChartClosedBall 0 q.xiCut)
    (T := {y : Space | ‖y‖ ≤ c.rad q.right}) time_smooth.continuous.measurable (isCompact_core c)
    (fun Y hY => (mem_closedBall_iff c Y).1 hY)
    (fun Y _ => congrArg Prod.snd (lineBallInverse_point ((0, 0), Y)))
    fun y hy => (inverse_smooth (lt_of_le_of_lt hy hr)).of_le (by simp)
  refine ⟨C, hC, fun h hm => ?_⟩
  have hvol : hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 q.xiCut) ≤
      (volume : Measure Space).restrict (hyperbolicChartClosedBall 0 q.xiCut) := by
    refine Measure.restrict_mono subset_rfl ?_
    rw [hyperbolicChartVolume]
    refine (withDensity_mono (g := 1) (ae_of_all _ fun x => ?_)).trans_eq withDensity_one
    rw [Pi.one_apply, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ?_)
    rw [joinedHyperboloidTime]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])
  have hfin : SFinite (hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 q.xiCut)) := by
    unfold hyperbolicChartVolume
    infer_instance
  rw [ballMeasure_none, restrict_core]
  exact lintegral_space_le time_smooth.continuous.measurable
    ((Measure.map_mono hvol time_smooth.continuous.measurable).trans hle) hm

/-- The physical integral inside the interface of a function of the point of the ball is bounded by
the integral over the ball of Section 5.1. -/
theorem LineChart.exists_lintegral_ballInverse_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : Cell → ℝ≥0∞, Measurable h →
    ∫⁻ p in c.lineCore, h (lineBallInverse p) ∂joinedCellVolume ≤ C * ∫⁻ y, h y ∂q.ballMeasure none := by
  have hr := (c.rad_mem q.right_mem_overlap).2
  have hmeas : Measurable fun y : Space => (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y :=
    ((Real.continuous_sqrt.measurable.comp (measurable_const.sub
      (measurable_norm.pow_const 2))).inv).smul measurable_id
  have hK := isCompact_hyperbolicChartClosedBall 0 q.xiCut
  obtain ⟨C, hC, hle⟩ := exists_map_restrict_le (S := {y : Space | ‖y‖ ≤ c.rad q.right})
    (T := hyperbolicChartClosedBall 0 q.xiCut) hmeas hK (fun y hy => by
      rw [mem_closedBall_iff c]
      have h := congrArg Prod.snd (lineBallPoint_inverse (p := ((0, 0), y)) (lt_of_le_of_lt hy hr))
      change (joinedHyperboloidTime ((Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y))⁻¹ •
        (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y = y at h
      rw [h]
      exact hy)
    (fun y hy => congrArg Prod.snd (lineBallPoint_inverse (p := ((0, 0), y)) (lt_of_le_of_lt hy hr)))
    fun Y _ => (time_smooth.contDiffAt).of_le (by simp)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (contDiff_joinedHyperboloidTime.continuous.continuousOn)
  have hvol : (volume : Measure Space).restrict (hyperbolicChartClosedBall 0 q.xiCut) ≤
      ENNReal.ofReal M • hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 q.xiCut) := by
    have hd : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ :=
      (contDiff_joinedHyperboloidTime.continuous.measurable.inv).ennreal_ofReal
    rw [hyperbolicChartVolume, restrict_withDensity hK.measurableSet, ← withDensity_smul _ hd]
    refine le_of_eq_of_le (withDensity_one (μ := (volume : Measure Space).restrict _)).symm
      (withDensity_mono ?_)
    filter_upwards [ae_restrict_mem hK.measurableSet] with Y hY
    have hT := joinedHyperboloidTime_pos Y
    rw [Pi.one_apply, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul
      ((norm_nonneg _).trans (hM Y hY)), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_inv_cancel₀ hT.ne']
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM Y hY)) (inv_pos.2 hT).le
  have hfin : SFinite (hyperbolicChartVolume.restrict (hyperbolicChartClosedBall 0 q.xiCut)) := by
    unfold hyperbolicChartVolume
    infer_instance
  refine ⟨C * ENNReal.ofReal M, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, fun h hm => ?_⟩
  rw [ballMeasure_none, restrict_core]
  refine lintegral_space_le hmeas (hle.trans ?_) hm
  rw [mul_smul]
  refine Measure.le_iff.mpr fun A _ => ?_
  change C * _ ≤ C * _
  exact mul_le_mul_right (hvol A) C

end Core

end NLW
