module

public import NLW.Acoustic.JoinedLinearShiftedRead
public import NLW.Radial.SmallProductPeriod
import NLW.Acoustic.ShiftedCloseSolverJacobian
import NLW.Radial.JoinPairings
import NLW.Radial.JoinedLinearBridgeMeasure
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The measures of the outer slots and of the ball coordinates

Section 5.1, (5.2), and Section 6.5. In the shell between the interface and a fixed radius the
variables `(x, Θ, ω)` and `(Θ, Y)`, `Y = sinh ξ ω`, are related by a change of variables. The file
proves two inequalities, with constants at fixed `ε`, between the integral over the outer interval
with weight one and the integral over the shell in the ball coordinates, for measurable functions
periodic in the angles.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell

/-- Lebesgue measure on a period cell of the torus times the space of the ball coordinates. -/
@[expose] noncomputable def joinedCellVolume : Measure Cell :=
  smallTorusMeasure.prod (volume : Measure Space)

/-- A function on the cover of period one in both angles, in the form used for integrals. -/
@[expose] def IsCellPeriodic {X Y : Type*} (g : X → (ℝ × ℝ) → Y) : Prop :=
  ∀ x r s, g x (r + 1, s) = g x (r, s) ∧ g x (r, s + 1) = g x (r, s)

section Polar

/-- The integral over a shell in polar coordinates. -/
theorem lintegral_cell_shell {a b : ℝ} (ha : 0 ≤ a) {h : Cell → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc a b}, h y ∂joinedCellVolume =
      ∫⁻ w : UnitSphere, ∫⁻ s in Ioc a b, ENNReal.ofReal (s ^ 2) *
        ∫⁻ Θ, h (Θ, s • (w : Space)) ∂smallTorusMeasure ∂volume
          ∂(volume : Measure Space).toSphere := by
  have hset : MeasurableSet {y : Cell | ‖y.2‖ ∈ Ioc a b} :=
    measurable_snd.norm measurableSet_Ioc
  have hset' : MeasurableSet {Y : Space | ‖Y‖ ∈ Ioc a b} := measurable_norm measurableSet_Ioc
  let G := fun Y : Space => ∫⁻ Θ, h (Θ, Y) ∂smallTorusMeasure
  have hG : Measurable G := hm.lintegral_prod_left'
  have h₁ : ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc a b}, h y ∂joinedCellVolume =
      ∫⁻ Y in {Y : Space | ‖Y‖ ∈ Ioc a b}, G Y := by
    rw [← lintegral_indicator hset, ← lintegral_indicator hset', joinedCellVolume,
      lintegral_prod_symm' _ (hm.indicator hset)]
    refine lintegral_congr fun Y => ?_
    by_cases hY : ‖Y‖ ∈ Ioc a b
    · rw [indicator_of_mem (show Y ∈ {Y : Space | ‖Y‖ ∈ Ioc a b} from hY)]
      exact lintegral_congr fun Θ => indicator_of_mem
        (show ((Θ, Y) : Cell) ∈ {y : Cell | ‖y.2‖ ∈ Ioc a b} from hY) h
    · rw [indicator_of_notMem (show Y ∉ {Y : Space | ‖Y‖ ∈ Ioc a b} from hY)]
      refine (lintegral_congr fun Θ => ?_).trans lintegral_zero
      exact indicator_of_notMem
        (show ((Θ, Y) : Cell) ∉ {y : Cell | ‖y.2‖ ∈ Ioc a b} from hY) h
  rw [h₁, ← lintegral_indicator hset', lintegral_space_eq_polar (hG.indicator hset')]
  refine lintegral_congr fun w => ?_
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun s hs => ha.trans_lt hs.1
  have h₂ : ∀ s ∈ Ioi (0 : ℝ), {Y : Space | ‖Y‖ ∈ Ioc a b}.indicator G (s • (w : Space)) *
      ENNReal.ofReal (s ^ 2) =
        (Ioc a b).indicator (fun s => ENNReal.ofReal (s ^ 2) * G (s • (w : Space))) s := by
    intro s hs
    have hn : ‖s • (w : Space)‖ = s := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one, Real.norm_of_nonneg (le_of_lt hs)]
    by_cases hs' : s ∈ Ioc a b
    · rw [indicator_of_mem (show s • (w : Space) ∈ {Y : Space | ‖Y‖ ∈ Ioc a b} by
        rw [mem_ofPred_eq, hn]; exact hs'), indicator_of_mem hs', mul_comm]
    · rw [indicator_of_notMem (show s • (w : Space) ∉ {Y : Space | ‖Y‖ ∈ Ioc a b} by
        rw [mem_ofPred_eq, hn]; exact hs'), indicator_of_notMem hs', zero_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi h₂, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.2 hsub]

end Polar

namespace JoinedParams

variable (q : JoinedParams)

/-- The integral over a part of the outer interval with weight one. -/
theorem lintegral_outerMeasure_none {I : Set ℝ} (hI : MeasurableSet I)
    (hsub : I ⊆ Icc q.left q.right)
    {h : Outer → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ z in {z : Outer | z.1 ∈ I}, h z ∂q.outerMeasure none =
      ∫⁻ w : UnitSphere, ENNReal.ofReal (q.S ^ 2) * ∫⁻ x in I,
        ∫⁻ Θ, h (x, Θ, (w : Space)) ∂smallTorusMeasure ∂volume
          ∂(volume : Measure Space).toSphere := by
  have hset : MeasurableSet {z : Outer | z.1 ∈ I} := measurable_fst hI
  have hμ : (q.outerMeasure none).restrict {z : Outer | z.1 ∈ I} =
      ((volume : Measure ℝ).restrict I).prod (smallCellMeasure q.S) := by
    have h₁ : q.outerMeasure none =
        ((volume : Measure ℝ).prod (smallCellMeasure q.S)).restrict
          (Icc q.left q.right ×ˢ univ) := by
      change Measure.withDensity _ (fun _ => ENNReal.ofReal (1 : ℝ)) = _
      rw [ENNReal.ofReal_one]
      exact withDensity_one
    have h₂ : {z : Outer | z.1 ∈ I} ∩ Icc q.left q.right ×ˢ univ = I ×ˢ univ := by
      ext z
      exact ⟨fun hz => ⟨hz.1, mem_univ _⟩, fun hz => ⟨hz.1, hsub hz.1, mem_univ _⟩⟩
    rw [h₁, Measure.restrict_restrict hset, h₂, ← Measure.prod_restrict, Measure.restrict_univ]
  have hS : smallSphereMeasure q.S = (ENNReal.ofReal (q.S ^ 2) •
      (volume : Measure Space).toSphere).map (Subtype.val : UnitSphere → Space) := by
    have h₁ := (joinedAngularArea_smul_eq_prod q.S).symm.trans (joined_transverse_measure_eq q.S)
    have h₂ := congrArg (Measure.map Prod.snd) h₁
    rw [Measure.map_snd_prod, Measure.map_snd_prod, measure_univ, one_smul, one_smul] at h₂
    rw [smallSphereMeasure, h₂]
  let g := fun p : ℝ × Space => ∫⁻ Θ, h (p.1, Θ, p.2) ∂smallTorusMeasure
  have hg : Measurable g := Measurable.lintegral_prod_right'
    (f := fun p : (ℝ × Space) × (ℝ × ℝ) => h (p.1.1, p.2, p.1.2))
      (hm.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  rw [hμ, lintegral_prod _ hm.aemeasurable]
  have h₁ (x : ℝ) : ∫⁻ y, h (x, y) ∂smallCellMeasure q.S =
      ∫⁻ w : UnitSphere, ENNReal.ofReal (q.S ^ 2) * g (x, w)
        ∂(volume : Measure Space).toSphere := by
    have hx : Measurable fun y : Cell => h (x, y) := hm.comp measurable_prodMk_left
    change ∫⁻ y, h (x, y) ∂smallTorusMeasure.prod (smallSphereMeasure q.S) = _
    have hgx : Measurable fun v : Space => g (x, v) := hg.comp measurable_prodMk_left
    rw [lintegral_prod_symm' _ hx, hS, lintegral_map hgx measurable_subtypeVal,
      lintegral_smul_measure, smul_eq_mul]
    exact (lintegral_const_mul _ (hgx.comp measurable_subtypeVal)).symm
  simp only [h₁]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun w => ?_
    exact lintegral_const_mul _ (hg.comp measurable_prodMk_right)
  · exact ((hg.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))).const_mul
      _).aemeasurable

section Jacobian

/-- The outer variable `x` as a function of the radius `s = |Y|`. -/
@[expose] noncomputable def outerOf (s : ℝ) : ℝ := (radialKappa q.α q.L (Real.arsinh s) - 1) / q.ε

theorem ballOuter_eq_outerOf (Y : Space) : q.ballOuter Y = q.outerOf ‖Y‖ := rfl

/-- The absolute value of the derivative of the outer variable in the radius. -/
@[expose] noncomputable def outerRate (s : ℝ) : ℝ :=
  2 * radialKappa q.α q.L (Real.arsinh s) * (Real.sqrt (1 + s ^ 2))⁻¹ / q.ε

theorem outerRate_pos (s : ℝ) : 0 < q.outerRate s := by
  have h : 0 < radialKappa q.α q.L (Real.arsinh s) :=
    div_pos (Real.exp_pos _) (mul_pos q.alpha_pos q.L_pos)
  have h₁ : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  exact div_pos (mul_pos (mul_pos two_pos h) (inv_pos.2 h₁)) q.eps_pos

theorem continuous_outerRate : Continuous q.outerRate := by
  have h : Continuous fun s : ℝ => radialKappa q.α q.L (Real.arsinh s) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_arsinh)).div_const _
  exact ((continuous_const.mul h).mul ((Real.continuous_sqrt.comp
    (continuous_const.add (continuous_id.pow 2))).inv₀ fun s =>
      (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + s ^ 2 by positivity)).ne')).div_const _

theorem hasDerivAt_outerOf (s : ℝ) : HasDerivAt q.outerOf (-q.outerRate s) s := by
  have h := ((((Real.hasDerivAt_arsinh s).const_mul (-2)).exp.div_const (q.α * q.L)).sub_const
    1).div_const q.ε
  refine h.congr_deriv ?_
  rw [outerRate, radialKappa]
  ring

theorem strictAnti_outerOf : StrictAnti q.outerOf :=
  strictAnti_of_hasDerivAt_neg (fun s => q.hasDerivAt_outerOf s) fun s =>
    neg_neg_of_pos (q.outerRate_pos s)

/-- The radius of the interface. -/
@[expose] noncomputable def interfaceRadius : ℝ := Real.sinh q.xiCut

theorem interfaceRadius_pos : 0 < q.interfaceRadius := Real.sinh_pos_iff.2 q.xiCut_pos

theorem outerOf_interface : q.outerOf q.interfaceRadius = q.right := by
  rw [outerOf, interfaceRadius, Real.arsinh_sinh, xiCut,
    radialKappa_radialXi q.alpha_pos q.L_pos q.K_pos]
  rfl

theorem left_lt_outerOf (s : ℝ) : q.left < q.outerOf s := by
  have h : 0 < radialKappa q.α q.L (Real.arsinh s) :=
    div_pos (Real.exp_pos _) (mul_pos q.alpha_pos q.L_pos)
  exact div_lt_div_of_pos_right (by linarith [q.one_le_K]) q.eps_pos

/-- The condition `κ < K` is the condition that the radius is beyond the interface. -/
theorem ballKappa_lt_iff (Y : Space) : q.ballKappa Y < q.K ↔ q.interfaceRadius < ‖Y‖ := by
  have h : q.ballKappa Y < q.K ↔ q.outerOf ‖Y‖ < q.outerOf q.interfaceRadius := by
    rw [outerOf_interface, ← ballOuter_eq_outerOf, ballOuter, right,
      div_lt_div_iff_of_pos_right q.eps_pos, sub_lt_sub_iff_right]
  rw [h, q.strictAnti_outerOf.lt_iff_gt]

variable {b : ℝ}

theorem outerOf_image_subset : q.outerOf '' Ioc q.interfaceRadius b ⊆ Icc q.left q.right := by
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨(q.left_lt_outerOf s).le, ?_⟩
  rw [← q.outerOf_interface]
  exact (q.strictAnti_outerOf hs.1).le

theorem measurableSet_outerOf_image : MeasurableSet (q.outerOf '' Ioc q.interfaceRadius b) :=
  measurableSet_Ioc.image_of_continuousOn_injOn
    (continuous_iff_continuousAt.2 fun s => (q.hasDerivAt_outerOf s).continuousAt).continuousOn
      q.strictAnti_outerOf.injective.injOn

private theorem lintegral_outerOf_image (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in q.outerOf '' Ioc q.interfaceRadius b, g x =
      ∫⁻ s in Ioc q.interfaceRadius b, ENNReal.ofReal (q.outerRate s) * g (q.outerOf s) := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
    (fun s _ => (q.hasDerivAt_outerOf s).hasDerivWithinAt) q.strictAnti_outerOf.injective.injOn]
  simp only [abs_neg, abs_of_pos (q.outerRate_pos _)]

/-- The Jacobian is bounded above and below on the shell. -/
private theorem exists_rate_bounds (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ioc q.interfaceRadius b,
    s ^ 2 ≤ C * (q.S ^ 2 * q.outerRate s) ∧ q.S ^ 2 * q.outerRate s ≤ C * s ^ 2 := by
  have ha := q.interfaceRadius_pos
  have hS := q.S_pos
  have h₁ : ContinuousOn (fun s => s ^ 2 / (q.S ^ 2 * q.outerRate s)) (Icc q.interfaceRadius b) :=
    ((continuous_pow 2).div (continuous_const.mul q.continuous_outerRate) fun s =>
      (mul_pos (pow_pos hS 2) (q.outerRate_pos s)).ne').continuousOn
  have h₂ : ContinuousOn (fun s => q.S ^ 2 * q.outerRate s / s ^ 2) (Icc q.interfaceRadius b) :=
    (continuous_const.mul q.continuous_outerRate).continuousOn.div (continuous_pow 2).continuousOn
      fun s hs => pow_ne_zero 2 (ha.trans_le hs.1).ne'
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂
  refine ⟨max 1 (max C₁ C₂), lt_max_of_lt_left one_pos, fun s hs => ?_⟩
  have hs₀ : 0 < s := ha.trans hs.1
  have hs' : s ∈ Icc q.interfaceRadius b := ⟨hs.1.le, hs.2⟩
  have hr : 0 < q.S ^ 2 * q.outerRate s := mul_pos (pow_pos hS 2) (q.outerRate_pos s)
  constructor
  · rw [← div_le_iff₀ hr]
    exact ((le_abs_self _).trans (hC₁ s hs')).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← div_le_iff₀ (pow_pos hs₀ 2)]
    exact ((le_abs_self _).trans (hC₂ s hs')).trans ((le_max_right _ _).trans (le_max_right _ _))

end Jacobian

section Compare

private theorem lintegral_torus_translate {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ r s, g (r + 1, s) = g (r, s) ∧ g (r, s + 1) = g (r, s)) (v : ℝ × ℝ) :
    ∫⁻ Θ, g (Θ + v) ∂smallTorusMeasure = ∫⁻ Θ, g Θ ∂smallTorusMeasure :=
  lintegral_smallTorusMeasure_add hg (fun r s => (h r s).1) (fun r s => (h r s).2) v

private theorem measurable_readPoint : Measurable q.readPoint := by
  have h₁ : Measurable fun s : ℝ => q.phaseAt (Real.arsinh s) := by
    have h : Measurable fun s : ℝ => (Ioi (0 : ℝ)).indicator q.phaseAt s := by
      have h := (q.contDiffOn_phaseAt.continuousOn).measurable_piecewise
        (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Ioi
      exact h
    have h' : Measurable q.phaseAt := by
      have hc : Continuous fun u => ((1 + 2 * q.α) * q.v u - Real.sqrt (1 + 2 * q.α)) /
          radialA q.α (q.v u) :=
        (((contDiff_const.mul q.slope.smooth).sub contDiff_const).div q.contDiff_radialA
          fun u => (q.coefficient_bounds u).2.1.ne').continuous
      exact (measurable_const.mul (intervalIntegral.continuous_primitive
        (fun _ _ => hc.intervalIntegrable _ _) _).measurable)
    exact h'.comp Real.continuous_arsinh.measurable
  have h₂ : Measurable fun y : Cell => ‖y.2‖ := measurable_snd.norm
  exact ((q.continuous_ballKappa.measurable.comp measurable_snd).sub_const 1 |>.div_const _).prodMk
    ((measurable_fst.sub ((h₁.comp h₂).smul_const q.Ω)).prodMk (h₂.inv.smul measurable_snd))

private theorem readPoint_smul {s : ℝ} (hs : 0 < s) (w : UnitSphere) (Θ : ℝ × ℝ) :
    q.readPoint (Θ, s • (w : Space)) =
      (q.outerOf s, Θ + -(q.phaseAt (Real.arsinh s) • q.Ω), (w : Space)) := by
  have hn : ‖s • (w : Space)‖ = s := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one, Real.norm_of_nonneg hs.le]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change q.outerOf ‖s • (w : Space)‖ = _
    rw [hn]
  · change Θ - q.phaseAt (Real.arsinh ‖s • (w : Space)‖) • q.Ω = _
    rw [hn, sub_eq_add_neg]
  · change ‖s • (w : Space)‖⁻¹ • s • (w : Space) = _
    rw [hn, inv_smul_smul₀ hs.ne']

/-- In the shell between the interface and the radius `b` the integral of a periodic function of
the outer variables, read in the ball coordinates, is bounded by its integral over the outer
interval with weight one. -/
theorem exists_lintegral_readPoint_le (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ h : Outer → ℝ≥0∞, Measurable h →
    IsCellPeriodic (fun (p : ℝ × Space) Θ => h (p.1, Θ, p.2)) →
      ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc q.interfaceRadius b}, h (q.readPoint y) ∂joinedCellVolume ≤
        ENNReal.ofReal C * ∫⁻ z, h z ∂q.outerMeasure none := by
  obtain ⟨C, hC, hrate⟩ := q.exists_rate_bounds b
  refine ⟨C, hC, fun h hm hper => ?_⟩
  have ha := q.interfaceRadius_pos
  let I := q.outerOf '' Ioc q.interfaceRadius b
  let W := fun (x : ℝ) (w : UnitSphere) => ∫⁻ Θ, h (x, Θ, (w : Space)) ∂smallTorusMeasure
  have h₁ : ∫⁻ z in {z : Outer | z.1 ∈ I}, h z ∂q.outerMeasure none ≤
      ∫⁻ z, h z ∂q.outerMeasure none :=
    setLIntegral_le_lintegral _ _
  refine le_trans ?_ (mul_le_mul_right h₁ _)
  refine (lintegral_cell_shell (b := b) ha.le (hm.comp q.measurable_readPoint)).trans_le ?_
  rw [q.lintegral_outerMeasure_none q.measurableSet_outerOf_image q.outerOf_image_subset hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [q.lintegral_outerOf_image, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  have hs₀ : 0 < s := ha.trans hs.1
  have hW : ∫⁻ Θ, (h ∘ q.readPoint) (Θ, s • (w : Space)) ∂smallTorusMeasure =
      W (q.outerOf s) w := by
    simp only [Function.comp_apply, q.readPoint_smul hs₀]
    exact lintegral_torus_translate (g := fun Θ => h (q.outerOf s, Θ, (w : Space)))
      (hm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
        (fun r t => hper (q.outerOf s, (w : Space)) r t) _
  rw [hW]
  change _ ≤ _ * (_ * (_ * W (q.outerOf s) w))
  rw [← mul_assoc (ENNReal.ofReal (q.S ^ 2)), ← mul_assoc (ENNReal.ofReal C),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hrate s hs).1) _

/-- Conversely, the integral over the outer interval with weight one of a function `h` supported in
the shell is bounded by the integral in the ball coordinates of any measurable `g` which majorizes
`h` at the corresponding points. -/
theorem exists_lintegral_outer_le (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (h : Outer → ℝ≥0∞) (g : Cell → ℝ≥0∞),
    Measurable h → Measurable g → IsCellPeriodic (fun (p : ℝ × Space) Θ => h (p.1, Θ, p.2)) →
      (∀ y : Cell, ‖y.2‖ ∈ Ioc q.interfaceRadius b → h (q.readPoint y) ≤ g y) →
      (∀ z : Outer, ‖z.2.2‖ = 1 → z.1 < q.right →
        z.1 ∉ q.outerOf '' Ioc q.interfaceRadius b → h z = 0) →
      ∫⁻ z, h z ∂q.outerMeasure none ≤ ENNReal.ofReal C *
        ∫⁻ y in {y : Cell | ‖y.2‖ ∈ Ioc q.interfaceRadius b}, g y ∂joinedCellVolume := by
  obtain ⟨C, hC, hrate⟩ := q.exists_rate_bounds b
  refine ⟨C, hC, fun h g hm hgm hper hle hzero => ?_⟩
  have ha := q.interfaceRadius_pos
  let I := q.outerOf '' Ioc q.interfaceRadius b
  have hI : MeasurableSet {z : Outer | z.1 ∈ I} := measurable_fst q.measurableSet_outerOf_image
  let W := fun (x : ℝ) (w : UnitSphere) => ∫⁻ Θ, h (x, Θ, (w : Space)) ∂smallTorusMeasure
  have hsplit : ∫⁻ z, h z ∂q.outerMeasure none = ∫⁻ z in {z : Outer | z.1 ∈ I}, h z
      ∂q.outerMeasure none := by
    rw [← lintegral_indicator hI]
    refine lintegral_congr_ae ?_
    have hmem : ∀ᵐ z ∂q.outerMeasure none, z ∈ Icc q.left q.right ×ˢ smallCellSet :=
      joinedOuterMeasure_ae_mem (ae_smallCellMeasure q.S)
    have hne : ∀ᵐ z ∂q.outerMeasure none, z.1 ≠ q.right := by
      have h₁ : q.outerMeasure none ≪ (volume : Measure ℝ).prod (smallCellMeasure q.S) :=
        (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
      have h₂ : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ q.right :=
        compl_mem_ae_iff.2 (measure_singleton q.right)
      have h₃ : ∀ᵐ z ∂(volume : Measure ℝ).prod (smallCellMeasure q.S), z.1 ≠ q.right :=
        Measure.quasiMeasurePreserving_fst.ae h₂
      exact h₁.ae_le h₃
    filter_upwards [hmem, hne] with z hz hz'
    by_cases hz₁ : z.1 ∈ I
    · exact (indicator_of_mem (show z ∈ {z : Outer | z.1 ∈ I} from hz₁) h).symm
    · rw [indicator_of_notMem (show z ∉ {z : Outer | z.1 ∈ I} from hz₁)]
      exact hzero z (mem_sphere_zero_iff_norm.1 hz.2.2) (lt_of_le_of_ne hz.1.2 hz') hz₁
  rw [hsplit, lintegral_cell_shell ha.le hgm,
    q.lintegral_outerMeasure_none q.measurableSet_outerOf_image q.outerOf_image_subset hm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [q.lintegral_outerOf_image, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  have hs₀ : 0 < s := ha.trans hs.1
  have hn : ‖s • (w : Space)‖ = s := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one, Real.norm_of_nonneg hs₀.le]
  have hW : W (q.outerOf s) w ≤ ∫⁻ Θ, g (Θ, s • (w : Space)) ∂smallTorusMeasure := by
    have h₁ := lintegral_torus_translate (g := fun Θ => h (q.outerOf s, Θ, (w : Space)))
      (hm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
        (fun r t => hper (q.outerOf s, (w : Space)) r t) (-(q.phaseAt (Real.arsinh s) • q.Ω))
    refine h₁.symm.trans_le (lintegral_mono fun Θ => ?_)
    have h₂ := hle (Θ, s • (w : Space)) (by rw [hn]; exact hs)
    rwa [q.readPoint_smul hs₀] at h₂
  change _ * (_ * W (q.outerOf s) w) ≤ _
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hC.le]
  exact mul_le_mul (ENNReal.ofReal_le_ofReal (hrate s hs).2) hW bot_le bot_le

end Compare

end JoinedParams

end NLW
