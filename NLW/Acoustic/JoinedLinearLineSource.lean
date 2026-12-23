module

public import NLW.Acoustic.JoinedLinearLineNorm
public import NLW.Acoustic.JoinedLinearLinePhysical
import NLW.Radial.JoinedLinearDefsPeriodic
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical sources and joined sources

Proposition 5.3(ii): at fixed parameters the norms are equivalent to those of the two
representations of Section 5.1. A smooth periodic function on space is a joined source: its first
component is the function in hyperboloid coordinates and the second one is the function after the
time translation, multiplied by the factor of the sources. The directional norm of the joined source
is bounded by the directional norm of the function on the torus times the unit ball. Conversely the
physical value of a joined source is bounded in `L²` by the source.
-/

public section

open Finset Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace LineChart

variable {q : JoinedParams} (c : LineChart q)

/-- The factor of the sources as a function on the outer interval, without cutoff. -/
@[expose] noncomputable def sourceFactorFn : Smooth :=
  joinedSmoothRadialFunction c.sourceFactor c.contDiff_sourceFactor

theorem outerPoint_add_unit (n : Fin 2) (w : Outer) :
    c.outerPoint (w + smallTorusUnit n) = c.outerPoint w + joinedLinearTorusUnit n := by
  refine Prod.ext ?_ ?_
  · change w.2.1 + _ + c.phase (w.1 + 0) • q.Ω = w.2.1 + c.phase w.1 • q.Ω + _
    rw [add_zero]
    exact add_right_comm _ _ _
  · change c.rad (w.1 + 0) • (w.2.2 + 0) = c.rad w.1 • w.2.2 + 0
    rw [add_zero, add_zero, add_zero]

theorem outerInverse_add_unit (n : Fin 2) (p : Cell) :
    c.outerInverse (p + joinedLinearTorusUnit n) = c.outerInverse p + smallTorusUnit n := by
  have h : (p + joinedLinearTorusUnit n).2 = p.2 := add_zero _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change c.inv ‖(p + joinedLinearTorusUnit n).2‖ = c.inv ‖p.2‖ + 0
    rw [h, add_zero]
  · change p.1 + (if n = 0 then (1, 0) else (0, 1)) -
        c.phase (c.inv ‖(p + joinedLinearTorusUnit n).2‖) • q.Ω =
      p.1 - c.phase (c.inv ‖p.2‖) • q.Ω + (if n = 0 then (1, 0) else (0, 1))
    rw [h]
    abel
  · change ‖(p + joinedLinearTorusUnit n).2‖⁻¹ • (p + joinedLinearTorusUnit n).2 =
      ‖p.2‖⁻¹ • p.2 + 0
    rw [h, add_zero]

/-- The joined source of a smooth periodic function on space. -/
@[expose] noncomputable def source (g : Ball) (hg : g ∈ joinedLinearBallPeriodic) : q.sourceSpace :=
  ⟨(lineBallPull g, c.sourceFactorFn * c.outerPull g), by
    refine q.mem_sourceSpace.2 ⟨fun n y => ?_, mul_mem (radialFunction_mem_smallPeriodic _)
      fun n z => ?_, fun z hz hy => ?_⟩
    · rw [lineBallPull_apply, lineBallPull_apply]
      refine Eq.trans (congrArg (g : Cell → ℝ) ?_) (hg n (lineBallPoint y))
      refine Prod.ext rfl ?_
      change (joinedHyperboloidTime (y.2 + 0))⁻¹ • (y.2 + 0) =
        (joinedHyperboloidTime y.2)⁻¹ • y.2 + 0
      rw [add_zero, add_zero]
    · rw [c.outerPull_apply, c.outerPull_apply, c.outerPoint_add_unit, hg n]
    · change c.sourceFactor z.1 * (g : Cell → ℝ) (c.outerPoint z) =
        q.sourceFactor z.1 * (g : Cell → ℝ) (lineBallPoint (q.outerPoint z))
      rw [c.lineBallPoint_outerPoint hz hy, c.sourceFactor_eq _ hz]⟩

/-- The physical value of the joined source of a function is the function. -/
theorem readSource_source {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) (p : Cell) :
    c.readSource (c.source g hg) p = (g : Cell → ℝ) p := by
  by_cases hp : ‖p.2‖ ≤ c.rad q.right
  · rw [readSource, ite_eq_left hp]
    change (lineBallPull g : Cell → ℝ) (lineBallInverse p) = _
    rw [lineBallPull_apply, lineBallPoint_inverse (hp.trans_lt c.rad_right_lt_one)]
  · have hp₀ : p.2 ≠ 0 := norm_pos_iff.1 ((c.rad_mem q.right_mem_overlap).1.trans (not_le.1 hp))
    rw [readSource, ite_eq_right hp]
    change (c.sourceFactor (c.inv ‖p.2‖))⁻¹ * (c.sourceFactor (c.inv ‖p.2‖) *
      (g : Cell → ℝ) (c.outerPoint (c.outerInverse p))) = _
    rw [inv_mul_cancel_left₀ (c.sourceFactor_pos _).ne', c.outerPoint_inverse hp₀]

theorem readSource_sub (h h' : Ball × Smooth) (p : Cell) :
    c.readSource (h - h') p = c.readSource h p - c.readSource h' p := by
  by_cases hp : ‖p.2‖ ≤ c.rad q.right
  · simp only [readSource, ite_eq_left hp]
    rfl
  · simp only [readSource, ite_eq_right hp]
    exact mul_sub _ _ _

/-- The integral over the core is part of the integral over the unit ball. -/
private theorem lintegral_core_le (h : Cell → ℝ≥0∞) : ∫⁻ y in c.lineCore, h y ∂joinedCellVolume ≤
    ∫⁻ y, h y ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) := by
  have h₁ : smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) =
      joinedCellVolume.restrict ((Set.univ : Set (ℝ × ℝ)) ×ˢ Metric.ball (0 : Space) 1) := by
    rw [joinedCellVolume, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [h₁]
  exact lintegral_mono_set fun y hy =>
    ⟨Set.mem_univ _, mem_ball_zero_iff.2 (lt_of_le_of_lt hy c.rad_right_lt_one)⟩

/-- The integral over the shell is part of the integral over the unit ball. -/
private theorem lintegral_shell_le (h : Cell → ℝ≥0∞) : ∫⁻ y in c.lineShell, h y ∂joinedCellVolume ≤
    ∫⁻ y, h y ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) := by
  have h₁ : smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.closedBall 0 1)) =
      joinedCellVolume.restrict ((Set.univ : Set (ℝ × ℝ)) ×ˢ Metric.closedBall (0 : Space) 1) := by
    rw [joinedCellVolume, ← Measure.prod_restrict, Measure.restrict_univ]
  have h₂ : (volume : Measure Space).restrict (Metric.ball 0 1) =
      (volume : Measure Space).restrict (Metric.closedBall 0 1) :=
    Measure.restrict_congr_set <| by
      have h₃ : (volume : Measure Space) (Metric.sphere 0 1) = 0 := Measure.addHaar_sphere _ _ _
      filter_upwards [compl_mem_ae_iff.2 h₃] with x hx
      exact ⟨fun h : dist x 0 < 1 => h.le, fun h : dist x 0 ≤ 1 => lt_of_le_of_ne h hx⟩
  rw [h₂, h₁]
  exact lintegral_mono_set fun y hy => ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 hy.2⟩

variable (k : ℕ)

/-- Proposition 5.3(ii): the directional norm of order `k` of the joined source of a smooth periodic
function is bounded by the directional norm of the function on the torus times the unit ball. -/
theorem exists_norm_source_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Ball) (hg : g ∈ joinedLinearBallPeriodic),
    ‖q.lineSourceJet k (c.source g hg)‖ ≤ C * ‖lineTorusJet q k hg‖ := by
  obtain ⟨C₁, _, h₁⟩ := linePullback_boundAt (φ := lineBallPoint) (hφ := contDiff_lineBallPoint)
    (X := q.ballField) (Y := q.linePhys) (ballField_lineBallPull q) q.isCompact_ballSet k
  obtain ⟨C₂, _, h₂⟩ := (linePullback_boundAt (φ := c.outerPoint) (hφ := c.contDiff_outerPoint)
    (X := q.outerField) (Y := q.linePhys) c.outerField_outerPull q.isCompact_outerSet k).mul_left
      q.isCompact_outerSet c.sourceFactorFn
  obtain ⟨M₁, hM₁, hcore⟩ := c.exists_lintegral_ballPoint_le
  obtain ⟨M₂, _, hshell⟩ := c.exists_lintegral_outerPoint_le
  let N₀ : ℝ≥0∞ := (Fintype.card (JoinedLinearWord (Fin 4) k) : ℝ≥0∞) *
    (Fintype.card (JoinedLinearWord (Fin 4) k) : ℝ≥0∞)
  let N₁ : ℝ≥0∞ := Fintype.card (LineBallWord k)
  let N₂ : ℝ≥0∞ := Fintype.card (LineOuterWord k)
  let A₁ : ℝ≥0∞ := N₁ * (ENNReal.ofReal (C₁ ^ 2) * N₀)
  let A₂ : ℝ≥0∞ := N₂ * (ENNReal.ofReal (C₂ ^ 2) * N₀)
  have hN₀ : N₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hA₁ : A₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN₀)
  have hA₂ : A₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN₀)
  have hA : (A₁ * M₁ + A₂ * ENNReal.ofReal M₂) * lineTorusConstant ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hA₁ hM₁,
      ENNReal.mul_ne_top hA₂ ENNReal.ofReal_ne_top⟩) lineTorusConstant_ne_top
  refine ⟨Real.sqrt ((A₁ * M₁ + A₂ * ENNReal.ofReal M₂) * lineTorusConstant).toReal,
    Real.sqrt_nonneg _, fun g hg => line_le_of_sq_le hA (norm_nonneg _) ?_⟩
  let I := ∫⁻ y, lineSq q k g y
    ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1))
  have hI : lineTorusConstant * ENNReal.ofReal (‖lineTorusJet q k hg‖ ^ 2) = I :=
    lineTorusConstant_mul_norm_sq k hg
  have h₃ : ENNReal.ofReal (‖q.lineSourceJet k (c.source g hg)‖ ^ 2) = _ :=
    ofReal_norm_lineJet_sq k _
  rw [h₃, mul_assoc, hI, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right ((hcore (lineSq q k g) (measurable_lineSq q k g)).trans
      (mul_le_mul_right (c.lintegral_core_le (lineSq q k g)) _)) A₁)
    rw [← lintegral_const_mul' _ _ hA₁]
    refine lintegral_mono_ae ?_
    filter_upwards [q.ae_ballMeasure none] with y hy
    refine (line_words_sq_le q.ballField k (fun w : LineBallWord k => List.ofFn w.2)
      (fun w => by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 w.1.2) y _).trans ?_
    change N₁ * _ ≤ N₁ * (ENNReal.ofReal (C₁ ^ 2) * N₀) * _
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_right ((line_ofReal_sq_le (smallJet_nonneg _ _ _ _) (h₁ y hy g)).trans ?_) _
    exact mul_le_mul_right (le_lineSq q k g _) _
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right ((hshell (lineSq q k g) (measurable_lineSq q k g)
      (lineSq_periodic q k hg)).trans (mul_le_mul_right (c.lintegral_shell_le (lineSq q k g)) _)) A₂)
    rw [← lintegral_const_mul' _ _ hA₂]
    refine lintegral_mono_ae ?_
    filter_upwards [q.ae_outerMeasure none] with w hw
    refine (line_words_sq_le q.outerField k (fun w : LineOuterWord k => List.ofFn w.2)
      (fun w => by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 w.1.2) w _).trans ?_
    change N₂ * _ ≤ N₂ * (ENNReal.ofReal (C₂ ^ 2) * N₀) * _
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_right ((line_ofReal_sq_le (smallJet_nonneg _ _ _ _) (h₂ w hw g)).trans ?_) _
    exact mul_le_mul_right (le_lineSq q k g _) _

/-- The square of the function on the outer interval in the shell. -/
private theorem outer_value_le (h : q.sourceSpace) {w : Outer} (hw : w ∈ q.outerSet) :
    ENNReal.ofReal (((c.sourceFactor (c.inv ‖(c.outerPoint w).2‖))⁻¹ *
      ((h : Ball × Smooth).2 : Outer → ℝ) (c.outerInverse (c.outerPoint w))) ^ 2) =
        ENNReal.ofReal (((c.sourceFactor w.1)⁻¹ * ((h : Ball × Smooth).2 : Outer → ℝ) w) ^ 2) := by
  have hr : 0 < c.rad w.1 :=
    (c.rad_mem q.right_mem_overlap).1.trans_le (c.strictAnti_rad.antitone hw.1.2)
  have hi := c.outerInverse_point hr (mem_sphere_zero_iff_norm.1 hw.2.2)
  have h₁ : c.inv ‖(c.outerPoint w).2‖ = w.1 := congrArg Prod.fst hi
  rw [hi, h₁]

/-- The physical value of a joined source is bounded in `L²` over the period cell times the unit
ball by the source. -/
theorem exists_readSource_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : q.sourceSpace,
    ∫⁻ p, ENNReal.ofReal (c.readSource h p ^ 2)
        ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) ≤
      C * ENNReal.ofReal (‖q.lineSourceJet 0 h‖ ^ 2) := by
  obtain ⟨M₁, hM₁, hcore⟩ := c.exists_lintegral_ballInverse_le
  obtain ⟨M₂, _, hshell⟩ := c.exists_lintegral_shell_le
  obtain ⟨Λ, hΛ⟩ := (isCompact_Icc (a := q.left) (b := q.right)).exists_bound_of_continuousOn
    (c.contDiff_sourceFactor.continuous.continuousOn.inv₀ fun x _ => (c.sourceFactor_pos x).ne')
  refine ⟨M₁ + ENNReal.ofReal M₂ * ENNReal.ofReal (Λ ^ 2), ENNReal.add_ne_top.2 ⟨hM₁,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩, fun h => ?_⟩
  have h₃ : ENNReal.ofReal (‖q.lineSourceJet 0 h‖ ^ 2) = _ := ofReal_norm_lineJet_sq 0 _
  rw [h₃]
  refine (c.lintegral_ball_le _).trans (le_trans (add_le_add ?_ ?_) (line_add_mul_le _ _ _ _))
  · have h₄ : ∫⁻ p in c.lineCore, ENNReal.ofReal (c.readSource h p ^ 2) ∂joinedCellVolume =
        ∫⁻ p in c.lineCore, ENNReal.ofReal
          (((h : Ball × Smooth).1 : Cell → ℝ) (lineBallInverse p) ^ 2) ∂joinedCellVolume := by
      refine setLIntegral_congr_fun c.measurableSet_lineCore fun p hp => ?_
      rw [readSource, ite_eq_left (show ‖p.2‖ ≤ c.rad q.right from hp)]
    rw [h₄]
    refine (hcore _ (measurable_line_sq (h : Ball × Smooth).1)).trans
      (mul_le_mul_right (lintegral_mono fun y => ?_) _)
    exact single_le_sum (f := fun w : LineBallWord 0 => ENNReal.ofReal
      ((w.map q.ballField (h : Ball × Smooth).1 : Cell → ℝ) y ^ 2)) (fun _ _ => zero_le)
        (mem_univ ⟨0, Fin.elim0⟩)
  · let G : Cell → ℝ := fun p => (c.sourceFactor (c.inv ‖p.2‖))⁻¹ *
      ((h : Ball × Smooth).2 : Outer → ℝ) (c.outerInverse p)
    have h₄ : ∫⁻ p in c.lineShell, ENNReal.ofReal (c.readSource h p ^ 2) ∂joinedCellVolume =
        ∫⁻ p in c.lineShell, ENNReal.ofReal (G p ^ 2) ∂joinedCellVolume := by
      refine setLIntegral_congr_fun c.measurableSet_lineShell fun p hp => ?_
      rw [readSource, ite_eq_right (show ¬ ‖p.2‖ ≤ c.rad q.right from not_le.2 hp.1)]
    have hinv : Measurable fun p : Cell => c.inv ‖p.2‖ :=
      c.contDiff_inv.continuous.measurable.comp measurable_snd.norm
    have hpt : Measurable c.outerInverse := hinv.prodMk
      ((measurable_fst.sub ((c.contDiff_phase.continuous.measurable.comp hinv).smul_const q.Ω)).prodMk
        (measurable_snd.norm.inv.smul measurable_snd))
    have hG : Measurable G := (c.contDiff_sourceFactor.continuous.measurable.comp hinv).inv.mul
      ((joinedSmoothAlgebra_contDiff _).continuous.measurable.comp hpt)
    have hper (n : Fin 2) (p : Cell) : G (p + joinedLinearTorusUnit n) = G p := by
      have h₅ : (p + joinedLinearTorusUnit n).2 = p.2 := add_zero _
      change (c.sourceFactor (c.inv ‖(p + joinedLinearTorusUnit n).2‖))⁻¹ *
        ((h : Ball × Smooth).2 : Outer → ℝ) (c.outerInverse (p + joinedLinearTorusUnit n)) = _
      rw [c.outerInverse_add_unit, h.2.2.1 n, h₅]
    have hcell : IsCellPeriodic fun (y : Space) Θ => ENNReal.ofReal (G (Θ, y) ^ 2) := fun y r s => by
      have h₅ (n : Fin 2) (Θ Θ' : ℝ × ℝ) (hΘ : ((Θ, y) : Cell) + joinedLinearTorusUnit n = (Θ', y)) :
          ENNReal.ofReal (G (Θ', y) ^ 2) = ENNReal.ofReal (G (Θ, y) ^ 2) := by
        rw [← hΘ, hper]
      refine ⟨h₅ 0 (r, s) _ ?_, h₅ 1 (r, s) _ ?_⟩
      · exact Prod.ext (Prod.ext rfl (add_zero s)) (add_zero y)
      · exact Prod.ext (Prod.ext (add_zero r) rfl) (add_zero y)
    rw [h₄]
    refine (hshell _ (hG.pow_const 2).ennreal_ofReal hcell).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [q.ae_outerMeasure none] with w hw
    refine (c.outer_value_le h hw).trans_le ?_
    have h₅ := single_le_sum (f := fun v : LineOuterWord 0 => ENNReal.ofReal
      ((v.map q.outerField (h : Ball × Smooth).2 : Outer → ℝ) w ^ 2)) (fun _ _ => zero_le)
        (mem_univ ⟨0, Fin.elim0⟩)
    refine le_trans ?_ (mul_le_mul_right h₅ _)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    change ((c.sourceFactor w.1)⁻¹ * ((h : Ball × Smooth).2 : Outer → ℝ) w) ^ 2 ≤
      (Λ * ((h : Ball × Smooth).2 : Outer → ℝ) w) ^ 2
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h₆ : |(c.sourceFactor w.1)⁻¹| ≤ Λ := hΛ w.1 hw.1
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₆ 2

end LineChart

end NLW
