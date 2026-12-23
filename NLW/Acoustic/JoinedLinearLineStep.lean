module

public import NLW.Acoustic.JoinedLinearLineDefs
public import NLW.Acoustic.JoinedLinearLineResidual
import NLW.Radial.JoinedLinearDefsLanding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximate solutions on the torus from the joined solution operators

Proposition 5.3(ii). For smooth coefficients and a smooth source the directional solution operator
of the joined problem gives a smooth joined field whose equation holds up to a small error in `L²`.
Its physical function vanishes on the unit sphere, has the directional bound, and satisfies the
equation with the coefficients of finite regularity on the torus up to an error which is small with
the distance of the coefficients.
-/

public section

open Finset Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

variable {q : JoinedParams}

/-- A smooth joined field close to the solution, whose image is close to the source. -/
private theorem exists_smooth_field {P₁ : Smooth} {E : JoinedSmallOperator} {m : ℕ} {C : ℝ}
    (R : DirectionalJoinedLinear q P₁ E m C) (h : q.sourceSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : q.fieldSpace, ‖q.lineFieldJet (m + 1) z‖ ≤ C * ‖q.lineSourceJet m h‖ + ε ∧
      ‖q.lineJet 0 (q.smoothOperator P₁ E 0 0 z) - q.lineSourceJet 0 h‖ ≤ ε := by
  let h' : q.LineSource m := joinedHigherSourceOf (V := q.sourceSpace) (q.lineSourceJet m) h
  have hn : ‖h'‖ = ‖q.lineSourceJet m h‖ := norm_joinedHigherSourceOf _ _
  have h₁ := R.solve_eq h'
  have h₂ : q.lineLower m (h' : q.LineSlots m) = q.lineSourceJet 0 h := q.lineLower_jet m _
  rw [h₂] at h₁
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.1 h₁ ε hε
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hz
  refine ⟨z, ?_, ?_⟩
  · have h₃ : q.lineFieldJet (m + 1) z = (R.solve h' : q.LineSlots (m + 1)) -
        ((R.solve h' : q.LineSlots (m + 1)) - q.lineFieldJet (m + 1) z) := (sub_sub_cancel _ _).symm
    rw [h₃]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hz.1.le)
    rw [← hn]
    exact R.solve_le h'
  · rw [norm_sub_rev]
    exact hz.2.le

/-- The data of one step of the approximation: smooth coefficients `E`, a smooth positive factor
`M` of the equation and a smooth change `D'` of the physical coefficients, close to the coefficients
`A` and the change `D` on the torus. -/
structure LineStepData (c : LineChart q) (P₁ : Smooth) (A D : Q → Circle₂ × Space → ℝ)
    (E : JoinedSmallOperator) (M : Ball) (D' : LineCoefficients (Fin 4) Ball) (ρ Λ m₀ δ : ℝ) :
    Prop where
  transition : E.LineTransition q
  factor_periodic : M ∈ joinedLinearBallPeriodic
  factor_lower : ∀ y : Cell, m₀ ≤ (M : Cell → ℝ) y
  factor_bound : ∀ y : Cell, smallJet (joinedLinearPoint y) q.linePhys 40 M ≤ Λ
  change_symm : D'.Symm
  change_support : D'.All fun d => ∀ p : Cell, ρ ≤ ‖p.2‖ → (d : Cell → ℝ) p = 0
  close : ∀ y : Cell, ‖y.2‖ < 1 → LineCloseAt (c.physical P₁ E) M A δ y
  change_close : LineApprox D' D δ

/-- The value of a function is bounded by its derivatives. -/
private theorem abs_le_jet (k : ℕ) (g : Ball) (y : Cell) :
    |(g : Cell → ℝ) y| ≤ smallJet (joinedLinearPoint y) q.linePhys k g :=
  le_smallJet (joinedLinearPoint y) q.linePhys k g

/-- The square of a sum of two terms. -/
private theorem ofReal_sq_add_le {x a b m : ℝ} (hm : 0 < m) (h : m * |x| ≤ a + b) :
    ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (2 * (m⁻¹) ^ 2) *
      (ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (b ^ 2)) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : |x| ≤ m⁻¹ * (a + b) := by rwa [le_inv_mul_iff₀ hm]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs, mul_pow] at h₂
  have h₃ : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  calc x ^ 2 ≤ m⁻¹ ^ 2 * (a + b) ^ 2 := h₂
    _ ≤ m⁻¹ ^ 2 * (2 * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
    _ = _ := by ring

/-- Proposition 5.3(ii), one step of the approximation. With constants depending on the parameters,
the chart, the phase `P₁`, the bound `C` of the joined solution operators and the bounds `Λ`, `m₀`
of the factor, every smooth periodic source `g` has an approximate solution `U`: a smooth periodic
function on space which vanishes on the unit sphere, with directional norm of order `41` at most `B
(‖g‖_40 + ε)`, where `‖g‖_40` is the norm of order `40` of the source and `ε > 0` is arbitrary (not
the parameter `q.ε`). The lower integral, on the torus times the unit ball, of the square of the
error in the equation with the coefficients `A + D` is bounded by `N ((δ ‖U‖_41)² + ε²)`.
Measurability of the error is not asserted; for measurable `A + D` this is an `L²` bound. -/
theorem LineChart.exists_approximate_solution (c : LineChart q) {P₁ : Smooth}
    (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) {C Λ m₀ : ℝ}
    (hC : 0 ≤ C) (hm₀ : 0 < m₀) : ∃ (B : ℝ) (N : ℝ≥0∞), 0 ≤ B ∧ N ≠ ⊤ ∧
      ∀ {A D : Q → Circle₂ × Space → ℝ} {E : JoinedSmallOperator} {M : Ball}
        {D' : LineCoefficients (Fin 4) Ball} {ρ δ η : ℝ}, ρ ≤ c.rad (-(1 / 2) / q.ε) →
        LineStepData c P₁ A D E M D' ρ Λ m₀ δ →
        (E.lineAdd (c.perturb (D'.scale M))).LineSmall q 44 η →
        Nonempty (DirectionalJoinedLinear q P₁ (E.lineAdd (c.perturb (D'.scale M))) 40 C) →
        ∀ (g : Ball) (hg : g ∈ joinedLinearBallPeriodic) {ε : ℝ}, 0 < ε →
          ∃ (U : Ball) (hU : U ∈ joinedLinearBallPeriodic),
            (∀ y : Cell, ‖y.2‖ = 1 → (U : Cell → ℝ) y = 0) ∧
            ‖lineTorusJet q 41 hU‖ ≤ B * (‖lineTorusJet q 40 hg‖ + ε) ∧
            ∫⁻ y, ENNReal.ofReal
                ((lineTorusOp q (fun a p => A a p + D a p) U y - (g : Cell → ℝ) y) ^ 2)
              ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) ≤
                N * (ENNReal.ofReal ((δ * ‖lineTorusJet q 41 hU‖) ^ 2) + ENNReal.ofReal (ε ^ 2)) := by
  obtain ⟨B₁, hB₁, h₁⟩ := c.exists_norm_readField_le 41
  obtain ⟨B₂, hB₂, h₂⟩ := c.exists_norm_source_le 40
  obtain ⟨B₃, hB₃, h₃⟩ := exists_norm_mul_le q 40 Λ
  obtain ⟨N₁, hN₁, h₄⟩ := c.exists_readSource_le
  let W₁ : ℝ≥0∞ := (Fintype.card (JoinedLinearWord (Fin 4) 41) : ℝ≥0∞) *
    (Fintype.card (JoinedLinearWord (Fin 4) 41) : ℝ≥0∞)
  let N₂ : ℝ≥0∞ := ENNReal.ofReal ((1 + Λ) ^ 2) * (W₁ * lineTorusConstant)
  have hW₁ : W₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hN₂ : N₂ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hW₁ lineTorusConstant_ne_top)
  refine ⟨B₁ * (C * (B₂ * B₃) + 1), ENNReal.ofReal (2 * (m₀⁻¹) ^ 2) * (N₂ + N₁), by positivity,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hN₂, hN₁⟩), ?_⟩
  intro A D E M D' ρ δ η hρ hd hsmall ⟨R⟩ g hg ε hε
  have hMg : M * g ∈ joinedLinearBallPeriodic := mul_mem hd.factor_periodic hg
  let h : q.sourceSpace := c.source (M * g) hMg
  obtain ⟨z, hz₁, hz₂⟩ := exists_smooth_field R h hε
  let U : Ball := c.readField z
  have hU : U ∈ joinedLinearBallPeriodic := c.readField_periodic z
  have hop : q.smoothOperator P₁ (E.lineAdd (c.perturb (D'.scale M))) 0 0 z ∈ q.sourceSpace :=
    q.smoothOperator_mem_sourceSpace hP hP' hsmall.outer_periodic hsmall.ball_periodic
      (by rw [abs_zero, mul_zero]; linarith [q.K_pos]) 0 z
  let r : q.sourceSpace := ⟨_, hop⟩ - h
  refine ⟨U, hU, fun y hy => c.readField_eq_zero z hy, ?_, ?_⟩
  · have h₅ : ‖q.lineSourceJet 40 h‖ ≤ B₂ * (B₃ * ‖lineTorusJet q 40 hg‖) :=
      (h₂ (M * g) hMg).trans (mul_le_mul_of_nonneg_left
        (h₃ M g hd.factor_periodic hg hd.factor_bound) hB₂)
    refine (h₁ z).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hz₁.trans ?_) hB₁
    have h₆ := mul_le_mul_of_nonneg_left h₅ hC
    have h₇ : 0 ≤ C * (B₂ * B₃) * ε := by positivity
    have h₈ : 0 ≤ ‖lineTorusJet q 40 hg‖ := norm_nonneg _
    nlinarith
  · have hr : ‖q.lineSourceJet 0 r‖ ≤ ε := by
      have h₅ : q.lineSourceJet 0 r = q.lineJet 0 (q.smoothOperator P₁
          (E.lineAdd (c.perturb (D'.scale M))) 0 0 z) - q.lineSourceJet 0 h := map_sub _ _ _
      rw [h₅]
      exact hz₂
    have hpoint (y : Cell) (hy : ‖y.2‖ < 1) :
        m₀ * |lineTorusOp q (fun a p => A a p + D a p) U y - (g : Cell → ℝ) y| ≤
          δ * (1 + Λ) * smallJet (joinedLinearPoint y) q.linePhys 41 U + |c.readSource r y| := by
      have hMy := hd.factor_lower y
      have hMΛ : |(M : Cell → ℝ) y| ≤ Λ := (abs_le_jet 40 M y).trans (hd.factor_bound y)
      have h₅ := abs_lineTorusOp_sub_le (q := q) hMΛ (hd.close y hy) hd.change_close hd.change_symm U
      have h₆ := c.lineEval_readField hd.transition P₁ (D := D'.scale M) hρ
        ⟨fun i j p hp => mul_eq_zero_of_right _ (hd.change_support.1 i j p hp),
          fun i p hp => mul_eq_zero_of_right _ (hd.change_support.2.1 i p hp),
            fun p hp => mul_eq_zero_of_right _ (hd.change_support.2.2 p hp)⟩ z y
      have h₇ : c.readSource r y = c.readSource (q.smoothOperator P₁
          (E.lineAdd (c.perturb (D'.scale M))) 0 0 z) y - (M : Cell → ℝ) y * (g : Cell → ℝ) y := by
        refine (c.readSource_sub _ _ y).trans (congrArg (c.readSource _ y - ·) ?_)
        exact c.readSource_source hMg y
      rw [h₆] at h₅
      have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd.close y hy).2.2
      have hΛ : 0 ≤ Λ := (abs_nonneg _).trans hMΛ
      have h₈ : δ * (1 + Λ) * smallJet (joinedLinearPoint y) q.linePhys 2 U ≤
          δ * (1 + Λ) * smallJet (joinedLinearPoint y) q.linePhys 41 U :=
        mul_le_mul_of_nonneg_left (smallJet_mono (joinedLinearPoint y) q.linePhys (by norm_num) U)
          (by positivity)
      calc m₀ * |lineTorusOp q (fun a p => A a p + D a p) U y - (g : Cell → ℝ) y| ≤
          |(M : Cell → ℝ) y| * |lineTorusOp q (fun a p => A a p + D a p) U y - (g : Cell → ℝ) y| :=
            mul_le_mul_of_nonneg_right (hMy.trans (le_abs_self _)) (abs_nonneg _)
        _ = |((M : Cell → ℝ) y * lineTorusOp q (fun a p => A a p + D a p) U y -
              c.readSource (q.smoothOperator P₁ (E.lineAdd (c.perturb (D'.scale M))) 0 0 z) y) +
                c.readSource r y| := by
            rw [← abs_mul, h₇]
            congr 1
            ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (h₅.trans h₈) le_rfl)
    have hmem : ∀ᵐ y ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)),
        ‖y.2‖ < 1 := by
      have h₅ := Measure.quasiMeasurePreserving_snd (μ := smallTorusMeasure)
        (ν := (volume : Measure Space).restrict (Metric.ball 0 1)) |>.ae
          (ae_restrict_mem Metric.isOpen_ball.measurableSet)
      exact h₅.mono fun y hy => mem_ball_zero_iff.1 hy
    let F : Cell → ℝ≥0∞ := fun y => ENNReal.ofReal ((δ * (1 + Λ)) ^ 2) * W₁ * lineSq q 41 U y
    have hF (y : Cell) : ENNReal.ofReal ((δ * (1 + Λ) *
        smallJet (joinedLinearPoint y) q.linePhys 41 U) ^ 2) ≤ F y := by
      change _ ≤ ENNReal.ofReal ((δ * (1 + Λ)) ^ 2) * W₁ * lineSq q 41 U y
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      exact mul_le_mul_right (le_lineSq q 41 U y) _
    have hint : ∫⁻ y, F y
          ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) =
        N₂ * ENNReal.ofReal ((δ * ‖lineTorusJet q 41 hU‖) ^ 2) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW₁)]
      have h₆ := lineTorusConstant_mul_norm_sq (q := q) 41 hU
      change _ = ∫⁻ y, lineSq q 41 U y ∂_ at h₆
      rw [← h₆, mul_pow δ (1 + Λ), mul_pow δ ‖_‖, mul_comm (δ ^ 2) ((1 + Λ) ^ 2),
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
      change _ = ENNReal.ofReal ((1 + Λ) ^ 2) * (W₁ * lineTorusConstant) * _
      ring
    have hread : ∫⁻ y, ENNReal.ofReal (|c.readSource r y| ^ 2)
          ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)) ≤
        N₁ * ENNReal.ofReal (ε ^ 2) := by
      simp only [sq_abs]
      refine (h₄ r).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
      exact pow_le_pow_left₀ (norm_nonneg _) hr 2
    have hFm : Measurable F := (measurable_lineSq q 41 U).const_mul _
    have hae : ∀ᵐ y ∂smallTorusMeasure.prod ((volume : Measure Space).restrict (Metric.ball 0 1)),
        ENNReal.ofReal ((lineTorusOp q (fun a p => A a p + D a p) U y - (g : Cell → ℝ) y) ^ 2) ≤
          ENNReal.ofReal (2 * (m₀⁻¹) ^ 2) * (F y + ENNReal.ofReal (|c.readSource r y| ^ 2)) :=
      hmem.mono fun y hy => (ofReal_sq_add_le hm₀ (hpoint y hy)).trans
        (mul_le_mul_right (add_le_add (hF y) le_rfl) _)
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hFm, hint]
    exact (mul_le_mul_right ((add_le_add le_rfl hread).trans (line_add_mul_le _ _ _ _)) _).trans
      (mul_assoc _ _ _).ge

end NLW
