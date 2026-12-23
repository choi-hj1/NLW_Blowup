module

public import NLW.Radial.JoinedLinearDefsSobolev
public import NLW.Radial.SmallProductBallCoefficient
import all NLW.Radial.JoinedLinearDefsBallField
import all NLW.Radial.JoinedLinearDefsInjective
import NLW.Radial.JoinedLinearBallActual
import NLW.Radial.JoinedLinearBridgeTorus
import NLW.Radial.Asymptotic
import NLW.Radial.JoinedLinearBallVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The supremum of the derivatives of a joined field

Proposition 5.8, (5.43) (the local Sobolev bound). For a smooth joined field the derivatives of
order at most `k` of the component on the ball at all points with `κ ≥ 0.95 K`, and those of the
outer component on the unit sphere for `x ≥ x_- + 1`, `κ ≤ 1.45 K`, are bounded by the norm of the
slots of order `k + 10`. Beyond the interface each component is bounded through the other one. The
constants depend on all the parameters.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

section Constant

/-- On a compact set the derivatives along the constant fields are bounded by the derivatives along
the letters of the ball. -/
private theorem constant_boundAt {Q : Set Cell} (hQ : IsCompact Q) (k : ℕ) :
    JoinedLinearBoundAt Q (smallBallField smallCoordinates) k
      (fun y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) fun f : Ball => f := by
  have h₀ (k : ℕ) : JoinedLinearBoundAt Q (smallBallField smallCoordinates) 0
      (fun y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter k f) fun f : Ball => f :=
    ⟨1, zero_le_one, fun y _ f => by
      rw [one_mul]
      exact le_smallJet (joinedLinearPoint y) joinedLinearBallLetter k f⟩
  induction k with
  | zero => exact h₀ 0
  | succ k ih =>
    have hl (l : Letters) : JoinedLinearBoundAt Q (smallBallField smallCoordinates) k
        (fun y f => smallJet (joinedLinearPoint y) joinedLinearBallLetter (k + 1) f)
          fun f : Ball => joinedLinearBallLetter l f := by
      obtain ⟨C, hC, h⟩ := ih
      exact ⟨C, hC, fun y hy f => (h y hy _).trans (mul_le_mul_of_nonneg_left
        (smallJet_field_le _ joinedLinearBallLetter k l f) hC)⟩
    refine (h₀ _).succ fun j => ?_
    cases j with
    | inl i => exact hl (Sum.inl i)
    | inr i =>
      change JoinedLinearBoundAt Q (smallBallField smallCoordinates) k _
        fun f : Ball => ballConstantField (ballFrame i) f
      simp only [ballConstantField_eq_frame, ballEulerField_eq_frame]
      exact (hl (Sum.inr i)).sub ((JoinedLinearBoundAt.sum _ fun l _ =>
        (hl (Sum.inr l)).mul_left hQ _).mul_left hQ _)

/-- On a compact set the derivatives along the letters of the ball are bounded by the derivatives
along the constant fields. -/
private theorem letter_boundAt {Q : Set Cell} (hQ : IsCompact Q) (k : ℕ) :
    JoinedLinearBoundAt Q joinedLinearBallLetter k
      (fun y f => smallJet (joinedLinearPoint y) (smallBallField smallCoordinates) k f)
        fun f : Ball => f := by
  have h₀ (k : ℕ) : JoinedLinearBoundAt Q joinedLinearBallLetter 0
      (fun y f => smallJet (joinedLinearPoint y) (smallBallField smallCoordinates) k f)
        fun f : Ball => f :=
    ⟨1, zero_le_one, fun y _ f => by
      rw [one_mul]
      exact le_smallJet (joinedLinearPoint y) (smallBallField smallCoordinates) k f⟩
  induction k with
  | zero => exact h₀ 0
  | succ k ih =>
    have hl (l : Letters) : JoinedLinearBoundAt Q joinedLinearBallLetter k
        (fun y f => smallJet (joinedLinearPoint y) (smallBallField smallCoordinates) (k + 1) f)
          fun f : Ball => smallBallField smallCoordinates l f := by
      obtain ⟨C, hC, h⟩ := ih
      exact ⟨C, hC, fun y hy f => (h y hy _).trans (mul_le_mul_of_nonneg_left
        (smallJet_field_le _ (smallBallField smallCoordinates) k l f) hC)⟩
    refine (h₀ _).succ fun j => ?_
    cases j with
    | inl i => exact hl (Sum.inl i)
    | inr i =>
      have h (f : Ball) : joinedLinearBallLetter (Sum.inr i) f =
          smallBallField smallCoordinates (Sum.inr i) f + joinedLinearFrameCoefficient i *
            ∑ l, joinedLinearCoordinate l * smallBallField smallCoordinates (Sum.inr l) f := by
        have h₁ := ballEulerField_eq_constant f
        change ballConstantField (ballFrame i) f + joinedLinearFrameCoefficient i * ballEulerField f = _
        rw [h₁]
        rfl
      simp only [h]
      exact (hl (Sum.inr i)).add ((JoinedLinearBoundAt.sum _ fun l _ =>
        (hl (Sum.inr l)).mul_left hQ _).mul_left hQ _)

/-- The derivatives of a periodic function at a point depend on the angles only through the point of
the torus. -/
private theorem ball_jet_periodic (k : ℕ) {f : Ball} (hf : f ∈ joinedLinearBallPeriodic)
    {Θ Θ' : ℝ × ℝ} (h : joinedLinearTorusMk Θ = joinedLinearTorusMk Θ') (Y : Space) :
    smallJet (joinedLinearPoint ((Θ, Y) : Cell)) joinedLinearBallLetter k f =
      smallJet (joinedLinearPoint ((Θ', Y) : Cell)) joinedLinearBallLetter k f := by
  have h₀ {f : Ball} (hf : f ∈ joinedLinearBallPeriodic) : joinedLinearPoint ((Θ, Y) : Cell) f =
      joinedLinearPoint ((Θ', Y) : Cell) f :=
    congrArg abs (joinedLinearBallPeriodic_eq_of_mk_eq hf Θ Θ' Y h)
  induction k generalizing f with
  | zero => exact h₀ hf
  | succ k ih =>
    refine congrArg₂ (· + ·) (h₀ hf) (sum_congr rfl fun j _ => ih ?_)
    cases j with
    | inl i => exact constant_mem_smallBallPeriodic hf (joinedLinearTorusUnit i)
    | inr i =>
      refine add_mem (constant_mem_smallBallPeriodic hf _) (mul_mem (fun j y => ?_) ?_)
      · change (y.2 + 0) i / (1 + joinedHyperboloidTime (y.2 + 0)) = _
        rw [add_zero]
        rfl
      · change ballEulerField f ∈ joinedLinearBallPeriodic
        rw [ballEulerField_eq_constant]
        refine sum_mem fun l _ => mul_mem (fun j y => ?_) (constant_mem_smallBallPeriodic hf _)
        change (y.2 + 0) l = y.2 l
        rw [add_zero]

end Constant

namespace JoinedParams

variable (q : JoinedParams)

section Radii

/-- The radius `|Y|` on the ball at `κ = t K`. -/
private noncomputable def radiusAt (t : ℝ) : ℝ := Real.sinh (radialXi q.α q.L (t * q.K))

private theorem le_ballKappa_iff {t : ℝ} (ht : 0 < t) {Y : Space} :
    t * q.K ≤ q.ballKappa Y ↔ ‖Y‖ ≤ q.radiusAt t := by
  have hαL := mul_pos q.alpha_pos q.L_pos
  have h : radialKappa q.α q.L (radialXi q.α q.L (t * q.K)) = t * q.K :=
    radialKappa_radialXi q.alpha_pos q.L_pos (mul_pos ht q.K_pos)
  have h₁ : ‖Y‖ ≤ q.radiusAt t ↔ Real.arsinh ‖Y‖ ≤ radialXi q.α q.L (t * q.K) := by
    rw [← Real.arsinh_le_arsinh, radiusAt, Real.arsinh_sinh]
  conv_lhs => rw [← h]
  rw [h₁, ballKappa, radialKappa, radialKappa, div_le_div_iff_of_pos_right hαL, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

private theorem radiusAt_lt {s t : ℝ} (hs : 0 < s) (hst : s < t) : q.radiusAt t < q.radiusAt s := by
  rw [radiusAt, radiusAt, Real.sinh_lt_sinh]
  have hαL := mul_pos q.alpha_pos q.L_pos
  have h (t : ℝ) (ht : 0 < t) : radialKappa q.α q.L (radialXi q.α q.L (t * q.K)) = t * q.K :=
    radialKappa_radialXi q.alpha_pos q.L_pos (mul_pos ht q.K_pos)
  have h₁ : radialKappa q.α q.L (radialXi q.α q.L (s * q.K)) <
      radialKappa q.α q.L (radialXi q.α q.L (t * q.K)) := by
    rw [h s hs, h t (hs.trans hst)]
    exact mul_lt_mul_of_pos_right hst q.K_pos
  rw [radialKappa, radialKappa, div_lt_div_iff_of_pos_right hαL, Real.exp_lt_exp] at h₁
  linarith

private theorem ballSet_eq : q.ballSet =
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Metric.closedBall (0 : Space) (q.radiusAt 1) := by
  rw [ballSet, closedBall_eq, radiusAt, one_mul]
  rfl

end Radii

section Slots

/-- The `L²` norms of the derivatives of the outer component are bounded by the slots. -/
theorem exists_outer_seminorm_le (i₀ : Option UnitSphere) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : q.fieldSpace, smallJet (joinedWeightedSeminorm (q.outerMeasure_memLp i₀)) q.outerLetter j
      (z : Ball × Smooth).2 ≤ C * ‖q.fieldJet j i₀ z‖ := by
  obtain ⟨C, hC, h⟩ := exists_smallJet_le_words q.outerLetter j
  refine ⟨C * ∑ _w : JoinedLinearWord (Option Letters) j, 1, by positivity, fun z => (h _ _).trans ?_⟩
  rw [mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) hC
  rw [one_mul]
  exact norm_slot_le (q.fieldJet j i₀ z) (Sum.inr (w, none))

/-- The `L²` norms of the derivatives of the component on the ball are bounded by the slots. -/
theorem exists_ball_seminorm_le (i₀ : Option UnitSphere) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : q.fieldSpace, smallJet (joinedWeightedSeminorm (q.ballMeasure_memLp i₀))
      joinedLinearBallLetter j (z : Ball × Smooth).1 ≤ C * ‖q.fieldJet j i₀ z‖ := by
  obtain ⟨C, hC, h⟩ := exists_smallJet_le_words joinedLinearBallLetter j
  refine ⟨C * ∑ _w : JoinedLinearWord Letters j, 1, by positivity, fun z => (h _ _).trans ?_⟩
  rw [mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) hC
  rw [one_mul]
  exact norm_slot_le (q.fieldJet j i₀ z) (Sum.inl (w, none))

end Slots

section Collar

private theorem left_add_one_le {κ : ℝ} (hκ : 0 ≤ κ) : q.left + 1 ≤ (κ - 1) / q.ε := by
  have hε := q.eps_pos
  have h₁ := q.eps_lt_one
  have hK := q.one_le_K
  rw [left, le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
  linarith

/-- In the collar `0.93 K ≤ κ ≤ K` below the ball the derivatives of the component on the ball are
bounded through the outer component. -/
private theorem exists_collar_le (i₀ : Option UnitSphere) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : q.fieldSpace) (y : Cell), y.1 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
      93 / 100 * q.K ≤ q.ballKappa y.2 → q.ballKappa y.2 ≤ q.K →
        smallJet (joinedLinearPoint y) joinedLinearBallLetter k (z : Ball × Smooth).1 ≤
          C * ‖q.fieldJet (k + 5) i₀ z‖ := by
  have hK := q.K_pos
  let A : Set Cell := ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ
    Metric.closedBall (0 : Space) (q.radiusAt (93 / 100))) ∩ {y | q.ballKappa y.2 ≤ q.K}
  have hA : IsCompact A := ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le (q.continuous_ballKappa.comp continuous_snd) continuous_const)
  have hb {y : Cell} (hy : y ∈ A) : 93 / 100 * q.K ≤ q.ballKappa y.2 ∧ q.ballKappa y.2 ≤ q.K :=
    ⟨(q.le_ballKappa_iff (by norm_num)).2 (mem_closedBall_zero_iff.1 hy.1.2), hy.2⟩
  have hne {y : Cell} (hy : y ∈ A) : y.2 ≠ 0 :=
    q.ne_zero_of_ballKappa (by linarith [(hb hy).2])
  have hQ : IsCompact (q.ballPoint '' A) := hA.image_of_continuousOn fun y hy =>
    (q.continuousAt_ballPoint (hne hy)).continuousWithinAt
  have hov {y : Cell} (hy : y ∈ A) : (q.ballPoint y).1 ∈ q.overlap :=
    q.ballOuter_mem_overlap (by linarith [(hb hy).1]) (by linarith [(hb hy).2])
  obtain ⟨C₁, hC₁, h₁⟩ := q.exists_ballJet_le hQ (by
      rintro _ ⟨y, hy, rfl⟩
      exact q.overlap_subset_clampInterval (hov hy)) (by
      rintro _ ⟨y, hy, rfl⟩ h₀
      have h := q.norm_ballPoint (hne hy)
      rw [h₀, norm_zero] at h
      exact zero_ne_one h) k
  obtain ⟨C₂, hC₂, h₂⟩ := q.exists_outer_jet_le i₀ k
  obtain ⟨C₃, hC₃, h₃⟩ := q.exists_outer_seminorm_le i₀ (k + 5)
  refine ⟨C₁ * (C₂ * C₃), by positivity, fun z y hy hκ hκ' => ?_⟩
  have hyA : y ∈ A := ⟨⟨hy, mem_closedBall_zero_iff.2 ((q.le_ballKappa_iff (by norm_num)).1 hκ)⟩, hκ'⟩
  have hp := q.outerPoint_ballPoint (y := y) (by linarith) (by linarith)
  have h := h₁ _ ⟨y, hyA, rfl⟩ (z : Ball × Smooth).1
  rw [hp, ← joinedLinearJet_congr _ k (q.fieldSpace_eventuallyEq z (hov hyA))] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₁
  refine (h₂ _ z.2.2.1 (q.ballPoint y) ⟨q.left_add_one_le ((by positivity : (0 : ℝ) ≤
    93 / 100 * q.K).trans hκ), div_le_div_of_nonneg_right (by linarith) q.eps_pos.le⟩
      (q.norm_ballPoint (hne hyA))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₃ z) hC₂

private theorem restrict_ballSet_le (i₀ : Option UnitSphere) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    (volume : Measure Cell).restrict q.ballSet ≤ c • q.ballMeasure i₀ := by
  obtain ⟨c, hc, h⟩ := q.ball_le i₀
  rw [Measure.restrict_congr_set q.ballInterior_ae] at h
  exact ⟨c, hc, h⟩

/-- Proposition 5.8, (5.43): the derivatives of the component on the ball at all points with `κ ≥
0.95 K` are bounded by the slots of the field. -/
theorem exists_field_ball_jet_le (i₀ : Option UnitSphere) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : q.fieldSpace) (y : Cell), 19 / 20 * q.K ≤ q.ballKappa y.2 →
      smallJet (joinedLinearPoint y) joinedLinearBallLetter k (z : Ball × Smooth).1 ≤
        C * ‖q.fieldJet (k + 10) i₀ z‖ := by
  set s₁ := q.radiusAt (19 / 20) with hs₁
  set s₂ := q.radiusAt (93 / 100) with hs₂
  obtain ⟨C₀, h₀⟩ := exists_smallJetSq_le_lintegral k
    (q.radiusAt_lt (by norm_num) (by norm_num) : s₁ < s₂)
  let U : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let R : Set Cell := U ×ˢ Metric.closedBall (0 : Space) s₂
  have hR : IsCompact R := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨C₁, hC₁, h₁⟩ := constant_boundAt hR (k + 5)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lintegral_jet_sq_le (q.ballMeasure_memLp i₀) joinedLinearBallLetter
    (k + 5)
  obtain ⟨C₃, hC₃, h₃⟩ := q.exists_ball_seminorm_le i₀ (k + 10)
  obtain ⟨C₄, hC₄, h₄⟩ := q.exists_collar_le i₀ (k + 5)
  obtain ⟨c, hc, hcm⟩ := q.restrict_ballSet_le i₀
  let R₁ : Set Cell := U ×ˢ Metric.closedBall (0 : Space) s₁
  obtain ⟨C₅, hC₅, h₅⟩ := letter_boundAt ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall _ _) : IsCompact R₁) k
  set D : ℝ≥0∞ := C₀ * (ENNReal.ofReal (C₁ ^ 2) * (c * ENNReal.ofReal (C₂ * C₃ ^ 2) +
    ENNReal.ofReal (C₄ ^ 2) * volume R)) with hD
  have hD₀ : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR.measure_lt_top.ne⟩))
  refine ⟨C₅ * Real.sqrt D.toReal, by positivity, fun z y hy => ?_⟩
  set f := (z : Ball × Smooth).1 with hf
  set X := ‖q.fieldJet (k + 10) i₀ z‖ with hX
  have hX₀ : 0 ≤ X := norm_nonneg _
  have hf₀ : f ∈ joinedLinearBallPeriodic := z.2.1
  have hyR : y.2 ∈ Metric.closedBall (0 : Space) s₁ :=
    mem_closedBall_zero_iff.2 ((q.le_ballKappa_iff (by norm_num)).1 hy)
  let G : Cell → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (smallJet (joinedLinearPoint w) joinedLinearBallLetter (k + 5) f ^ 2)
  -- the two parts of the integral
  have hin : ∫⁻ w in q.ballSet, G w ≤ c * ENNReal.ofReal (C₂ * C₃ ^ 2) * ENNReal.ofReal (X ^ 2) := by
    refine (lintegral_mono' hcm le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ((h₂ f).trans (ENNReal.ofReal_le_ofReal ?_)) c
    have h := ((smallJet_mono (joinedWeightedSeminorm (q.ballMeasure_memLp i₀)) joinedLinearBallLetter
      (by omega : k + 5 ≤ k + 10) f).trans (h₃ z))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) h 2)
      hC₂).trans_eq ?_
    ring
  have hout : ∫⁻ w in R \ q.ballSet, G w ≤
      ENNReal.ofReal (C₄ ^ 2) * volume R * ENNReal.ofReal (X ^ 2) := by
    have h : ∀ w ∈ R \ q.ballSet, G w ≤ ENNReal.ofReal (C₄ ^ 2 * X ^ 2) := fun w hw => by
      rw [← mul_pow]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) (h₄ z w hw.1.1
        ((q.le_ballKappa_iff (by norm_num)).2 (mem_closedBall_zero_iff.1 hw.1.2)) ?_) 2)
      by_contra hκ
      refine hw.2 ?_
      rw [ballSet_eq]
      refine ⟨hw.1.1, mem_closedBall_zero_iff.2 ((q.le_ballKappa_iff one_pos).1 ?_)⟩
      rw [one_mul]
      exact (not_le.1 hκ).le
    have hm : MeasurableSet (R \ q.ballSet) :=
      hR.measurableSet.diff q.isCompact_ballSet.measurableSet
    refine (setLIntegral_mono' hm h).trans ?_
    rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg _), mul_right_comm]
    exact mul_le_mul_left (mul_le_mul_right (measure_mono Set.sdiff_subset) _) _
  have hint : ∫⁻ x in Metric.closedBall (0 : Space) s₂, ∫⁻ θ, smallJetSq smallCoordinates (k + 5) f
      (θ, x) ∂smallTorusMeasure ≤ ENNReal.ofReal (C₁ ^ 2) * (c * ENNReal.ofReal (C₂ * C₃ ^ 2) +
        ENNReal.ofReal (C₄ ^ 2) * volume R) * ENNReal.ofReal (X ^ 2) := by
    rw [← lintegral_smallChartMeasure s₂ (measurable_smallJetSq smallCoordinates (k + 5) f)]
    have hm : smallChartMeasure s₂ = (volume : Measure Cell).restrict R := by
      rw [smallChartMeasure, smallTorusMeasure, Measure.prod_restrict]
      exact Measure.prod_restrict _ _
    rw [hm]
    have h : ∀ w ∈ R, smallJetSq smallCoordinates (k + 5) f w ≤ ENNReal.ofReal (C₁ ^ 2) * G w :=
      fun w hw => by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) (h₁ w hw f) 2)
    refine (setLIntegral_mono' hR.measurableSet h).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hsub : R ⊆ q.ballSet ∪ R \ q.ballSet := fun w hw => by
      by_cases h : w ∈ q.ballSet
      exacts [Or.inl h, Or.inr ⟨hw, h⟩]
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [add_mul]
    exact add_le_add hin hout
  -- the value at the point
  let Θ := joinedLinearTorusRep (joinedLinearTorusMk y.1)
  have hper : smallJet (joinedLinearPoint y) joinedLinearBallLetter k f =
      smallJet (joinedLinearPoint ((Θ, y.2) : Cell)) joinedLinearBallLetter k f :=
    ball_jet_periodic k hf₀ (joinedLinearTorusMk_rep _).symm y.2
  have hval := (h₀ f hf₀ Θ y.2 (mem_closedBall_zero_iff.1 hyR)).trans (mul_le_mul_right hint _)
  rw [← mul_assoc, ← hD] at hval
  have hreal : smallJet (joinedLinearPoint ((Θ, y.2) : Cell)) (smallBallField smallCoordinates) k f ≤
      Real.sqrt D.toReal * X := by
    have h : ENNReal.ofReal (smallJet (joinedLinearPoint ((Θ, y.2) : Cell))
        (smallBallField smallCoordinates) k f ^ 2) ≤ ENNReal.ofReal (D.toReal * X ^ 2) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD₀]
      exact hval
    have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
    refine abs_le_of_sq_le_sq' (h'.trans_eq ?_) (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hper, mul_assoc]
  exact (h₅ (Θ, y.2) ⟨joinedLinearTorusRep_mem _, hyR⟩ f).trans (mul_le_mul_of_nonneg_left hreal hC₅)

private theorem outer_jet_periodic (k : ℕ) {F : Smooth} (hF : F ∈ smallPeriodic) {Θ Θ' : ℝ × ℝ}
    (h : joinedLinearTorusMk Θ = joinedLinearTorusMk Θ') (x : ℝ) (y : Space) :
    smallJet (joinedLinearPoint ((x, Θ, y) : Outer)) q.outerLetter k F =
      smallJet (joinedLinearPoint ((x, Θ', y) : Outer)) q.outerLetter k F := by
  have h₀ {F : Smooth} (hF : F ∈ smallPeriodic) : joinedLinearPoint ((x, Θ, y) : Outer) F =
      joinedLinearPoint ((x, Θ', y) : Outer) F :=
    congrArg abs (smallPeriodic_eq_of_mk_eq hF x y h)
  induction k generalizing F with
  | zero => exact h₀ hF
  | succ k ih =>
    refine congrArg₂ (· + ·) (h₀ hF) (sum_congr rfl fun j _ => ih ?_)
    cases j with
    | none => exact radial_mem_smallPeriodic hF
    | some j => exact letter_mem_smallPeriodic q.S j hF

/-- Proposition 5.8, (5.43): the derivatives of the outer component on the unit sphere for `x ≥ x_-
+ 1` and `κ ≤ 1.45 K` are bounded by the slots of the field. -/
theorem exists_field_outer_jet_le (i₀ : Option UnitSphere) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : q.fieldSpace) (w : Outer), q.left + 1 ≤ w.1 → 1 + q.ε * w.1 ≤ 29 / 20 * q.K →
      ‖w.2.2‖ = 1 → smallJet (joinedLinearPoint w) q.outerLetter k (z : Ball × Smooth).2 ≤
        C * ‖q.fieldJet (k + 10) i₀ z‖ := by
  have hK := q.K_pos
  have hε := q.eps_pos
  obtain ⟨C₁, hC₁, h₁⟩ := q.exists_outer_jet_le i₀ k
  obtain ⟨C₂, hC₂, h₂⟩ := q.exists_outer_seminorm_le i₀ (k + 10)
  obtain ⟨C₃, hC₃, h₃⟩ := q.exists_field_ball_jet_le i₀ k
  let Q : Set Outer := Set.Icc q.right ((29 / 20 * q.K - 1) / q.ε) ×ˢ smallCellSet
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_smallCellSet
  have hQκ {w : Outer} (hw : w ∈ Q) : q.K ≤ 1 + q.ε * w.1 ∧ 1 + q.ε * w.1 ≤ 29 / 20 * q.K := by
    have h₁ := (div_le_iff₀ hε).1 hw.1.1
    have h₂ := (le_div_iff₀ hε).1 hw.1.2
    constructor <;> linarith
  have hov {w : Outer} (hw : w ∈ Q) : w.1 ∈ q.overlap :=
    q.mem_overlap.2 ⟨by linarith [(hQκ hw).1], by linarith [(hQκ hw).2]⟩
  obtain ⟨C₄, hC₄, h₄⟩ := q.boundAt_transition hQ
    (fun w hw => q.overlap_subset_clampInterval (hov hw)) k
  refine ⟨C₁ * C₂ + C₄ * C₃, by positivity, fun z w hw hκ hy => ?_⟩
  have hX := norm_nonneg (q.fieldJet (k + 10) i₀ z)
  by_cases hx : w.1 ≤ q.right
  · refine (h₁ _ z.2.2.1 w ⟨hw, hx⟩ hy).trans ?_
    have h := (smallJet_mono (joinedWeightedSeminorm (q.outerMeasure_memLp i₀)) q.outerLetter
      (by omega : k + 5 ≤ k + 10) (z : Ball × Smooth).2).trans (h₂ z)
    rw [add_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h hC₁).trans (le_add_of_nonneg_right (by positivity))
  · let Θ := joinedLinearTorusRep (joinedLinearTorusMk w.2.1)
    have hwQ : ((w.1, Θ, w.2.2) : Outer) ∈ Q := ⟨⟨(not_le.1 hx).le, by
      rw [le_div_iff₀ hε]
      linarith⟩, joinedLinearTorusRep_mem _, mem_sphere_zero_iff_norm.2 hy⟩
    have hper := q.outer_jet_periodic k z.2.2.1 (joinedLinearTorusMk_rep (joinedLinearTorusMk
      w.2.1)).symm w.1 w.2.2
    change smallJet (joinedLinearPoint w) q.outerLetter k (z : Ball × Smooth).2 = _ at hper
    rw [hper, joinedLinearJet_congr _ k (q.fieldSpace_eventuallyEq z (hov hwQ))]
    refine (h₄ _ hwQ _).trans ?_
    have hb := h₃ z (q.outerPoint (w.1, Θ, w.2.2)) (by
      change _ ≤ q.ballKappa (q.radius w.1 • w.2.2)
      rw [q.ballKappa_radius_smul w.1 hy, kappa_eq_of_mem (q.overlap_subset_clampInterval (hov hwQ))]
      linarith [(hQκ hwQ).1])
    rw [add_mul, mul_assoc C₄]
    exact (mul_le_mul_of_nonneg_left hb hC₄).trans (le_add_of_nonneg_left (by positivity))

end Collar

end JoinedParams

end NLW
