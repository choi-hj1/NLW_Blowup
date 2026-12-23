module

public import NLW.Radial.SmallProductBallCut
public import NLW.Radial.SmallProductBallFrame
public import NLW.Radial.SmallProductBallEnergy
public import NLW.Radial.JoinedLinearDefsWave
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator inside the ball in the hyperbolic charts

Proposition 5.8, (5.43). The part of the small operator on `κ > 1.1 K` is the operator on the ball
multiplied by the cutoff of the radial partition. In each hyperbolic chart it is an operator of
second order in the frame of the chart, and its coefficients satisfy the product estimate with the
bound `C ε⁻² η`. Two classes of coefficients are treated: bounds by `η` in the uniformly local norm
of order `m`, and bounds by `η` of the derivatives of order at most `m` in given torus directions
and in the space variables.
-/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

/-- The derivatives of order at most `m` in the torus directions `t` and in the space variables
of the hyperbolic charts are at most `η` over the unit ball of each chart. -/
@[expose] def SmallBallSupBound {T : Type*} [Fintype T] (t : T → ℝ × ℝ) (m : ℕ) (η : ℝ)
    (e : Ball) : Prop :=
  ∀ (c : Space) (z : Cell), ‖z.2‖ ≤ 1 →
    smallJet (smallPoint z) (smallBallField t) m (smallChart c e) ≤ η

/-- The coefficients on the ball, indexed by the identity and the fields. -/
@[expose] noncomputable def smallBallCoefficients (E : JoinedSmallOperator) : Frame → Frame → Ball
  | none, none => E.ball₀
  | none, some k => E.ball₁ k
  | some _, none => 0
  | some k, some n => E.ball₂ k n

theorem smallBallCoefficients_forall {E : JoinedSmallOperator} {p : Ball → Prop}
    (h : E.BallForall p) (h₀ : p 0) (k n : Frame) : p (smallBallCoefficients E k n) := by
  rcases k with - | k <;> rcases n with - | n
  · exact h.2.2
  · exact h.2.1 n
  · exact h₀
  · exact h.1 k n

section Periodic

/-- The fields of the ball preserve the periodicity in the torus variables. -/
theorem smallFieldFrame_mem_smallBallPeriodic (ε : ℝ) (Ω : ℝ × ℝ) (k : Frame) {g : Ball}
    (hg : g ∈ smallBallPeriodic) : smallFieldFrame ε Ω k g ∈ smallBallPeriodic := by
  rcases k with - | - | i
  · exact hg
  · exact constant_mem_smallBallPeriodic hg _
  · have h₁ : ballEulerField g ∈ smallBallPeriodic := fun k z => by
      have h : (fun y => (g : Cell → ℝ) (y + (smallCoordinates k, 0))) = (g : Cell → ℝ) :=
        funext (hg k)
      change fderiv ℝ (g : Cell → ℝ) (z + (smallCoordinates k, 0)) (0 + (0, z.2 + 0)) =
        fderiv ℝ (g : Cell → ℝ) z (0 + (0, z.2))
      rw [← fderiv_comp_add_right, h, add_zero]
    have h₂ : joinedLinearFrameCoefficient i ∈ smallBallPeriodic := fun k z => by
      change (z.2 + 0) i / (1 + joinedHyperboloidTime (z.2 + 0)) =
        z.2 i / (1 + joinedHyperboloidTime z.2)
      rw [add_zero]
    exact smallBallPeriodic.add_mem (constant_mem_smallBallPeriodic hg _)
      (smallBallPeriodic.mul_mem h₂ h₁)

end Periodic

namespace JoinedParams

variable (q : JoinedParams)

/-- The part of the small operator on `κ > 1.1 K`, before the averages. -/
@[expose] noncomputable def smallBallCut (E : JoinedSmallOperator) : Ball →ₗ[ℝ] Ball :=
  LinearMap.mulLeft ℝ q.ballOuterCutoff ∘ₗ q.smallBall E

theorem averagedBall_eq (E : JoinedSmallOperator) (τ : ℝ) (g : Ball) : q.averagedBall E τ g =
    joinedLinearBallAverage τ (q.smallBallCut E (joinedLinearBallAverage τ g)) := rfl

private theorem ballField_eq (k : Option (Fin 3)) (g : Ball) :
    q.ballField k g = smallFieldFrame q.ε q.Ω (some k) g := by
  cases k <;> rfl

theorem smallBall_eq_sum (E : JoinedSmallOperator) (g : Ball) : q.smallBall E g =
    ∑ k, ∑ n, smallBallCoefficients E k n *
      smallFieldFrame q.ε q.Ω k (smallFieldFrame q.ε q.Ω n g) := by
  have h : q.smallBall E g = ∑ k, ∑ n, E.ball₂ k n * q.ballField k (q.ballField n g) +
      ∑ k, E.ball₁ k * q.ballField k g + E.ball₀ * g := by
    simp only [smallBall, LinearMap.add_apply, LinearMap.sum_apply]
    rfl
  have h₁ : ∑ n, smallBallCoefficients E none n * smallFieldFrame q.ε q.Ω none
      (smallFieldFrame q.ε q.Ω n g) = E.ball₀ * g + ∑ k, E.ball₁ k * q.ballField k g := by
    rw [Fintype.sum_option]
    exact congrArg (E.ball₀ * g + ·) (sum_congr rfl fun k _ =>
      congrArg (E.ball₁ k * ·) (q.ballField_eq k g).symm)
  have h₂ (k : Option (Fin 3)) : ∑ n, smallBallCoefficients E (some k) n *
      smallFieldFrame q.ε q.Ω (some k) (smallFieldFrame q.ε q.Ω n g) =
        ∑ n, E.ball₂ k n * q.ballField k (q.ballField n g) := by
    rw [Fintype.sum_option, show smallBallCoefficients E (some k) none = 0 from rfl, zero_mul,
      zero_add]
    exact sum_congr rfl fun n _ => by rw [ballField_eq, ballField_eq]; rfl
  rw [h]
  refine Eq.symm ((Fintype.sum_option _).trans ?_)
  rw [h₁, sum_congr rfl fun k _ => h₂ k]
  abel

theorem ballOuterCutoff_mem_smallBallPeriodic : q.ballOuterCutoff ∈ smallBallPeriodic :=
  fun i z => by
    change 1 - joinedShellErrorCutoff q.K (q.ballKappa (z.2 + 0)) =
      1 - joinedShellErrorCutoff q.K (q.ballKappa z.2)
    rw [add_zero]

/-- The coefficients of the cut operator. -/
private noncomputable def cutCoefficients (E : JoinedSmallOperator) (k n : Frame) : Ball :=
  q.ballOuterCutoff * smallBallCoefficients E k n

private theorem smallBallCut_eq_sum (E : JoinedSmallOperator) (g : Ball) : q.smallBallCut E g =
    ∑ k, ∑ n, q.cutCoefficients E k n *
      smallFieldFrame q.ε q.Ω k (smallFieldFrame q.ε q.Ω n g) := by
  change q.ballOuterCutoff * q.smallBall E g = _
  rw [smallBall_eq_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun n _ => (mul_assoc _ _ _).symm

private theorem representation (E : JoinedSmallOperator) (c : Space) (s : ℝ) :
    SmallChartRepresentation q.Ω (q.smallBallCut E) c s
      (smallFrameCoefficients q.ε q.Ω c (q.cutCoefficients E)) := fun g _ z _ => by
  rw [smallBallCut_eq_sum, smallChart_fieldOperator]

private theorem periodic {E : JoinedSmallOperator} (hE : E.BallForall (· ∈ smallBallPeriodic))
    {g : Ball} (hg : g ∈ smallBallPeriodic) : q.smallBallCut E g ∈ smallBallPeriodic := by
  rw [smallBallCut_eq_sum]
  exact smallBallPeriodic.sum_mem fun k _ => smallBallPeriodic.sum_mem fun n _ =>
    smallBallPeriodic.mul_mem (smallBallPeriodic.mul_mem q.ballOuterCutoff_mem_smallBallPeriodic
      (smallBallCoefficients_forall hE smallBallPeriodic.zero_mem k n))
      (smallFieldFrame_mem_smallBallPeriodic _ _ k (smallFieldFrame_mem_smallBallPeriodic _ _ n hg))

/-- The cut operator is supported in the ball `κ ≥ 1.1 K`. -/
theorem smallBallCut_support (E : JoinedSmallOperator) (g : Ball) (z : Cell)
    (hz : radialXi q.α q.L (11 / 10 * q.K) < hyperbolicChartDist z.2 0) :
    (q.smallBallCut E g : Cell → ℝ) z = 0 := by
  have hK := q.K_pos
  have hp : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  rw [hyperbolicChartDist_zero] at hz
  have h : q.ballKappa z.2 ≤ 11 * q.K / 10 := by
    have h₁ : radialKappa q.α q.L (radialXi q.α q.L (11 / 10 * q.K)) = 11 / 10 * q.K :=
      radialKappa_radialXi q.alpha_pos q.L_pos (by positivity)
    refine le_trans ?_ (h₁.le.trans (by linarith))
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hp.le
  change (1 - joinedShellErrorCutoff q.K (q.ballKappa z.2)) * (q.smallBall E g : Cell → ℝ) z = 0
  rw [joinedShellErrorCutoff_eq_one hK h, sub_self, zero_mul]

variable (T : Type*) [Fintype T]

/-- The coefficients in a chart, pointwise in terms of the given coefficients. -/
private theorem exists_coefficients_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    (E : JoinedSmallOperator) (t : T → ℝ × ℝ) (c : Space) (z : Cell), ‖z.2‖ ≤ 1 → ∀ j p,
      smallJet (smallPoint z) (smallBallField t) m
        (smallFrameCoefficients q.ε q.Ω c (q.cutCoefficients E) j p) ≤
      C * q.ε⁻¹ ^ 2 * ∑ k, ∑ n, smallJet (smallPoint z) (smallBallField t) m
        (smallChart c (smallBallCoefficients E k n)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallFrameCoefficients_le T m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallBallCutoff_jet_le T m
  set B : ℝ := (1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ m
  refine ⟨C₁ * (B * C₂), by positivity, fun q E t c z hz j p => ?_⟩
  have hε := q.eps_pos
  refine (h₁ t q.Ω hε q.eps_lt_one.le c _ z hz j p).trans ?_
  have h₃ (k n : Frame) : smallJet (smallPoint z) (smallBallField t) m
      (smallChart c (q.cutCoefficients E k n)) ≤ B * C₂ * smallJet (smallPoint z) (smallBallField t) m
        (smallChart c (smallBallCoefficients E k n)) := by
    rw [cutCoefficients, smallChart_mul]
    exact (smallJet_mul_le_of_bound (smallPoint_mul_le z) (h₂ q t c z hz) _).trans_eq
      (mul_assoc _ _ _).symm
  calc
    _ ≤ C₁ * q.ε⁻¹ ^ 2 * ∑ k, ∑ n, B * C₂ * smallJet (smallPoint z) (smallBallField t) m
        (smallChart c (smallBallCoefficients E k n)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun n _ => h₃ k n) (by positivity)
    _ = _ := by
      simp only [← mul_sum]
      ring

private theorem sinh_two_le : Real.sinh (2 * (1 / 100)) ≤ 1 := by
  have h₁ := Real.add_one_le_exp (-(2 * (1 / 100) : ℝ))
  have h₂ : Real.exp (2 * (1 / 100)) * Real.exp (-(2 * (1 / 100))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₃ := Real.exp_pos (2 * (1 / 100) : ℝ)
  have h₄ := Real.exp_pos (-(2 * (1 / 100) : ℝ))
  rw [Real.sinh_eq]
  nlinarith

private theorem sinh_lt : Real.sinh (1 / 100) < Real.sinh (2 * (1 / 100)) :=
  Real.sinh_lt_sinh.2 (by norm_num)

/-- Proposition 5.8, (5.43), for coefficients with bounds in supremum: if the derivatives of order
at most `m` of the coefficients on the ball in the torus directions `t` and in the space variables
of the charts are at most `η`, then the cut operator satisfies the product estimates of the charts
with the bound `C ε⁻² η`. Nothing is assumed on other torus derivatives. The constant depends only
on `m` and on the number of directions. -/
theorem exists_smallBallOperator_of_sup (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    {E : JoinedSmallOperator} {t : T → ℝ × ℝ} {η : ℝ}, 0 ≤ η →
      E.BallForall (· ∈ smallBallPeriodic) → E.BallForall (SmallBallSupBound t m η) →
        SmallBallOperator t q.Ω m (1 / 100) (radialXi q.α q.L (11 / 10 * q.K))
          (C * q.ε⁻¹ ^ 2 * η) (q.smallBallCut E) := by
  obtain ⟨C, hC, h⟩ := exists_coefficients_le T m
  refine ⟨C * 25, by positivity, fun q {E t η} hη hper hE => ⟨fun g hg => q.periodic hper hg,
    fun g z hz => q.smallBallCut_support E g z hz, fun c _ => ⟨_, q.representation E c _, ?_⟩⟩⟩
  have hε := q.eps_pos
  have h₀ : SmallBallSupBound t m η 0 := fun c z _ => by
    rw [map_zero, smallJet_zero]
    exact hη
  refine smallChartProduct_of_sup sinh_lt.le (by positivity) fun j p z hz => ?_
  have hz' : ‖z.2‖ ≤ 1 := hz.trans (sinh_lt.le.trans sinh_two_le)
  calc
    _ ≤ C * q.ε⁻¹ ^ 2 * ∑ _k : Frame, ∑ _n : Frame, η := (h q E t c z hz' j p).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun n _ =>
        smallBallCoefficients_forall hE h₀ k n c z hz') (by positivity))
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- Proposition 5.8, (5.43), for coefficients with bounds in uniformly local norms: if the
coefficients on the ball are periodic and bounded by `η` in the uniformly local norm of order `m ≥
10`, the cut operator satisfies the product estimates of the charts with the bound `C ε⁻² η`. The
constant depends only on `m`. -/
theorem exists_smallBallOperator_of_local {m : ℕ} (hm : 10 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : JoinedParams) {E : JoinedSmallOperator} {η : ℝ}, 0 ≤ η →
      E.BallForall (· ∈ smallBallPeriodic) → E.BallForall (JoinedLinearBallLocalBound m η) →
        SmallBallOperator smallCoordinates q.Ω m (1 / 100) (radialXi q.α q.L (11 / 10 * q.K))
          (C * q.ε⁻¹ ^ 2 * η) (q.smallBallCut E) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallChartProduct_of_local hm sinh_lt
  obtain ⟨C, hC, h⟩ := exists_coefficients_le (Fin 2) m
  refine ⟨C₁ * (C * 25), by positivity, fun q {E η} hη hper hE => ⟨fun g hg => q.periodic hper hg,
    fun g z hz => q.smallBallCut_support E g z hz, fun c _ => ⟨_, q.representation E c _, ?_⟩⟩⟩
  have hε := q.eps_pos
  set ν : ℝ := C * q.ε⁻¹ ^ 2 with hν
  have hν₀ : 0 ≤ ν := by positivity
  have h₀ : JoinedLinearBallLocalBound m η 0 := fun c => by
    simp only [smallJetSq, map_zero, smallJet_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero,
      lintegral_zero]
    exact zero_le
  have he : C₁ * (C * 25) * q.ε⁻¹ ^ 2 * η = C₁ * (ν * 25 * η) := by
    rw [hν]
    ring
  rw [he]
  refine h₁ q.Ω (by positivity) (fun j p => smallFrameCoefficients_mem_smallBallPeriodic _ _ _
    (fun k n => smallChart_mem_smallBallPeriodic c (smallBallPeriodic.mul_mem
      q.ballOuterCutoff_mem_smallBallPeriodic
        (smallBallCoefficients_forall hper smallBallPeriodic.zero_mem k n))) j p) fun j p => ?_
  let J (r : Frame × Frame) (z : Cell) : ℝ := smallJet (smallPoint z)
    (smallBallField smallCoordinates) m (smallChart c (smallBallCoefficients E r.1 r.2))
  have hsq (z : Cell) (hz : ‖z.2‖ ≤ 1) : smallJetSq smallCoordinates m
      (smallFrameCoefficients q.ε q.Ω c (q.cutCoefficients E) j p) z ≤
        ENNReal.ofReal (ν ^ 2 * 25) * ∑ r : Frame × Frame, smallJetSq smallCoordinates m
          (smallChart c (smallBallCoefficients E r.1 r.2)) z := by
    have h₂ : smallJet (smallPoint z) (smallBallField smallCoordinates) m
        (smallFrameCoefficients q.ε q.Ω c (q.cutCoefficients E) j p) ≤ ν * ∑ r, J r z :=
      (h q E smallCoordinates c z hz j p).trans_eq (by rw [Fintype.sum_prod_type])
    have h₃ : (∑ r, J r z) ^ 2 ≤ 25 * ∑ r, J r z ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Frame × Frame => (1 : ℝ)) fun r => J r z
      simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod, Fintype.card_option,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      norm_num at h
      exact h
    unfold smallJetSq
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => sq_nonneg _, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (smallJet_nonneg _ _ _ _) h₂ 2).trans ?_)
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (sq_nonneg ν)
  calc
    _ ≤ ∫⁻ z, smallJetSq smallCoordinates m
        (smallFrameCoefficients q.ε q.Ω c (q.cutCoefficients E) j p) z ∂smallChartMeasure 1 :=
      lintegral_mono' (smallChartMeasure_mono sinh_two_le) le_rfl
    _ ≤ ∫⁻ z, ENNReal.ofReal (ν ^ 2 * 25) * ∑ r : Frame × Frame, smallJetSq smallCoordinates m
        (smallChart c (smallBallCoefficients E r.1 r.2)) z ∂smallChartMeasure 1 :=
      lintegral_mono_ae ((ae_smallChartMeasure 1).mono hsq)
    _ = ENNReal.ofReal (ν ^ 2 * 25) * ∑ r : Frame × Frame, ∫⁻ z, smallJetSq smallCoordinates m
        (smallChart c (smallBallCoefficients E r.1 r.2)) z ∂smallChartMeasure 1 := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum _ fun r _ => measurable_smallJetSq _ _ _]
    _ ≤ ENNReal.ofReal (ν ^ 2 * 25) * ∑ _r : Frame × Frame, ENNReal.ofReal (η ^ 2) :=
      mul_le_mul_right (sum_le_sum fun r _ => smallBallCoefficients_forall hE h₀ r.1 r.2 c) _
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => sq_nonneg _, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

end JoinedParams

end NLW
