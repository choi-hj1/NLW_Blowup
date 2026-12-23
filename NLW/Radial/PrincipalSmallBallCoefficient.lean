module

public import NLW.Radial.PrincipalSmallBallNorm
public import NLW.Radial.SmallProductBallActual

import NLW.Radial.JoinedLinearDefsBound
import NLW.Radial.SmallProductBallCut
import NLW.Radial.SmallProductBallSobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the small operator on the ball

Proposition 5.7, step 4 of the proof, in the ball. The coefficients of the small operator,
multiplied by the cutoff of the radial partition, are supported in the ball `κ ≥ 1.1 K`. If they are
bounded by `η` in the uniformly local norm of order `m ≥ 6`, then they and their first derivatives
`∂_τ`, `E_i` are at most `C (1 + ε⁻¹ (|Ω₁| + |Ω₂|)) η` at every point, with a numerical constant
`C`. -/

public section

open Finset MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))
local notation "Fields" => Option (Fin 3)

/-- The first derivatives at the center of a chart in terms of the uniformly local norm. -/
private theorem exists_center_jet_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ}, 6 ≤ m → ∀ {η : ℝ}, 0 ≤ η →
    ∀ {e : Ball}, e ∈ smallBallPeriodic → JoinedLinearBallLocalBound m η e → ∀ y : Cell,
      smallJet (smallPoint (y.1, 0)) (smallBallField smallCoordinates) 1 (smallChart y.2 e) ≤ C * η := by
  obtain ⟨C, hC⟩ := exists_smallJetSq_le_lintegral 1 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨√C, Real.sqrt_nonneg _, fun {m} hm {η} hη {e} he h y => ?_⟩
  have h₁ := hC (smallChart y.2 e) (smallChart_mem_smallBallPeriodic y.2 he) y.1 0 norm_zero.le
  have h₂ := h y.2
  rw [lintegral_smallChartMeasure 1 (measurable_smallJetSq _ _ _)] at h₂
  have h₃ : smallJetSq smallCoordinates 1 (smallChart y.2 e) (y.1, 0) ≤
      ENNReal.ofReal ((√C * η) ^ 2) := by
    refine h₁.trans ((mul_le_mul_right ((lintegral_mono fun x => lintegral_mono fun q =>
      smallJetSq_mono _ hm _ _).trans h₂) _).trans_eq ?_)
    have h₅ : (0 : ℝ) ≤ C := C.2
    rw [mul_pow, Real.sq_sqrt h₅, ENNReal.ofReal_mul h₅, ENNReal.ofReal_coe_nnreal]
  have h₄ := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h₃
  exact (sq_le_sq₀ (smallJet_nonneg _ _ _ _) (by positivity)).1 h₄

namespace JoinedParams

variable (q : JoinedParams)

/-- The coefficients of the small operator on the ball with the cutoff of the radial partition. -/
@[expose] noncomputable def smallBallCutCoefficients (E : JoinedSmallOperator) (k n : Frame) : Ball :=
  q.ballOuterCutoff * smallBallCoefficients E k n

theorem smallBallCut_eq_operator (E : JoinedSmallOperator) (g : Ball) :
    q.smallBallCut E g = q.smallBallOperator (q.smallBallCutCoefficients E) g := by
  have h (k : Frame) (g : Ball) : smallFieldFrame q.ε q.Ω k g = q.ballComponent k g := by
    rcases k with - | - | i <;> rfl
  change q.ballOuterCutoff * q.smallBall E g = _
  rw [smallBall_eq_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [h, h]
  exact (mul_assoc _ _ _).symm

/-- The cutoff vanishes beyond the radius of `κ = 1.1 K`. -/
private theorem cutoff_support :
    SmallBallSupport (radialXi q.α q.L (11 / 10 * q.K)) (q.ballOuterCutoff : Cell → ℝ) := fun z hz => by
  have hK := q.K_pos
  have hp : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  rw [hyperbolicChartDist_zero] at hz
  refine q.ballOuterCutoff_eq_zero ?_
  have h₁ : radialKappa q.α q.L (radialXi q.α q.L (11 / 10 * q.K)) = 11 / 10 * q.K :=
    radialKappa_radialXi q.alpha_pos q.L_pos (by positivity)
  refine le_trans ?_ h₁.le
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hp.le

private theorem abs_field_le (k : Fields) (g : Ball) (y : Cell) {Λ : ℝ}
    (h : smallJet (smallPoint (y.1, 0)) (smallBallField smallCoordinates) 1 (smallChart y.2 g) ≤ Λ) :
    |(g : Cell → ℝ) y| ≤ Λ ∧ |(q.ballField k g : Cell → ℝ) y| ≤ q.smallTimeFactor * Λ := by
  set p := smallPoint (y.1, 0)
  have hsum : p (smallChart y.2 g) + ∑ i, p (smallBallField smallCoordinates i (smallChart y.2 g)) ≤ Λ := h
  have h₀ : 0 ≤ p (smallChart y.2 g) := apply_nonneg _ _
  have hs : 0 ≤ ∑ i, p (smallBallField smallCoordinates i (smallChart y.2 g)) :=
    sum_nonneg fun _ _ => apply_nonneg _ _
  have hi (i : Fin 2 ⊕ Fin 3) : p (smallBallField smallCoordinates i (smallChart y.2 g)) ≤ Λ :=
    (single_le_sum (f := fun i => p (smallBallField smallCoordinates i (smallChart y.2 g)))
      (fun _ _ => apply_nonneg _ _) (mem_univ i)).trans (by linarith)
  have hv : |(g : Cell → ℝ) y| = p (smallChart y.2 g) := abs_smallFieldFrame_center 0 none g y
  have hΛ : 0 ≤ Λ := by linarith
  have hL := q.one_le_smallTimeFactor
  refine ⟨by rw [hv]; linarith, ?_⟩
  cases k with
  | some l =>
    have h₁ : |(joinedLinearFrame l g : Cell → ℝ) y| = _ :=
      abs_smallFieldFrame_center 0 (some (some l)) g y
    exact (h₁.trans_le (hi (Sum.inr l))).trans (le_mul_of_one_le_left hΛ hL)
  | none =>
    have h₁ (j : Fin 2) : |(smallTorusField (smallCoordinates j) g : Cell → ℝ) y| ≤ Λ := by
      have h₂ := abs_smallFieldFrame_center (smallCoordinates j) (some none) g y
      have h₃ : (smallFieldFrame 1 (smallCoordinates j) (some none) g : Cell → ℝ) y =
          (smallTorusField (smallCoordinates j) g : Cell → ℝ) y := by
        change (smallTorusField ((1 : ℝ)⁻¹ • smallCoordinates j) g : Cell → ℝ) y = _
        rw [inv_one, one_smul]
      rw [h₃] at h₂
      exact h₂.trans_le (hi (Sum.inl j))
    rw [ballField_none]
    change |q.ε⁻¹ * q.Ω.1 * _ + q.ε⁻¹ * q.Ω.2 * _| ≤ _
    have hε := inv_pos.2 q.eps_pos
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (q.ε⁻¹ * q.Ω.2), abs_mul, abs_mul, abs_of_pos hε]
    calc
      _ ≤ q.ε⁻¹ * |q.Ω.1| * Λ + q.ε⁻¹ * |q.Ω.2| * Λ := by
        gcongr
        · exact h₁ 0
        · exact h₁ 1
      _ ≤ q.smallTimeFactor * Λ := by
        rw [smallTimeFactor]
        linarith

/-- Proposition 5.7, step 4 of the proof, in the ball. For a small operator with the bound `η` in
the uniformly local norms of order `m ≥ 6`, the coefficients with the cutoff of the radial partition
are periodic, supported in the ball of the radius of `κ = 1.1 K`, have a symmetric principal part,
and are bounded with their first derivatives `∂_τ`, `E_i` by `C (1 + ε⁻¹ (|Ω₁| + |Ω₂|)) η`. The
constant is numerical. -/
theorem exists_smallBallCoefficientBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams) {m : ℕ}, 6 ≤ m →
    ∀ {η : ℝ}, 0 ≤ η → ∀ {E : JoinedSmallOperator}, E.Small q m η →
      q.SmallBallCoefficientBound (radialXi q.α q.L (11 / 10 * q.K)) (C * q.smallTimeFactor * η)
        (q.smallBallCutCoefficients E) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_center_jet_le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallBallCutoff_jet_le (Fin 2) 1
  set N : ℝ := (1 + 2 * Fintype.card (Fin 2 ⊕ Fin 3)) ^ 1 with hN
  have hN₀ : 0 ≤ N := by positivity
  refine ⟨N * C₂ * C₁, by positivity, fun q {m} hm {η} hη {E} hE => ?_⟩
  have hL := q.one_le_smallTimeFactor
  have hper : E.BallForall (· ∈ smallBallPeriodic) := hE.ball_periodic
  have hp (k n : Frame) : smallBallCoefficients E k n ∈ smallBallPeriodic :=
    smallBallCoefficients_forall hper smallBallPeriodic.zero_mem k n
  have hzero : JoinedLinearBallLocalBound m η 0 := fun c => by
    simp only [smallJetSq, map_zero, smallJet_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero,
      lintegral_zero]
    exact zero_le
  have hb (k n : Frame) : JoinedLinearBallLocalBound m η (smallBallCoefficients E k n) :=
    smallBallCoefficients_forall hE.ball_bound hzero k n
  have hΛ : 0 ≤ N * C₂ * C₁ * η := by positivity
  have hjet (k n : Frame) (y : Cell) : smallJet (smallPoint (y.1, 0))
      (smallBallField smallCoordinates) 1 (smallChart y.2 (q.smallBallCutCoefficients E k n)) ≤
        N * C₂ * C₁ * η := by
    rw [smallBallCutCoefficients, smallChart_mul]
    refine (smallJet_mul_le_of_bound (smallPoint_mul_le _)
      (h₂ q smallCoordinates y.2 (y.1, 0) (norm_zero.trans_le zero_le_one)) _).trans ?_
    calc
      _ ≤ N * (C₂ * (C₁ * η)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h₁ hm hη (hp k n) (hb k n) y) hC₂) hN₀
      _ = _ := by ring
  have hle : N * C₂ * C₁ * η ≤ N * C₂ * C₁ * q.smallTimeFactor * η := by
    refine (le_mul_of_one_le_right hΛ hL).trans_eq ?_
    ring
  exact {
    nonneg := by positivity
    periodic := fun k n => smallBallPeriodic.mul_mem q.ballOuterCutoff_mem_smallBallPeriodic (hp k n)
    support := fun k n => q.cutoff_support.mul_right _
    symm := fun k n => congrArg (q.ballOuterCutoff * ·) (hE.ball_symm k n)
    zero := fun k => mul_zero _
    bound := fun k n z => (q.abs_field_le none _ z (hjet k n z)).1.trans hle
    deriv := fun j k n z => (q.abs_field_le j _ z (hjet k n z)).2.trans_eq (by ring) }

end JoinedParams

end NLW
