module

public import NLW.Radial.SmallProductBallPoint
public import NLW.Radial.SmallProductBallCoefficient
public import NLW.Radial.BallEllipticMixed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator of the ball in a chart

Proposition 5.8, (5.43). On the ball the small operator is a sum of products of at most two of the
fields `∂_τ = ε⁻¹ Ω · ∂_Θ` and `E_i`, with coefficients on the left. In the hyperbolic chart with
center `c` it is an operator of second order in the frame `1, Ω · ∂_Θ, ∂_w`. This module computes
its coefficients. Their derivatives of order at most `m` at a point of the unit ball of the chart
are bounded by the ones of the given coefficients in the chart, times `ε⁻²` and a constant, for `0 <
ε ≤ 1`, uniformly in `c`.
-/

public section

open Finset Metric Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

section Matrix

/-- The identity and the fields `∂_τ`, `E_i` of the ball. -/
@[expose] noncomputable def smallFieldFrame (ε : ℝ) (Ω : ℝ × ℝ) : Frame → Ball →ₗ[ℝ] Ball
  | none => LinearMap.id
  | some none => (ballTimeField ε Ω).toLinearMap
  | some (some i) => (joinedLinearFrame i).toLinearMap

/-- The entries of the matrix which expresses the fields in the frame of a chart. -/
@[expose] noncomputable def smallFrameEntry (ε : ℝ) (c : Space) : Frame → Frame → Space → ℝ
  | none, none => fun _ => 1
  | some none, some none => fun _ => ε⁻¹
  | some (some i), some (some l) => fun w =>
      ⟪smallAxis l, ballFrameCoefficient i (ballFrameParameter c) w⟫
  | _, _ => fun _ => 0

theorem contDiff_smallFrameEntry (ε : ℝ) (c : Space) (k j : Frame) :
    ContDiff ℝ ∞ (smallFrameEntry ε c k j) := by
  rcases k with - | - | i <;> rcases j with - | - | l
  all_goals first
    | exact contDiff_const
    | exact contDiff_const.inner ℝ (contDiff_ballFrameCoefficient i c)

/-- The matrix which expresses the fields in the frame of a chart. -/
@[expose] noncomputable def smallFrameMatrix (ε : ℝ) (c : Space) (k j : Frame) : Ball :=
  smallSpaceFunction (smallFrameEntry ε c k j) (contDiff_smallFrameEntry ε c k j)

private theorem ballFrame_eq (i : Fin 3) : ballFrame i = smallAxis i := rfl

private theorem chart_time (ε : ℝ) (Ω : ℝ × ℝ) (c : Space) (g : Ball) :
    smallChart c (ballTimeField ε Ω g) = ε⁻¹ • smallTorusField Ω (smallChart c g) := by
  have h₁ : ballTimeField ε Ω = smallTorusField (ε⁻¹ • Ω) := rfl
  have h₂ : smallTorusField (ε⁻¹ • Ω) (smallChart c g) = ε⁻¹ • smallTorusField Ω (smallChart c g) :=
    Subtype.ext <| funext fun z => by
      change _ = ε⁻¹ * (smallTorusField Ω (smallChart c g) : Cell → ℝ) z
      rw [smallTorusField_apply, smallTorusField_apply, ← smul_eq_mul, ← map_smul]
      congr 1
      exact Prod.ext rfl (smul_zero _).symm
  rw [h₁, ← h₂]
  exact (smallTorusField_pull _ _ _).symm

private theorem chart_frame (c : Space) (i : Fin 3) (g : Ball) (z : Cell) :
    (smallChart c (joinedLinearFrame i g) : Cell → ℝ) z =
      ∑ l, ⟪smallAxis l, ballFrameCoefficient i (ballFrameParameter c) z.2⟫ *
        (smallSpaceField (smallAxis l) (smallChart c g) : Cell → ℝ) z := by
  have hg : ContDiff ℝ ∞ (ballSlice g z.1) := contDiff_ballSlice g z.1
  have h₁ : (smallChart c (joinedLinearFrame i g) : Cell → ℝ) z =
      ballBoost c (ballFrameDerivative i (ballSlice g z.1)) z.2 :=
    congrFun (ballSlice_frame i g z.1) _
  have h₂ (e : Space) : fderiv ℝ (ballBoost c (ballSlice g z.1)) z.2 e =
      (smallSpaceField e (smallChart c g) : Cell → ℝ) z := by
    have h := congrFun (ballSlice_constantField (smallChart c g) z.1 e) z.2
    exact h.symm
  rw [h₁, ballBoost_frameDerivative i c hg, ballFrameChart]
  conv_lhs => rw [← smallAxis_expansion (ballFrameCoefficient i (ballFrameParameter c) z.2)]
  rw [map_sum]
  exact sum_congr rfl fun l _ => by rw [map_smul, h₂, smul_eq_mul]

/-- Proposition 5.8, (5.43): the fields of the ball in the chart with center `c`. -/
theorem smallChart_fieldFrame (ε : ℝ) (Ω : ℝ × ℝ) (c : Space) (k : Frame) (g : Ball) :
    smallChart c (smallFieldFrame ε Ω k g) =
      ∑ j, smallFrameMatrix ε c k j * smallBallFrame Ω j (smallChart c g) := by
  refine Subtype.ext <| funext fun z => ?_
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Fintype.sum_option, Fintype.sum_option]
  change _ = smallFrameEntry ε c k none z.2 * _ + (smallFrameEntry ε c k (some none) z.2 * _ +
    ∑ l, smallFrameEntry ε c k (some (some l)) z.2 * _)
  rcases k with - | - | i
  · simp only [smallFrameEntry, zero_mul, sum_const_zero, add_zero, one_mul]
    rfl
  · simp only [smallFrameEntry, zero_mul, sum_const_zero, add_zero, zero_add]
    exact congrArg (fun u : Ball => (u : Cell → ℝ) z) (chart_time ε Ω c g)
  · simp only [smallFrameEntry, zero_mul, zero_add]
    exact chart_frame c i g z

end Matrix

section Coefficients

/-- The derivations of the frame of a chart. The identity is replaced by zero. -/
@[expose] noncomputable def smallFrameDerivation (Ω : ℝ × ℝ) : Frame → Derivation ℝ Ball Ball
  | none => 0
  | some none => smallTorusField Ω
  | some (some l) => smallSpaceField (smallAxis l)

private theorem frame_mul (Ω : ℝ × ℝ) (j : Frame) (a b : Ball) : smallBallFrame Ω j (a * b) =
    a * smallBallFrame Ω j b + smallFrameDerivation Ω j a * b := by
  rcases j with - | - | l
  · exact (add_eq_left.2 (zero_mul b)).symm
  · exact ((smallTorusField Ω).leibniz a b).trans (congrArg (_ + ·) (mul_comm b _))
  · exact ((smallSpaceField (smallAxis l)).leibniz a b).trans (congrArg (_ + ·) (mul_comm b _))

/-- The contribution of the product of the fields `k` and `n` to the coefficient of the
elements `j` and `p` of the frame of the chart. -/
@[expose] noncomputable def smallFrameFactor (ε : ℝ) (Ω : ℝ × ℝ) (c : Space) (k n j p : Frame) :
    Ball :=
  smallFrameMatrix ε c k j * smallFrameMatrix ε c n p +
    if j = none then
      ∑ i, smallFrameMatrix ε c k i * smallFrameDerivation Ω i (smallFrameMatrix ε c n p) else 0

/-- The coefficients in the frame of a chart of the operator `∑ e_{kn} X_k X_n`. -/
@[expose] noncomputable def smallFrameCoefficients (ε : ℝ) (Ω : ℝ × ℝ) (c : Space)
    (e : Frame → Frame → Ball) (j p : Frame) : Ball :=
  ∑ k, ∑ n, smallChart c (e k n) * smallFrameFactor ε Ω c k n j p

private theorem factor_operator (ε : ℝ) (Ω : ℝ × ℝ) (c : Space) (k n : Frame) (G : Ball) :
    ∑ j, ∑ p, smallFrameFactor ε Ω c k n j p * smallBallFrame Ω j (smallBallFrame Ω p G) =
      ∑ j, smallFrameMatrix ε c k j *
        smallBallFrame Ω j (∑ p, smallFrameMatrix ε c n p * smallBallFrame Ω p G) := by
  have h₁ (j : Frame) : smallFrameMatrix ε c k j *
      smallBallFrame Ω j (∑ p, smallFrameMatrix ε c n p * smallBallFrame Ω p G) =
      ∑ p, smallFrameMatrix ε c k j * smallFrameMatrix ε c n p *
          smallBallFrame Ω j (smallBallFrame Ω p G) +
        ∑ p, smallFrameMatrix ε c k j * smallFrameDerivation Ω j (smallFrameMatrix ε c n p) *
          smallBallFrame Ω p G := by
    rw [map_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [frame_mul]
    ring
  have h₂ : ∑ j : Frame, ∑ p, (if j = none then ∑ i, smallFrameMatrix ε c k i *
      smallFrameDerivation Ω i (smallFrameMatrix ε c n p) else 0) *
        smallBallFrame Ω j (smallBallFrame Ω p G) =
      ∑ j, ∑ p, smallFrameMatrix ε c k j * smallFrameDerivation Ω j (smallFrameMatrix ε c n p) *
        smallBallFrame Ω p G := by
    rw [Fintype.sum_eq_single none fun j hj => sum_eq_zero fun p _ => by rw [ite_eq_right hj, zero_mul],
      sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [ite_eq_left rfl, sum_mul]
    rfl
  simp only [smallFrameFactor, add_mul, sum_add_distrib, h₁, h₂]

/-- Proposition 5.8, (5.43): an operator `∑ e_{kn} X_k X_n` in the fields of the ball, written in
the chart with center `c`. -/
theorem smallChart_fieldOperator (ε : ℝ) (Ω : ℝ × ℝ) (c : Space) (e : Frame → Frame → Ball)
    (g : Ball) : smallChart c (∑ k, ∑ n, e k n * smallFieldFrame ε Ω k (smallFieldFrame ε Ω n g)) =
      smallChartOperator (smallBallFrame Ω) (smallFrameCoefficients ε Ω c e) (smallChart c g) := by
  have h₁ (k n : Frame) : smallChart c (e k n * smallFieldFrame ε Ω k (smallFieldFrame ε Ω n g)) =
      ∑ j, ∑ p, smallChart c (e k n) * smallFrameFactor ε Ω c k n j p *
        smallBallFrame Ω j (smallBallFrame Ω p (smallChart c g)) := by
    rw [smallChart_mul, smallChart_fieldFrame, smallChart_fieldFrame, ← factor_operator, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
  rw [smallChartOperator_apply, map_sum]
  simp only [map_sum, h₁, smallFrameCoefficients, sum_mul]
  calc
    _ = ∑ k, ∑ j, ∑ n, ∑ p, smallChart c (e k n) * smallFrameFactor ε Ω c k n j p *
        smallBallFrame Ω j (smallBallFrame Ω p (smallChart c g)) :=
      sum_congr rfl fun k _ => sum_comm
    _ = ∑ j, ∑ k, ∑ p, ∑ n, smallChart c (e k n) * smallFrameFactor ε Ω c k n j p *
        smallBallFrame Ω j (smallBallFrame Ω p (smallChart c g)) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_comm
    _ = _ := sum_congr rfl fun j _ => sum_comm

end Coefficients

section Bounds

variable {T : Type*} [Fintype T]

private theorem exists_entry_jets (n : ℕ) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    ∀ (c w : Space), ‖w‖ ≤ 1 → ∀ k j,
      BallPointJetLe n (smallFrameEntry ε c k j) w (Λ * ε⁻¹) := by
  obtain ⟨Λ, hΛ, h⟩ := exists_ballFrameCoefficient_jets n
  refine ⟨Λ, hΛ, fun {ε} hε hε₁ c w hw k j => ?_⟩
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have h₁ : 1 ≤ Λ * ε⁻¹ := one_le_mul_of_one_le_of_one_le hΛ hi
  have hc {a : ℝ} (ha : |a| ≤ Λ * ε⁻¹) : BallPointJetLe n (fun _ : Space => a) w (Λ * ε⁻¹) :=
    (BallPointJetLe.const n w a).mono le_rfl ha
  have h₀ : BallPointJetLe n (fun _ : Space => (0 : ℝ)) w (Λ * ε⁻¹) :=
    hc (by rw [abs_zero]; positivity)
  rcases k with - | - | i <;> rcases j with - | - | l
  · exact hc (a := 1) (by rwa [abs_one])
  · exact h₀
  · exact h₀
  · exact h₀
  · exact hc (a := ε⁻¹) (by
      rw [abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (by positivity) hΛ)
  · exact h₀
  · exact h₀
  · exact h₀
  · refine ((h i c w hw).clm (contDiff_ballFrameCoefficient i c) (innerSL ℝ (smallAxis l))).mono
      le_rfl ?_
    rw [innerSL_apply_norm, norm_smallAxis, one_mul]
    exact le_mul_of_one_le_right hΛ₀ hi

variable (T) in
/-- The derivatives of the factors in a chart, at most quadratic in `ε⁻¹`. -/
private theorem exists_factor_jet_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : T → ℝ × ℝ) (Ω : ℝ × ℝ)
    {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (c : Space) (z : Cell), ‖z.2‖ ≤ 1 → ∀ k n j p,
      smallJet (smallPoint z) (smallBallField t) m (smallFrameFactor ε Ω c k n j p) ≤
        C * ε⁻¹ ^ 2 := by
  obtain ⟨Λ, hΛ, h⟩ := exists_entry_jets (m + 1)
  set B : ℝ := (1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ m with hB
  set c₀ : ℝ := 4 ^ (m + 1) * Λ with hc₀
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  refine ⟨B * c₀ ^ 2 * (1 + Fintype.card Frame), by positivity,
    fun t Ω {ε} hε hε₁ c z hz k n j p => ?_⟩
  set D := smallBallField t
  have hM (k j : Frame) : smallJet (smallPoint z) D (m + 1) (smallFrameMatrix ε c k j) ≤
      c₀ * ε⁻¹ := by
    refine (smallJet_spaceFunction_le t (m + 1) (contDiff_smallFrameEntry ε c k j)
      (h hε hε₁ c z.2 hz k j) z.1).trans (le_of_eq ?_)
    rw [hc₀, mul_assoc]
  have hM' (k j : Frame) : smallJet (smallPoint z) D m (smallFrameMatrix ε c k j) ≤ c₀ * ε⁻¹ :=
    (smallJet_le_succ _ _ _ _).trans (hM k j)
  have hD (i n p : Frame) : smallJet (smallPoint z) D m
      (smallFrameDerivation Ω i (smallFrameMatrix ε c n p)) ≤ c₀ * ε⁻¹ := by
    rcases i with - | - | l
    · exact (smallJet_zero _ _ m).trans_le (by positivity)
    · change smallJet _ _ m (smallTorusField Ω (smallFrameMatrix ε c n p)) ≤ _
      rw [smallFrameMatrix, smallTorusField_spaceFunction, smallJet_zero]
      positivity
    · exact (smallJet_field_le (smallPoint z) D m (Sum.inr l) _).trans (hM n p)
  have hprod {a b : Ball} (ha : smallJet (smallPoint z) D m a ≤ c₀ * ε⁻¹)
      (hb : smallJet (smallPoint z) D m b ≤ c₀ * ε⁻¹) :
      smallJet (smallPoint z) D m (a * b) ≤ B * c₀ ^ 2 * ε⁻¹ ^ 2 := by
    refine (smallJet_mul_le_of_bound (smallPoint_mul_le z) ha b).trans ?_
    calc
      _ ≤ B * (c₀ * ε⁻¹ * (c₀ * ε⁻¹)) := by gcongr
      _ = _ := by ring
  have hsum : smallJet (smallPoint z) D m (if j = none then ∑ i, smallFrameMatrix ε c k i *
      smallFrameDerivation Ω i (smallFrameMatrix ε c n p) else 0) ≤
        Fintype.card Frame * (B * c₀ ^ 2 * ε⁻¹ ^ 2) := by
    split_ifs
    · refine (smallJet_sum_le _ _ _ m _).trans
        ((sum_le_sum fun i _ => hprod (hM' k i) (hD i n p)).trans (le_of_eq ?_))
      rw [sum_const, card_univ, nsmul_eq_mul]
    · rw [smallJet_zero]
      positivity
  refine (smallJet_add_le _ _ m _ _).trans
    ((add_le_add (hprod (hM' k j) (hM' n p)) hsum).trans (le_of_eq ?_))
  ring

variable (T) in
/-- Proposition 5.8, (5.43): the derivatives of order at most `m` of the coefficients in a chart are
bounded at each point of the unit ball by the ones of the given coefficients in the same chart, with
a loss `ε⁻²`. The constant depends only on `m` and on the number of torus directions. -/
theorem exists_smallFrameCoefficients_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (c : Space) (e : Frame → Frame → Ball)
      (z : Cell), ‖z.2‖ ≤ 1 → ∀ j p,
      smallJet (smallPoint z) (smallBallField t) m (smallFrameCoefficients ε Ω c e j p) ≤
        C * ε⁻¹ ^ 2 *
          ∑ k, ∑ n, smallJet (smallPoint z) (smallBallField t) m (smallChart c (e k n)) := by
  obtain ⟨C, hC, h⟩ := exists_factor_jet_le T m
  set B : ℝ := (1 + 2 * Fintype.card (T ⊕ Fin 3)) ^ m with hB
  refine ⟨B * C, by positivity, fun t Ω {ε} hε hε₁ c e z hz j p => ?_⟩
  rw [mul_sum]
  refine (smallJet_sum_le _ _ _ m _).trans (sum_le_sum fun k _ => ?_)
  rw [mul_sum]
  refine (smallJet_sum_le _ _ _ m _).trans (sum_le_sum fun n _ => ?_)
  rw [mul_comm (smallChart c (e k n))]
  refine (smallJet_mul_le_of_bound (smallPoint_mul_le z) (h t Ω hε hε₁ c z hz k n j p) _).trans
    (le_of_eq ?_)
  ring

theorem spaceFunction_mem_smallBallPeriodic {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    smallSpaceFunction φ hφ ∈ smallBallPeriodic := fun i z => by
  change φ (z.2 + 0) = φ z.2
  rw [add_zero]

theorem smallFrameCoefficients_mem_smallBallPeriodic (ε : ℝ) (Ω : ℝ × ℝ) (c : Space)
    {e : Frame → Frame → Ball} (he : ∀ k n, smallChart c (e k n) ∈ smallBallPeriodic) (j p : Frame) :
    smallFrameCoefficients ε Ω c e j p ∈ smallBallPeriodic := by
  have hM (k j : Frame) : smallFrameMatrix ε c k j ∈ smallBallPeriodic :=
    spaceFunction_mem_smallBallPeriodic _
  have hD (i : Frame) {u : Ball} (hu : u ∈ smallBallPeriodic) :
      smallFrameDerivation Ω i u ∈ smallBallPeriodic := by
    rcases i with - | - | l
    · exact smallBallPeriodic.zero_mem
    · exact constant_mem_smallBallPeriodic hu _
    · exact constant_mem_smallBallPeriodic hu _
  refine smallBallPeriodic.sum_mem fun k _ => smallBallPeriodic.sum_mem fun n _ =>
    smallBallPeriodic.mul_mem (he k n) (smallBallPeriodic.add_mem
      (smallBallPeriodic.mul_mem (hM k j) (hM n p)) ?_)
  split_ifs
  · exact smallBallPeriodic.sum_mem fun i _ => smallBallPeriodic.mul_mem (hM k i) (hD i (hM n p))
  · exact smallBallPeriodic.zero_mem

end Bounds

end NLW
