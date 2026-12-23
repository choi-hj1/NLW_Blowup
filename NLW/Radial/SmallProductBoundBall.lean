module

public import NLW.Radial.SmallProductBoundOuterEstimate
public import NLW.Radial.SmallProductBoundSource
public import NLW.Radial.SmallProductBallWeight
public import NLW.Radial.JoinedLinearOrderInterior
public import NLW.Radial.JoinedLinearDefsPeriodic

import NLW.Radial.BallEllipticParams
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small perturbation in the equation on the ball

Proposition 5.8, (5.43). In the equation on the ball the small perturbation of a joined field `(g,
F)` is `Π_τ (1 - χ) E Π_τ g`, averaged in the coordinates of the ball, plus the function on the ball
which represents `Π_τ χ E Π_τ F`. Its commutators with the words of length at most `m` in the
letters are at most `C ε ^ (-c) η` times the sum of the norm of order `m` of `F` and the square root
of the energy of order `m` of `g`, assuming that the coefficients satisfy the product estimates with
the bound `η`. A second part which comes from a source vanishing for `κ ≥ K` vanishes in the norm
over the ball.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams)

/-- The weighted norm on the ball in terms of the integral over the ball and the torus. -/
theorem ofReal_orderBall_sq (i : Option UnitSphere) (f : Ball) :
    ENNReal.ofReal (q.orderBall i f ^ 2) = smallBallSq (q.ballWeight i) q.xiCut
      (fun Θ Y => ENNReal.ofReal ((f : Cell → ℝ) (Θ, Y) ^ 2)) := by
  have hf := (joinedSmoothAlgebra_contDiff f).continuous
  have hjet (θ : ℝ × ℝ) (x : Space) : ballJetSq 0 (ballSlice f θ) x =
      ENNReal.ofReal ((f : Cell → ℝ) (θ, x) ^ 2) := by
    rw [ballJetSq, Finset.sum_range_one, ballIntrinsicJet, ← ofReal_norm,
      norm_iteratedFDeriv_zero_ballBoost, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rfl
  have hw : Measurable fun Y => ENNReal.ofReal (q.ballWeight i Y) :=
    (q.measurable_ballWeight i).ennreal_ofReal
  have hH : Measurable fun y : Cell => ENNReal.ofReal ((f : Cell → ℝ) y ^ 2) :=
    (hf.pow 2).measurable.ennreal_ofReal
  rw [← q.ballJetIntegral_eq_orderBall, ballJetIntegral]
  simp only [hjet]
  have hσ : ballTorusMeasure = smallTorusMeasure := rfl
  rw [hσ, lintegral_lintegral_swap ((hw.comp measurable_snd).mul hH).aemeasurable]
  exact lintegral_congr fun x => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable {q}

theorem orderBall_le {i : Option UnitSphere} {f : Ball} {V : ℝ} (hV : 0 ≤ V)
    (h : smallBallSq (q.ballWeight i) q.xiCut
      (fun Θ Y => ENNReal.ofReal ((f : Cell → ℝ) (Θ, Y) ^ 2)) ≤ ENNReal.ofReal (V ^ 2)) :
    q.orderBall i f ≤ V := by
  rw [← q.ofReal_orderBall_sq i f] at h
  exact (sq_le_sq₀ (apply_nonneg _ _) hV).1 ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg V)).1 h)

/-- A function on the ball which represents a source vanishing for `κ ≥ K` vanishes in the norm
over the ball `κ ≥ K`. -/
theorem orderBall_sourceToBall_eq_zero (hq : JoinedLinearOrderRange q) (i : Option UnitSphere)
    {u : Smooth} (hu : ∀ z : Outer, q.right ≤ z.1 → (u : Outer → ℝ) z = 0) :
    q.orderBall i (q.sourceToBall u) = 0 := by
  refine le_antisymm (orderBall_le le_rfl ?_) (apply_nonneg _ _)
  rw [zero_pow two_ne_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero, smallBallSq]
  refine (setLIntegral_congr_fun (measurableSet_hyperbolicChartClosedBall 0 q.xiCut)
    (g := fun _ => 0) fun x hx => ?_).trans lintegral_zero
  have hx' : Real.arsinh ‖x‖ ≤ q.xiCut := by
    rw [← hyperbolicChartDist_zero]
    exact hx
  have hK : q.K ≤ q.ballKappa x := by
    have h₁ : radialKappa q.α q.L q.xiCut = q.K := radialKappa_radialXi q.alpha_pos q.L_pos q.K_pos
    rw [← h₁, ballKappa, radialKappa, radialKappa]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith only [hx']))
      (mul_pos q.alpha_pos q.L_pos).le
  have h (Θ : ℝ × ℝ) : (q.sourceToBall u : Cell → ℝ) (Θ, x) = 0 := by
    rw [sourceToBall_apply, hu _ ?_, mul_zero]
    exact div_le_div_of_nonneg_right (by linarith only [hK]) q.eps_pos.le
  simp only [h, zero_pow two_ne_zero, ENNReal.ofReal_zero, lintegral_zero, mul_zero]

end JoinedParams

/-- Proposition 5.8, (5.43), in the equation on the ball. The commutators of the small perturbation
with the words of length at most `m`. The coefficients of `E` satisfy the product estimates of order
`m` with the bound `η` in the outer variables and in the charts of the ball and are of period one,
and `F` is the outer representation of `g` near the interface. -/
theorem exists_ballPerturbation_comm_le (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {q : JoinedParams}, SmallTransferRange m q →
      JoinedLinearOrderRange q → ∀ {t : T → ℝ × ℝ} {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}
      {d' : JoinedOuterCalculus Letters Smooth} {ι : T ⊕ Fin 3 → Letters},
      SmallJoinedCalculus q Ω₀ t d d' ι → ∀ (i : Option UnitSphere) {η τ : ℝ}, 0 ≤ η →
      |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator},
      E.OuterForall (fun e => ∀ b, SmallOuterCoefficient d' q.S (q.continuous_outerWeight i) m η
        q.left b e) → E.OuterForall (· ∈ smallPeriodic) → E.BallForall (· ∈ joinedLinearBallPeriodic) →
      SmallBallOperator t q.Ω m (1 / 100) (radialXi q.α q.L (11 / 10 * q.K)) η (q.smallBallCut E) →
      ∀ {g : Ball} {F : Smooth}, g ∈ smallBallPeriodic → F ∈ smallPeriodic →
      (∀ z ∈ joinedLinearOrderLocus q.overlap, (F : Outer → ℝ) z = (q.transition g : Outer → ℝ) z) →
      ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g ≤ ENNReal.ofReal (X ^ 2) →
      ∀ b : List (T ⊕ Fin 3), b.length ≤ m →
        q.orderBall i (derivationWord (smallBallLetter t q.S) b
          (q.averagedBall E τ g + q.sourceToBall (q.averagedOuter E τ F)) -
            (q.averagedBall E τ (derivationWord (smallBallLetter t q.S) b g) +
              q.sourceToBall (q.averagedOuter E τ (d.W b F)))) ≤
          C * q.ε⁻¹ ^ c * η * (d.orderNorm (q.orderOuter i) m F + X) := by
  obtain ⟨C₁, hC₁, h₁⟩ := JoinedParams.exists_averagedBall_le T m hΩ₀
  obtain ⟨c, C₂, hC₂, h₂⟩ := exists_averagedOuter_le T m hΩ₀
  refine ⟨c + 3, C₁ + 16 * C₂, by positivity, ?_⟩
  intro q hq hrange t d d' ι hd i η τ hη hτ E hE hper hper' hB g F hg hF hgF X hX hen b hb
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  have hτ₁ : |τ| ≤ 1 := hτ.trans (by norm_num)
  set Z := d.orderNorm (q.orderOuter i) m F + X with hZ
  have hX₁ : X ≤ Z := le_add_of_nonneg_left (JoinedOuterCalculus.orderNorm_nonneg _ _ _ _)
  have hZ₀ : 0 ≤ Z := hX.trans hX₁
  -- the part averaged on the ball
  have hball : q.orderBall i (derivationWord (smallBallLetter t q.S) b (q.averagedBall E τ g) -
      q.averagedBall E τ (derivationWord (smallBallLetter t q.S) b g)) ≤ C₁ * η * X := by
    refine JoinedParams.orderBall_le (by positivity) (((h₁ q hrange.one_le_S hd.directions hB hτ i
      hg).1 b hb).trans ((mul_le_mul_right hen _).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  -- the part averaged in the outer variables
  set h := q.averagedOuter E τ F with hh
  set h' := q.averagedOuter E τ (d.W b F) with hh'
  set f := derivationWord (smallBallLetter t q.S) b (q.sourceToBall h) - q.sourceToBall h' with hf
  have hwF : d.W b F ∈ smallPeriodic := by
    have hletter (j : Letters) {u : Smooth} (hu : u ∈ smallPeriodic) : d'.Y j u ∈ smallPeriodic := by
      obtain ⟨a, ha⟩ := hd.outer.letter j
      rw [ha]
      exact sum_mem fun k _ => smallPeriodic.smul_mem (letter_mem_smallPeriodic q.S k hu) _
    rw [← hd.widening.W]
    generalize b.map ι = a
    induction a with
    | nil => exact hF
    | cons j a ih => exact hletter j ih
  have hend := JoinedParams.smallEnd_mem hrange
  have hsub : Icc q.right q.smallEnd ⊆ q.overlap := (Set.Icc_subset_Icc_right (le_add_of_nonneg_right
    (by norm_num))).trans
    (JoinedParams.Icc_smallEnd_subset hrange)
  have hfper : f ∈ smallBallPeriodic := sub_mem
    (smallBallWord_mem_smallBallPeriodic t q.S b (q.sourceToBall_periodic (q.averagedOuter_periodic
      hper τ hF))) (q.sourceToBall_periodic (q.averagedOuter_periodic hper τ hwF))
  have hinside (u : Smooth) (y : Cell) (hy : ‖y.2‖ < q.radius q.smallEnd) :
      (q.sourceToBall (q.averagedOuter E τ u) : Cell → ℝ) y = 0 :=
    JoinedParams.sourceToBall_eq_zero hend
      (fun _ hz => JoinedParams.averagedOuter_eq_zero hrange E hτ₁ u hz) hy
  have hf₀ (y : Cell) (hy : ‖y.2‖ < q.radius q.smallEnd) : (f : Cell → ℝ) y = 0 := by
    change (derivationWord (smallBallLetter t q.S) b (q.sourceToBall h) : Cell → ℝ) y -
      (q.sourceToBall h' : Cell → ℝ) y = 0
    rw [smallBallWord_eq_zero_inside t q.S (hinside F) b y hy, hinside _ y hy, sub_zero]
  have hfu (z : Outer) (hz : z.1 ∈ Icc q.right q.smallEnd) (hy : ‖z.2.2‖ = 1) :
      (q.sourceTransition f : Outer → ℝ) z = ((d.W b h - h' : Smooth) : Outer → ℝ) z := by
    have hlocus : z ∈ joinedLinearOrderLocus q.overlap := ⟨hsub hz, hy⟩
    have h₃ := hd.letters.derivative_eq_zero isOpen_Ioo (u := q.sourceTransition (q.sourceToBall h) - h)
      (fun w hw => sub_eq_zero.2 (q.sourceTransition_sourceToBall h hw.1 hw.2)) 0 b z hlocus
    have h₄ := q.sourceTransition_sourceToBall h' hlocus.1 hy
    rw [show d.D 0 (d.W b (q.sourceTransition (q.sourceToBall h) - h)) =
      d.W b (q.sourceTransition (q.sourceToBall h)) - d.W b h from map_sub (d.W b) _ _,
      hd.letters.word_sourceTransition] at h₃
    rw [hf, map_sub]
    exact congrArg₂ (· - ·) (sub_eq_zero.1 h₃) h₄
  have hcomm := (h₂ hq hrange hd i hη hτ hE hg hF hgF hX hen).2 0 b (by omega)
  rw [pow_zero, one_mul, one_mul, show d.D 0 (d.W b (q.averagedOuter E τ F)) = d.W b h from rfl,
    show d.D 0 (d.W b F) = d.W b F from rfl] at hcomm
  have hcomm' := (smallSeminorm_mono (q.continuous_outerWeight i) q.left_lt_right.le
    le_rfl (d.W b h - h')).trans hcomm
  have hout := JoinedParams.orderBall_le (by positivity) (smallBallSq_source_le hq q.right_le_smallEnd
    (hsub.trans q.overlap_subset_clampInterval) i hfper hfu hf₀ (by positivity) hcomm')
  rw [map_add, add_sub_add_comm]
  refine (map_add_le_add _ _ _).trans ((add_le_add hball hout).trans ?_)
  have h₅ : (1 : ℝ) ≤ q.ε⁻¹ ^ (c + 3) := one_le_pow₀ ht
  have h₆ : C₁ * η * X ≤ C₁ * η * (q.ε⁻¹ ^ (c + 3) * Z) := mul_le_mul_of_nonneg_left
    (hX₁.trans (le_mul_of_one_le_left hZ₀ h₅)) (by positivity)
  refine (add_le_add h₆ le_rfl).trans (le_of_eq ?_)
  rw [pow_add]
  ring

end NLW
