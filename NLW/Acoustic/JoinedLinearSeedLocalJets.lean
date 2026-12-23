module

public import NLW.Acoustic.BaseFamilySeedEstLocal
public import NLW.Radial.JoinedLinearDefsMaps
public import NLW.Radial.BallEllipticWord
import NLW.Acoustic.OuterChartDataJet
import NLW.Radial.BallEllipticMixedJet
import NLW.Radial.SmallProductBoundPoint
import NLW.Radial.JoinedLinearDefsSobolev
import NLW.Radial.JoinedHighOrderCloseWords
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives in the recentered charts and the words in the frame

Section 5.1. At every point of the ball the derivatives of order at most `N` of a smooth function,
in the hyperbolic chart recentered at the point, are bounded by its words of length at most `N` in
the torus derivatives and the frame `E_i`. The constant depends only on `N`.
-/

public section

open Finset
open scoped ContDiff ENNReal

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The two unit directions of the torus. -/
private def unitTorus (i : Fin 2) : ℝ × ℝ := if i = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1)

/-- The direction of a letter of a chart. -/
private noncomputable def chartDirection : Letters → Slow
  | Sum.inl i => (unitTorus i, 0)
  | Sum.inr l => (0, smallAxis l)

/-- The coordinates in the directions of the letters. -/
private def chartCoordinate (v : Slow) : Letters → ℝ
  | Sum.inl i => if i = 0 then v.1.1 else v.1.2
  | Sum.inr l => v.2 l

private theorem sum_chartDirection (v : Slow) : ∑ k, chartCoordinate v k • chartDirection k = v := by
  have h₂ : ∑ l, v.2 l • smallAxis l = v.2 := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v.2
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [chartCoordinate, chartDirection, unitTorus, Prod.fst_sum]
  · simp [chartCoordinate, chartDirection, unitTorus, Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.snd_sum]
    refine Eq.trans ?_ h₂
    simp [chartCoordinate, chartDirection]

private theorem abs_chartCoordinate_le (v : Slow) (k : Letters) : |chartCoordinate v k| ≤ ‖v‖ := by
  rcases k with i | l
  · fin_cases i
    · exact (norm_fst_le v.1).trans (norm_fst_le v)
    · exact (norm_snd_le v.1).trans (norm_fst_le v)
  · exact (PiLp.norm_apply_le v.2 l).trans (norm_snd_le v)

private theorem field_apply (k : Letters) (u : Ball) (z : Slow) :
    (smallBallField unitTorus k u : Slow → ℝ) z = fderiv ℝ (u : Slow → ℝ) z (chartDirection k) := by
  rcases k with i | l
  · change fderiv ℝ (u : Slow → ℝ) z ((unitTorus i, 0) + 0) = _
    rw [add_zero]
    rfl
  · change fderiv ℝ (u : Slow → ℝ) z ((0, smallAxis l) + 0) = _
    rw [add_zero]
    rfl

private theorem chartWord_eq (w : List Letters) (u : Ball) :
    outerChartWord chartDirection w (u : Slow → ℝ) =
      (derivationWord (smallBallField unitTorus) w u : Ball) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    funext z
    change fderiv ℝ (outerChartWord chartDirection w (u : Slow → ℝ)) z (chartDirection k) = _
    rw [ih, ← field_apply]
    rfl

/-- The derivatives at a point of a chart are bounded by the derivatives along the constant
fields. -/
private theorem norm_iteratedFDeriv_le_smallJet (u : Ball) (z : Slow) {k N : ℕ} (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (u : Slow → ℝ) z‖ ≤
      5 ^ N * smallJet (smallPoint z) (smallBallField unitTorus) N u := by
  have h₀ := smallJet_nonneg (smallPoint z) (smallBallField unitTorus) N u
  refine (norm_iteratedFDeriv_le_of_words (joinedSmoothAlgebra_contDiff u) sum_chartDirection
    abs_chartCoordinate_le h₀ fun w hw => ?_).trans ?_
  · rw [chartWord_eq]
    exact seminorm_word_le_smallJet (p := smallPoint z) (D := smallBallField unitTorus) w
      (hw.trans_le hk) u
  · refine mul_le_mul_of_nonneg_right ?_ h₀
    have hc : (Fintype.card Letters : ℝ) = 5 := by simp
    rw [hc]
    exact pow_le_pow_right₀ (by norm_num) hk

/-- Section 5.1. The square sum of the derivatives of order at most `N` at a point `(θ, x)`, in the
chart recentered at `x`, is at most `(C Λ)²` if the words of length at most `N` in the torus
derivatives and the frame are at most `Λ` there. The constant depends only on `N`. -/
theorem exists_seedHyperbolicJetSq_le_words (N : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (f : Ball) (θ : Angles)
    (x : Space) {Λ : ℝ}, (∀ b : List Letters, b.length ≤ N →
      |(ballFieldWord joinedLinearBallLetter b f : Slow → ℝ) (θ, x)| ≤ Λ) →
        seedHyperbolicJetSq N (f : Slow → ℝ) θ x ≤ ENNReal.ofReal ((C * Λ) ^ 2) := by
  obtain ⟨C, hC, hmix⟩ := exists_mixedJet_of_words.{0} N
  have hcount : (1 : ℝ) ≤ (1 + Fintype.card Letters) ^ N :=
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  set D : ℝ := (1 + Fintype.card Letters) ^ N with hD
  have h5 : (1 : ℝ) ≤ 5 ^ N := one_le_pow₀ (by norm_num)
  have hE : (1 : ℝ) ≤ 5 ^ N * (D * C) :=
    one_le_mul_of_one_le_of_one_le h5 (one_le_mul_of_one_le_of_one_le hcount hC)
  refine ⟨(N + 1) * (5 ^ N * (D * C)), one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg N)) hE, fun f θ x Λ h => ?_⟩
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (h [] (Nat.zero_le _))
  have hjet : smallJet (smallPoint (θ, 0)) (smallBallField unitTorus) N (smallChart x f) ≤
      D * (C * Λ) := by
    refine BallMixedJetLe.smallJet_le (hmix (t := unitTorus) (z := (θ, x)) fun b hb => ?_)
    have h₁ : ballFrameLetter unitTorus = joinedLinearBallLetter := ballFrameLetter_coordinate
    rw [h₁]
    exact h b hb
  set M := 5 ^ N * (D * C) * Λ with hM
  have hM₀ : 0 ≤ M := mul_nonneg (zero_le_one.trans hE) hΛ
  have hk {k : ℕ} (hk : k ∈ range (N + 1)) : ‖seedHyperbolicJet k (f : Slow → ℝ) θ x‖ₑ ^ 2 ≤
      ENNReal.ofReal (M ^ 2) := by
    have h₁ : ‖seedHyperbolicJet k (f : Slow → ℝ) θ x‖ ≤ M := by
      refine (norm_iteratedFDeriv_le_smallJet (smallChart x f) (θ, 0)
        (Nat.lt_succ_iff.1 (mem_range.1 hk))).trans ?_
      refine (mul_le_mul_of_nonneg_left hjet (by positivity)).trans_eq ?_
      rw [hM]
      ring
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
  refine (Finset.sum_le_card_nsmul _ _ _ fun k => hk).trans ?_
  rw [card_range, nsmul_eq_mul]
  have h₂ : ((N + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (N + 1 : ℝ) := by
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  rw [h₂, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₃ : ((N + 1 : ℝ) * (5 ^ N * (D * C)) * Λ) ^ 2 = (N + 1) ^ 2 * M ^ 2 := by rw [hM]; ring
  rw [h₃]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
  have h₄ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith only [h₄]

end NLW
