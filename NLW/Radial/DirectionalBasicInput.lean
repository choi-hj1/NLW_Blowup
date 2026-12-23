module

public import NLW.Radial.DirectionalBasicCoefficient
public import NLW.Radial.DirectionalBasicSup
public import NLW.Radial.DirectionalLinearNarrow
public import NLW.Radial.DirectionalLinearNorm

import NLW.Radial.JoinedLinearOrderCenter
import NLW.Radial.SmallProductBallPull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The directional hypotheses and norms in the form of the product estimates

Proposition 5.3(ii). The calculus with the letters `D₀ = Ω · ∂_Θ` and the three scaled rotations is
one of the calculi of the product estimates. Bounds of the words of a coefficient, as in
`JoinedSmallOperator.LineSmall`, give the bounds in supremum along these letters, and in the
hyperbolic charts along `Ω · ∂_Θ` and the space variables. The outer norm of order `m` of the
calculus is bounded by the directional outer norm of order `m + 1`. No derivative transverse to `Ω`
occurs.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Line" => Unit ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams)

section Calculus

theorem directionalBasic_isTorusTime : (q.calculus 0 0).IsTorusTime where
  time_rotation _ := rfl
  rot_torus _ := rfl

/-- The calculus of the outer equation with the letters `D₀` and the scaled rotations. The large
coefficient and the average are not used. -/
@[expose] noncomputable def directionalBasicCalculus : JoinedOuterCalculus Line Smooth :=
  (q.calculus 0 0).directional q.directionalBasic_isTorusTime

theorem directionalBasicCalculus_letter (j : Line) (u : Smooth) :
    q.directionalBasicCalculus.Y j u = q.lineLetter j u := by
  rcases j with - | r <;> rfl

theorem directionalBasicCalculus_ordered (n : ℕ) (b : List Line) (u : Smooth) :
    q.directionalBasicCalculus.D n (q.directionalBasicCalculus.W b u) = q.lineOrdered n b u := by
  have h : q.directionalBasicCalculus.W b u = derivationWord q.lineLetter b u := by
    induction b with
    | nil => rfl
    | cons j b ih =>
      change q.directionalBasicCalculus.Y j (q.directionalBasicCalculus.W b u) = q.lineLetter j _
      rw [ih, directionalBasicCalculus_letter]
  rw [h]
  rfl

theorem smallDirectionalCalculus_directionalBasic :
    SmallDirectionalCalculus q.S q.ε q.Ω q.directionalBasicCalculus where
  dx := rfl
  phase _ := rfl
  rotation _ := rfl
  theta := rfl
  time_phase := rfl
  time_rotation _ := rfl
  rot _ := rfl

variable {q}

theorem smallJoinedCalculus_directionalBasic (hq : JoinedLinearOrderRange q) :
    SmallJoinedCalculus q 1 (fun _ : Unit => q.Ω) q.directionalBasicCalculus
      q.directionalBasicCalculus.widen (Sum.map (fun _ => 0) id) :=
  smallJoinedCalculus_directional hq q.smallDirectionalCalculus_directionalBasic rfl

/-- If the words of order at most `m` of a coefficient on the outer interval are at most `η` on the
unit sphere, it is bounded in supremum along the letters. -/
theorem directionalBasic_outerSup {m : ℕ} {η : ℝ} {e : Smooth}
    (h : ∀ (w : LineOuterWord m) (z : Outer), ‖z.2.2‖ = 1 → |(w.map q.outerField e : Outer → ℝ) z|
        ≤ η) :
    SmallOuterSupBound q.directionalBasicCalculus m η e := by
  intro n b hb z hz
  rw [directionalBasicCalculus_ordered, lineOrdered_eq_word]
  refine directionalBasic_word_le h ?_ (mem_sphere_zero_iff_norm.1 hz.2)
  rwa [List.length_append, List.length_replicate, List.length_map]

end Calculus

section BallSide

variable {q}

/-- The words in `Ω · ∂_Θ` and the frame from the words in `∂_τ` and the frame. -/
theorem directionalBasic_abs_frameWord_le (b : List Line) (f : Ball) (y : Cell) :
    |(ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b f : Cell → ℝ) y| ≤
      |(derivationWord q.ballField (b.map lineBallIndex) f : Cell → ℝ) y| := by
  obtain ⟨s, hs₂, hs₁, h⟩ := q.lineFrameWord_eq b
  have hs₀ : 0 ≤ s := (pow_nonneg q.eps_pos.le _).trans hs₂
  rw [h]
  change |s * _| ≤ _
  rw [abs_mul, abs_of_nonneg hs₀]
  exact mul_le_of_le_one_left (abs_nonneg _) hs₁

/-- The derivatives of a function in the chart centered at a point, from its words in `∂_τ` and the
frame of length at most `m + 1`. -/
theorem exists_directionalBasic_centerFrame_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams) (f :
    Ball)
    (y : Cell) {Λ : ℝ}, (∀ b : List (Option (Fin 3)), b.length ≤ m + 1 →
      |(derivationWord q.ballField b f : Cell → ℝ) y| ≤ Λ) →
        smallCenterFrameJet (fun _ : Unit => q.Ω) q.Ω m f y ≤ C * Λ := by
  obtain ⟨C, hC, h⟩ := exists_centerFrameJet_le_words Unit m
  refine ⟨C, zero_le_one.trans hC, fun q f y Λ hΛ => ?_⟩
  refine h (fun _ => q.Ω) q.Ω f y (fun b hb => ?_) (fun b hb => ?_) fun i b hb => ?_
  · refine (directionalBasic_abs_frameWord_le b f y).trans (hΛ _ ?_)
    rw [List.length_map]
    omega
  · have h₁ := directionalBasic_abs_frameWord_le (q := q) (b ++ [Sum.inl ()]) f y
    have h₂ : ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) (b ++ [Sum.inl ()]) f =
        ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b (smallTorusField q.Ω f) := by
      rw [ballFieldWord_eq_derivationWord, ballFieldWord_eq_derivationWord, derivationWord_append]
      rfl
    rw [h₂] at h₁
    refine h₁.trans (hΛ _ ?_)
    rw [List.length_map, List.length_append, List.length_singleton]
    omega
  · have h₁ := directionalBasic_abs_frameWord_le (q := q) (b ++ [Sum.inr i]) f y
    have h₂ : ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) (b ++ [Sum.inr i]) f =
        ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b (joinedLinearFrame i f) := by
      rw [ballFieldWord_eq_derivationWord, ballFieldWord_eq_derivationWord, derivationWord_append]
      rfl
    rw [h₂] at h₁
    refine h₁.trans (hΛ _ ?_)
    rw [List.length_map, List.length_append, List.length_singleton]
    omega

/-- If the words of order at most `m + 1` of a coefficient on the ball are at most `η`, it is
bounded in supremum along `Ω · ∂_Θ` and the space variables of the hyperbolic charts by `C η`. The
constant depends only on `m`. -/
theorem exists_directionalBasic_ballSup (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams) {η : ℝ}
    {e : Ball}, (∀ (w : LineBallWord (m + 1)) (y : Cell), |(w.map q.ballField e : Cell → ℝ) y| ≤ η)
        →
      SmallBallSupBound (fun _ : Unit => q.Ω) m (C * η) e := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_directionalBasic_centerFrame_le m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_frameJet_chart_le (T := Unit) m 1
  refine ⟨C₂ * C₁, by positivity, fun q η e he c z hz => ?_⟩
  have h₃ := h₁ q e (z.1, joinedHyperboloidBoost z.2 (-c)) (Λ := η) fun b hb => by
    have h := he ⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩ (z.1, joinedHyperboloidBoost z.2 (-c))
    change |(derivationWord q.ballField (List.ofFn b.get) e : Cell → ℝ) _| ≤ η at h
    rwa [List.ofFn_get] at h
  have h₄ : smallJet (smallPoint z) (smallBallField fun _ : Unit => q.Ω) m (smallChart c e) ≤
      smallFrameJet (smallPoint z) (smallBallField fun _ : Unit => q.Ω) (smallBallFrame q.Ω) m
        (smallChart c e) := Finset.single_le_sum (f := fun k => smallJet (smallPoint z)
          (smallBallField fun _ : Unit => q.Ω) m (smallBallFrame q.Ω k (smallChart c e)))
            (fun _ _ => smallJet_nonneg _ _ _ _) (Finset.mem_univ none)
  refine h₄.trans ((h₂ (fun _ => q.Ω) q.Ω z.1 c z.2 hz e).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ hC₂

end BallSide

section Norm

/-- The outer norm of order `m` of the calculus is at most a constant times the directional outer
norm of order `m + 1`. -/
theorem directionalBasic_orderNorm_le (m : ℕ) (F : Smooth) :
    q.directionalBasicCalculus.orderNorm (q.orderOuter none) m F ≤
      JoinedOuterCalculus.smallCount Line m * (7 * q.lineOuterNorm (m + 1) F) := by
  set d := q.directionalBasicCalculus with hd
  set V := q.lineOuterNorm (m + 1) F with hV
  have hV₀ : 0 ≤ V := q.lineOuterNorm_nonneg _ _
  have hword {n : ℕ} {b : List Line} (h : n + b.length ≤ m + 1) :
      q.orderOuter none (q.lineOrdered n b F) ≤ V := q.lineOrdered_le (q.orderOuter none) h F
  have hletter (n : ℕ) (j : Line) (b : List Line) : d.D n (d.Y j (d.W b F)) =
      q.lineOrdered n (j :: b) F := q.directionalBasicCalculus_ordered n (j :: b) F
  refine d.orderNorm_le_of_terms (by positivity) fun n b hb => ?_
  have h₁ : q.orderOuter none (d.D n (d.W b F)) ≤ V := by
    rw [hd, directionalBasicCalculus_ordered]
    exact hword (by omega)
  have h₂ : q.orderOuter none (d.D (n + 1) (d.W b F)) ≤ V := by
    rw [hd, directionalBasicCalculus_ordered]
    exact hword (by omega)
  have h₃ : q.orderOuter none (d.D n (d.D₀ (d.W b F))) ≤ V := by
    have h₄ : d.D₀ (d.W b F) = d.Y (Sum.inl ()) (d.W b F) := by
      rw [JoinedOuterCalculus.D₀_apply, Fintype.sum_sum_type]
      change ∑ i : Unit, (1 : ℝ) • d.Y (Sum.inl i) (d.W b F) + ∑ r : Fin 3, (0 : ℝ) • _ = _
      simp
    rw [h₄, hletter]
    exact hword (by rw [List.length_cons]; omega)
  have h₄ (j : Line) : |d.rot j| * q.orderOuter none (d.D n (d.Y j (d.W b F))) ≤ V := by
    rw [hletter]
    have h₅ : |d.rot j| ≤ 1 := by
      rcases j with - | r
      · change |(0 : ℝ)| ≤ 1
        rw [abs_zero]
        exact zero_le_one
      · change |(1 : ℝ)| ≤ 1
        rw [abs_one]
    refine (mul_le_of_le_one_left (apply_nonneg _ _) h₅).trans (hword ?_)
    rw [List.length_cons]
    omega
  rw [JoinedOuterCalculus.orderTerm]
  have h₅ := Finset.sum_le_card_nsmul Finset.univ _ V fun j _ => h₄ j
  have h₆ : Fintype.card Line = 4 := by simp
  rw [Finset.card_univ, h₆, nsmul_eq_mul] at h₅
  push_cast at h₅
  linarith only [h₁, h₂, h₃, h₅]

end Norm

end JoinedParams

end NLW
