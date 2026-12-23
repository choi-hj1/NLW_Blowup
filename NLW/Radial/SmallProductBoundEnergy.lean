module

public import NLW.Radial.SmallProductBoundPoint
public import NLW.Radial.SmallProductBoundBall

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy on the ball in terms of the norm of the joined fields

Proposition 5.8, (5.43). The energy of order `m` on the ball used in the product estimates, with
derivatives in charts centered at the points, is at most a constant times the square of the norm
`𝒳_m`. The outer norm of the ordered derivatives of a joined field is also at most a constant times
`𝒳_m`.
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
local notation "Frame" => Option (Option (Fin 3))

/-- The square integral of a finite sum of functions on the ball. -/
theorem JoinedParams.smallBallSq_sum_le (q : JoinedParams) (i : Option UnitSphere) {ι : Type*}
    [Fintype ι] (f : ι → Ball) {C : ℝ} {F : (ℝ × ℝ) → Space → ℝ}
    (hF : ∀ θ x, 0 ≤ F θ x) (h : ∀ θ x, F θ x ≤ C * ∑ a, |(f a : Cell → ℝ) (θ, x)|) :
    smallBallSq (q.ballWeight i) q.xiCut (fun θ x => ENNReal.ofReal (F θ x ^ 2)) ≤
      ENNReal.ofReal (((Fintype.card ι + 1) * C * ∑ a, q.orderBall i (f a)) ^ 2) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have hf (a : ι) : Continuous (f a : Cell → ℝ) := (joinedSmoothAlgebra_contDiff (f a)).continuous
  have hpoint (θ : ℝ × ℝ) (x : Space) : ENNReal.ofReal (F θ x ^ 2) ≤
      ∑ a, ENNReal.ofReal (C ^ 2 * N) * ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) := by
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (hF θ x) (h θ x) 2).trans ?_)
    have h₁ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
      (fun a => |(f a : Cell → ℝ) (θ, x)|)
    simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h₁
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg C)
  have hmono : smallBallSq (q.ballWeight i) q.xiCut (fun θ x => ENNReal.ofReal (F θ x ^ 2)) ≤
      ∑ a, ENNReal.ofReal (C ^ 2 * N) * smallBallSq (q.ballWeight i) q.xiCut
        (fun θ x => ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2)) := by
    unfold smallBallSq
    refine (lintegral_mono fun x => mul_le_mul_right (lintegral_mono fun θ => hpoint θ x) _).trans ?_
    have hm (a : ι) : Measurable fun y : Cell => ENNReal.ofReal ((f a : Cell → ℝ) y ^ 2) :=
      ((hf a).pow 2).measurable.ennreal_ofReal
    have hw : Measurable fun x => ENNReal.ofReal (q.ballWeight i x) :=
      (q.measurable_ballWeight i).ennreal_ofReal
    have hin (x : Space) : ENNReal.ofReal (q.ballWeight i x) * ∫⁻ θ, ∑ a, ENNReal.ofReal (C ^ 2 * N) *
        ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) ∂smallTorusMeasure =
        ∑ a, ENNReal.ofReal (C ^ 2 * N) * (ENNReal.ofReal (q.ballWeight i x) *
          ∫⁻ θ, ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) ∂smallTorusMeasure) := by
      have h₁ (a : ι) : Measurable fun θ : ℝ × ℝ => ENNReal.ofReal (C ^ 2 * N) *
          ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) :=
        ((hm a).comp measurable_prodMk_right).const_mul _
      rw [lintegral_finsetSum _ fun a _ => h₁ a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    simp only [hin]
    have h₂ (a : ι) : Measurable fun x : Space => ENNReal.ofReal (C ^ 2 * N) *
        (ENNReal.ofReal (q.ballWeight i x) *
          ∫⁻ θ, ENNReal.ofReal ((f a : Cell → ℝ) (θ, x) ^ 2) ∂smallTorusMeasure) :=
      (hw.mul (hm a).lintegral_prod_left').const_mul _
    rw [lintegral_finsetSum _ fun a _ => h₂ a]
    exact Finset.sum_le_sum fun a _ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le
  refine hmono.trans ?_
  simp only [← q.ofReal_orderBall_sq i]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₀ (a : ι) : 0 ≤ q.orderBall i (f a) := apply_nonneg _ _
  have h₂ : ∑ a, q.orderBall i (f a) ^ 2 ≤ (∑ a, q.orderBall i (f a)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => h₀ a
  have h₃ : N ≤ (N + 1) ^ 2 := by nlinarith only [hN₀]
  calc
    _ ≤ C ^ 2 * (N + 1) ^ 2 * (∑ a, q.orderBall i (f a)) ^ 2 := by gcongr
    _ = _ := by ring

/-- Proposition 5.8, (5.43). The energy of order `m` on the ball is at most a constant times the
square of the norm `𝒳_m`. The constant depends only on `m`. -/
theorem exists_smallBallEnergy_le_fieldNorm (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : JoinedParams)
    (i₀ i : Option UnitSphere) (z : q.fieldSpace),
      smallBallEnergy smallCoordinates q.Ω (q.ballWeight i) q.xiCut m (z : Ball × Smooth).1 ≤
        ENNReal.ofReal ((C * q.fieldNorm i (q.fieldJet m i₀ z)) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_smallCenterFrameJet_le_words (Fin 2) m
  refine ⟨(Fintype.card (JoinedLinearBallIndex m) + 1) * C, by positivity, fun q i₀ i z => ?_⟩
  set g := (z : Ball × Smooth).1
  have hslot (k : Frame) (f : Ball) : smallFieldFrame q.ε q.Ω k f = q.ballComponent k f := by
    rcases k with - | - | r <;> rfl
  have hpoint (θ : ℝ × ℝ) (x : Space) : smallCenterFrameJet smallCoordinates q.Ω m g (θ, x) ≤
      C * ∑ a : JoinedLinearBallIndex m, |(a.1.map joinedLinearBallLetter (q.ballComponent a.2 g) :
        Cell → ℝ) (θ, x)| := by
    refine h smallCoordinates q.Ω q.eps_pos q.eps_lt_one.le g (θ, x) fun k b hb => ?_
    have h₁ := Finset.single_le_sum (f := fun a : JoinedLinearBallIndex m =>
      |(a.1.map joinedLinearBallLetter (q.ballComponent a.2 g) : Cell → ℝ) (θ, x)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨⟨b.length, Nat.lt_succ_of_le hb⟩, b.get⟩, k))
    refine le_trans (le_of_eq ?_) h₁
    rw [hslot, ballFieldWord_eq_derivationWord]
    change |(derivationWord (ballFrameLetter ballCoordinate) b _ : Cell → ℝ) _| =
      |(derivationWord joinedLinearBallLetter (List.ofFn b.get) _ : Cell → ℝ) _|
    rw [List.ofFn_get, ballFrameLetter_ballCoordinate]
  have h₂ := q.smallBallSq_sum_le i (fun a : JoinedLinearBallIndex m =>
    a.1.map joinedLinearBallLetter (q.ballComponent a.2 g))
      (F := fun θ x => smallCenterFrameJet smallCoordinates q.Ω m g (θ, x))
        (fun θ x => smallCenterFrameJet_nonneg _ _ _ _ _) hpoint
  rw [smallBallEnergy_eq]
  refine h₂.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)) (mul_le_mul_of_nonneg_left ?_
      (by positivity)) 2))
  rw [q.fieldNorm_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _)

section Comparison

/-- A word which contains a rotation is a shorter word applied to a rotation. -/
private theorem exists_rotation_back (S : ℝ) {w : List Letters} (hw : ∃ r : Fin 3, Sum.inr r ∈ w) :
    ∃ (r : Fin 3) (w' : List Letters), w'.length + 1 = w.length ∧ ∀ a : Smooth,
      derivationWord (joinedSmoothLetter S) w a =
        derivationWord (joinedSmoothLetter S) w' (joinedSmoothLetter S (Sum.inr r) a) := by
  induction w with
  | nil => simp at hw
  | cons j b ih =>
    by_cases hb : ∃ r : Fin 3, Sum.inr r ∈ b
    · obtain ⟨r, w', h₁, h₂⟩ := ih hb
      refine ⟨r, j :: w', by simp [h₁], fun a => ?_⟩
      rw [derivationWord_cons, h₂, derivationWord_cons]
    · obtain ⟨r, hr⟩ := hw
      have hj : j = Sum.inr r := by
        rcases List.mem_cons.1 hr with h | h
        · exact h.symm
        · exact absurd ⟨r, h⟩ hb
      subst hj
      refine ⟨r, b, by simp, fun a => ?_⟩
      rw [derivationWord_cons]
      clear ih hr
      induction b with
      | nil => rfl
      | cons k b ih =>
        obtain ⟨i, rfl⟩ : ∃ i, k = Sum.inl i := by
          rcases k with i | s
          · exact ⟨i, rfl⟩
          · exact absurd ⟨s, List.mem_cons_self⟩ hb
        rw [derivationWord_cons, joinedSmoothLetter_torus, ih fun ⟨s, hs⟩ =>
          hb ⟨s, List.mem_cons_of_mem _ hs⟩, derivationWord_cons]

private theorem ordered_eq_word (S : ℝ) (n : ℕ) (b : List Letters) (u : Smooth) :
    derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter S) b u) =
      derivationWord (joinedLinearOrderLetter S) (List.replicate n none ++ b.map some) u := by
  induction n with
  | zero =>
    induction b with
    | nil => rfl
    | cons j b ih => exact congrArg (joinedSmoothLetter S j) ih
  | succ n ih => exact congrArg joinedSmoothRadial ih

/-- The norm of order `m` of the ordered derivatives is at most a constant times the outer part of
the norm `𝒳_m`. -/
theorem JoinedParams.orderNorm_le_components (q : JoinedParams) (P₁ : Smooth) (τ : ℝ)
    (N : Seminorm ℝ Smooth) (m : ℕ) (F : Smooth) : (q.calculus P₁ τ).orderNorm N m F ≤
      JoinedOuterCalculus.smallCount Letters m * (8 *
        ∑ k, smallJet N (joinedLinearOrderLetter q.S) m (q.outerComponent k F)) := by
  set d := q.calculus P₁ τ with hd
  set V := ∑ k, smallJet N (joinedLinearOrderLetter q.S) m (q.outerComponent k F) with hV
  have hterm (k : Option Frame) :
      smallJet N (joinedLinearOrderLetter q.S) m (q.outerComponent k F) ≤ V :=
    Finset.single_le_sum (f := fun k => smallJet N (joinedLinearOrderLetter q.S) m
      (q.outerComponent k F)) (fun _ _ => smallJet_nonneg _ _ _ _) (Finset.mem_univ k)
  have hV₀ : 0 ≤ V := (smallJet_nonneg _ _ _ _).trans (hterm none)
  have hword (k : Option Frame) {n : ℕ} {b : List Letters} (h : n + b.length ≤ m) :
      N (derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
        (q.outerComponent k F))) ≤ V := by
    rw [ordered_eq_word]
    refine (word_le_smallJet N _ _ ?_ _).trans (hterm k)
    rwa [List.length_append, List.length_replicate, List.length_map]
  refine d.orderNorm_le_of_terms (by positivity) fun n b hb => ?_
  have h₁ : N (d.D n (d.W b F)) ≤ V := hword none hb
  have h₂ : N (d.D (n + 1) (d.W b F)) ≤ V := by
    refine le_trans (le_of_eq (congrArg N ?_)) (hword (some none) hb)
    change derivationPower joinedSmoothRadial (n + 1) (derivationWord (joinedSmoothLetter q.S) b F) =
      derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
        (joinedSmoothRadial F))
    have h (b : List Letters) : derivationWord (joinedSmoothLetter q.S) b (joinedSmoothRadial F) =
        joinedSmoothRadial (derivationWord (joinedSmoothLetter q.S) b F) :=
      derivationWord_comm (f := joinedSmoothRadial.toLinearMap)
        (fun j a => (d.dx_Y j a).symm) b F
    rw [h]
    clear hb h₁
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg joinedSmoothRadial ih
  have h₃ : N (d.D n (d.D₀ (d.W b F))) ≤ V := by
    refine le_trans (le_of_eq (congrArg N ?_)) (hword (some (some none)) hb)
    rw [← d.W_D₀, (smallJoinedLetters_calculus q P₁ τ).time]
    rfl
  have h₄ (j : Letters) : |d.rot j| * N (d.D n (d.Y j (d.W b F))) ≤ V := by
    rcases j with i | r
    · rw [(smallJoinedLetters_calculus q P₁ τ).rot_torus, abs_zero, zero_mul]
      exact hV₀
    · rw [(smallJoinedLetters_calculus q P₁ τ).rot_rotation, abs_one, one_mul]
      obtain ⟨s, w, hw, h⟩ := exists_rotation_back q.S (w := Sum.inr r :: b) ⟨r, List.mem_cons_self⟩
      rw [List.length_cons] at hw
      refine le_trans (le_of_eq (congrArg N ?_)) (hword (some (some (some s))) (n := n) (b := w)
        (by omega))
      exact congrArg (derivationPower joinedSmoothRadial n) (h F)
  rw [JoinedOuterCalculus.orderTerm]
  have h₅ := Finset.sum_le_card_nsmul Finset.univ _ V fun j _ => h₄ j
  have h₆ : Fintype.card Letters = 5 := by simp
  rw [Finset.card_univ, h₆, nsmul_eq_mul] at h₅
  push_cast at h₅
  linarith only [h₁, h₂, h₃, h₅]

/-- The outer norm of order `m` of a joined field is at most a constant times `𝒳_m`. -/
theorem JoinedParams.orderNorm_le_fieldNorm (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) (m : ℕ)
    (i₀ i : Option UnitSphere) (z : q.fieldSpace) :
    (q.calculus P₁ τ).orderNorm (q.orderOuter i) m (z : Ball × Smooth).2 ≤
      JoinedOuterCalculus.smallCount Letters m * (8 * q.fieldNorm i (q.fieldJet m i₀ z)) := by
  refine (q.orderNorm_le_components P₁ τ (q.orderOuter i) m _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (JoinedOuterCalculus.smallCount_nonneg _ m))
  rw [q.fieldNorm_eq]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)

end Comparison

end NLW
