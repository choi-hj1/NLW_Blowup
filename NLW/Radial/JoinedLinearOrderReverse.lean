module

public import NLW.Radial.JoinedLinearOrderSource
import NLW.Radial.SmallProductTransferSum

import all NLW.Radial.JoinedLinearOrderRecover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ordered derivatives from the norm of a joined field

Proposition 5.8, step 2 of the proof. The ordered outer norm of order `m`, in which the frame is
applied after the tangential words, and the ball part of the norm are at most a constant, which
depends only on `m`, times the norm `𝒳_m`, in which the frame is applied first, if `J / ε ≥ 1`.
Together with `exists_fieldNorm_le` the two norms are equivalent for `J / ε ≥ 1`.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- A scaled rotation of a tangential word from tangential words of scaled rotations. -/
private theorem rotation_word_le {S : ℝ} (hS : 1 ≤ S) (F : Smooth) (b : List Letters) :
    ∀ (p : Seminorm ℝ Smooth) {Q : ℝ}, (∀ b' : List Letters, b'.length ≤ b.length → ∀ l : Fin 3,
      p (derivationWord (joinedSmoothLetter S) b' (joinedSmoothLetter S (Sum.inr l) F)) ≤ Q) →
      ∀ l : Fin 3, p (joinedSmoothLetter S (Sum.inr l) (derivationWord (joinedSmoothLetter S) b F)) ≤
        2 ^ b.length * Q := by
  induction b with
  | nil =>
    intro p Q h l
    rw [List.length_nil, pow_zero, one_mul]
    exact h [] le_rfl l
  | cons c b ih =>
    intro p Q h l
    rw [List.length_cons] at h
    obtain ⟨s, l', hs, hc⟩ := letter_rotation hS c l
    set u := derivationWord (joinedSmoothLetter S) b F
    have h₁ : joinedSmoothLetter S (Sum.inr l) (joinedSmoothLetter S c u) =
        joinedSmoothLetter S c (joinedSmoothLetter S (Sum.inr l) u) -
          s • joinedSmoothLetter S (Sum.inr l') u := by
      rw [hc, add_sub_cancel_right]
    have h₂ := ih (p.comp (joinedSmoothLetter S c).toLinearMap) (Q := Q)
      (fun b' hb' k => h (c :: b') (by rw [List.length_cons]; omega) k) l
    have h₄ := ih p (Q := Q) (fun b' hb' k => h b' (by omega) k) l'
    change p (joinedSmoothLetter S (Sum.inr l) (joinedSmoothLetter S c u)) ≤ _
    change p (joinedSmoothLetter S c (joinedSmoothLetter S (Sum.inr l) u)) ≤ _ at h₂
    rw [h₁, List.length_cons, pow_succ]
    refine (map_sub_le_add p _ _).trans ?_
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    have h₅ := mul_le_mul hs h₄ (apply_nonneg _ _) zero_le_one
    linarith only [h₂, h₅]

/-- An ordered derivative is a word in all the outer fields. -/
private theorem ordered_eq_word (S : ℝ) (n : ℕ) (b : List Letters) (u : Smooth) :
    derivationWord (joinedLinearOrderLetter S) (List.replicate n none ++ b.map some) u =
      derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter S) b u) := by
  induction n with
  | zero =>
    rw [List.replicate_zero, List.nil_append]
    induction b with
    | nil => rfl
    | cons j b ih => exact congrArg (joinedSmoothLetter S j) ih
  | succ n ih => exact congrArg joinedSmoothRadial ih

/-- The ordered outer norm from the norms of the components. -/
private theorem exists_orderNorm_le_components (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams), 1 ≤ q.S →
    ∀ (N : Seminorm ℝ Smooth) (F : Smooth), (q.calculus 0 0).orderNorm N m F ≤
      C * ∑ k, smallJet N (joinedLinearOrderLetter q.S) m (q.outerComponent k F) := by
  have hcount := JoinedOuterCalculus.smallCount_nonneg Letters m
  refine ⟨1 + JoinedOuterCalculus.smallCount Letters m * (3 + 3 * 2 ^ m),
    le_add_of_nonneg_right (by positivity), fun q hS N F => ?_⟩
  set d := q.calculus 0 0
  set Z := ∑ k, smallJet N (joinedLinearOrderLetter q.S) m (q.outerComponent k F) with hZ
  have hZ₀ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _
  have hword (k : Option (Option (Option (Fin 3)))) {n : ℕ} {b : List Letters} (hb : n + b.length ≤ m) :
      N (derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
        (q.outerComponent k F))) ≤ Z := by
    rw [← ordered_eq_word]
    refine (word_le_smallJet N _ _ (by simpa using hb) _).trans ?_
    exact Finset.single_le_sum (f := fun k => smallJet N (joinedLinearOrderLetter q.S) m
      (q.outerComponent k F)) (fun _ _ => smallJet_nonneg _ _ _ _) (Finset.mem_univ k)
  have hterm (n : ℕ) (b : List Letters) (hb : n + b.length ≤ m) :
      d.orderTerm N F n b ≤ (3 + 3 * 2 ^ m) * Z := by
    have h₀ : N (d.D n (d.W b F)) ≤ Z := hword none hb
    have h₁ : N (d.D (n + 1) (d.W b F)) ≤ Z := by
      have h := hword (some none) hb
      have hc : derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
          (joinedSmoothRadial F)) = d.D (n + 1) (d.W b F) :=
        (congrArg _ (d.dx_W b F)).trans (derivationPower_succ' _ _ _).symm
      rw [← hc]
      exact h
    have h₂ : N (d.D n (d.D₀ (d.W b F))) ≤ Z := by
      have h := hword (some (some none)) hb
      have hD : q.outerComponent (some (some none)) F = d.D₀ F :=
        (congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T F) (q.calculus_frame 0 0 (some none))).symm
      have hc : derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
          (q.outerComponent (some (some none)) F)) = d.D n (d.D₀ (d.W b F)) := by
        rw [hD]
        exact congrArg _ (d.W_D₀ b F)
      rwa [← hc]
    have h₃ (l : Fin 3) : N (d.D n (d.Y (Sum.inr l) (d.W b F))) ≤ 2 ^ m * Z := by
      refine (rotation_word_le hS F b (N.comp (derivationPower joinedSmoothRadial n)) (Q := Z)
        (fun b' hb' l => hword (some (some (some l))) (by omega)) l).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hZ₀
    have hrot : ∑ j, |d.rot j| * N (d.D n (d.Y j (d.W b F))) =
        ∑ l : Fin 3, N (d.D n (d.Y (Sum.inr l) (d.W b F))) := by
      rw [Fintype.sum_sum_type]
      have h₄ (k : Fin 2) : |d.rot (Sum.inl k)| = 0 := abs_zero
      have h₅ (k : Fin 3) : |d.rot (Sum.inr k)| = 1 := abs_one
      simp only [h₄, h₅, zero_mul, one_mul, Finset.sum_const_zero, zero_add]
    have h₆ : ∑ l : Fin 3, N (d.D n (d.Y (Sum.inr l) (d.W b F))) ≤ 3 * (2 ^ m * Z) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun l _ => h₃ l).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    unfold JoinedOuterCalculus.orderTerm
    rw [hrot]
    linarith only [h₀, h₁, h₂, h₆]
  refine (d.orderNorm_le_of_terms (by positivity) hterm).trans ?_
  linarith only [hZ₀, show (1 + JoinedOuterCalculus.smallCount Letters m * (3 + 3 * 2 ^ m)) * Z =
    Z + JoinedOuterCalculus.smallCount Letters m * ((3 + 3 * 2 ^ m) * Z) by ring]

/-- The ball part of the norm is at most the sum of the slots on the ball. -/
private theorem orderBallNorm_le_sum (q : JoinedParams) (i : Option UnitSphere) (m : ℕ) (f : Ball) :
    q.orderBallNorm i m f ≤ ∑ a : JoinedLinearBallIndex m,
      q.orderBall i (a.1.map joinedLinearBallLetter (q.ballComponent a.2 f)) := by
  have hslot (v : Ball) : ‖joinedSmoothToLp (q.ballMeasure_memLp i) v‖ₑ ^ 2 =
      ENNReal.ofReal (q.orderBall i v ^ 2) := by
    rw [ENNReal.ofReal_pow (apply_nonneg _ _), ← ofReal_norm]
    rfl
  refine q.orderBallNorm_le i (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) ?_
  rw [← q.sum_fieldSlots_sq i m f]
  simp only [hslot]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => apply_nonneg _ _)

/-- The ordered outer norm and the ball part of a smooth joined field, for `J / ε ≥ 1`, are at most
a constant depending only on `m` times the norm `𝒳_m`. -/
theorem exists_orderNorm_le_fieldNorm (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams), 1 ≤ q.S →
    ∀ (i₀ i : Option UnitSphere) (z : q.fieldSpace),
      (q.calculus 0 0).orderNorm (q.orderOuter i) m (z : Ball × Smooth).2 +
        q.orderBallNorm i m (z : Ball × Smooth).1 ≤ C * q.fieldNorm i (q.fieldJet m i₀ z) := by
  obtain ⟨C, hC, h⟩ := exists_orderNorm_le_components m
  refine ⟨C, hC, fun q hS i₀ i z => ?_⟩
  have h₁ := h q hS (q.orderOuter i) (z : Ball × Smooth).2
  have h₂ := orderBallNorm_le_sum q i m (z : Ball × Smooth).1
  have h₃ : 0 ≤ ∑ a : JoinedLinearBallIndex m, q.orderBall i (a.1.map joinedLinearBallLetter
      (q.ballComponent a.2 (z : Ball × Smooth).1)) := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  rw [q.fieldNorm_eq, mul_add]
  have h₄ := le_mul_of_one_le_left h₃ hC
  linarith only [h₁, h₂, h₄]

end NLW
