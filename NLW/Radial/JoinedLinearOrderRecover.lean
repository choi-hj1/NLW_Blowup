module

public import NLW.Radial.JoinedLinearOrderNorm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer part of the norm of a joined field from the ordered derivatives

Proposition 5.8, step 2 of the proof. On the outer interval the words in `∂_x`, the torus
derivatives and the scaled rotations of the components `F, F_x, D₀ F, X_i F` (`D₀` is `∂_Ω` in the
paper) are combinations of the ordered derivatives in `orderNorm`, since `∂_x` commutes with the
other fields and the commutator of two scaled rotations is `ε / J` times the third. Hence, for `J /
ε ≥ 1`, the outer part of the norm `𝒳_m` is at most a constant, which depends only on `m`, times
`orderNorm`.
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

variable {S : ℝ}

/-- The words in all the outer fields with the radial derivatives in front. -/
theorem joinedLinearOrder_word_eq (w : List (Option Letters)) : ∃ (n : ℕ) (b : List Letters),
    n + b.length = w.length ∧ ∀ u : Smooth, derivationWord (joinedLinearOrderLetter S) w u =
      derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter S) b u) := by
  induction w with
  | nil => exact ⟨0, [], rfl, fun _ => rfl⟩
  | cons j w ih =>
    obtain ⟨n, b, hn, h⟩ := ih
    rcases j with _ | j
    · refine ⟨n + 1, b, by rw [List.length_cons, ← hn]; omega, fun u => ?_⟩
      exact congrArg joinedSmoothRadial (h u)
    · refine ⟨n, j :: b, by rw [List.length_cons, List.length_cons, ← hn]; omega, fun u => ?_⟩
      refine (congrArg (joinedSmoothLetter S j) (h u)).trans ?_
      exact (derivationPower_comm (f := (joinedSmoothLetter S j).toLinearMap)
        (joinedSmoothRadial_letter S j) n _).symm

/-- A letter past a scaled rotation. -/
private theorem letter_rotation (hS : 1 ≤ S) (c : Letters) (l : Fin 3) : ∃ (s : ℝ) (l' : Fin 3),
    |s| ≤ 1 ∧ ∀ F : Smooth, joinedSmoothLetter S c (joinedSmoothLetter S (Sum.inr l) F) =
      joinedSmoothLetter S (Sum.inr l) (joinedSmoothLetter S c F) +
        s • joinedSmoothLetter S (Sum.inr l') F := by
  have hi : |S⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans hS))]
    exact inv_le_one_of_one_le₀ hS
  rcases c with k | k
  · refine ⟨0, 0, by simp, fun F => ?_⟩
    rw [zero_smul, add_zero]
    exact (joinedSmoothLetter_torus S k (Sum.inr l) F).symm
  · obtain rfl | rfl | rfl : l = k ∨ l = k + 1 ∨ k = l + 1 := by
      fin_cases k <;> fin_cases l <;> simp
    · exact ⟨0, 0, by simp, fun F => by rw [zero_smul, add_zero]⟩
    · exact ⟨-S⁻¹, k + 2, by rwa [abs_neg], fun F => by
        rw [← joinedSmoothLetter_rotation_comm, add_sub_cancel]⟩
    · refine ⟨S⁻¹, l + 2, hi, fun F => ?_⟩
      have h := joinedSmoothLetter_rotation_comm S l F
      rw [neg_smul, ← neg_eq_iff_eq_neg, neg_sub] at h
      rw [← h, add_sub_cancel]

/-- A tangential word of a scaled rotation from scaled rotations of tangential words. -/
private theorem word_rotation_le (hS : 1 ≤ S) (p : Seminorm ℝ Smooth) (b : List Letters) :
    ∀ (F : Smooth) {Q : ℝ}, (∀ b' : List Letters, b'.length ≤ b.length → ∀ l : Fin 3,
      p (joinedSmoothLetter S (Sum.inr l) (derivationWord (joinedSmoothLetter S) b' F)) ≤ Q) →
      ∀ l : Fin 3, p (derivationWord (joinedSmoothLetter S) b (joinedSmoothLetter S (Sum.inr l) F)) ≤
        2 ^ b.length * Q := by
  induction b using List.reverseRecOn with
  | nil =>
    intro F Q h l
    rw [List.length_nil, pow_zero, one_mul]
    exact h [] le_rfl l
  | append_singleton b c ih =>
    intro F Q h l
    have hlen : (b ++ [c]).length = b.length + 1 := by simp
    rw [hlen] at h
    obtain ⟨s, l', hs, hc⟩ := letter_rotation hS c l
    have h₁ : derivationWord (joinedSmoothLetter S) (b ++ [c]) (joinedSmoothLetter S (Sum.inr l) F) =
        derivationWord (joinedSmoothLetter S) b (joinedSmoothLetter S (Sum.inr l)
          (joinedSmoothLetter S c F)) +
        s • derivationWord (joinedSmoothLetter S) b (joinedSmoothLetter S (Sum.inr l') F) := by
      rw [derivationWord_append, ← map_smul, ← map_add, ← hc]
      rfl
    have h₂ := ih (joinedSmoothLetter S c F) (Q := Q) (fun b' hb' k => by
      have h₃ := h (b' ++ [c]) (by simpa using hb') k
      rwa [derivationWord_append] at h₃) l
    have h₄ := ih F (Q := Q) (fun b' hb' k => h b' (by omega) k) l'
    rw [h₁, hlen, pow_succ]
    refine (map_add_le_add p _ _).trans ?_
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    have h₅ := mul_le_mul hs h₄ (apply_nonneg _ _) zero_le_one
    linarith only [h₂, h₅]

/-- One ordered term is at most the norm of order `m`. -/
private theorem orderTerm_le {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]
    (d : JoinedOuterCalculus J A) (N : Seminorm ℝ A) (F : A) {m n : ℕ} {b : List J}
    (h : n + b.length ≤ m) : d.orderTerm N F n b ≤ d.orderNorm N m F := by
  have hS : ∀ l k, 0 ≤ joinedWordSum (d.orderTerm N F) l k :=
    joinedWordSum_nonneg (d.orderTerm_nonneg N F)
  have h₁ : d.orderTerm N F n b ≤ joinedWordSum (d.orderTerm N F) n b.length := by
    have h₂ := Finset.single_le_sum (f := fun w : Fin b.length → J => d.orderTerm N F n (List.ofFn w))
      (fun _ _ => d.orderTerm_nonneg N F _ _) (Finset.mem_univ b.get)
    rwa [List.ofFn_get] at h₂
  refine h₁.trans ((le_joinedOrderSum hS n b.length).trans ?_)
  exact Finset.single_le_sum (f := fun i => joinedOrderSum (joinedWordSum (d.orderTerm N F)) i)
    (fun _ _ => joinedOrderSum_nonneg hS _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- Every word of length at most `m` of a component on the outer interval. -/
private theorem outer_word_le (q : JoinedParams) (hS : 1 ≤ q.S) (N : Seminorm ℝ Smooth) (F : Smooth)
    {m : ℕ} (w : List (Option Letters)) (hw : w.length ≤ m) (k : Option (Option (Option (Fin 3)))) :
    N (derivationWord (joinedLinearOrderLetter q.S) w (q.outerComponent k F)) ≤
      2 ^ m * (q.calculus 0 0).orderNorm N m F := by
  obtain ⟨n, b, hn, h⟩ := joinedLinearOrder_word_eq (S := q.S) w
  rw [h]
  set d := q.calculus 0 0
  have hX := JoinedOuterCalculus.orderNorm_nonneg d N m F
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hone {x : ℝ} (hx : x ≤ d.orderNorm N m F) : x ≤ 2 ^ m * d.orderNorm N m F :=
    hx.trans (le_mul_of_one_le_left hX h2)
  have hterm := orderTerm_le d N F (m := m) (n := n) (b := b) (by omega)
  have hsum (n : ℕ) (b : List Letters) :
      0 ≤ ∑ j, |d.rot j| * N (d.D n (d.Y j (d.W b F))) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (apply_nonneg _ _)
  have h₀ (n : ℕ) (b : List Letters) := apply_nonneg N (d.D n (d.W b F))
  have h₁ (n : ℕ) (b : List Letters) := apply_nonneg N (d.D (n + 1) (d.W b F))
  have h₂ (n : ℕ) (b : List Letters) := apply_nonneg N (d.D n (d.D₀ (d.W b F)))
  unfold JoinedOuterCalculus.orderTerm at hterm
  have hfour {x₀ x₁ x₂ x₃ X : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
      (hx : x₀ + x₁ + x₂ + x₃ ≤ X) : x₀ ≤ X ∧ x₁ ≤ X ∧ x₂ ≤ X ∧ x₃ ≤ X := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hx₀, hx₁, hx₂, hx₃, hx]
  obtain ⟨t₀, t₁, t₂, -⟩ := hfour (h₀ n b) (h₁ n b) (h₂ n b) (hsum n b) hterm
  rcases k with _ | _ | _ | l
  · exact hone t₀
  · have hc : derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
        (joinedSmoothRadial F)) = d.D (n + 1) (d.W b F) := by
      refine (congrArg _ (d.dx_W b F)).trans ?_
      exact (derivationPower_succ' _ _ _).symm
    change N (derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
      (joinedSmoothRadial F))) ≤ _
    rw [hc]
    exact hone t₁
  · have hD : q.outerComponent (some (some none)) F = d.D₀ F := by
      have h := congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T F) (q.calculus_frame 0 0 (some none))
      exact h.symm
    have hc : derivationPower joinedSmoothRadial n (derivationWord (joinedSmoothLetter q.S) b
        (q.outerComponent (some (some none)) F)) = d.D n (d.D₀ (d.W b F)) := by
      rw [hD]
      exact congrArg _ (d.W_D₀ b F)
    rw [hc]
    exact hone t₂
  · have h₃ := word_rotation_le hS (N.comp (derivationPower joinedSmoothRadial n)) b F
      (Q := d.orderNorm N m F) (fun b' hb' l => by
        have h₄ := orderTerm_le d N F (m := m) (n := n) (b := b') (by omega)
        unfold JoinedOuterCalculus.orderTerm at h₄
        have h₅ := Finset.single_le_sum
          (f := fun j => |d.rot j| * N (d.D n (d.Y j (d.W b' F))))
          (fun _ _ => mul_nonneg (abs_nonneg _) (apply_nonneg _ _)) (Finset.mem_univ (Sum.inr l))
        have h₆ : |d.rot (Sum.inr l)| = 1 := abs_one
        rw [h₆, one_mul] at h₅
        exact h₅.trans (hfour (h₀ n b') (h₁ n b') (h₂ n b') (hsum n b') h₄).2.2.2) l
    refine le_trans h₃ (mul_le_mul_of_nonneg_right ?_ hX)
    exact pow_le_pow_right₀ one_le_two (by omega)

/-- For `J / ε ≥ 1` and every seminorm the sum over the components `F, F_x, D₀ F, X_i F` of the
derivatives of order at most `m` is at most a constant, which depends only on `m`, times the ordered
norm of `F`. -/
theorem exists_outer_norm_le (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams), 1 ≤ q.S →
    ∀ (N : Seminorm ℝ Smooth) (F : Smooth),
      ∑ k, smallJet N (joinedLinearOrderLetter q.S) m (q.outerComponent k F) ≤
        C * (q.calculus 0 0).orderNorm N m F := by
  let W := JoinedLinearWord (Option Letters) m
  let I := Option (Option (Option (Fin 3)))
  refine ⟨1 + Fintype.card I * (Fintype.card W * 2 ^ m), le_add_of_nonneg_right (by positivity),
    fun q hS N F => ?_⟩
  have hX := JoinedOuterCalculus.orderNorm_nonneg (q.calculus 0 0) N m F
  have h₁ (k : I) : smallJet N (joinedLinearOrderLetter q.S) m (q.outerComponent k F) ≤
      Fintype.card W * (2 ^ m * (q.calculus 0 0).orderNorm N m F) := by
    rw [smallJet_eq_sum_words]
    refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => outer_word_le q hS N F (List.ofFn w.2)
      (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 w.1.2) k).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => h₁ k).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul]
  linarith only [hX, show (1 + Fintype.card I * (Fintype.card W * 2 ^ m : ℝ)) *
    (q.calculus 0 0).orderNorm N m F = (q.calculus 0 0).orderNorm N m F +
      Fintype.card I * (Fintype.card W * (2 ^ m * (q.calculus 0 0).orderNorm N m F)) by ring]

end NLW
