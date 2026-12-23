module

public import NLW.Radial.BallEllipticSlots
public import NLW.Radial.SmallProductTransferJet

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives in centered charts and the words in the frame

Section 5.1. At every point of the ball the derivatives of order at most `n` in the torus directions
`t` and in the chart centered at the point bound the words of length at most `n` in the torus
derivatives and the frame `E_i`. Conversely, for a field `f` the derivatives of order at most `n` of
`f`, `Ω · ∂_Θ f` and the chart gradient of `f` are bounded by the words of length at most `n` of
`f`, `Ω · ∂_Θ f` and `E_i f`. The constants depend only on `n` and on the number of torus
directions.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

universe u

variable {T : Type u} [Fintype T]

section Words

/-- The words in the space directions of a chart. -/
private noncomputable def spaceWord (c : List (Fin 3)) : Ball →ₗ[ℝ] Ball :=
  derivationWord (fun l => smallSpaceField (smallAxis l)) c

private theorem torus_spaceWord (t : ℝ × ℝ) (c : List (Fin 3)) (f : Ball) :
    smallTorusField t (spaceWord c f) = spaceWord c (smallTorusField t f) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change smallTorusField t (smallSpaceField (smallAxis l) (spaceWord c f)) =
      smallSpaceField (smallAxis l) (spaceWord c (smallTorusField t f))
    rw [smallTorusField_space, ih]

omit [Fintype T] in
/-- The torus derivatives of a word can be applied first, before the change of chart. -/
private theorem word_order (t : T → ℝ × ℝ) (b : List (T ⊕ Fin 3)) : ∃ (c : List (Fin 3)) (a : List T),
    a.length + c.length = b.length ∧ ((∃ l, Sum.inr l ∈ b) → 1 ≤ c.length) ∧ ∀ (x : Space) (f : Ball),
      derivationWord (smallBallField t) b (smallChart x f) =
        spaceWord c (smallChart x (ballFieldWord (ballTorusLetter t) a f)) := by
  induction b with
  | nil => exact ⟨[], [], rfl, fun ⟨_, h⟩ => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | cons j b ih =>
    obtain ⟨c, a, hl, hr, h⟩ := ih
    rcases j with i | l
    · refine ⟨c, i :: a, by rw [List.length_cons, List.length_cons, ← hl]; omega, fun ⟨l, hm⟩ =>
        hr ⟨l, (List.mem_cons.1 hm).resolve_left (by simp)⟩, fun x f => ?_⟩
      refine (congrArg (smallTorusField (t i)) (h x f)).trans ?_
      rw [torus_spaceWord]
      exact congrArg (spaceWord c) (smallTorusField_pull _ (t i) _)
    · refine ⟨l :: c, a, by rw [List.length_cons, List.length_cons, ← hl]; omega,
        fun _ => by rw [List.length_cons]; omega, fun x f => ?_⟩
      exact congrArg (smallSpaceField (smallAxis l)) (h x f)

/-- The words in the space directions are values of the iterated derivatives. -/
private theorem spaceWord_apply (c : List (Fin 3)) : ∃ v : Fin c.length → Space, (∀ i, ‖v i‖ ≤ 1) ∧
    ∀ (x : Space) (f : Ball) (z : Cell), (spaceWord c (smallChart x f) : Cell → ℝ) z =
      iteratedFDeriv ℝ c.length (ballBoost x (ballSlice f z.1)) z.2 v := by
  induction c with
  | nil => exact ⟨Fin.elim0, fun i => i.elim0, fun x f z =>
      (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := ballBoost x (ballSlice f z.1)) (x := z.2)
        (Fin.elim0 : Fin 0 → Space)).symm⟩
  | cons l c ih =>
    obtain ⟨v, hv, h⟩ := ih
    refine ⟨Fin.cons (smallAxis l) v, fun i => ?_, fun x f z => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact (norm_smallAxis l).le
      · exact hv i
    · change (smallSpaceField (smallAxis l) (spaceWord c (smallChart x f)) : Cell → ℝ) z = _
      rw [smallSpaceField_apply]
      set F := spaceWord c (smallChart x f)
      have hF : DifferentiableAt ℝ (F : Cell → ℝ) z :=
        ((joinedSmoothAlgebra_contDiff F).differentiable (by simp)) z
      have h₁ : HasFDerivAt (fun w : Space => (F : Cell → ℝ) (z.1, w))
          ((fderiv ℝ (F : Cell → ℝ) z).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Space)) z.2 :=
        HasFDerivAt.comp z.2 (g := (F : Cell → ℝ)) (f := fun w : Space => (z.1, w))
          hF.hasFDerivAt (hasFDerivAt_prodMk_right z.1 z.2)
      have h₂ : (fun w : Space => (F : Cell → ℝ) (z.1, w)) =
          fun w => iteratedFDeriv ℝ c.length (ballBoost x (ballSlice f z.1)) w v :=
        funext fun w => h x f (z.1, w)
      have hg : ContDiff ℝ ∞ (ballBoost x (ballSlice f z.1)) :=
        contDiff_ballBoost x (contDiff_ballSlice f z.1)
      have h₃ : DifferentiableAt ℝ (iteratedFDeriv ℝ c.length (ballBoost x (ballSlice f z.1))) z.2 :=
        (hg.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) z.2
      have h₄ : HasFDerivAt (fun w => iteratedFDeriv ℝ c.length (ballBoost x (ballSlice f z.1)) w v)
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin c.length => Space) ℝ v).comp
            (fderiv ℝ (iteratedFDeriv ℝ c.length (ballBoost x (ballSlice f z.1))) z.2)) z.2 :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin c.length => Space) ℝ v).hasFDerivAt.comp z.2
          h₃.hasFDerivAt
      rw [h₂] at h₁
      have h₅ := congrArg (fun L : Space →L[ℝ] ℝ => L (smallAxis l)) (h₁.unique h₄)
      refine h₅.trans ?_
      change fderiv ℝ (iteratedFDeriv ℝ c.length (ballBoost x (ballSlice f z.1))) z.2 (smallAxis l) v = _
      exact (iteratedFDeriv_succ_apply_left (n := c.length)
        (Fin.cons (smallAxis l) v : Fin (c.length + 1) → Space)).symm

omit [Fintype T] in
/-- A word in a chart at the center is bounded by the mixed derivatives. -/
private theorem center_word_le (t : T → ℝ × ℝ) (b : List (T ⊕ Fin 3)) {f : Ball} {y : Cell} {Λ : ℝ}
    (h : ∀ (a : List T) (j : ℕ), a.length + j = b.length → ((∃ l, Sum.inr l ∈ b) → 1 ≤ j) →
      ‖iteratedFDeriv ℝ j (ballBoost y.2 (ballSlice (ballFieldWord (ballTorusLetter t) a f) y.1)) 0‖ ≤ Λ) :
    |(derivationWord (smallBallField t) b (smallChart y.2 f) : Cell → ℝ) (y.1, 0)| ≤ Λ := by
  obtain ⟨c, a, hl, hr, hw⟩ := word_order t b
  obtain ⟨v, hv, hs⟩ := spaceWord_apply c
  rw [hw, hs]
  refine le_trans ?_ (h a c.length hl hr)
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ v).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => hv i)

end Words

/-- The number of words of length at most `n` in the letters `T ⊕ Fin 3`. -/
private noncomputable def centerCount (T : Type u) [Fintype T] (n : ℕ) : ℝ :=
  (1 + Fintype.card (T ⊕ Fin 3)) ^ n

private theorem smallJet_le_count {I A : Type*} [Fintype I] [CommRing A] [Algebra ℝ A]
    (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) (n : ℕ) : ∀ (f : A) {Λ : ℝ},
      (∀ b : List I, b.length ≤ n → p (derivationWord D b f) ≤ Λ) →
        smallJet p D n f ≤ (1 + Fintype.card I) ^ n * Λ := by
  induction n with
  | zero =>
    intro f Λ h
    rw [pow_zero, one_mul]
    exact h [] le_rfl
  | succ n ih =>
    intro f Λ h
    have hΛ : 0 ≤ Λ := (apply_nonneg p _).trans (h [] (Nat.zero_le _))
    have happ (b : List I) (i : I) : derivationWord D (b ++ [i]) f = derivationWord D b (D i f) := by
      induction b with
      | nil => rfl
      | cons j b ih' => exact congrArg (D j) (ih' )
    have h₁ (i : I) : smallJet p D n (D i f) ≤ (1 + Fintype.card I) ^ n * Λ := ih (D i f) fun b hb => by
      rw [← happ]
      exact h _ (by rw [List.length_append, List.length_singleton]; omega)
    have h₂ : p f ≤ (1 + Fintype.card I) ^ n * Λ := (h [] (Nat.zero_le _)).trans
      (le_mul_of_one_le_left hΛ (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))
    refine (add_le_add h₂ (Finset.sum_le_card_nsmul _ _ _ fun i _ => h₁ i)).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul]
    ring

/-- Section 5.1. The derivatives of order at most `n`, in the chart centered at a point, of `f`, of
`Ω · ∂_Θ f` and of the chart gradient of `f` are bounded by the words of length at most `n` in the
torus derivatives and the frame of `f`, `Ω · ∂_Θ f` and `E_i f` at the point. -/
theorem exists_centerFrameJet_le_words (T : Type u) [Fintype T] (n : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ (t : T → ℝ × ℝ) (Ω : ℝ × ℝ) (f : Ball) (y : Cell) {Λ : ℝ},
      (∀ b : List (T ⊕ Fin 3), b.length ≤ n →
        |(ballFieldWord (ballFrameLetter t) b f : Cell → ℝ) y| ≤ Λ) →
      (∀ b : List (T ⊕ Fin 3), b.length ≤ n →
        |(ballFieldWord (ballFrameLetter t) b (smallTorusField Ω f) : Cell → ℝ) y| ≤ Λ) →
      (∀ i, ∀ b : List (T ⊕ Fin 3), b.length ≤ n →
        |(ballFieldWord (ballFrameLetter t) b (joinedLinearFrame i f) : Cell → ℝ) y| ≤ Λ) →
      smallCenterFrameJet t Ω n f y ≤ C * Λ := by
  obtain ⟨C, hC, hmix⟩ := exists_mixedJet_of_words.{u} n
  have hchoose : ∀ j, ∃ C ≥ (1 : ℝ), ∀ g : Space → ℝ, ContDiff ℝ ∞ g → ∀ (x : Space) (Λ : ℝ),
      BallPointJetLe 0 (ballBoost x g) 0 Λ →
        (∀ i, BallPointJetLe j (ballBoost x (ballFrameDerivative i g)) 0 Λ) →
        BallPointJetLe (j + 1) (ballBoost x g) 0 (C * Λ) := exists_jets_le_of_ballFrameDerivative
  choose G hG hjet using hchoose
  set D := ∑ j ∈ range (n + 1), G j with hD
  have hG₀ (j : ℕ) : 0 ≤ G j := zero_le_one.trans (hG j)
  have hGD {j : ℕ} (hj : j ≤ n) : G j ≤ D :=
    Finset.single_le_sum (fun j _ => hG₀ j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hD₁ : 1 ≤ D := (hG 0).trans (hGD (Nat.zero_le n))
  have hN : 1 ≤ centerCount T n := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine ⟨5 * (centerCount T n * (D * C)), ?_, fun t Ω f y Λ h₀ h₁ h₂ => ?_⟩
  · have := one_le_mul_of_one_le_of_one_le hN (one_le_mul_of_one_le_of_one_le hD₁ hC)
    linarith only [this]
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (h₀ [] (Nat.zero_le _))
  have hCΛ : 0 ≤ C * Λ := mul_nonneg (zero_le_one.trans hC) hΛ
  have hle : C * Λ ≤ D * C * Λ := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left hCΛ hD₁
  have m₀ := hmix h₀
  have m₁ := hmix h₁
  have m₂ (i : Fin 3) := hmix (h₂ i)
  -- the jets of a field with mixed derivatives of order `n`
  have hfield {g : Ball} (hg : BallMixedJetLe t n 0 g y (C * Λ)) :
      smallJet (smallPoint (y.1, 0)) (smallBallField t) n (smallChart y.2 g) ≤
        centerCount T n * (D * C * Λ) :=
    smallJet_le_count _ _ n _ fun b hb => (center_word_le t b (y := y) fun a j ha _ =>
      hg a j (by omega) j le_rfl).trans hle
  have hmixed : BallMixedJetLe t n 1 f y (D * C * Λ) := fun a j ha => by
    have hj : BallPointJetLe (j + 1) (ballBoost y.2 (ballSlice (ballFieldWord (ballTorusLetter t) a f)
        y.1)) 0 (G j * (C * Λ)) := by
      refine hjet j _ (contDiff_ballSlice _ _) y.2 (C * Λ) ((m₀ a j ha).mono (Nat.zero_le _) le_rfl)
        fun i => ?_
      have h₃ := m₂ i a j ha
      rwa [ballTorusWord_comm t fun a f => smallTorusField_frame (t a) i f, ballSlice_frame] at h₃
    refine hj.mono le_rfl ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hGD (by omega)) hCΛ
  rw [smallCenterFrameJet, smallFrameJet]
  refine (Finset.sum_le_card_nsmul _ _ (centerCount T n * (D * C * Λ)) fun k _ => ?_).trans_eq ?_
  · rcases k with _ | _ | l
    · exact hfield m₀
    · have h₃ : smallBallFrame Ω (some none) (smallChart y.2 f) = smallChart y.2 (smallTorusField Ω f) :=
        smallTorusField_pull _ Ω f
      rw [h₃]
      exact hfield m₁
    · refine smallJet_le_count _ _ n _ fun b hb => ?_
      have happ : derivationWord (smallBallField t) b (smallSpaceField (smallAxis l)
          (smallChart y.2 f)) = derivationWord (smallBallField t) (b ++ [Sum.inr l])
            (smallChart y.2 f) := by
        induction b with
        | nil => rfl
        | cons j b ih => exact congrArg (smallBallField t j) (ih (by
            rw [List.length_cons] at hb
            omega))
      change |(derivationWord (smallBallField t) b (smallSpaceField (smallAxis l) (smallChart y.2 f)) :
        Cell → ℝ) (y.1, 0)| ≤ _
      rw [happ]
      refine center_word_le t _ (y := y) fun a j ha hj => ?_
      have hj₁ : 1 ≤ j := hj ⟨l, by simp⟩
      rw [List.length_append, List.length_singleton] at ha
      exact hmixed a (j - 1) (by omega) j (by omega)
  · rw [Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_option, Fintype.card_fin]
    push_cast
    ring

/-- One letter of the frame costs one derivative in the centered charts. -/
private theorem exists_centerJet_letter_le (T : Type u) [Fintype T] (n : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ (t : T → ℝ × ℝ) (j : T ⊕ Fin 3) (f : Ball) (y : Cell),
      smallCenterJet t n (ballFrameLetter t j f) y ≤ C * smallCenterJet t (n + 1) f y := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallCenterJet_field_le T n
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallCenterFrameJet_le T n (le_refl (0 : ℝ))
  refine ⟨1 + C₁ * C₂, le_add_of_nonneg_right (mul_nonneg hC₁ hC₂), fun t j f y => ?_⟩
  have h₀ : 0 ≤ smallCenterJet t (n + 1) f y := smallCenterJet_nonneg _ _ _ _
  rcases j with i | i
  · have h : smallChart y.2 (smallTorusField (t i) f) = smallBallField t (Sum.inl i) (smallChart y.2 f) :=
      (smallTorusField_pull _ (t i) f).symm
    have h₃ : smallCenterJet t n (ballFrameLetter t (Sum.inl i) f) y ≤ smallCenterJet t (n + 1) f y := by
      change smallJet _ _ n (smallChart y.2 (smallTorusField (t i) f)) ≤ _
      rw [h]
      exact smallJet_field_le _ _ n _ _
    exact h₃.trans (le_mul_of_one_le_left h₀ (le_add_of_nonneg_right (mul_nonneg hC₁ hC₂)))
  · have hdir : SmallDirections t (0 : ℝ × ℝ) 0 := ⟨fun _ => 0, by simp, by simp⟩
    have h₃ := h₁ t (0 : ℝ × ℝ) one_pos le_rfl (some (some i)) f y
    have h₄ := mul_le_mul_of_nonneg_left (h₂ hdir f y) hC₁
    rw [inv_one, mul_one] at h₃
    refine (h₃.trans h₄).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h₀

/-- Section 5.1. Every word of length at most `n` in the torus derivatives and the frame of `f` at a
point is bounded by the derivatives of order at most `n` of `f` in the chart centered at the point.
-/
theorem exists_word_le_centerJet (T : Type u) [Fintype T] (n : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ (t : T → ℝ × ℝ) (f : Ball) (y : Cell) (b : List (T ⊕ Fin 3)), b.length ≤ n →
      |(ballFieldWord (ballFrameLetter t) b f : Cell → ℝ) y| ≤ C * smallCenterJet t n f y := by
  have key : ∀ k n, ∃ C ≥ (1 : ℝ), ∀ (t : T → ℝ × ℝ) (f : Ball) (y : Cell) (b : List (T ⊕ Fin 3)),
      b.length = k → smallCenterJet t n (ballFieldWord (ballFrameLetter t) b f) y ≤
        C * smallCenterJet t (n + k) f y := by
    intro k
    induction k with
    | zero =>
      refine fun n => ⟨1, le_rfl, fun t f y b hb => ?_⟩
      obtain rfl := List.length_eq_zero_iff.1 hb
      rw [one_mul]
      exact le_rfl
    | succ k ih =>
      intro n
      obtain ⟨C₁, hC₁, h₁⟩ := exists_centerJet_letter_le T n
      obtain ⟨C₂, hC₂, h₂⟩ := ih (n + 1)
      refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun t f y b hb => ?_⟩
      rcases b with _ | ⟨j, b⟩
      · exact absurd hb (by simp)
      refine (h₁ t j (ballFieldWord (ballFrameLetter t) b f) y).trans ?_
      rw [mul_assoc, show n + (k + 1) = n + 1 + k by omega]
      exact mul_le_mul_of_nonneg_left (h₂ t f y b (by simpa using hb)) (zero_le_one.trans hC₁)
  choose C hC h using fun k => key k 0
  have hC₀ (k : ℕ) : 0 ≤ C k := zero_le_one.trans (hC k)
  have hle {k : ℕ} (hk : k ≤ n) : C k ≤ ∑ k ∈ range (n + 1), C k :=
    Finset.single_le_sum (fun k _ => hC₀ k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨∑ k ∈ range (n + 1), C k, (hC 0).trans (hle (Nat.zero_le n)), fun t f y b hb => ?_⟩
  refine (abs_le_smallCenterJet t 0 _ y).trans ((h b.length t f y b rfl).trans ?_)
  refine mul_le_mul (hle hb) (smallJet_mono _ _ (by omega) _) (smallCenterJet_nonneg _ _ _ _)
    ((hC₀ 0).trans (hle (Nat.zero_le n)))

end NLW
