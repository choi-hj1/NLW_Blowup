module

public import NLW.Acoustic.JoinedLinearLineDefs
public import NLW.Radial.DirectionalLinearHypotheses
public import NLW.Radial.DirectionalLinearTransfer
public import NLW.Radial.JoinedLinearOrderSource

import NLW.Radial.JoinedLinearDefsNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The directional norms as sums over words

Proposition 5.3(ii). The norm of the directional jet of order `k` of a pair `(f, F)` is comparable,
with constants depending only on `k`, with the sum of the weighted norms of all words of length at
most `k` in `∂_τ` and the frame applied to `f`, on `{κ ≥ K}`, and in `∂_x`, `∂_Ω = Ω · ∂_Θ` and the
scaled rotations applied to `F`, on the outer interval. On the outer interval the words are the
ordered derivatives `∂_x^n Y^b`, since `∂_x` commutes with the other fields. On the ball the square
integrals of the elliptic estimate, taken with `Ω · ∂_Θ` in place of `∂_τ = ε⁻¹ Ω · ∂_Θ`, are
compared with the sum over the words.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Words

variable {I A : Type*} [Fintype I] [CommRing A] [Algebra ℝ A]

/-- The recursive norm of order `n` from a bound for the words of length at most `n`. -/
theorem smallJet_le_of_words_le (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) (n : ℕ) (f : A) {Λ : ℝ}
    (h : ∀ b : List I, b.length ≤ n → p (derivationWord D b f) ≤ Λ) :
    smallJet p D n f ≤ Fintype.card (JoinedLinearWord I n) * Λ := by
  rw [smallJet_eq_sum_words]
  refine (Finset.sum_le_card_nsmul _ _ Λ fun w _ => h (List.ofFn w.2) ?_).trans_eq ?_
  · rw [List.length_ofFn]
    exact Nat.lt_succ_iff.1 w.1.2
  · rw [Finset.card_univ, nsmul_eq_mul]

end Words

namespace JoinedParams

variable (q : JoinedParams)

/-- The sum of the norms of the words of length at most `k` in `∂_x`, `∂_Ω` and the scaled
rotations. -/
@[expose] noncomputable def lineOuterNorm (k : ℕ) (F : Smooth) : ℝ :=
  smallJet (q.orderOuter none) q.outerField k F

/-- The sum of the norms on `{κ ≥ K}` of the words of length at most `k` in `∂_τ` and the frame. -/
@[expose] noncomputable def lineBallNorm (k : ℕ) (f : Ball) : ℝ :=
  smallJet (q.orderBall none) q.ballField k f

theorem lineOuterNorm_nonneg (k : ℕ) (F : Smooth) : 0 ≤ q.lineOuterNorm k F := smallJet_nonneg _ _ _ _

theorem lineBallNorm_nonneg (k : ℕ) (f : Ball) : 0 ≤ q.lineBallNorm k f := smallJet_nonneg _ _ _ _

theorem lineOuterNorm_mono {k k' : ℕ} (h : k ≤ k') (F : Smooth) :
    q.lineOuterNorm k F ≤ q.lineOuterNorm k' F := smallJet_mono _ _ h F

theorem lineBallNorm_mono {k k' : ℕ} (h : k ≤ k') (f : Ball) :
    q.lineBallNorm k f ≤ q.lineBallNorm k' f := smallJet_mono _ _ h f

/-- The norm of a directional jet is at most the sum over the words. -/
theorem norm_lineJet_le (k : ℕ) (z : Ball × Smooth) :
    ‖q.lineJet k z‖ ≤ q.lineBallNorm k z.1 + q.lineOuterNorm k z.2 := by
  refine (norm_slots_le_sum _).trans (le_of_eq ?_)
  rw [lineBallNorm, lineOuterNorm, smallJet_eq_sum_words, smallJet_eq_sum_words]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => congrArg norm
    (joinedLinearJet_inl _ _ _ _ z w)) (Finset.sum_congr rfl fun w _ => congrArg norm
      (joinedLinearJet_inr _ _ _ _ z w))

/-- The sum over the words is at most a number, which depends only on `k`, times the norm of the
directional jet. -/
theorem lineNorm_le (k : ℕ) (z : Ball × Smooth) : q.lineBallNorm k z.1 + q.lineOuterNorm k z.2 ≤
    (Fintype.card (LineBallWord k) + Fintype.card (LineOuterWord k)) * ‖q.lineJet k z‖ := by
  have h₁ : q.lineBallNorm k z.1 ≤ Fintype.card (LineBallWord k) * ‖q.lineJet k z‖ := by
    rw [lineBallNorm, smallJet_eq_sum_words]
    refine (Finset.sum_le_card_nsmul _ _ ‖q.lineJet k z‖ fun w _ => ?_).trans_eq ?_
    · exact (le_of_eq (congrArg norm (joinedLinearJet_inl _ _ _ _ z w)).symm).trans
        (norm_slot_le (q.lineJet k z) (Sum.inl w))
    · rw [Finset.card_univ, nsmul_eq_mul]
  have h₂ : q.lineOuterNorm k z.2 ≤ Fintype.card (LineOuterWord k) * ‖q.lineJet k z‖ := by
    rw [lineOuterNorm, smallJet_eq_sum_words]
    refine (Finset.sum_le_card_nsmul _ _ ‖q.lineJet k z‖ fun w _ => ?_).trans_eq ?_
    · exact (le_of_eq (congrArg norm (joinedLinearJet_inr _ _ _ _ z w)).symm).trans
        (norm_slot_le (q.lineJet k z) (Sum.inr w))
    · rw [Finset.card_univ, nsmul_eq_mul]
  rw [add_mul]
  exact add_le_add h₁ h₂

section OuterWords

/-- A letter `∂_Ω` or a rotation as one of the outer fields. -/
@[expose] def lineIndex : Unit ⊕ Fin 3 → Option (Option (Fin 3)) :=
  Sum.elim (fun _ => some none) fun r => some (some r)

theorem lineLetter_eq (j : Unit ⊕ Fin 3) : q.lineLetter j = q.outerField (lineIndex j) := by
  rcases j with - | r <;> rfl

/-- An ordered derivative is a word in the outer fields. -/
theorem lineOrdered_eq_word (n : ℕ) (b : List (Unit ⊕ Fin 3)) (u : Smooth) : q.lineOrdered n b u =
    derivationWord q.outerField (List.replicate n none ++ b.map lineIndex) u := by
  symm
  unfold lineOrdered
  induction n with
  | zero =>
    rw [List.replicate_zero, List.nil_append]
    induction b with
    | nil => rfl
    | cons j b ih =>
      rw [List.map_cons, derivationWord_cons, ih, derivationWord_cons, lineLetter_eq]
      rfl
  | succ n ih => exact congrArg joinedSmoothRadial ih

theorem radial_outerField (k : Option (Option (Fin 3))) (u : Smooth) :
    joinedSmoothRadial (q.outerField k u) = q.outerField k (joinedSmoothRadial u) := by
  rcases k with - | - | r
  · rfl
  · rw [outerField_time_apply, outerField_time_apply, map_add, Derivation.map_smul, Derivation.map_smul,
      joinedSmoothRadial_letter, joinedSmoothRadial_letter]
  · exact joinedSmoothRadial_letter q.S (Sum.inr r) u

/-- Every word in the outer fields is an ordered derivative of the same order. -/
theorem exists_lineOrdered_eq (w : List (Option (Option (Fin 3)))) : ∃ (n : ℕ) (b : List (Unit ⊕ Fin 3)),
    n + b.length = w.length ∧ ∀ u : Smooth, derivationWord q.outerField w u = q.lineOrdered n b u := by
  induction w with
  | nil => exact ⟨0, [], rfl, fun _ => rfl⟩
  | cons k w ih =>
    obtain ⟨n, b, hn, h⟩ := ih
    have key (j : Unit ⊕ Fin 3) (u : Smooth) : q.outerField (lineIndex j) (q.lineOrdered n b u) =
        q.lineOrdered n (j :: b) u := by
      unfold lineOrdered
      rw [derivationWord_cons, lineLetter_eq]
      exact (derivationPower_comm (f := (q.outerField (lineIndex j)).toLinearMap)
        (q.radial_outerField (lineIndex j)) n _).symm
    rcases k with - | - | r
    · exact ⟨n + 1, b, by rw [List.length_cons, ← hn]; omega, fun u => congrArg joinedSmoothRadial (h u)⟩
    · exact ⟨n, Sum.inl () :: b, by rw [List.length_cons, List.length_cons, ← hn]; omega, fun u =>
        (congrArg (q.outerField (some none)) (h u)).trans (key (Sum.inl ()) u)⟩
    · exact ⟨n, Sum.inr r :: b, by rw [List.length_cons, List.length_cons, ← hn]; omega, fun u =>
        (congrArg (q.outerField (some (some r))) (h u)).trans (key (Sum.inr r) u)⟩

/-- An ordered derivative of order at most `k` in a seminorm is at most the sum over the words. -/
theorem lineOrdered_le (p : Seminorm ℝ Smooth) {n k : ℕ} {b : List (Unit ⊕ Fin 3)}
    (hb : n + b.length ≤ k) (u : Smooth) : p (q.lineOrdered n b u) ≤ smallJet p q.outerField k u := by
  rw [lineOrdered_eq_word]
  exact word_le_smallJet p _ _ (by simpa using hb) _

/-- The sum over the words from a bound for the ordered derivatives. -/
theorem smallJet_le_of_lineOrdered (p : Seminorm ℝ Smooth) (k : ℕ) (u : Smooth) {Λ : ℝ}
    (h : ∀ (n : ℕ) (b : List (Unit ⊕ Fin 3)), n + b.length ≤ k → p (q.lineOrdered n b u) ≤ Λ) :
    smallJet p q.outerField k u ≤ Fintype.card (LineOuterWord k) * Λ :=
  smallJet_le_of_words_le p _ k u fun w hw => by
    obtain ⟨n, b, hn, hw'⟩ := q.exists_lineOrdered_eq w
    rw [hw']
    exact h n b (hn.trans_le hw)

end OuterWords

section BallWords

/-- A letter `Ω · ∂_Θ` or `E_i` as one of the fields `∂_τ`, `E_i`. -/
@[expose] def lineBallIndex : Unit ⊕ Fin 3 → Option (Fin 3) := Sum.elim (fun _ => none) some

theorem smallTorusField_eq_time (g : Ball) : smallTorusField q.Ω g = q.ε • ballTimeField q.ε q.Ω g := by
  refine Subtype.ext <| funext fun y => ?_
  change (smallTorusField q.Ω g : Cell → ℝ) y = q.ε * (ballTimeField q.ε q.Ω g : Cell → ℝ) y
  rw [smallTorusField_apply]
  change _ = q.ε * fderiv ℝ (g : Cell → ℝ) y ((q.ε⁻¹ • q.Ω, 0) + 0)
  rw [add_zero, show ((q.ε⁻¹ • q.Ω, 0) : Cell) = q.ε⁻¹ • (q.Ω, 0) from
    Prod.ext rfl (smul_zero _).symm, map_smul, smul_eq_mul, mul_inv_cancel_left₀ q.eps_pos.ne']

/-- A word in `Ω · ∂_Θ` and the frame is a multiple, between `ε ^ |b|` and one, of the word in `∂_τ`
and the frame. -/
theorem lineFrameWord_eq (b : List (Unit ⊕ Fin 3)) : ∃ s : ℝ, q.ε ^ b.length ≤ s ∧ s ≤ 1 ∧
    ∀ f : Ball, ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b f =
      s • derivationWord q.ballField (b.map lineBallIndex) f := by
  have hε := q.eps_pos
  have hε₁ := q.eps_lt_one.le
  induction b with
  | nil => exact ⟨1, by simp, le_rfl, fun f => (one_smul ℝ f).symm⟩
  | cons j b ih =>
    obtain ⟨s, hs₂, hs₁, h⟩ := ih
    have hs₀ : 0 ≤ s := (pow_nonneg hε.le _).trans hs₂
    rw [List.length_cons, pow_succ]
    rcases j with u | i
    · refine ⟨s * q.ε, mul_le_mul_of_nonneg_right hs₂ hε.le,
        (mul_le_mul hs₁ hε₁ hε.le zero_le_one).trans_eq (one_mul 1), fun f => ?_⟩
      change smallTorusField q.Ω (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b f) =
        (s * q.ε) • ballTimeField q.ε q.Ω (derivationWord q.ballField (b.map lineBallIndex) f)
      rw [h, smallTorusField_eq_time, Derivation.map_smul, smul_smul, mul_comm]
    · refine ⟨s, (mul_le_of_le_one_right (pow_nonneg hε.le _) hε₁).trans hs₂, hs₁, fun f => ?_⟩
      change joinedLinearFrame i (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b f) =
        s • joinedLinearFrame i (derivationWord q.ballField (b.map lineBallIndex) f)
      rw [h, Derivation.map_smul]

/-- The square integral of the words of length at most `n` in `Ω · ∂_Θ` and the frame on `{κ ≥ K}`
is at most a constant, which depends only on `n`, times the square of the sum over the words in
`∂_τ` and the frame. -/
theorem _root_.NLW.exists_ballFrameIntegral_le_lineBallNorm (n : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ (q : JoinedParams) (h : Ball), ballFrameIntegral ballTorusMeasure (q.ballWeight none) q.xiCut
      (fun _ : Unit => q.Ω) n h ≤ ENNReal.ofReal ((C * q.lineBallNorm n h) ^ 2) := by
  set M : ℝ := 1 + Fintype.card (JoinedLinearWord (Unit ⊕ Fin 3) n) with hM
  have hM₁ : 1 ≤ M := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨M, hM₁, fun q h => ?_⟩
  have hone (w : JoinedLinearWord (Unit ⊕ Fin 3) n) : ballJetIntegral ballTorusMeasure
      (q.ballWeight none) q.xiCut 0 (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω)
        (List.ofFn w.2) h) ≤ ENNReal.ofReal (q.lineBallNorm n h ^ 2) := by
    obtain ⟨s, hs₂, hs₁, hw⟩ := q.lineFrameWord_eq (List.ofFn w.2)
    have hs₀ : 0 ≤ s := (pow_nonneg q.eps_pos.le _).trans hs₂
    rw [q.ballJetIntegral_eq_orderBall, hw, map_smul_eq_mul, Real.norm_of_nonneg hs₀]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hs₀ (apply_nonneg _ _)) ?_ 2)
    refine (mul_le_of_le_one_left (apply_nonneg _ _) hs₁).trans (word_le_smallJet _ _ _ ?_ _)
    rw [List.length_map, List.length_ofFn]
    exact Nat.lt_succ_iff.1 w.1.2
  have hsum : ballFrameIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (fun _ : Unit => q.Ω) n h =
      ∑ w : JoinedLinearWord (Unit ⊕ Fin 3) n, ballJetIntegral ballTorusMeasure (q.ballWeight none)
        q.xiCut 0 (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) (List.ofFn w.2) h) := by
    rw [Fintype.sum_sigma, ballFrameIntegral, Finset.sum_range]
    rfl
  rw [hsum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => hone w).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_pow]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hM₁ two_ne_zero)

/-- The norm of one word in `∂_τ` and the frame from the square integral of the elliptic estimate,
with the loss `ε ^ (-n)`. -/
private theorem word_le_of_ballFrameIntegral {n : ℕ} {g : Ball} {X : ℝ} (hX : 0 ≤ X)
    (h : ballFrameIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (fun _ : Unit => q.Ω) n g ≤
      ENNReal.ofReal (X ^ 2)) (b' : List (Option (Fin 3))) (hb : b'.length ≤ n) :
    q.orderBall none (derivationWord q.ballField b' g) ≤ q.ε⁻¹ ^ n * X := by
  have hε := q.eps_pos
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ hε).2 q.eps_lt_one.le
  set b : List (Unit ⊕ Fin 3) := b'.map fun j => j.elim (Sum.inl ()) Sum.inr with hbdef
  have hmap : b.map lineBallIndex = b' := by
    rw [hbdef, List.map_map]
    refine (List.map_congr_left fun j _ => ?_).trans (List.map_id b')
    rcases j with - | i <;> rfl
  have hlen : b.length = b'.length := List.length_map _
  obtain ⟨s, hs₂, -, hw⟩ := q.lineFrameWord_eq b
  rw [hmap] at hw
  have hs₀ : 0 < s := (pow_pos hε _).trans_le hs₂
  have h₁ : q.orderBall none (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) b g) ≤ X := by
    have h₂ := Finset.single_le_sum (f := fun c : Fin b.length → Unit ⊕ Fin 3 =>
      ballJetIntegral ballTorusMeasure (q.ballWeight none) q.xiCut 0
        (ballFieldWord (ballFrameLetter fun _ : Unit => q.Ω) (List.ofFn c) g))
          (fun _ _ => zero_le) (Finset.mem_univ b.get)
    rw [List.ofFn_get] at h₂
    have h₃ := (h₂.trans (Finset.single_le_sum (f := fun k' => ballWordSum (ballFrameLetter
      fun _ : Unit => q.Ω) (ballJetIntegral ballTorusMeasure (q.ballWeight none) q.xiCut 0) k' g)
        (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le (hlen.trans_le hb))))).trans h
    rw [q.ballJetIntegral_eq_orderBall, ENNReal.ofReal_le_ofReal_iff (sq_nonneg X)] at h₃
    exact (sq_le_sq₀ (apply_nonneg _ _) hX).1 h₃
  rw [hw, map_smul_eq_mul, Real.norm_of_nonneg hs₀.le] at h₁
  have h₄ : s⁻¹ ≤ q.ε⁻¹ ^ n := by
    refine (inv_anti₀ (pow_pos hε _) hs₂).trans ?_
    rw [← inv_pow, hlen]
    exact pow_le_pow_right₀ ht hb
  calc
    _ = s⁻¹ * (s * q.orderBall none (derivationWord q.ballField b' g)) := by
      rw [inv_mul_cancel_left₀ hs₀.ne']
    _ ≤ q.ε⁻¹ ^ n * X := mul_le_mul h₄ h₁ (mul_nonneg hs₀.le (apply_nonneg _ _))
      (pow_nonneg (zero_le_one.trans ht) n)

/-- The sum over the words of length at most `m + 1` in `∂_τ` and the frame, from the square
integral of the words of length at most `m` in `Ω · ∂_Θ` and the frame of `f`, `∂_τ f` and `E_i f`,
with the loss `ε ^ (-m)`. The constant depends only on `m`. -/
theorem _root_.NLW.exists_lineBallNorm_le (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams) (f : Ball)
    {X : ℝ}, 0 ≤ X → ballFieldIntegral ballTorusMeasure (q.ballWeight none) q.xiCut
      (fun _ : Unit => q.Ω) (ballTimeField q.ε q.Ω) m f ≤ ENNReal.ofReal (X ^ 2) →
        q.lineBallNorm (m + 1) f ≤ C * (q.ε⁻¹ ^ m * X) := by
  refine ⟨1 + Fintype.card (LineBallWord (m + 1)), le_add_of_nonneg_right (Nat.cast_nonneg _),
    fun q f X hX h => ?_⟩
  have ht₀ : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have hcomp (k : Option (Option (Fin 3))) : ballFrameIntegral ballTorusMeasure (q.ballWeight none)
      q.xiCut (fun _ : Unit => q.Ω) m (q.ballComponent k f) ≤ ENNReal.ofReal (X ^ 2) := by
    refine le_trans ?_ h
    unfold ballFieldIntegral
    rcases k with - | - | i
    · exact (le_add_right le_rfl).trans (le_add_right le_rfl)
    · exact (le_add_left le_rfl).trans (le_add_right le_rfl)
    · exact (Finset.single_le_sum (f := fun i => ballFrameIntegral ballTorusMeasure
        (q.ballWeight none) q.xiCut (fun _ : Unit => q.Ω) m (joinedLinearFrame i f))
          (fun _ _ => zero_le) (Finset.mem_univ i)).trans (le_add_left le_rfl)
  have hY : 0 ≤ q.ε⁻¹ ^ m * X := mul_nonneg (pow_nonneg ht₀ m) hX
  refine (smallJet_le_of_words_le (q.orderBall none) q.ballField (m + 1) f fun w hw => ?_).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hY)
  rcases w.eq_nil_or_concat with rfl | ⟨w', k, rfl⟩
  · exact q.word_le_of_ballFrameIntegral hX (hcomp none) [] (Nat.zero_le m)
  · rw [List.concat_eq_append, derivationWord_append]
    exact q.word_le_of_ballFrameIntegral hX (hcomp (some k)) w' (by simpa using hw)

/-- The components of a field are bounded by the sum over the words of length at most one. -/
theorem orderBall_component_le_lineBallNorm {n : ℕ} (hn : 1 ≤ n) (k : Option (Option (Fin 3))) (f : Ball) :
    q.orderBall none (q.ballComponent k f) ≤ q.lineBallNorm n f := by
  rcases k with - | k
  · exact word_le_smallJet (q.orderBall none) q.ballField [] (Nat.zero_le n) f
  · exact word_le_smallJet (q.orderBall none) q.ballField [k] hn f

/-- The words of length at most `n` in `Ω · ∂_Θ` and the scaled rotations of a function on the ball
`{κ ≥ K}` are at most a constant, which depends only on `n`, times the sum over the words in `∂_τ`
and the frame, for all parameters which satisfy `JoinedLinearOrderRange`. -/
theorem _root_.NLW.exists_lineBallLetter_word_le (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (q : JoinedParams),
    JoinedLinearOrderRange q → ∀ (h : Ball) (b : List (Unit ⊕ Fin 3)), b.length ≤ n →
      q.orderBall none (derivationWord q.lineBallLetter b h) ≤ C * q.lineBallNorm n h := by
  obtain ⟨C₁, hC₁, hs⟩ := exists_ballSourceIntegral_le Unit n
  obtain ⟨C₂, hC₂, hf⟩ := exists_ballFrameIntegral_le_lineBallNorm n
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun q hq h b hb => ?_⟩
  have hC₁₀ : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hC₂₀ : 0 ≤ C₂ := zero_le_one.trans hC₂
  have hN := q.lineBallNorm_nonneg n h
  have h₁ := (hs (σ := ballTorusMeasure) (q.measurable_ballWeight none) hq.one_le_S
    (hq.sinh_radialXi_le q.one_le_K) (fun _ : Unit => q.Ω) h).trans (mul_le_mul_right (hf q h) _)
  have h₂ : ballJetIntegral ballTorusMeasure (q.ballWeight none) q.xiCut 0
      (ballFieldWord q.lineBallLetter b h) ≤ ballSourceIntegral ballTorusMeasure (q.ballWeight none)
        q.xiCut (smallBallLetter (fun _ : Unit => q.Ω) q.S) (n + 1) h := by
    have h₃ := Finset.single_le_sum (f := fun c : Fin b.length → Unit ⊕ Fin 3 =>
      ballJetIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (n + 1 - 1 - b.length)
        (ballFieldWord q.lineBallLetter (List.ofFn c) h)) (fun _ _ => zero_le) (Finset.mem_univ b.get)
    rw [List.ofFn_get] at h₃
    refine ((ballJetIntegral_mono (Nat.zero_le _) le_rfl _).trans h₃).trans ?_
    exact Finset.single_le_sum (f := fun k => ballWordSum (smallBallLetter (fun _ : Unit => q.Ω) q.S)
      (ballJetIntegral ballTorusMeasure (q.ballWeight none) q.xiCut (n + 1 - 1 - k)) k h)
        (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hb))
  have h₄ := h₂.trans h₁
  rw [q.ballJetIntegral_eq_orderBall, ← ENNReal.ofReal_mul hC₁₀,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁₀ (sq_nonneg _)), ballFieldWord_eq_derivationWord] at h₄
  refine (sq_le_sq₀ (apply_nonneg _ _) (by positivity)).1 (h₄.trans ?_)
  rw [mul_assoc C₁, mul_pow C₁]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC₁ two_ne_zero) (sq_nonneg _)

end BallWords

end JoinedParams

end NLW
