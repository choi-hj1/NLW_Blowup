module

public import NLW.Radial.BallEllipticMixed

import all NLW.Radial.BallEllipticFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Equivalence of the two readings of the derivatives on the ball

Section 5.5. `BallMixedJetLe t n r u z Λ` bounds at the point `z` the chart derivatives of order at
most `n - |a| + r` of the torus derivatives `∂^a u`, `|a| ≤ n`. It passes to the torus derivatives,
to the frame derivatives and, for `1 ≤ S` and `|x| ≤ S`, to the rotations divided by `S` of `u`,
each of which costs one derivative. The constants of the frame and rotation estimates are chosen
after `n` and `r`, and may depend on them through `n + r`. The words in the torus derivatives and
the frame of length at most `n` control it for `r = 0`. The constant of `exists_mixedJet_of_words`
is chosen after `n` only. The constants of `exists_words_of_mixedJet` and
`exists_tangential_of_mixedJet` are chosen after `n` and the type `T` of the torus letters, and may
depend on both; in the applications `T` is a fixed finite type.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

universe u

variable {T : Type u}

/-- At the point `z` the chart derivatives of order at most `n - |a| + r` of the torus
derivatives `∂^a u`, `|a| ≤ n`, are at most `Λ`. -/
@[expose] def BallMixedJetLe (t : T → ℝ × ℝ) (n r : ℕ) (u : Ball) (z : Cell) (Λ : ℝ) : Prop :=
  ∀ (a : List T) (j : ℕ), a.length + j ≤ n →
    BallPointJetLe (j + r) (ballBoost z.2 (ballSlice (ballFieldWord (ballTorusLetter t) a u) z.1)) 0 Λ

theorem boost_zero_neg (x : Space) : joinedHyperboloidBoost 0 (-x) = x := by
  simp [joinedHyperboloidBoost, joinedHyperboloidTime]

theorem norm_iteratedFDeriv_zero_ballBoost (g : Space → ℝ) (x : Space) :
    ‖iteratedFDeriv ℝ 0 (ballBoost x g) 0‖ = |g x| := by
  rw [norm_iteratedFDeriv_zero, ballBoost, boost_zero_neg, Real.norm_eq_abs]

namespace BallMixedJetLe

variable {t : T → ℝ × ℝ} {n r : ℕ} {u : Ball} {z : Cell} {Λ : ℝ}

theorem nonneg (h : BallMixedJetLe t n r u z Λ) : 0 ≤ Λ := (h [] 0 (Nat.zero_le _)).nonneg

theorem mono (h : BallMixedJetLe t n r u z Λ) {k l : ℕ} {M : ℝ} (hk : k ≤ n) (hl : k + l ≤ n + r)
    (hM : Λ ≤ M) : BallMixedJetLe t k l u z M := fun a j ha => by
  refine (h a (n - a.length) (by omega)).mono (by omega) hM

theorem abs_le (h : BallMixedJetLe t n r u z Λ) : |(u : Cell → ℝ) z| ≤ Λ := by
  have h₁ := h [] 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero_ballBoost] at h₁

/-- A torus derivative. -/
theorem torus (h : BallMixedJetLe t (n + 1) r u z Λ) (b : T) :
    BallMixedJetLe t n r (ballTorusLetter t b u) z Λ := fun a j ha => by
  have h₁ := h (a ++ [b]) j (by rw [List.length_append, List.length_singleton]; omega)
  rwa [ballFieldWord_append] at h₁

end BallMixedJetLe

private theorem exists_uniform {P : ℕ → ℝ → Prop} (hP : ∀ j C D, C ≤ D → P j C → P j D)
    (h : ∀ j, ∃ C ≥ (1 : ℝ), P j C) (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ j ≤ n, P j C := by
  choose C hC h using h
  have h₀ (j : ℕ) : 0 ≤ C j := zero_le_one.trans (hC j)
  have h₁ (j : ℕ) (hj : j ≤ n) : C j ≤ ∑ j ∈ Finset.range (n + 1), C j :=
    Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_range.mpr (by omega))
  exact ⟨∑ j ∈ Finset.range (n + 1), C j, (hC 0).trans (h₁ 0 (Nat.zero_le _)), fun j hj =>
    hP j _ _ (h₁ j hj) (h j)⟩

/-- The frame derivatives: each costs one derivative. The constant is chosen after
`n` and `r`. -/
theorem BallMixedJetLe.exists_frame (n r : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {T : Type u} {t : T → ℝ × ℝ}
    {u : Ball} {z : Cell} {Λ : ℝ}, BallMixedJetLe t n (r + 1) u z Λ →
      ∀ i, BallMixedJetLe t n r (joinedLinearFrame i u) z (C * Λ) := by
  obtain ⟨C, hC, h⟩ := exists_uniform (P := fun j C => ∀ g : Space → ℝ, ContDiff ℝ ∞ g →
    ∀ (x : Space) (Λ : ℝ), BallPointJetLe (j + 1) (ballBoost x g) 0 Λ →
      ∀ i, BallPointJetLe j (ballBoost x (ballFrameDerivative i g)) 0 (C * Λ))
    (fun j C D hCD h g hg x Λ hΛ i => (h g hg x Λ hΛ i).mono le_rfl
      (mul_le_mul_of_nonneg_right hCD hΛ.nonneg))
    exists_ballFrameDerivative_jets_le (n + r)
  refine ⟨C, hC, fun {T t u z Λ} hu i a j ha => ?_⟩
  rw [ballTorusWord_comm t fun a f => smallTorusField_frame (t a) i f, ballSlice_frame]
  exact h (j + r) (by omega) _ (contDiff_ballSlice _ _) z.2 Λ (hu a j ha) i

/-- The rotations divided by `S`, for `1 ≤ S` and `|x| ≤ S`: each costs one
derivative. The constant is chosen after `n` and `r`. -/
theorem BallMixedJetLe.exists_rotation (n r : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {T : Type u} {t : T → ℝ × ℝ}
    {u : Ball} {z : Cell} {Λ S : ℝ}, 1 ≤ S → ‖z.2‖ ≤ S → BallMixedJetLe t n (r + 1) u z Λ →
      ∀ i, BallMixedJetLe t n r (joinedAffineDerivation 0 (joinedBallRotation S i) u) z (C * Λ) := by
  obtain ⟨C, hC, h⟩ := BallMixedJetLe.exists_frame n r
  obtain ⟨D, hD, h'⟩ := exists_position_jets_le (n + r)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hp : (1 : ℝ) ≤ 2 ^ (n + r) := one_le_pow₀ one_le_two
  refine ⟨2 * (2 ^ (n + r) * (D * C)), ?_, fun {T t u z Λ S} hS hz hu i a j ha => ?_⟩
  · have := one_le_mul_of_one_le_of_one_le hp (one_le_mul_of_one_le_of_one_le hD hC)
    linarith only [this]
  have hΛ := hu.nonneg
  set g := ballFieldWord (ballTorusLetter t) a u
  have hE (l : Fin 3) : BallPointJetLe (j + r) (ballBoost z.2 (ballFrameDerivative l (ballSlice g z.1)))
      0 (C * Λ) := by
    have h₁ := h hu l a j ha
    rwa [ballTorusWord_comm t fun a f => smallTorusField_frame (t a) l f, ballSlice_frame] at h₁
  have hEs (l : Fin 3) : ContDiff ℝ ∞ (ballBoost z.2 (ballFrameDerivative l (ballSlice g z.1))) :=
    contDiff_ballBoost _ (contDiff_ballFrameDerivative l (contDiff_ballSlice g z.1))
  have hx (l : Fin 3) : BallPointJetLe (j + r) (ballBoost z.2 fun y => S⁻¹ * y l) 0 D :=
    (h' S z.2 hS hz l).mono (by omega) le_rfl
  have hxs (l : Fin 3) : ContDiff ℝ ∞ (ballBoost z.2 fun y : Space => S⁻¹ * y l) :=
    contDiff_ballBoost _ (contDiff_const.mul (PiLp.proj 2 (fun _ : Fin 3 => ℝ) l : Space →L[ℝ] ℝ).contDiff)
  have hm (k l : Fin 3) := BallPointJetLe.mul (hxs k) (hEs l) (hx k) (hE l)
  have hs := (hm i (i + 1)).sub ((hxs i).mul (hEs (i + 1))) ((hxs (i + 1)).mul (hEs i)) (hm (i + 1) i)
  have he : ballBoost z.2 (ballSlice (ballFieldWord (ballTorusLetter t) a
      (joinedAffineDerivation 0 (joinedBallRotation S i) u)) z.1) =
      fun w => ballBoost z.2 (fun y : Space => S⁻¹ * y i) w *
          ballBoost z.2 (ballFrameDerivative (i + 1) (ballSlice g z.1)) w -
        ballBoost z.2 (fun y : Space => S⁻¹ * y (i + 1)) w *
          ballBoost z.2 (ballFrameDerivative i (ballSlice g z.1)) w := by
    rw [ballTorusWord_comm t fun a f => smallTorusField_rotation (t a) S i f]
    funext w
    exact ballSlice_rotation S i g z.1 _
  rw [he]
  refine hs.mono le_rfl ?_
  have h₁ : (2 : ℝ) ^ (j + r) ≤ 2 ^ (n + r) := pow_le_pow_right₀ one_le_two (by omega)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hD₀ (mul_nonneg hC₀ hΛ))
  linarith only [h₂]

private theorem torusWord_eq (t : T → ℝ × ℝ) (a : List T) (u : Ball) :
    ballFieldWord (ballTorusLetter t) a u = ballFieldWord (ballFrameLetter t) (a.map Sum.inl) u := by
  induction a with
  | nil => rfl
  | cons j a ih => exact congrArg (ballTorusLetter t j) ih

private theorem value_of_words {t : T → ℝ × ℝ} {z : Cell} {Λ : ℝ} {u : Ball} {n : ℕ}
    (h : ∀ b : List (T ⊕ Fin 3), b.length ≤ n →
      |(ballFieldWord (ballFrameLetter t) b u : Cell → ℝ) z| ≤ Λ) {a : List T} (ha : a.length ≤ n) :
    BallPointJetLe 0 (ballBoost z.2 (ballSlice (ballFieldWord (ballTorusLetter t) a u) z.1)) 0 Λ := by
  intro i hi
  obtain rfl := Nat.le_zero.mp hi
  rw [norm_iteratedFDeriv_zero_ballBoost, torusWord_eq]
  exact h _ (by rwa [List.length_map])

private theorem words_step {n : ℕ} {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hw : ∀ {t : T → ℝ × ℝ} {z : Cell} {Λ : ℝ} {u : Ball}, (∀ b : List (T ⊕ Fin 3), b.length ≤ n →
      |(ballFieldWord (ballFrameLetter t) b u : Cell → ℝ) z| ≤ Λ) → BallMixedJetLe t n 0 u z (C * Λ))
    (hj : ∀ j ≤ n, ∀ g : Space → ℝ, ContDiff ℝ ∞ g → ∀ (x : Space) (Λ : ℝ),
      BallPointJetLe 0 (ballBoost x g) 0 Λ →
        (∀ i, BallPointJetLe j (ballBoost x (ballFrameDerivative i g)) 0 Λ) →
        BallPointJetLe (j + 1) (ballBoost x g) 0 (D * Λ))
    {t : T → ℝ × ℝ} {z : Cell} {Λ : ℝ} {u : Ball} (h : ∀ b : List (T ⊕ Fin 3), b.length ≤ n + 1 →
      |(ballFieldWord (ballFrameLetter t) b u : Cell → ℝ) z| ≤ Λ) :
    BallMixedJetLe t (n + 1) 0 u z (D * C * Λ) := by
  intro a j ha
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (h [] (Nat.zero_le _))
  have hCΛ : Λ ≤ C * Λ := le_mul_of_one_le_left hΛ hC
  rw [mul_assoc]
  rcases j with _ | j
  · exact (value_of_words h ha).mono le_rfl
      (hCΛ.trans (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hC) hΛ) hD))
  · refine hj j (by omega) _ (contDiff_ballSlice _ _) z.2 (C * Λ)
      ((value_of_words h (by omega)).mono le_rfl hCΛ) fun i => ?_
    have h₁ : BallMixedJetLe t n 0 (joinedLinearFrame i u) z (C * Λ) := hw fun b hb => by
      have h₂ := h (b ++ [Sum.inr i]) (by
        rw [List.length_append, List.length_singleton]
        omega)
      rwa [ballFieldWord_append] at h₂
    have h₂ := h₁ a j (by omega)
    rwa [ballTorusWord_comm t fun a f => smallTorusField_frame (t a) i f, ballSlice_frame] at h₂

/-- The words in the torus derivatives and the frame of length at most `n` bound the torus
derivatives of the chart derivatives of total order at most `n`. -/
theorem exists_mixedJet_of_words (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {T : Type u} {t : T → ℝ × ℝ}
    {z : Cell} {Λ : ℝ} {u : Ball}, (∀ b : List (T ⊕ Fin 3), b.length ≤ n →
      |(ballFieldWord (ballFrameLetter t) b u : Cell → ℝ) z| ≤ Λ) →
      BallMixedJetLe t n 0 u z (C * Λ) := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun {T t z Λ u} h a j ha => ?_⟩
    obtain ⟨ha, rfl⟩ : a.length = 0 ∧ j = 0 := by omega
    rw [one_mul]
    exact value_of_words h (by omega)
  | succ n ih =>
    obtain ⟨C, hC, hw⟩ := ih
    obtain ⟨D, hD, hj⟩ := exists_uniform (P := fun j C => ∀ g : Space → ℝ,
      ContDiff ℝ ∞ g → ∀ (x : Space) (Λ : ℝ), BallPointJetLe 0 (ballBoost x g) 0 Λ →
        (∀ i, BallPointJetLe j (ballBoost x (ballFrameDerivative i g)) 0 Λ) →
        BallPointJetLe (j + 1) (ballBoost x g) 0 (C * Λ))
      (fun j C D hCD h g hg x Λ h₀ h₁ => (h g hg x Λ h₀ h₁).mono le_rfl
        (mul_le_mul_of_nonneg_right hCD h₀.nonneg))
      exists_jets_le_of_ballFrameDerivative n
    exact ⟨D * C, one_le_mul_of_one_le_of_one_le hD hC,
      fun {T t z Λ u} h => words_step hC hD hw hj h⟩

/-- The words in letters each of which costs one derivative. -/
private theorem exists_words_of_letters {T : Type u} {Y : (T → ℝ × ℝ) → ℝ → T ⊕ Fin 3 → Derivation ℝ Ball Ball}
    {G : ℝ → Cell → Prop} (hY : ∀ n, ∃ D ≥ (1 : ℝ), ∀ {t : T → ℝ × ℝ} {S : ℝ} {z : Cell} {Λ : ℝ}
      {u : Ball}, G S z → BallMixedJetLe t (n + 1) 0 u z Λ →
        ∀ i, BallMixedJetLe t n 0 (Y t S i u) z (D * Λ)) (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {t : T → ℝ × ℝ} {S : ℝ} {z : Cell} {Λ : ℝ} {u : Ball}, G S z →
      BallMixedJetLe t n 0 u z Λ → ∀ b : List (T ⊕ Fin 3), b.length ≤ n →
        BallMixedJetLe t (n - b.length) 0 (ballFieldWord (Y t S) b u) z (C * Λ) := by
  have key : ∀ k, ∃ C ≥ (1 : ℝ), ∀ {t : T → ℝ × ℝ} {S : ℝ} {z : Cell} {Λ : ℝ} {u : Ball}, G S z →
      BallMixedJetLe t n 0 u z Λ → ∀ b : List (T ⊕ Fin 3), b.length = k → k ≤ n →
        BallMixedJetLe t (n - k) 0 (ballFieldWord (Y t S) b u) z (C * Λ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, le_rfl, fun {t S z Λ u} _ h b hb _ => ?_⟩
      obtain rfl := List.length_eq_zero_iff.mp hb
      rw [one_mul]
      exact h
    | succ k ih =>
      obtain ⟨C, hC, hw⟩ := ih
      obtain ⟨D, hD, hf⟩ := hY (n - (k + 1))
      refine ⟨D * C, one_le_mul_of_one_le_of_one_le hD hC, fun {t S z Λ u} hG h b hb hk => ?_⟩
      rcases b with _ | ⟨i, b⟩
      · exact absurd hb (by simp)
      have h₁ := hw hG h b (by simpa using hb) (by omega)
      rw [mul_assoc]
      exact hf hG (h₁.mono (by omega) (by omega) le_rfl) i
  obtain ⟨C, hC, h⟩ := exists_uniform (P := fun k C => ∀ {t : T → ℝ × ℝ} {S : ℝ} {z : Cell}
    {Λ : ℝ} {u : Ball}, G S z → BallMixedJetLe t n 0 u z Λ →
      ∀ b : List (T ⊕ Fin 3), b.length = k → k ≤ n →
        BallMixedJetLe t (n - k) 0 (ballFieldWord (Y t S) b u) z (C * Λ))
    (fun k C D hCD h {t S z Λ u} hG hu b hb hk => (h hG hu b hb hk).mono le_rfl le_rfl
      (mul_le_mul_of_nonneg_right hCD hu.nonneg)) key n
  exact ⟨C, hC, fun {t S z Λ u} hG hu b hb => h b.length hb hG hu b rfl hb⟩

/-- The torus derivatives of the chart derivatives of total order at most `n` bound the words
in the torus derivatives and the frame of length at most `n`. The constant may depend on `n`
and on the type `T`. -/
theorem exists_words_of_mixedJet (T : Type u) (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {t : T → ℝ × ℝ}
    {z : Cell} {Λ : ℝ} {u : Ball}, BallMixedJetLe t n 0 u z Λ →
      ∀ b : List (T ⊕ Fin 3), b.length ≤ n →
        |(ballFieldWord (ballFrameLetter t) b u : Cell → ℝ) z| ≤ C * Λ := by
  obtain ⟨C, hC, h⟩ := exists_words_of_letters (T := T) (Y := fun t _ => ballFrameLetter t)
    (G := fun _ _ => True) (fun n => by
      obtain ⟨D, hD, hf⟩ := BallMixedJetLe.exists_frame.{u} n 0
      refine ⟨D, hD, fun {t S z Λ u} _ hu i => ?_⟩
      rcases i with i | i
      · exact (hu.torus i).mono le_rfl le_rfl (le_mul_of_one_le_left hu.nonneg hD)
      · exact hf (hu.mono (by omega) (by omega) le_rfl) i) n
  exact ⟨C, hC, fun {t z Λ u} hu b hb => (h (S := 0) trivial hu b hb).abs_le⟩

/-- If `u` satisfies the mixed jet bound of order `n` and `r = 0`, then for `1 ≤ S`
and `|x| ≤ S` the word `b`, `|b| ≤ n`, in the torus derivatives and the rotations divided by
`S`, applied to `u`, satisfies it with order `n - |b|` and `r = 0`. The constant may depend
on `n` and on the type `T`. -/
theorem exists_tangential_of_mixedJet (T : Type u) (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ {t : T → ℝ × ℝ}
    {S : ℝ} {z : Cell} {Λ : ℝ} {u : Ball}, 1 ≤ S ∧ ‖z.2‖ ≤ S → BallMixedJetLe t n 0 u z Λ →
      ∀ b : List (T ⊕ Fin 3), b.length ≤ n →
        BallMixedJetLe t (n - b.length) 0 (ballFieldWord (smallBallLetter t S) b u) z (C * Λ) :=
  exists_words_of_letters (Y := fun t S => smallBallLetter t S) (G := fun S z => 1 ≤ S ∧ ‖z.2‖ ≤ S)
    (fun n => by
      obtain ⟨D, hD, hf⟩ := BallMixedJetLe.exists_rotation.{u} n 0
      refine ⟨D, hD, fun {t S z Λ u} hG hu i => ?_⟩
      rcases i with i | i
      · exact (hu.torus i).mono le_rfl le_rfl (le_mul_of_one_le_left hu.nonneg hD)
      · exact hf hG.1 hG.2 (hu.mono (by omega) (by omega) le_rfl) i) n

end NLW
