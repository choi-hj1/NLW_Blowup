module

public import NLW.Radial.SmallProductJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A second order operator and its commutators at one point

Proposition 5.8, (5.43). In a chart the small operator is `∑ a_{kl} X_k X_l` with the frame `X`,
which in the application contains the identity. The derivatives of the operator and of its
commutators with a word of letters are bounded by the products of a derivative of the coefficients
and a derivative of the values of the frame on the field. For the commutator with a word `w` and the
derivatives of order `n`, at most `n + |w|` derivatives fall on either factor and at most `n + |w| +
1` in total. The relations of the frame and the letters are assumed (`SmallChartLetters`).
-/

public section

open Finset

namespace NLW

variable {A I J L : Type*} [CommRing A] [Algebra ℝ A] [Fintype I] [Fintype L]

/-- The derivatives of order at most `n` of the values of the frame. -/
@[expose] noncomputable def smallFrameJet (p : Seminorm ℝ A) (D : I → Derivation ℝ A A)
    (X : L → A →ₗ[ℝ] A) (n : ℕ) (g : A) : ℝ := ∑ l, smallJet p D n (X l g)

/-- The operator `∑ a_{kl} X_k X_l`. -/
@[expose] noncomputable def smallChartOperator (X : L → A →ₗ[ℝ] A) (a : L → L → A) : A →ₗ[ℝ] A :=
  ∑ k, ∑ l, LinearMap.mulLeft ℝ (a k l) ∘ₗ X k ∘ₗ X l

theorem smallChartOperator_apply (X : L → A →ₗ[ℝ] A) (a : L → L → A) (g : A) :
    smallChartOperator X a g = ∑ k, ∑ l, a k l * X k (X l g) := by
  simp [smallChartOperator, LinearMap.sum_apply]

/-- A bound for all products of a derivative of order `i` of a coefficient and a
derivative of order `j` of a value of the frame, `i, j ≤ n`, `i + j ≤ n + 1`. -/
@[expose] def SmallPair (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) (X : L → A →ₗ[ℝ] A)
    (a : L → L → A) (g : A) (n : ℕ) (M : ℝ) : Prop :=
  ∀ i j k l, i ≤ n → j ≤ n → i + j ≤ n + 1 → smallJet p D i (a k l) * smallFrameJet p D X j g ≤ M

/-- The relations of the frame `X` and the letters `Y` with the fields `D` of a chart
at one point, for the derivatives of order at most `m`. -/
structure SmallChartLetters (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) (X : L → A →ₗ[ℝ] A)
    (Y : J → Derivation ℝ A A) (m : ℕ) (Λ : ℝ) : Prop where
  mul_le : ∀ a b, p (a * b) ≤ p a * p b
  one_le : 1 ≤ Λ
  frame : ∀ l n f, n ≤ m → smallJet p D n (X l f) ≤ Λ * smallJet p D (n + 1) f
  letter : ∀ j n f, n ≤ m → smallJet p D n (Y j f) ≤ Λ * smallJet p D (n + 1) f
  comm : ∀ j l n f, n ≤ m →
    smallJet p D n (Y j (X l f) - X l (Y j f)) ≤ Λ * smallFrameJet p D X n f

variable {p : Seminorm ℝ A} {D : I → Derivation ℝ A A} {X : L → A →ₗ[ℝ] A}
  {Y : J → Derivation ℝ A A} {m : ℕ} {Λ : ℝ}

theorem smallFrameJet_nonneg (n : ℕ) (g : A) : 0 ≤ smallFrameJet p D X n g :=
  sum_nonneg fun _ _ => smallJet_nonneg p D n _

theorem smallJet_le_frame (n : ℕ) (l : L) (g : A) :
    smallJet p D n (X l g) ≤ smallFrameJet p D X n g :=
  single_le_sum (f := fun l => smallJet p D n (X l g)) (fun _ _ => smallJet_nonneg p D n _)
    (mem_univ l)

theorem smallFrameJet_mono {n k : ℕ} (h : n ≤ k) (g : A) :
    smallFrameJet p D X n g ≤ smallFrameJet p D X k g :=
  sum_le_sum fun _ _ => smallJet_mono p D h _

theorem SmallPair.nonneg [Nonempty L] {a : L → L → A} {g : A} {n : ℕ} {M : ℝ}
    (h : SmallPair p D X a g n M) : 0 ≤ M := by
  obtain ⟨l⟩ := ‹Nonempty L›
  exact (mul_nonneg (smallJet_nonneg p D 0 (a l l)) (smallFrameJet_nonneg 0 g)).trans
    (h 0 0 l l (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

namespace SmallChartLetters

variable (h : SmallChartLetters p D X Y m Λ)

include h

theorem frame_frame_le {n : ℕ} (hn : n ≤ m) (k l : L) (g : A) :
    smallJet p D n (X k (X l g)) ≤ Λ * smallFrameJet p D X (n + 1) g :=
  (h.frame k n _ hn).trans (mul_le_mul_of_nonneg_left (smallJet_le_frame (n + 1) l g)
    (zero_le_one.trans h.one_le))

theorem frame_letter_le {n : ℕ} (hn : n ≤ m) (j : J) (g : A) :
    smallFrameJet p D X n (Y j g) ≤
      Λ * (1 + Fintype.card L) * smallFrameJet p D X (n + 1) g := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hl (l : L) : smallJet p D n (X l (Y j g)) ≤
      Λ * smallJet p D (n + 1) (X l g) + Λ * smallFrameJet p D X (n + 1) g := by
    have he : X l (Y j g) = Y j (X l g) + (-1 : ℝ) • (Y j (X l g) - X l (Y j g)) := by
      rw [neg_one_smul]
      abel
    rw [he]
    refine (smallJet_add_le p D n _ _).trans (add_le_add (h.letter j n _ hn) ?_)
    rw [smallJet_smul, abs_neg, abs_one, one_mul]
    exact (h.comm j l n g hn).trans
      (mul_le_mul_of_nonneg_left (smallFrameJet_mono n.le_succ g) hΛ)
  refine (sum_le_sum fun l _ => hl l).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  change Λ * smallFrameJet p D X (n + 1) g + _ = _
  ring

theorem frame_word_le (w : List J) {n : ℕ} (hn : n + w.length ≤ m) (g : A) :
    smallFrameJet p D X n (derivationWord Y w g) ≤
      (Λ * (1 + Fintype.card L)) ^ w.length * smallFrameJet p D X (n + w.length) g := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  induction w generalizing n with
  | nil => simp
  | cons j w ih =>
    rw [List.length_cons] at hn ⊢
    rw [derivationWord_cons]
    refine (h.frame_letter_le (by omega) j _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (n := n + 1) (by omega)) (by positivity)).trans
      (le_of_eq ?_)
    rw [show n + 1 + w.length = n + (w.length + 1) by omega]
    ring

/-- The derivatives of order at most `n` of the operator, at one point. -/
theorem operator_le {n : ℕ} (hn : n ≤ m) {a : L → L → A} {g : A} {M : ℝ}
    (hM : SmallPair p D X a g (n + 1) M) : smallJet p D n (smallChartOperator X a g) ≤
      Fintype.card L ^ 2 * ((1 + 2 * Fintype.card I) ^ n * (Λ * M)) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hterm (k l : L) : smallJet p D n (a k l * X k (X l g)) ≤
      (1 + 2 * Fintype.card I) ^ n * (Λ * M) := by
    refine smallJet_mul_le h.mul_le n fun i j hij => ?_
    calc
      _ ≤ smallJet p D i (a k l) * (Λ * smallFrameJet p D X (j + 1) g) :=
        mul_le_mul_of_nonneg_left (h.frame_frame_le (by omega) k l g) (smallJet_nonneg p D i _)
      _ = Λ * (smallJet p D i (a k l) * smallFrameJet p D X (j + 1) g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM i (j + 1) k l (by omega) (by omega) (by omega)) hΛ
  rw [smallChartOperator_apply]
  refine (smallJet_sum_le p D _ n _).trans ((sum_le_sum fun k _ =>
    (smallJet_sum_le p D _ n _).trans (sum_le_sum fun l _ => hterm k l)).trans (le_of_eq ?_))
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem comm_frame_frame_le {n : ℕ} (hn : n + 1 ≤ m) (j : J) (k l : L) (g : A) :
    smallJet p D n (Y j (X k (X l g)) - X k (X l (Y j g))) ≤
      Λ ^ 2 * (1 + Fintype.card L) * smallFrameJet p D X (n + 1) g := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have he : Y j (X k (X l g)) - X k (X l (Y j g)) =
      (Y j (X k (X l g)) - X k (Y j (X l g))) + X k (Y j (X l g) - X l (Y j g)) := by
    rw [map_sub]
    abel
  have h₁ : smallFrameJet p D X n (X l g) ≤
      Fintype.card L * (Λ * smallFrameJet p D X (n + 1) g) := by
    refine (sum_le_sum fun k _ => h.frame_frame_le (by omega) k l g).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h₂ : smallJet p D n (X k (Y j (X l g) - X l (Y j g))) ≤
      Λ * (Λ * smallFrameJet p D X (n + 1) g) :=
    (h.frame k n _ (by omega)).trans (mul_le_mul_of_nonneg_left (h.comm j l (n + 1) g hn) hΛ)
  rw [he]
  refine (smallJet_add_le p D n _ _).trans ((add_le_add ((h.comm j k n _ (by omega)).trans
    (mul_le_mul_of_nonneg_left h₁ hΛ)) h₂).trans (le_of_eq ?_))
  ring

/-- The constant of one commutator. -/
@[expose] noncomputable def letterConstant (c d m : ℕ) (Λ : ℝ) : ℝ :=
  Λ * (1 + d) + d ^ 2 * ((1 + 2 * c) ^ m * (Λ ^ 2 * (2 + d)))

omit h in
theorem letterConstant_nonneg (c d m : ℕ) (hΛ : 0 ≤ Λ) : 0 ≤ letterConstant c d m Λ := by
  unfold letterConstant
  positivity

/-- The commutator of the operator with one letter. -/
theorem comm_letter_le {n : ℕ} (hn : n + 1 ≤ m) (j : J) {a : L → L → A} {g : A} {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : SmallPair p D X a g (n + 1) M) :
    smallJet p D n (Y j (smallChartOperator X a g) - smallChartOperator X a (Y j g)) ≤
      Fintype.card L ^ 2 * ((1 + 2 * Fintype.card I) ^ m * (Λ ^ 2 * (2 + Fintype.card L))) * M := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hB : (1 : ℝ) ≤ 1 + 2 * Fintype.card I := by
    have : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
    linarith
  have h₁ (k l : L) : smallJet p D n (Y j (a k l) * X k (X l g)) ≤
      (1 + 2 * Fintype.card I) ^ n * (Λ ^ 2 * M) := by
    refine smallJet_mul_le h.mul_le n fun i q hij => ?_
    calc
      _ ≤ (Λ * smallJet p D (i + 1) (a k l)) * (Λ * smallFrameJet p D X (q + 1) g) :=
        mul_le_mul (h.letter j i _ (by omega)) (h.frame_frame_le (by omega) k l g)
          (smallJet_nonneg p D q _) (mul_nonneg hΛ (smallJet_nonneg p D _ _))
      _ = Λ ^ 2 * (smallJet p D (i + 1) (a k l) * smallFrameJet p D X (q + 1) g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM (i + 1) (q + 1) k l (by omega) (by omega) (by omega))
        (by positivity)
  have h₂ (k l : L) : smallJet p D n (a k l * (Y j (X k (X l g)) - X k (X l (Y j g)))) ≤
      (1 + 2 * Fintype.card I) ^ n * (Λ ^ 2 * (1 + Fintype.card L) * M) := by
    refine smallJet_mul_le h.mul_le n fun i q hij => ?_
    calc
      _ ≤ smallJet p D i (a k l) *
          (Λ ^ 2 * (1 + Fintype.card L) * smallFrameJet p D X (q + 1) g) :=
        mul_le_mul_of_nonneg_left (h.comm_frame_frame_le (by omega) j k l g)
          (smallJet_nonneg p D i _)
      _ = Λ ^ 2 * (1 + Fintype.card L) *
          (smallJet p D i (a k l) * smallFrameJet p D X (q + 1) g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM i (q + 1) k l (by omega) (by omega) (by omega))
        (by positivity)
  have he : Y j (smallChartOperator X a g) - smallChartOperator X a (Y j g) =
      ∑ k, ∑ l, (Y j (a k l) * X k (X l g) +
        a k l * (Y j (X k (X l g)) - X k (X l (Y j g)))) := by
    rw [smallChartOperator_apply, smallChartOperator_apply, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hterm (k l : L) : smallJet p D n (Y j (a k l) * X k (X l g) +
      a k l * (Y j (X k (X l g)) - X k (X l (Y j g)))) ≤
      (1 + 2 * Fintype.card I) ^ m * (Λ ^ 2 * (2 + Fintype.card L)) * M := by
    refine (smallJet_add_le p D n _ _).trans ((add_le_add (h₁ k l) (h₂ k l)).trans ?_)
    calc
      _ = (1 + 2 * Fintype.card I) ^ n * (Λ ^ 2 * (2 + Fintype.card L)) * M := by ring
      _ ≤ _ := by
        have := pow_le_pow_right₀ hB (by omega : n ≤ m)
        gcongr
  rw [he]
  refine (smallJet_sum_le p D _ n _).trans ((sum_le_sum fun k _ =>
    (smallJet_sum_le p D _ n _).trans (sum_le_sum fun l _ => hterm k l)).trans (le_of_eq ?_))
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- The commutator of the operator with a word of letters, at one point. At most
`n + |w|` derivatives fall on a coefficient or on a value of the frame, and at most
`n + |w| + 1` in total. -/
theorem comm_word_le (w : List J) {n : ℕ} (hn : n + w.length ≤ m) {a : L → L → A} {g : A} {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : SmallPair p D X a g (n + w.length) M) :
    smallJet p D n (derivationWord Y w (smallChartOperator X a g) -
      smallChartOperator X a (derivationWord Y w g)) ≤
        letterConstant (Fintype.card I) (Fintype.card L) m Λ ^ w.length * M := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  set κ := letterConstant (Fintype.card I) (Fintype.card L) m Λ with hκ
  set C := (Fintype.card L : ℝ) ^ 2 *
    ((1 + 2 * Fintype.card I) ^ m * (Λ ^ 2 * (2 + Fintype.card L))) with hC
  have hC₀ : 0 ≤ C := by positivity
  have hκC : κ = Λ * (1 + Fintype.card L) + C := rfl
  have hκ₀ : 0 ≤ κ := letterConstant_nonneg _ _ _ hΛ
  have hΛκ : Λ * (1 + Fintype.card L) ≤ κ := by linarith only [hκC, hC₀]
  have hd : (0 : ℝ) ≤ Fintype.card L := Nat.cast_nonneg _
  induction w generalizing n with
  | nil =>
    change smallJet p D n (smallChartOperator X a g - smallChartOperator X a g) ≤ _
    rw [sub_self, smallJet_zero]
    positivity
  | cons j w ih =>
    rw [List.length_cons] at hn hM ⊢
    have h₁ : smallJet p D n (Y j (derivationWord Y w (smallChartOperator X a g) -
        smallChartOperator X a (derivationWord Y w g))) ≤ Λ * (κ ^ w.length * M) :=
      (h.letter j n _ (by omega)).trans (mul_le_mul_of_nonneg_left (ih (n := n + 1) (by omega)
        (by rwa [show n + 1 + w.length = n + (w.length + 1) by omega])) hΛ)
    have hpair : SmallPair p D X a (derivationWord Y w g) (n + 1) (κ ^ w.length * M) := by
      intro i q k l hi hq hiq
      calc
        _ ≤ smallJet p D i (a k l) * ((Λ * (1 + Fintype.card L)) ^ w.length *
            smallFrameJet p D X (q + w.length) g) :=
          mul_le_mul_of_nonneg_left (h.frame_word_le w (by omega) g) (smallJet_nonneg p D i _)
        _ = (Λ * (1 + Fintype.card L)) ^ w.length *
            (smallJet p D i (a k l) * smallFrameJet p D X (q + w.length) g) := by ring
        _ ≤ (Λ * (1 + Fintype.card L)) ^ w.length * M :=
          mul_le_mul_of_nonneg_left (hM i (q + w.length) k l (by omega) (by omega) (by omega))
            (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hΛκ _) hM₀
    have h₂ := h.comm_letter_le (n := n) (by omega) j (by positivity) hpair
    have he : derivationWord Y (j :: w) (smallChartOperator X a g) -
        smallChartOperator X a (derivationWord Y (j :: w) g) =
        Y j (derivationWord Y w (smallChartOperator X a g) -
          smallChartOperator X a (derivationWord Y w g)) +
        (Y j (smallChartOperator X a (derivationWord Y w g)) -
          smallChartOperator X a (Y j (derivationWord Y w g))) := by
      rw [derivationWord_cons, derivationWord_cons, map_sub]
      abel
    rw [he]
    refine (smallJet_add_le p D n _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have hΛ' : Λ ≤ Λ * (1 + Fintype.card L) := le_mul_of_one_le_right hΛ (by linarith)
    calc
      _ = (Λ + C) * (κ ^ w.length * M) := by ring
      _ ≤ κ * (κ ^ w.length * M) :=
        mul_le_mul_of_nonneg_right (by linarith only [hκC, hΛ']) (by positivity)
      _ = _ := by ring

end SmallChartLetters

end NLW
