module

public import NLW.Radial.BallEllipticMixedJet
public import NLW.Radial.BallEllipticOrder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square integrals of words in the frame and of chart derivatives

Section 5.5. The square integral over a hyperbolic ball, with a weight, of all words of length at
most `n` in the torus derivatives and the frame is equivalent to the square integral of the torus
derivatives of the chart derivatives of total order at most `n`. The constants depend only on `n`
and on the number of the torus directions: not on the weight, the radius of the ball, the measure on
the torus or the directions.
-/

public section

open Finset MeasureTheory
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell

universe u

/-- The square integral of all words of length at most `n` in the torus derivatives and the
frame of the ball. -/
@[expose] noncomputable def ballFrameIntegral {T : Type u} [Fintype T] (σ : Measure (ℝ × ℝ))
    (w : Space → ℝ) (R : ℝ) (t : T → ℝ × ℝ) (n : ℕ) (f : Ball) : ℝ≥0∞ :=
  ∑ k ∈ range (n + 1), ballWordSum (ballFrameLetter t) (ballJetIntegral σ w R 0) k f

/-- The square integral of the chart derivatives of order at most `n - |a| + r` of the torus
derivatives `∂^a f`, `|a| ≤ n`. -/
@[expose] noncomputable def ballMixedIntegral {T : Type u} [Fintype T] (σ : Measure (ℝ × ℝ))
    (w : Space → ℝ) (R : ℝ) (t : T → ℝ × ℝ) (n r : ℕ) (f : Ball) : ℝ≥0∞ :=
  ∑ k ∈ range (n + 1), ballWordSum (ballTorusLetter t) (ballJetIntegral σ w R (n - k + r)) k f

section Squares

private theorem enorm_sq {V : Type*} [NormedAddCommGroup V] (a : V) :
    ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem jetSq_le {j : ℕ} {g : Space → ℝ} {x : Space} {Λ : ℝ}
    (h : BallPointJetLe j (ballBoost x g) 0 Λ) {n : ℕ} (hj : j ≤ n) :
    ballJetSq j g x ≤ ENNReal.ofReal ((n + 1) * Λ ^ 2) := by
  have h₁ : ∀ k ∈ range (j + 1), ‖ballIntrinsicJet k g x‖ₑ ^ 2 ≤ ENNReal.ofReal (Λ ^ 2) :=
    fun k hk => by
      rw [enorm_sq]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (h k (Nat.lt_succ_iff.mp (mem_range.mp hk))) 2)
  refine (Finset.sum_le_card_nsmul _ _ _ h₁).trans ?_
  rw [card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have : (j : ℝ) ≤ n := by exact_mod_cast hj
  linarith only [this]

private theorem jets_of_sq {j : ℕ} {g : Space → ℝ} {x : Space} {P : ℝ≥0∞} (hP : P ≠ ⊤)
    (h : ballJetSq j g x ≤ P) : BallPointJetLe j (ballBoost x g) 0 √P.toReal := fun k hk => by
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ : ‖ballIntrinsicJet k g x‖ₑ ^ 2 ≤ P := (Finset.single_le_sum
    (f := fun k => ‖ballIntrinsicJet k g x‖ₑ ^ 2) (fun _ _ => zero_le)
    (mem_range.mpr (Nat.lt_succ_of_le hk))).trans h
  rw [enorm_sq] at h₁
  exact (ENNReal.ofReal_le_iff_le_toReal hP).mp h₁

private theorem jetSq_ne_top (j : ℕ) (g : Space → ℝ) (x : Space) : ballJetSq j g x ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top eNorm_ne_top

private theorem ofReal_sq_sqrt {P : ℝ≥0∞} (hP : P ≠ ⊤) {N C : ℝ} (hN : 0 ≤ N) :
    ENNReal.ofReal (N * (C * √P.toReal) ^ 2) = ENNReal.ofReal (N * C ^ 2) * P := by
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, ← mul_assoc,
    ENNReal.ofReal_mul (mul_nonneg hN (sq_nonneg C)), ENNReal.ofReal_toReal hP]

end Squares

section Words

variable {J : Type u} [Fintype J] (Y : J → Derivation ℝ Ball Ball)

/-- The number of words of length at most `n`, at least one. -/
private noncomputable def wordCount (J : Type u) [Fintype J] (n : ℕ) : ℝ :=
  1 + ∑ k ∈ range (n + 1), (Fintype.card J : ℝ) ^ k

private theorem one_le_wordCount (n : ℕ) : 1 ≤ wordCount J n :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

private theorem words_le {n : ℕ} {Φ : ℕ → Ball → ℝ≥0∞} {f : Ball} {X : ℝ≥0∞}
    (h : ∀ b : List J, b.length ≤ n → Φ b.length (ballFieldWord Y b f) ≤ X) :
    ∑ k ∈ range (n + 1), ballWordSum Y (Φ k) k f ≤ ENNReal.ofReal (wordCount J n) * X := by
  have h₁ : ∀ k ∈ range (n + 1), ballWordSum Y (Φ k) k f ≤ ((Fintype.card J : ℝ≥0∞) ^ k) * X := by
    intro k hk
    refine (Finset.sum_le_card_nsmul univ _ X fun b _ => ?_).trans ?_
    · have h₂ := h (List.ofFn b) (by
        rw [List.length_ofFn]
        exact Nat.lt_succ_iff.mp (mem_range.mp hk))
      rwa [List.length_ofFn] at h₂
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_rfl
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  have h₃ : ∑ k ∈ range (n + 1), (Fintype.card J : ℝ≥0∞) ^ k =
      ENNReal.ofReal (∑ k ∈ range (n + 1), (Fintype.card J : ℝ) ^ k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [h₃]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)

private theorem le_words {n : ℕ} (Φ : ℕ → Ball → ℝ≥0∞) (f : Ball) {b : List J} (hb : b.length ≤ n) :
    Φ b.length (ballFieldWord Y b f) ≤ ∑ k ∈ range (n + 1), ballWordSum Y (Φ k) k f := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ballWordSum Y (Φ k) k f)
    (fun _ _ => zero_le) (mem_range.mpr (Nat.lt_succ_of_le hb)))
  have h : Φ b.length (ballFieldWord Y b f) = Φ b.length (ballFieldWord Y (List.ofFn b.get) f) := by
    rw [List.ofFn_get]
  rw [h]
  exact Finset.single_le_sum (f := fun c : Fin b.length → J => Φ b.length
    (ballFieldWord Y (List.ofFn c) f)) (fun _ _ => zero_le) (mem_univ b.get)

private theorem words_ne_top {n : ℕ} (j : ℕ → ℕ) (f : Ball) (z : Cell) : ∑ k ∈ range (n + 1),
    ballWordSum Y (fun v => ballJetSq (j k) (ballSlice v z.1) z.2) k f ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => jetSq_ne_top _ _ _

end Words

section Integrals

variable {σ : Measure (ℝ × ℝ)} {w : Space → ℝ} {R : ℝ}

private theorem integral_words {J : Type u} [Fintype J] (Y : J → Derivation ℝ Ball Ball)
    (hw : Measurable w) (N : ℕ) (j : ℕ → ℕ) (f : Ball) :
    ∑ k ∈ range N, ballWordSum Y (ballJetIntegral σ w R (j k)) k f =
      ∫⁻ θ, ∫⁻ x in hyperbolicChartClosedBall 0 R, ENNReal.ofReal (w x) * ∑ k ∈ range N,
        ballWordSum Y (fun v => ballJetSq (j k) (ballSlice v θ) x) k f ∂hyperbolicChartVolume ∂σ := by
  unfold ballWordSum
  rw [Finset.sum_sigma', ballJetIntegral_sum hw _ (fun p : (k : ℕ) × (Fin k → J) => j p.1)
    fun p => ballFieldWord Y (List.ofFn p.2) f]
  refine lintegral_congr fun θ => lintegral_congr fun x => ?_
  rw [Finset.sum_sigma']

/-- A pointwise comparison on the ball gives the comparison of the square integrals. -/
private theorem integral_words_le {J J' : Type u} [Fintype J] [Fintype J']
    {Y : J → Derivation ℝ Ball Ball} {Y' : J' → Derivation ℝ Ball Ball} (hw : Measurable w)
    {N N' : ℕ} {j j' : ℕ → ℕ} {f f' : Ball} {C : ℝ}
    (h : ∀ θ : ℝ × ℝ, ∀ x ∈ hyperbolicChartClosedBall 0 R,
      ∑ k ∈ range N, ballWordSum Y (fun v => ballJetSq (j k) (ballSlice v θ) x) k f ≤
        ENNReal.ofReal C * ∑ k ∈ range N',
          ballWordSum Y' (fun v => ballJetSq (j' k) (ballSlice v θ) x) k f') :
    ∑ k ∈ range N, ballWordSum Y (ballJetIntegral σ w R (j k)) k f ≤
      ENNReal.ofReal C * ∑ k ∈ range N', ballWordSum Y' (ballJetIntegral σ w R (j' k)) k f' := by
  rw [integral_words Y hw, integral_words Y' hw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_hyperbolicChartClosedBall 0 R) fun x hx => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (h θ x hx) _

end Integrals

section Comparison

variable (T : Type u) [Fintype T] (n : ℕ)

private theorem mixed_of_sq {T : Type u} [Fintype T] {n r : ℕ} (t : T → ℝ × ℝ) (f : Ball) (z : Cell) :
    BallMixedJetLe t n r f z √(∑ k ∈ range (n + 1), ballWordSum (ballTorusLetter t)
      (fun v => ballJetSq (n - k + r) (ballSlice v z.1) z.2) k f).toReal := fun a j ha => by
  have h := le_words (ballTorusLetter t)
    (fun k v => ballJetSq (n - k + r) (ballSlice v z.1) z.2) f (n := n) (b := a) (by omega)
  exact (jets_of_sq (words_ne_top _ _ f z) h).mono (by omega) le_rfl

private theorem frame_of_sq {T : Type u} [Fintype T] {n : ℕ} (t : T → ℝ × ℝ) (f : Ball) (z : Cell)
    (b : List (T ⊕ Fin 3)) (hb : b.length ≤ n) :
    |(ballFieldWord (ballFrameLetter t) b f : Cell → ℝ) z| ≤
      √(∑ k ∈ range (n + 1), ballWordSum (ballFrameLetter t)
        (fun v => ballJetSq 0 (ballSlice v z.1) z.2) k f).toReal := by
  have h := le_words (ballFrameLetter t) (fun _ v => ballJetSq 0 (ballSlice v z.1) z.2) f hb
  have h₁ := jets_of_sq (words_ne_top (ballFrameLetter t) (fun _ => 0) f z) h 0 le_rfl
  rwa [norm_iteratedFDeriv_zero_ballBoost] at h₁

private theorem value_jets {g : Ball} {z : Cell} {Λ : ℝ} (h : |(g : Cell → ℝ) z| ≤ Λ) :
    BallPointJetLe 0 (ballBoost z.2 (ballSlice g z.1)) 0 Λ := fun i hi => by
  obtain rfl := Nat.le_zero.mp hi
  rw [norm_iteratedFDeriv_zero_ballBoost]
  exact h

private theorem jet_const_one_le {C : ℝ} (hC : 1 ≤ C) {J : Type u} [Fintype J] (n l : ℕ) :
    1 ≤ wordCount J n * (l + 1) * C ^ 2 :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_wordCount n)
    (le_add_of_nonneg_left (Nat.cast_nonneg l))) (one_le_pow₀ hC)

/-- The words in the torus derivatives and the frame are bounded by the torus derivatives of
the chart derivatives. -/
theorem exists_ballFrameIntegral_le : ∃ C ≥ (1 : ℝ), ∀ {σ : Measure (ℝ × ℝ)} {w : Space → ℝ},
    Measurable w → ∀ (R : ℝ) (t : T → ℝ × ℝ) (f : Ball),
      ballFrameIntegral σ w R t n f ≤ ENNReal.ofReal C * ballMixedIntegral σ w R t n 0 f := by
  obtain ⟨C, hC, h⟩ := exists_words_of_mixedJet T n
  refine ⟨wordCount (T ⊕ Fin 3) n * ((0 : ℕ) + 1) * C ^ 2, jet_const_one_le hC n 0,
    fun {σ w} hw R t f => integral_words_le hw fun θ x _ => ?_⟩
  have h₁ := h (mixed_of_sq (r := 0) (n := n) t f (θ, x))
  have hc := words_ne_top (n := n) (ballTorusLetter t) (fun k => n - k + 0) f (θ, x)
  refine (words_le (ballFrameLetter t) (Φ := fun _ v => ballJetSq 0 (ballSlice v θ) x) fun b hb =>
    jetSq_le (value_jets (z := (θ, x)) (h₁ b hb)) le_rfl).trans ?_
  rw [ofReal_sq_sqrt hc (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by
    linarith only [one_le_wordCount (J := T ⊕ Fin 3) n]), ← mul_assoc]

/-- The torus derivatives of the chart derivatives are bounded by the words in the torus
derivatives and the frame. -/
theorem exists_ballMixedIntegral_le : ∃ C ≥ (1 : ℝ), ∀ {σ : Measure (ℝ × ℝ)} {w : Space → ℝ},
    Measurable w → ∀ (R : ℝ) (t : T → ℝ × ℝ) (f : Ball),
      ballMixedIntegral σ w R t n 0 f ≤ ENNReal.ofReal C * ballFrameIntegral σ w R t n f := by
  obtain ⟨C, hC, h⟩ := exists_mixedJet_of_words.{u} n
  refine ⟨wordCount T n * (n + 1) * C ^ 2, jet_const_one_le hC n n,
    fun {σ w} hw R t f => integral_words_le hw fun θ x _ => ?_⟩
  have h₁ := h (frame_of_sq (n := n) t f (θ, x))
  have hc := words_ne_top (n := n) (ballFrameLetter t) (fun _ => 0) f (θ, x)
  refine (words_le (ballTorusLetter t) (Φ := fun k v => ballJetSq (n - k + 0) (ballSlice v θ) x)
    fun a ha => jetSq_le (n := n) (h₁ a (n - a.length) (by omega)) (by omega)).trans ?_
  rw [ofReal_sq_sqrt hc (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by
    linarith only [one_le_wordCount (J := T) n]), ← mul_assoc]

/-- The words of length at most `n` of a frame derivative of `f` are bounded by the chart
derivatives of order at most `n - |a| + 1` of the torus derivatives `∂^a f`, `|a| ≤ n`. -/
theorem exists_ballFrameIntegral_frame_le : ∃ C ≥ (1 : ℝ), ∀ {σ : Measure (ℝ × ℝ)}
    {w : Space → ℝ}, Measurable w → ∀ (R : ℝ) (t : T → ℝ × ℝ) (f : Ball) (i : Fin 3),
      ballFrameIntegral σ w R t n (joinedLinearFrame i f) ≤
        ENNReal.ofReal C * ballMixedIntegral σ w R t n 1 f := by
  obtain ⟨C, hC, h⟩ := exists_words_of_mixedJet T n
  obtain ⟨D, hD, h'⟩ := BallMixedJetLe.exists_frame.{u} n 0
  refine ⟨wordCount (T ⊕ Fin 3) n * ((0 : ℕ) + 1) * (C * D) ^ 2,
    jet_const_one_le (one_le_mul_of_one_le_of_one_le hC hD) n 0,
    fun {σ w} hw R t f i => integral_words_le hw fun θ x _ => ?_⟩
  have h₁ := h (h' (mixed_of_sq (r := 1) (n := n) t f (θ, x)) i)
  have hc := words_ne_top (n := n) (ballTorusLetter t) (fun k => n - k + 1) f (θ, x)
  refine (words_le (ballFrameLetter t) (Φ := fun _ v => ballJetSq 0 (ballSlice v θ) x) fun b hb =>
    jetSq_le (value_jets (z := (θ, x)) (h₁ b hb)) le_rfl).trans ?_
  rw [← mul_assoc C D, ofReal_sq_sqrt hc (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by
    linarith only [one_le_wordCount (J := T ⊕ Fin 3) n]), ← mul_assoc]

private theorem mixed_base {T : Type u} {t : T → ℝ × ℝ} {n : ℕ} {u : Ball} {θ : ℝ × ℝ} {x : Space}
    {Λ : ℝ} (h : BallMixedJetLe t n 0 u (θ, x) Λ) : BallPointJetLe n (ballBoost x (ballSlice u θ)) 0 Λ :=
  h [] n (by simp)

private theorem source_pointwise {T : Type u} [Fintype T] {n : ℕ} {C D : ℝ}
    (h : ∀ {t : T → ℝ × ℝ} {z : Cell} {Λ : ℝ} {u : Ball}, (∀ b : List (T ⊕ Fin 3), b.length ≤ n →
      |(ballFieldWord (ballFrameLetter t) b u : Cell → ℝ) z| ≤ Λ) → BallMixedJetLe t n 0 u z (C * Λ))
    (h' : ∀ {t : T → ℝ × ℝ} {S : ℝ} {z : Cell} {Λ : ℝ} {u : Ball}, 1 ≤ S ∧ ‖z.2‖ ≤ S →
      BallMixedJetLe t n 0 u z Λ → ∀ b : List (T ⊕ Fin 3), b.length ≤ n →
        BallMixedJetLe t (n - b.length) 0 (ballFieldWord (smallBallLetter t S) b u) z (D * Λ))
    {S : ℝ} (hS : 1 ≤ S) (t : T → ℝ × ℝ) (f : Ball) (θ : ℝ × ℝ) {x : Space} (hx : ‖x‖ ≤ S) :
    ∑ k ∈ range (n + 1), ballWordSum (smallBallLetter t S)
        (fun v => ballJetSq (n - k) (ballSlice v θ) x) k f ≤
      ENNReal.ofReal (wordCount (T ⊕ Fin 3) n * (n + 1) * (D * C) ^ 2) *
        ∑ k ∈ range (n + 1), ballWordSum (ballFrameLetter t)
          (fun v => ballJetSq 0 (ballSlice v θ) x) k f := by
  have hc := words_ne_top (n := n) (ballFrameLetter t) (fun _ => 0) f (θ, x)
  have h₁ := h' (S := S) (z := (θ, x)) ⟨hS, hx⟩ (h (frame_of_sq (n := n) t f (θ, x)))
  refine (words_le (smallBallLetter t S) (Φ := fun k v => ballJetSq (n - k) (ballSlice v θ) x)
    fun b hb => jetSq_le (mixed_base (h₁ b hb)) (Nat.sub_le n b.length)).trans ?_
  rw [← mul_assoc D C, ofReal_sq_sqrt hc (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by
    linarith only [one_le_wordCount (J := T ⊕ Fin 3) n]), ← mul_assoc]

/-- The derivatives of a source in the elliptic estimate, with the torus derivatives and the
rotations divided by `S` as letters, are bounded on `sinh ξ ≤ S` by the words in the torus
derivatives and the frame. -/
theorem exists_ballSourceIntegral_le : ∃ C ≥ (1 : ℝ), ∀ {σ : Measure (ℝ × ℝ)} {w : Space → ℝ},
    Measurable w → ∀ {R S : ℝ}, 1 ≤ S → Real.sinh R ≤ S → ∀ (t : T → ℝ × ℝ) (h : Ball),
      ballSourceIntegral σ w R (smallBallLetter t S) (n + 1) h ≤
        ENNReal.ofReal C * ballFrameIntegral σ w R t n h := by
  obtain ⟨C, hC, h⟩ := exists_mixedJet_of_words.{u} n
  obtain ⟨D, hD, h'⟩ := exists_tangential_of_mixedJet T n
  refine ⟨wordCount (T ⊕ Fin 3) n * (n + 1) * (D * C) ^ 2,
    jet_const_one_le (one_le_mul_of_one_le_of_one_le hD hC) n n, ?_⟩
  intro σ w hw R S hS hR t f
  have hj : ballSourceIntegral σ w R (smallBallLetter t S) (n + 1) f =
      ∑ k ∈ range (n + 1), ballWordSum (smallBallLetter t S) (ballJetIntegral σ w R (n - k)) k f := by
    unfold ballSourceIntegral
    simp only [Nat.add_sub_cancel]
  rw [hj]
  refine integral_words_le (j := fun k => n - k) (j' := fun _ => 0) hw fun θ x hx => ?_
  refine source_pointwise h h' hS t f θ ?_
  have h₀ : hyperbolicChartDist x 0 ≤ R := hx
  rw [hyperbolicChartDist, joinedHyperboloidBoost_zero] at h₀
  rw [← Real.sinh_arsinh ‖x‖]
  exact (Real.sinh_le_sinh.mpr h₀).trans hR

end Comparison

end NLW
