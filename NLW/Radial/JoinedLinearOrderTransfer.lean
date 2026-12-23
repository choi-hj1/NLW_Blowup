module

public import NLW.Radial.JoinedLinearOrderPoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial loss in the change to the frame derivatives of the ball

Proposition 5.8, step 2 of the proof (the two representations on the overlap). For every `N` there
is an exponent `c` such that at every point `(x, Θ, y)`, `|y| = 1`, with `0.8 K < κ` and `κ ≤ K`, at
which the coefficients of the change of representation are bounded (`JoinedLinearOrderGood (N +
1)`), and for `|Ω₁| + |Ω₂| ≤ ε⁻¹`, the words of length at most `N` in the torus derivatives and the
frame of `f` at the corresponding point of the ball are at most `ε ^ (-c)` times the derivatives of
order at most `N` of the outer representation of `f` along `∂_x`, the torus derivatives and the
scaled rotations. The representation may be the one of fields or the one of sources, and it is used
only on the unit sphere.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- Assumed bounds at a point for the derivatives of the coefficients of the change of
representation. -/
structure JoinedLinearOrderPointBounds (N p : ℕ) (q : JoinedParams) (z : Outer) : Prop where
  four_le : 4 ≤ q.ε⁻¹
  omega : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹
  mem : z.1 ∈ q.clampInterval
  norm : ‖z.2.2‖ = 1
  amplitude : q.orderJet z N q.amplitudeRate ≤ q.ε⁻¹ ^ p
  phase : q.orderJet z N q.phaseRate ≤ q.ε⁻¹ ^ p
  radius : q.orderJet z N q.radiusRateInv ≤ q.ε⁻¹ ^ p
  coth : q.orderJet z N q.orderCoth ≤ q.ε⁻¹ ^ p
  ratio : q.orderJet z N q.orderRatio ≤ q.ε⁻¹ ^ p
  source : q.orderJet z N q.orderSource ≤ q.ε⁻¹ ^ p
  coordinate : ∀ i, q.orderJet z N (joinedLinearOrderCoordinate i) ≤ q.ε⁻¹ ^ p

namespace JoinedLinearOrderPointBounds

variable {N p : ℕ} {q : JoinedParams} {z : Outer} (h : JoinedLinearOrderPointBounds N p q z)

include h

private theorem one_le : 1 ≤ q.ε⁻¹ := (by norm_num : (1 : ℝ) ≤ 4).trans h.four_le

/-- Multiplication by one of the coefficients. -/
private theorem mul_le {a : Smooth} (ha : q.orderJet z N a ≤ q.ε⁻¹ ^ p) {n : ℕ} (hn : n ≤ N)
    (u : Smooth) : q.orderJet z n (a * u) ≤ q.ε⁻¹ ^ (2 * N + p) * q.orderJet z n u := by
  have h₁ := smallJet_mul_le_of_bound (p := joinedLinearPoint z) (D := joinedLinearOrderLetter q.S)
    (joinedLinearPoint_mul_le z) ((smallJet_mono _ _ hn a).trans ha) u
  have hc : (1 + 2 * (Fintype.card (Option Letters) : ℝ)) = 13 := by
    simp
    norm_num
  rw [hc, ← mul_assoc] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (smallJet_nonneg _ _ _ _))
  have ht := h.four_le
  have h13 : (13 : ℝ) ≤ q.ε⁻¹ ^ 2 := by nlinarith only [ht]
  rw [pow_add, pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans h.one_le) p)
  exact (pow_le_pow_left₀ (by norm_num) h13 n).trans
    (pow_le_pow_right₀ (one_le_pow₀ h.one_le) hn)

private theorem time_le {n : ℕ} (f : Ball) :
    q.orderJet z n (q.transition (ballTimeField q.ε q.Ω f)) ≤
      q.ε⁻¹ ^ 2 * q.orderJet z (n + 1) (q.transition f) := by
  have hi : 0 ≤ q.ε⁻¹ := zero_le_one.trans h.one_le
  have h₀ := smallJet_nonneg (joinedLinearPoint z) (joinedLinearOrderLetter q.S) (n + 1) (q.transition f)
  have h₁ (k : Fin 2) : q.orderJet z n (joinedSmoothLetter q.S (Sum.inl k) (q.transition f)) ≤
      q.orderJet z (n + 1) (q.transition f) :=
    smallJet_field_le _ (joinedLinearOrderLetter q.S) n (some (Sum.inl k)) _
  rw [q.transition_time]
  refine (smallJet_add_le _ _ _ _ _).trans ?_
  rw [smallJet_smul, smallJet_smul, abs_mul, abs_mul, abs_of_nonneg hi]
  calc
    _ ≤ q.ε⁻¹ * |q.Ω.1| * q.orderJet z (n + 1) (q.transition f) +
        q.ε⁻¹ * |q.Ω.2| * q.orderJet z (n + 1) (q.transition f) :=
      add_le_add (mul_le_mul_of_nonneg_left (h₁ 0) (by positivity))
        (mul_le_mul_of_nonneg_left (h₁ 1) (by positivity))
    _ = q.ε⁻¹ * (|q.Ω.1| + |q.Ω.2|) * q.orderJet z (n + 1) (q.transition f) := by ring
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.omega hi) h₀

private theorem euler_le {n : ℕ} (hn : n ≤ N) (f : Ball) :
    q.orderJet z n (q.transition (ballEulerField f)) ≤
      q.ε⁻¹ ^ (2 * (2 * N + p) + 3) * q.orderJet z (n + 1) (q.transition f) := by
  set J := q.orderJet z (n + 1) (q.transition f) with hJ
  have hJ₀ : 0 ≤ J := smallJet_nonneg _ _ _ _
  set B := q.ε⁻¹ ^ (2 * N + p) with hB
  have ht := h.four_le
  have hB₁ : 1 ≤ B := one_le_pow₀ h.one_le
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have h₀ : q.orderJet z n (q.transition (ballEulerField f)) = q.orderJet z n (q.radiusRateInv *
      (joinedSmoothRadial (q.transition f) - q.amplitudeRate * q.transition f -
        q.phaseRate * q.transition (ballTimeField q.ε q.Ω f))) :=
    joinedLinearOrder_jet_congr q.isOpen_clampInterval ⟨h.mem, h.norm⟩ n
      fun w hw => q.transition_euler_apply f hw.1
  have hsub (u v : Smooth) : q.orderJet z n (u - v) ≤ q.orderJet z n u + q.orderJet z n v := by
    have h₁ := smallJet_add_le (joinedLinearPoint z) (joinedLinearOrderLetter q.S) n u ((-1 : ℝ) • v)
    rwa [smallJet_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h₁
  have h₁ : q.orderJet z n (joinedSmoothRadial (q.transition f)) ≤ J :=
    smallJet_field_le _ (joinedLinearOrderLetter q.S) n none _
  have h₂ : q.orderJet z n (q.amplitudeRate * q.transition f) ≤ B * J :=
    (h.mul_le h.amplitude hn _).trans (mul_le_mul_of_nonneg_left (smallJet_le_succ _ _ _ _) hB₀)
  have h₃ : q.orderJet z n (q.phaseRate * q.transition (ballTimeField q.ε q.Ω f)) ≤
      B * (q.ε⁻¹ ^ 2 * J) :=
    (h.mul_le h.phase hn _).trans (mul_le_mul_of_nonneg_left (h.time_le f) hB₀)
  rw [h₀]
  refine (h.mul_le h.radius hn _).trans ?_
  have h₄ : q.orderJet z n (joinedSmoothRadial (q.transition f) - q.amplitudeRate * q.transition f -
      q.phaseRate * q.transition (ballTimeField q.ε q.Ω f)) ≤ B * q.ε⁻¹ ^ 3 * J := by
    refine ((hsub _ _).trans (add_le_add ((hsub _ _).trans (add_le_add h₁ h₂)) h₃)).trans ?_
    have h₅ : 1 + B + B * q.ε⁻¹ ^ 2 ≤ B * q.ε⁻¹ ^ 3 := by
      have h₆ : 2 + q.ε⁻¹ ^ 2 ≤ q.ε⁻¹ ^ 3 := by nlinarith only [ht, sq_nonneg q.ε⁻¹]
      have h₇ := mul_le_mul_of_nonneg_left h₆ hB₀
      linarith only [h₇, hB₁]
    have h₈ := mul_le_mul_of_nonneg_right h₅ hJ₀
    linarith only [h₈]
  refine (mul_le_mul_of_nonneg_left h₄ hB₀).trans_eq ?_
  rw [hB]
  ring

/-- One letter on the ball costs one derivative of the outer representation. -/
private theorem letter_le {n : ℕ} (hn : n ≤ N) (j : Letters) (f : Ball) :
    q.orderJet z n (q.transition (joinedLinearBallLetter j f)) ≤
      q.ε⁻¹ ^ (4 * (2 * N + p) + 4) * q.orderJet z (n + 1) (q.transition f) := by
  set J := q.orderJet z (n + 1) (q.transition f) with hJ
  have hJ₀ : 0 ≤ J := smallJet_nonneg _ _ _ _
  have ht := h.four_le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans h.one_le
  rcases j with k | i
  · have h₁ : q.transition (joinedLinearBallLetter (Sum.inl k) f) =
        joinedSmoothLetter q.S (Sum.inl k) (q.transition f) := (q.letter_transition (Sum.inl k) f).symm
    rw [h₁]
    refine (smallJet_field_le _ (joinedLinearOrderLetter q.S) n (some (Sum.inl k)) _).trans ?_
    exact le_mul_of_one_le_left hJ₀ (one_le_pow₀ h.one_le)
  · set B := q.ε⁻¹ ^ (2 * N + p) with hB
    have hB₁ : 1 ≤ B := one_le_pow₀ h.one_le
    have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
    have h₀ : q.orderJet z n (q.transition (joinedLinearBallLetter (Sum.inr i) f)) =
        q.orderJet z n (joinedLinearOrderCoordinate i * (q.orderCoth * q.transition (ballEulerField f)) +
          (joinedLinearOrderCoordinate (i + 2) * (q.orderRatio *
              joinedSmoothLetter q.S (Sum.inr (i + 2)) (q.transition f)) -
            joinedLinearOrderCoordinate (i + 1) * (q.orderRatio *
              joinedSmoothLetter q.S (Sum.inr i) (q.transition f)))) :=
      joinedLinearOrder_jet_congr q.isOpen_clampInterval ⟨h.mem, h.norm⟩ n
        fun w hw => q.transition_frame_apply f i hw.2
    have h₁ : q.orderJet z n (joinedLinearOrderCoordinate i *
        (q.orderCoth * q.transition (ballEulerField f))) ≤
          B * (B * (q.ε⁻¹ ^ (2 * (2 * N + p) + 3) * J)) :=
      (h.mul_le (h.coordinate i) hn _).trans (mul_le_mul_of_nonneg_left
        ((h.mul_le h.coth hn _).trans (mul_le_mul_of_nonneg_left (h.euler_le hn f) hB₀)) hB₀)
    have h₂ (k l : Fin 3) : q.orderJet z n (joinedLinearOrderCoordinate k * (q.orderRatio *
        joinedSmoothLetter q.S (Sum.inr l) (q.transition f))) ≤ B * (B * J) :=
      (h.mul_le (h.coordinate k) hn _).trans (mul_le_mul_of_nonneg_left
        ((h.mul_le h.ratio hn _).trans (mul_le_mul_of_nonneg_left
          (smallJet_field_le _ (joinedLinearOrderLetter q.S) n (some (Sum.inr l)) _) hB₀)) hB₀)
    have h₃ : q.orderJet z n (joinedLinearOrderCoordinate (i + 2) * (q.orderRatio *
          joinedSmoothLetter q.S (Sum.inr (i + 2)) (q.transition f)) -
        joinedLinearOrderCoordinate (i + 1) * (q.orderRatio *
          joinedSmoothLetter q.S (Sum.inr i) (q.transition f))) ≤ B * (B * J) + B * (B * J) := by
      have h₄ := smallJet_add_le (joinedLinearPoint z) (joinedLinearOrderLetter q.S) n
        (joinedLinearOrderCoordinate (i + 2) * (q.orderRatio *
          joinedSmoothLetter q.S (Sum.inr (i + 2)) (q.transition f)))
        ((-1 : ℝ) • (joinedLinearOrderCoordinate (i + 1) * (q.orderRatio *
          joinedSmoothLetter q.S (Sum.inr i) (q.transition f))))
      rw [smallJet_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h₄
      exact h₄.trans (add_le_add (h₂ _ _) (h₂ _ _))
    rw [h₀]
    refine ((smallJet_add_le _ _ _ _ _).trans (add_le_add h₁ h₃)).trans ?_
    have h₅ : q.ε⁻¹ ^ (2 * (2 * N + p) + 3) = B ^ 2 * q.ε⁻¹ ^ 3 := by rw [hB]; ring
    have h₆ : q.ε⁻¹ ^ (4 * (2 * N + p) + 4) = B ^ 4 * q.ε⁻¹ ^ 4 := by rw [hB]; ring
    rw [h₅, h₆]
    have h₇ : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB₁ (by norm_num)
    have h₈ : q.ε⁻¹ ^ 3 + 2 ≤ q.ε⁻¹ ^ 4 := by
      have h₉ : (4 : ℝ) ^ 3 ≤ q.ε⁻¹ ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
      nlinarith only [h₉, ht]
    have h₁₀ : B ^ 4 * q.ε⁻¹ ^ 3 + 2 * B ^ 2 ≤ B ^ 4 * q.ε⁻¹ ^ 4 := by
      have h₁₁ := mul_le_mul_of_nonneg_left h₈ (pow_nonneg hB₀ 4)
      linarith only [h₁₁, h₇]
    have h₁₂ := mul_le_mul_of_nonneg_right h₁₀ hJ₀
    linarith only [h₁₂, show B * (B * (B ^ 2 * q.ε⁻¹ ^ 3 * J)) + (B * (B * J) + B * (B * J)) =
      (B ^ 4 * q.ε⁻¹ ^ 3 + 2 * B ^ 2) * J by ring]

/-- The words on the ball in terms of the outer representation of a field. -/
private theorem word_le (b : List Letters) : ∀ {n : ℕ}, n + b.length ≤ N → ∀ f : Ball,
    q.orderJet z n (q.transition (ballFieldWord joinedLinearBallLetter b f)) ≤
      (q.ε⁻¹ ^ (4 * (2 * N + p) + 4)) ^ b.length * q.orderJet z (n + b.length) (q.transition f) := by
  induction b with
  | nil =>
    intro n _ f
    rw [List.length_nil, pow_zero, one_mul]
    exact le_rfl
  | cons j b ih =>
    intro n hn f
    rw [List.length_cons] at hn ⊢
    have hB : 0 ≤ q.ε⁻¹ ^ (4 * (2 * N + p) + 4) := pow_nonneg (zero_le_one.trans h.one_le) _
    refine (h.letter_le (by omega) j (ballFieldWord joinedLinearBallLetter b f)).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (n := n + 1) (by omega) f) hB).trans_eq ?_
    rw [show n + 1 + b.length = n + (b.length + 1) by omega]
    generalize q.ε⁻¹ ^ (4 * (2 * N + p) + 4) = B
    ring

end JoinedLinearOrderPointBounds

/-- For every `N` the coefficients are bounded at all points at which the conditions hold. -/
private theorem exists_pointBounds (N : ℕ) : ∃ p : ℕ, ∀ (q : JoinedParams) (z : Outer),
    JoinedLinearOrderGood (N + 1) q z.1 → |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ → ‖z.2.2‖ = 1 →
      JoinedLinearOrderPointBounds N p q z := by
  obtain ⟨c₁, h₁⟩ := joinedLinearOrderPoly_amplitude N
  obtain ⟨c₂, h₂⟩ := joinedLinearOrderPoly_phase N
  obtain ⟨c₃, h₃⟩ := joinedLinearOrderPoly_radius_inv N (N + 1)
  obtain ⟨c₄, h₄⟩ := joinedLinearOrderPoly_coth N (N + 1)
  obtain ⟨c₅, h₅⟩ := joinedLinearOrderPoly_ratio N (N + 1)
  obtain ⟨c₆, h₆⟩ := joinedLinearOrderPoly_source N (N + 1)
  refine ⟨N + 2 * N + (c₁ + c₂ + c₃ + c₄ + c₅ + c₆), fun q z hz hΩ hy => ?_⟩
  have ht := hz.range.four_le_inv
  have ht₁ : 1 ≤ q.ε⁻¹ := hz.range.one_le_inv
  have hN : (N : ℝ) + 1 ≤ q.ε⁻¹ ^ N := by
    have h : (N : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
    exact h.trans (pow_le_pow_left₀ zero_le_two (by linarith only [ht]) N)
  have hbound {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℕ} (h : JoinedJetLe N g z.1 (q.ε⁻¹ ^ c))
      (hc : c ≤ c₁ + c₂ + c₃ + c₄ + c₅ + c₆) :
      q.orderJet z N (joinedSmoothRadialFunction g hg) ≤
        q.ε⁻¹ ^ (N + 2 * N + (c₁ + c₂ + c₃ + c₄ + c₅ + c₆)) := by
    refine (joinedLinearOrder_jet_radial hg h).trans ?_
    refine (mul_le_mul_of_nonneg_right hN (pow_nonneg (zero_le_one.trans ht₁) c)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ ht₁ (by omega)
  refine ⟨ht, hΩ, hz.mem, hy, hbound _ (h₁ q z.1 hz) (by omega), hbound _ (h₂ q z.1 hz) (by omega),
    hbound _ (h₃ q z.1 hz) (by omega), hbound _ (h₄ q z.1 hz) (by omega),
    hbound _ (h₅ q z.1 hz) (by omega), hbound _ (h₆ q z.1 hz) (by omega), fun i => ?_⟩
  refine (joinedLinearOrder_jet_coordinate hz.range.one_le_S N i hy).trans ?_
  have h7 : (7 : ℝ) ≤ q.ε⁻¹ ^ 2 := by nlinarith only [ht]
  refine (pow_le_pow_left₀ (by norm_num) h7 N).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ ht₁ (by omega)

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap), for the outer
representation of a field. At a point `(x, Θ, y)` with `|y| = 1`, `ξ(x) ≥ ξ(x_c)`, at which the
conditions `JoinedLinearOrderGood (N + 1)` hold, and for `|Ω₁| + |Ω₂| ≤ ε⁻¹`, every word of length
at most `N` in the torus derivatives and the frame of `f` at the corresponding point of the ball is
at most `ε ^ (-c)` times the derivatives of order at most `N` of the outer representation. The
exponent `c` depends only on `N`. -/
theorem exists_word_le_transition (N : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) (z : Outer),
    JoinedLinearOrderGood (N + 1) q z.1 → |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ → ‖z.2.2‖ = 1 →
      q.xiCut ≤ q.xi z.1 → ∀ (f : Ball) (b : List Letters), b.length ≤ N →
        |(ballFieldWord joinedLinearBallLetter b f : Cell → ℝ) (q.outerPoint z)| ≤
          q.ε⁻¹ ^ c * q.orderJet z N (q.transition f) := by
  obtain ⟨p, hp⟩ := exists_pointBounds N
  refine ⟨(4 * (2 * N + p) + 4) * N, fun q z hz hΩ hy hx f b hb => ?_⟩
  have h := hp q z hz hΩ hy
  have h₁ := h.word_le b (n := 0) (by omega) f
  have ha := q.one_le_amplitude hx
  have h₂ : |(ballFieldWord joinedLinearBallLetter b f : Cell → ℝ) (q.outerPoint z)| ≤
      q.orderJet z 0 (q.transition (ballFieldWord joinedLinearBallLetter b f)) := by
    change _ ≤ |q.amplitude z.1 * _|
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans ha)]
    exact le_mul_of_one_le_left (abs_nonneg _) ha
  refine (h₂.trans h₁).trans (mul_le_mul ?_ (smallJet_mono _ _ (by omega) _)
    (smallJet_nonneg _ _ _ _) (pow_nonneg (zero_le_one.trans h.one_le) _))
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.one_le (Nat.mul_le_mul_left _ hb)

/-- The same bound for a source: `G` agrees on the unit sphere, for `x` in an open part `U` of
`0.8 K < κ < 1.7 K`, with the outer representation of `u` as a source. -/
theorem exists_word_le_sourceTransition (N : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) {U : Set ℝ},
    IsOpen U → U ⊆ q.clampInterval → ∀ z ∈ joinedLinearOrderLocus U,
      JoinedLinearOrderGood (N + 1) q z.1 → |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹ → q.xiCut ≤ q.xi z.1 →
        ∀ (u : Ball) (G : Smooth), (∀ w ∈ joinedLinearOrderLocus U,
          (G : Outer → ℝ) w = (q.sourceTransition u : Outer → ℝ) w) →
          ∀ b : List Letters, b.length ≤ N →
            |(ballFieldWord joinedLinearBallLetter b u : Cell → ℝ) (q.outerPoint z)| ≤
              q.ε⁻¹ ^ c * q.orderJet z N G := by
  obtain ⟨p, hp⟩ := exists_pointBounds N
  obtain ⟨c, hc⟩ := exists_word_le_transition N
  refine ⟨c + (2 * N + p), fun q {U} hU hUq z hz hgood hΩ hx u G hG b hb => ?_⟩
  have h := hp q z hgood hΩ hz.2
  have h₁ : q.orderJet z N (q.transition u) = q.orderJet z N (q.orderSource * G) := by
    refine joinedLinearOrder_jet_congr hU hz N fun w hw => ?_
    change _ = 4 * q.kappa w.1 / q.ε ^ 2 * (G : Outer → ℝ) w
    rw [hG w hw, q.sourceTransition_apply, q.transition_apply, JoinedParams.sourceFactor]
    have h₂ := (q.kappa_pos w.1).ne'
    have h₃ := q.eps_pos.ne'
    field_simp
  refine (hc q z hgood hΩ hz.2 hx u b hb).trans ?_
  rw [h₁, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.mul_le h.source le_rfl G)
    (pow_nonneg (zero_le_one.trans h.one_le) c)

end NLW
