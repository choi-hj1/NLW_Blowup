module

public import NLW.Radial.JoinedLinearOrderTransfer

import all NLW.Radial.JoinedLinearOrderTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change of representation with directional derivatives only

Section 5.1, (5.2). The change of representation translates the torus variable along `Ω` only. At a
point `(x, Θ, y)` with `|y| = 1` and `0.8 K < κ < 1.7 K` the words of length at most `N` in `∂_τ`
and the frame `E_i` of a function on the ball are bounded by the derivatives of order at most `N` of
its outer representation along `∂_x`, `∂_Ω = Ω · ∂_Θ` and the scaled rotations, with a loss `ε ^
(-c)` where `c` depends only on `N`. The bound is stated for the representation of sources, under
the hypotheses of `exists_line_word_le_source`. The one of fields occurs only in the proof.
-/

public section

open Finset Set
open scoped ContDiff

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The derivatives of order at most `n` at `z` along `∂_x`, `∂_Ω` and the scaled rotations. -/
noncomputable abbrev JoinedParams.linePointJet (q : JoinedParams) (z : Outer) (n : ℕ) (u : Smooth) : ℝ :=
  smallJet (joinedLinearPoint z) q.outerField n u

namespace JoinedParams

variable (q : JoinedParams)

theorem outerField_time_apply (u : Smooth) : q.outerField (some none) u =
    q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) u + q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) u := rfl

/-- The outer representation of `∂_τ f` is `ε⁻¹ ∂_Ω` of the one of `f`. -/
theorem transition_time_eq (f : Ball) : q.transition (ballTimeField q.ε q.Ω f) =
    q.ε⁻¹ • q.outerField (some none) (q.transition f) := by
  rw [q.transition_time, outerField_time_apply, smul_add, smul_smul, smul_smul]

/-- For `|Ω₁| + |Ω₂| ≤ 1` the directional derivatives are bounded by all derivatives. -/
theorem linePointJet_le (hΩ : |q.Ω.1| + |q.Ω.2| ≤ 1) (z : Outer) (n : ℕ) (u : Smooth) :
    q.linePointJet z n u ≤ q.orderJet z n u := by
  induction n generalizing u with
  | zero => exact le_rfl
  | succ n ih =>
    have h₁ : |q.Ω.1| ≤ 1 := by linarith only [hΩ, abs_nonneg q.Ω.2]
    have h₂ : |q.Ω.2| ≤ 1 := by linarith only [hΩ, abs_nonneg q.Ω.1]
    have hn (v : Smooth) : 0 ≤ q.orderJet z n v := smallJet_nonneg _ _ _ _
    have ht : q.linePointJet z n (q.outerField (some none) u) ≤
        q.orderJet z n (joinedSmoothLetter q.S (Sum.inl 0) u) +
          q.orderJet z n (joinedSmoothLetter q.S (Sum.inl 1) u) := by
      rw [outerField_time_apply]
      refine (smallJet_add_le _ _ _ _ _).trans ?_
      rw [smallJet_smul, smallJet_smul]
      exact add_le_add ((mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)).trans
        (mul_le_of_le_one_left (hn _) h₁)) ((mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)).trans
          (mul_le_of_le_one_left (hn _) h₂))
    change _ + ∑ k, smallJet _ _ n (q.outerField k u) ≤
      _ + ∑ j, smallJet _ _ n (joinedLinearOrderLetter q.S j u)
    refine add_le_add le_rfl ?_
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    refine add_le_add (ih _) (add_le_add ht (sum_le_sum fun i _ => ih _))

/-- The directional derivatives at a point of the unit sphere depend only on the values there. -/
theorem linePointJet_congr {U : Set ℝ} (hU : IsOpen U) {z : Outer} (hz : z ∈ joinedLinearOrderLocus U)
    (n : ℕ) {u u' : Smooth} (h : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = (u' : Outer → ℝ) z) :
    q.linePointJet z n u = q.linePointJet z n u' := by
  have h₀ : joinedLinearPoint z u = joinedLinearPoint z u' := congrArg abs (h z hz)
  induction n generalizing u u' with
  | zero => exact h₀
  | succ n ih =>
    have hletter (j : Option Letters) : ∀ w ∈ joinedLinearOrderLocus U,
        (joinedLinearOrderLetter q.S j u : Outer → ℝ) w =
          (joinedLinearOrderLetter q.S j u' : Outer → ℝ) w := fun w hw => by
      have h₁ := joinedLinearOrder_letter_eq_zero (S := q.S) hU (u := u - u')
        (fun w hw => sub_eq_zero.2 (h w hw)) j w hw
      rw [map_sub] at h₁
      exact sub_eq_zero.1 h₁
    have hfield (k : Option (Option (Fin 3))) : ∀ w ∈ joinedLinearOrderLocus U,
        (q.outerField k u : Outer → ℝ) w = (q.outerField k u' : Outer → ℝ) w := fun w hw => by
      rcases k with - | - | i
      · exact hletter none w hw
      · exact congrArg₂ (fun a b : ℝ => q.Ω.1 * a + q.Ω.2 * b) (hletter (some (Sum.inl 0)) w hw)
          (hletter (some (Sum.inl 1)) w hw)
      · exact hletter (some (Sum.inr i)) w hw
    change joinedLinearPoint z u + _ = joinedLinearPoint z u' + _
    rw [h₀]
    exact congrArg _ (sum_congr rfl fun k _ => ih (hfield k) (congrArg abs (hfield k z hz)))

end JoinedParams

section Point

variable {N p : ℕ} {q : JoinedParams} {z : Outer} (h : JoinedLinearOrderPointBounds N p q z)
  (hΩ : |q.Ω.1| + |q.Ω.2| ≤ 1)

include h hΩ

/-- Multiplication by one of the coefficients of the change of representation. -/
private theorem line_mul_le {a : Smooth} (ha : q.orderJet z N a ≤ q.ε⁻¹ ^ p) {n : ℕ} (hn : n ≤ N)
    (u : Smooth) : q.linePointJet z n (a * u) ≤ q.ε⁻¹ ^ (2 * N + p) * q.linePointJet z n u := by
  have h₁ := smallJet_mul_le_of_bound (p := joinedLinearPoint z) (D := q.outerField)
    (joinedLinearPoint_mul_le z)
      ((q.linePointJet_le hΩ z n a).trans ((smallJet_mono _ _ hn a).trans ha)) u
  have hc : (1 + 2 * (Fintype.card (Option (Option (Fin 3))) : ℝ)) = 11 := by
    simp
    norm_num
  rw [hc, ← mul_assoc] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (smallJet_nonneg _ _ _ _))
  have ht := h.four_le
  have h13 : (11 : ℝ) ≤ q.ε⁻¹ ^ 2 := by nlinarith only [ht]
  rw [pow_add, pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans h.one_le) p)
  exact (pow_le_pow_left₀ (by norm_num) h13 n).trans
    (pow_le_pow_right₀ (one_le_pow₀ h.one_le) hn)

omit hΩ in
private theorem line_time_le {n : ℕ} (f : Ball) :
    q.linePointJet z n (q.transition (ballTimeField q.ε q.Ω f)) ≤
      q.ε⁻¹ * q.linePointJet z (n + 1) (q.transition f) := by
  have hi : 0 ≤ q.ε⁻¹ := zero_le_one.trans h.one_le
  rw [q.transition_time_eq, JoinedParams.linePointJet, smallJet_smul, abs_of_nonneg hi]
  exact mul_le_mul_of_nonneg_left (smallJet_field_le _ q.outerField n (some none) _) hi

private theorem line_euler_le {n : ℕ} (hn : n ≤ N) (f : Ball) :
    q.linePointJet z n (q.transition (ballEulerField f)) ≤
      q.ε⁻¹ ^ (2 * (2 * N + p) + 3) * q.linePointJet z (n + 1) (q.transition f) := by
  set J := q.linePointJet z (n + 1) (q.transition f) with hJ
  have hJ₀ : 0 ≤ J := smallJet_nonneg _ _ _ _
  set B := q.ε⁻¹ ^ (2 * N + p) with hB
  have ht := h.four_le
  have hB₁ : 1 ≤ B := one_le_pow₀ h.one_le
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have h₀ : q.linePointJet z n (q.transition (ballEulerField f)) = q.linePointJet z n (q.radiusRateInv *
      (joinedSmoothRadial (q.transition f) - q.amplitudeRate * q.transition f -
        q.phaseRate * q.transition (ballTimeField q.ε q.Ω f))) :=
    q.linePointJet_congr q.isOpen_clampInterval ⟨h.mem, h.norm⟩ n
      fun w hw => q.transition_euler_apply f hw.1
  have hsub (u v : Smooth) : q.linePointJet z n (u - v) ≤ q.linePointJet z n u + q.linePointJet z n v := by
    have h₁ := smallJet_add_le (joinedLinearPoint z) q.outerField n u ((-1 : ℝ) • v)
    rwa [smallJet_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h₁
  have h₁ : q.linePointJet z n (joinedSmoothRadial (q.transition f)) ≤ J :=
    smallJet_field_le _ q.outerField n none _
  have h₂ : q.linePointJet z n (q.amplitudeRate * q.transition f) ≤ B * J :=
    (line_mul_le h hΩ h.amplitude hn _).trans
      (mul_le_mul_of_nonneg_left (smallJet_le_succ _ _ _ _) hB₀)
  have h₃ : q.linePointJet z n (q.phaseRate * q.transition (ballTimeField q.ε q.Ω f)) ≤
      B * (q.ε⁻¹ * J) :=
    (line_mul_le h hΩ h.phase hn _).trans (mul_le_mul_of_nonneg_left (line_time_le h f) hB₀)
  rw [h₀]
  refine (line_mul_le h hΩ h.radius hn _).trans ?_
  have h₄ : q.linePointJet z n (joinedSmoothRadial (q.transition f) - q.amplitudeRate * q.transition f -
      q.phaseRate * q.transition (ballTimeField q.ε q.Ω f)) ≤ B * q.ε⁻¹ ^ 3 * J := by
    refine ((hsub _ _).trans (add_le_add ((hsub _ _).trans (add_le_add h₁ h₂)) h₃)).trans ?_
    have h₅ : 1 + B + B * q.ε⁻¹ ≤ B * q.ε⁻¹ ^ 3 := by
      have h₆ : 2 + q.ε⁻¹ ≤ q.ε⁻¹ ^ 3 := by nlinarith only [ht, sq_nonneg q.ε⁻¹]
      have h₇ := mul_le_mul_of_nonneg_left h₆ hB₀
      linarith only [h₇, hB₁]
    have h₈ := mul_le_mul_of_nonneg_right h₅ hJ₀
    linarith only [h₈]
  refine (mul_le_mul_of_nonneg_left h₄ hB₀).trans_eq ?_
  rw [hB]
  ring

/-- One of the fields `∂_τ`, `E_i` on the ball costs one directional derivative of the outer
representation. -/
private theorem line_letter_le {n : ℕ} (hn : n ≤ N) (j : Option (Fin 3)) (f : Ball) :
    q.linePointJet z n (q.transition (q.ballField j f)) ≤
      q.ε⁻¹ ^ (4 * (2 * N + p) + 4) * q.linePointJet z (n + 1) (q.transition f) := by
  set J := q.linePointJet z (n + 1) (q.transition f) with hJ
  have hJ₀ : 0 ≤ J := smallJet_nonneg _ _ _ _
  have ht := h.four_le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans h.one_le
  rcases j with - | i
  · refine (line_time_le h f).trans (mul_le_mul_of_nonneg_right ?_ hJ₀)
    exact le_self_pow₀ h.one_le (by omega)
  · set B := q.ε⁻¹ ^ (2 * N + p) with hB
    have hB₁ : 1 ≤ B := one_le_pow₀ h.one_le
    have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
    have h₀ : q.linePointJet z n (q.transition (joinedLinearFrame i f)) =
        q.linePointJet z n (joinedLinearOrderCoordinate i * (q.orderCoth * q.transition (ballEulerField f)) +
          (joinedLinearOrderCoordinate (i + 2) * (q.orderRatio *
              joinedSmoothLetter q.S (Sum.inr (i + 2)) (q.transition f)) -
            joinedLinearOrderCoordinate (i + 1) * (q.orderRatio *
              joinedSmoothLetter q.S (Sum.inr i) (q.transition f)))) :=
      q.linePointJet_congr q.isOpen_clampInterval ⟨h.mem, h.norm⟩ n
        fun w hw => q.transition_frame_apply f i hw.2
    have h₁ : q.linePointJet z n (joinedLinearOrderCoordinate i *
        (q.orderCoth * q.transition (ballEulerField f))) ≤
          B * (B * (q.ε⁻¹ ^ (2 * (2 * N + p) + 3) * J)) :=
      (line_mul_le h hΩ (h.coordinate i) hn _).trans (mul_le_mul_of_nonneg_left
        ((line_mul_le h hΩ h.coth hn _).trans
          (mul_le_mul_of_nonneg_left (line_euler_le h hΩ hn f) hB₀)) hB₀)
    have h₂ (k l : Fin 3) : q.linePointJet z n (joinedLinearOrderCoordinate k * (q.orderRatio *
        joinedSmoothLetter q.S (Sum.inr l) (q.transition f))) ≤ B * (B * J) :=
      (line_mul_le h hΩ (h.coordinate k) hn _).trans (mul_le_mul_of_nonneg_left
        ((line_mul_le h hΩ h.ratio hn _).trans (mul_le_mul_of_nonneg_left
          (smallJet_field_le _ q.outerField n (some (some l)) _) hB₀)) hB₀)
    have h₃ : q.linePointJet z n (joinedLinearOrderCoordinate (i + 2) * (q.orderRatio *
          joinedSmoothLetter q.S (Sum.inr (i + 2)) (q.transition f)) -
        joinedLinearOrderCoordinate (i + 1) * (q.orderRatio *
          joinedSmoothLetter q.S (Sum.inr i) (q.transition f))) ≤ B * (B * J) + B * (B * J) := by
      have h₄ := smallJet_add_le (joinedLinearPoint z) q.outerField n
        (joinedLinearOrderCoordinate (i + 2) * (q.orderRatio *
          joinedSmoothLetter q.S (Sum.inr (i + 2)) (q.transition f)))
        ((-1 : ℝ) • (joinedLinearOrderCoordinate (i + 1) * (q.orderRatio *
          joinedSmoothLetter q.S (Sum.inr i) (q.transition f))))
      rw [smallJet_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h₄
      exact h₄.trans (add_le_add (h₂ _ _) (h₂ _ _))
    change q.linePointJet z n (q.transition (joinedLinearFrame i f)) ≤ _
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

private theorem line_word_le (b : List (Option (Fin 3))) : ∀ {n : ℕ}, n + b.length ≤ N → ∀ f : Ball,
    q.linePointJet z n (q.transition (derivationWord q.ballField b f)) ≤
      (q.ε⁻¹ ^ (4 * (2 * N + p) + 4)) ^ b.length * q.linePointJet z (n + b.length) (q.transition f) := by
  induction b with
  | nil =>
    intro n _ f
    rw [List.length_nil, pow_zero, one_mul]
    exact le_rfl
  | cons j b ih =>
    intro n hn f
    rw [List.length_cons] at hn ⊢
    have hB : 0 ≤ q.ε⁻¹ ^ (4 * (2 * N + p) + 4) := pow_nonneg (zero_le_one.trans h.one_le) _
    refine (line_letter_le h hΩ (by omega) j (derivationWord q.ballField b f)).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (n := n + 1) (by omega) f) hB).trans_eq ?_
    rw [show n + 1 + b.length = n + (b.length + 1) by omega]
    generalize q.ε⁻¹ ^ (4 * (2 * N + p) + 4) = B
    ring

end Point

/-- Section 5.1, with directional derivatives, for the sources. For every `N` there is an exponent
`c` such that at every point `z = (x, Θ, y)` with `|y| = 1`, `x` in an open part `U` of `0.8 K < κ <
1.7 K`, at which the conditions `JoinedLinearOrderGood (N + 1)` hold, and for `|Ω₁| + |Ω₂| ≤ 1`, the
following holds. If `G` agrees on the unit sphere, for `x ∈ U`, with the outer representation of `u`
as a source, then the outer representation as a source of every word of length at most `N` in `∂_τ`
and the frame, applied to `u`, is at `z` at most `ε ^ (-c)` times the derivatives of order at most
`N` of `G` along `∂_x`, `∂_Ω` and the scaled rotations. For `ξ(x) ≥ ξ(x_c)` the same bound holds for
the value of the word at the corresponding point of the ball. -/
theorem exists_line_word_le_source (N : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) {U : Set ℝ},
    IsOpen U → U ⊆ q.clampInterval → ∀ z ∈ joinedLinearOrderLocus U,
      JoinedLinearOrderGood (N + 1) q z.1 → |q.Ω.1| + |q.Ω.2| ≤ 1 → ∀ (u : Ball) (G : Smooth),
        (∀ w ∈ joinedLinearOrderLocus U, (G : Outer → ℝ) w = (q.sourceTransition u : Outer → ℝ) w) →
          ∀ b : List (Option (Fin 3)), b.length ≤ N →
            |(q.sourceTransition (derivationWord q.ballField b u) : Outer → ℝ) z| ≤
                q.ε⁻¹ ^ c * q.linePointJet z N G ∧
              (q.xiCut ≤ q.xi z.1 → |(derivationWord q.ballField b u : Cell → ℝ) (q.outerPoint z)| ≤
                q.ε⁻¹ ^ c * q.linePointJet z N G) := by
  obtain ⟨p, hp⟩ := exists_pointBounds N
  refine ⟨(4 * (2 * N + p) + 4) * N + (2 * N + p), fun q {U} hU hUq z hz hgood hΩ u G hG b hb => ?_⟩
  have h := hp q z hgood (hΩ.trans hgood.range.one_le_inv) hz.2
  have ht := h.one_le
  have h₁ : q.linePointJet z N (q.transition u) = q.linePointJet z N (q.orderSource * G) := by
    refine q.linePointJet_congr hU hz N fun w hw => ?_
    change _ = 4 * q.kappa w.1 / q.ε ^ 2 * (G : Outer → ℝ) w
    rw [hG w hw, q.sourceTransition_apply, q.transition_apply, JoinedParams.sourceFactor]
    have h₂ := (q.kappa_pos w.1).ne'
    have h₃ := q.eps_pos.ne'
    field_simp
  have key : q.amplitude z.1 * |(derivationWord q.ballField b u : Cell → ℝ) (q.outerPoint z)| ≤
      q.ε⁻¹ ^ ((4 * (2 * N + p) + 4) * N + (2 * N + p)) * q.linePointJet z N G := by
    have h₂ : q.amplitude z.1 * |(derivationWord q.ballField b u : Cell → ℝ) (q.outerPoint z)| =
        q.linePointJet z 0 (q.transition (derivationWord q.ballField b u)) := by
      change _ = |q.amplitude z.1 * _|
      rw [abs_mul, abs_of_pos (q.amplitude_pos _)]
      rfl
    have h₃ := (line_word_le h hΩ b (n := 0) (by omega) u).trans (mul_le_mul_of_nonneg_left
      (smallJet_mono _ _ (by omega : 0 + b.length ≤ N) _) (pow_nonneg (pow_nonneg
        (zero_le_one.trans ht) _) _))
    rw [h₂]
    refine h₃.trans ((mul_le_mul_of_nonneg_left h₁.le (pow_nonneg (pow_nonneg
      (zero_le_one.trans ht) _) _)).trans ?_)
    rw [pow_add _ ((4 * (2 * N + p) + 4) * N), mul_assoc]
    refine mul_le_mul ?_ (line_mul_le h hΩ h.source le_rfl G) (smallJet_nonneg _ _ _ _)
      (pow_nonneg (zero_le_one.trans ht) _)
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (Nat.mul_le_mul_left _ hb)
  -- the factor of the sources is at most the amplitude
  have hfactor : q.sourceFactor z.1 ≤ q.amplitude z.1 := by
    have hκ : 1 ≤ q.kappa z.1 := by
      rw [JoinedParams.kappa_eq_of_mem hgood.mem]
      have h₂ := (mul_lt_mul_of_pos_left hgood.mem.1 q.eps_pos).le
      rw [mul_div_cancel₀ _ q.eps_pos.ne'] at h₂
      linarith only [h₂, hgood.range.four_le_K]
    have hε : q.ε ^ 2 ≤ 4 * q.kappa z.1 := by
      have h₂ := pow_le_one₀ (n := 2) q.eps_pos.le q.eps_lt_one.le
      linarith only [h₂, hκ]
    rw [JoinedParams.sourceFactor]
    exact mul_le_of_le_one_right (q.amplitude_pos z.1).le
      ((div_le_one (mul_pos four_pos (q.kappa_pos z.1))).2 hε)
  refine ⟨?_, fun hx => ?_⟩
  · refine le_trans ?_ key
    rw [q.sourceTransition_apply, abs_mul, abs_of_pos (q.sourceFactor_pos _)]
    exact mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)
  · exact (le_mul_of_one_le_left (abs_nonneg _) (q.one_le_amplitude hx)).trans key

end NLW
