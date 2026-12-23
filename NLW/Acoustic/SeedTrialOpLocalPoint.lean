module

public import NLW.Acoustic.SeedTrialOpTame
public import NLW.Radial.SmallProductTransferJet
import NLW.Acoustic.SeedTrialOpTransferTame
import NLW.Radial.JoinedLinearOrderTransfer
import NLW.Radial.SmallProductBoundEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of a joined field in centered charts from its outer function

Section 5.1. At a point of the unit sphere with `0.9 K < κ ≤ K` the derivatives of order at most `N`
of a field `f` of the ball, of `Ω · ∂_Θ f` and of the chart gradient of `f`, in the chart centered
at the corresponding point, are bounded, with polynomial loss, by the derivatives of order at most
`N` of the components `F, F_x, ∂_Ω F` and of the scaled rotations of the outer function `F` of the
joined field. No derivative of order `N + 1` of `F` in another direction occurs.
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
local notation "Frame" => Option (Option (Fin 3))

/-- The derivatives of order at most `N` at `z` of the components of a field on the outer interval. -/
@[expose] noncomputable def seedTrialOpFieldJet (q : JoinedParams) (N : ℕ) (F : Smooth) (z : Outer) : ℝ :=
  ∑ k, q.orderJet z N (q.outerComponent k F)

theorem seedTrialOpFieldJet_nonneg (q : JoinedParams) (N : ℕ) (F : Smooth) (z : Outer) :
    0 ≤ seedTrialOpFieldJet q N F z := sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _

theorem seedTrialOpFieldJet_mono (q : JoinedParams) {N N' : ℕ} (h : N ≤ N') (F : Smooth) (z : Outer) :
    seedTrialOpFieldJet q N F z ≤ seedTrialOpFieldJet q N' F z :=
  sum_le_sum fun _ _ => smallJet_mono _ _ h _

theorem orderJet_component_le_seedTrialOpFieldJet (q : JoinedParams) (N : ℕ) (F : Smooth) (z : Outer)
    (k : Option Frame) : q.orderJet z N (q.outerComponent k F) ≤ seedTrialOpFieldJet q N F z :=
  single_le_sum (f := fun k => q.orderJet z N (q.outerComponent k F)) (fun _ _ => smallJet_nonneg _ _ _ _)
    (mem_univ k)

private theorem component_congr (q : JoinedParams) {U : Set ℝ} (hU : IsOpen U) {u u' : Smooth}
    (h : ∀ w ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) w = (u' : Outer → ℝ) w) (k : Option Frame) :
    ∀ w ∈ joinedLinearOrderLocus U,
      (q.outerComponent k u : Outer → ℝ) w = (q.outerComponent k u' : Outer → ℝ) w := by
  intro w hw
  have hl (j : Option Letters) :
      (joinedLinearOrderLetter q.S j u : Outer → ℝ) w = (joinedLinearOrderLetter q.S j u' : Outer → ℝ) w := by
    have h₁ : q.orderJet w 1 (u - u') = 0 :=
      (joinedLinearOrder_jet_congr hU hw 1 (u' := 0) fun w hw => sub_eq_zero.2 (h w hw)).trans
        (smallJet_zero _ _ _)
    have h₂ := smallJet_field_le (joinedLinearPoint w) (joinedLinearOrderLetter q.S) 0 j (u - u')
    have h₃ : |(joinedLinearOrderLetter q.S j (u - u') : Outer → ℝ) w| ≤ 0 := h₂.trans_eq h₁
    have h₄ := abs_nonpos_iff.1 h₃
    rw [map_sub] at h₄
    exact sub_eq_zero.1 h₄
  rcases k with _ | _ | _ | i
  · exact h w hw
  · exact hl none
  · change q.Ω.1 * (joinedLinearOrderLetter q.S (some (Sum.inl 0)) u : Outer → ℝ) w +
        q.Ω.2 * (joinedLinearOrderLetter q.S (some (Sum.inl 1)) u : Outer → ℝ) w =
      q.Ω.1 * (joinedLinearOrderLetter q.S (some (Sum.inl 0)) u' : Outer → ℝ) w +
        q.Ω.2 * (joinedLinearOrderLetter q.S (some (Sum.inl 1)) u' : Outer → ℝ) w
    rw [hl, hl]
  · exact hl (some (Sum.inr i))

/-- The outer representation of a component of a field of the ball in terms of the components of the
outer function. -/
private theorem exists_component_le (N : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) {U : Set ℝ}, IsOpen U →
    U ⊆ q.clampInterval → ∀ z ∈ joinedLinearOrderLocus U, SeedTrialOpPlace (N + 1) q z →
      ∀ (f : Ball) (F : Smooth), (∀ w ∈ joinedLinearOrderLocus U,
        (F : Outer → ℝ) w = (q.transition f : Outer → ℝ) w) → ∀ k : Frame,
          q.orderJet z N (q.transition (q.ballComponent k f)) ≤
            q.ε⁻¹ ^ c * seedTrialOpFieldJet q N F z := by
  choose a ha using fun (k : Option (Fin 3)) (n : Frame) =>
    seedTrialOpTame_transfer₁ (X := Unit) (N := N) le_rfl k n
  choose b hb using fun k : Option (Fin 3) => seedTrialOpTame_transfer₀ (X := Unit) (N := N) le_rfl k
  set A := ∑ k, ∑ n, a k n with hA
  set B := ∑ k, b k with hB
  have haA (k : Option (Fin 3)) (n : Frame) : a k n ≤ A :=
    (single_le_sum (f := fun n => a k n) (fun _ _ => Nat.zero_le _) (mem_univ n)).trans
      (single_le_sum (f := fun k => ∑ n, a k n) (fun _ _ => Nat.zero_le _) (mem_univ k))
  have hbB (k : Option (Fin 3)) : b k ≤ B := single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ k)
  refine ⟨2 * N + (A + B) + 2, fun q U hU hUc z hz hP f F hF k => ?_⟩
  have h₁ := hP.one_le
  have h₀ := hP.inv_nonneg
  have hΦ := seedTrialOpFieldJet_nonneg q N F z
  have hcomp (k : Option Frame) : q.orderJet z N (q.outerComponent k (q.transition f)) ≤
      seedTrialOpFieldJet q N F z :=
    (joinedLinearOrder_jet_congr hU hz N (component_congr q hU hF k)).symm.le.trans
      (orderJet_component_le_seedTrialOpFieldJet q N F z k)
  rcases k with _ | k
  · exact (hcomp none).trans (le_mul_of_one_le_left hΦ (one_le_pow₀ h₁))
  · have hterm {e : Smooth} {c : ℕ} (hc : c ≤ A + B) (he : q.orderJet z N e ≤ q.ε⁻¹ ^ c * 1)
        (k : Option Frame) : q.orderJet z N (e * q.outerComponent k (q.transition f)) ≤
          q.ε⁻¹ ^ (2 * N + (A + B)) * seedTrialOpFieldJet q N F z := by
      rw [mul_one] at he
      refine (hP.mul_le N (he.trans (pow_le_pow_right₀ h₁ hc))).trans ?_
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (hcomp k) (pow_nonneg h₀ _)
    change q.orderJet z N (q.transition (q.ballField k f)) ≤ _
    refine (joinedLinearOrder_jet_congr hU hz N fun w hw =>
      transition_ballField q k f (hUc hw.1) hw.2).le.trans ?_
    rw [seedTrialOpTransferField]
    refine (smallJet_add_le _ _ _ _ _).trans ?_
    have hsum : q.orderJet z N (∑ n, seedTrialOpTransfer₁ q k n * q.outerField n (q.transition f)) ≤
        ∑ _n : Frame, q.ε⁻¹ ^ (2 * N + (A + B)) * seedTrialOpFieldJet q N F z :=
      (smallJet_sum_le _ _ _ _ _).trans (sum_le_sum fun n _ =>
        hterm ((haA k n).trans (Nat.le_add_right _ _)) (ha k n q () z hP) (some n))
    have hlast := hterm ((hbB k).trans (Nat.le_add_left _ A)) (hb k q () z hP) none
    have hcard : (Fintype.card Frame : ℝ) = 5 := by simp
    rw [sum_const, card_univ, nsmul_eq_mul, hcard] at hsum
    refine (add_le_add hsum hlast).trans ?_
    have h₂ : 6 ≤ q.ε⁻¹ ^ 2 := by nlinarith only [hP.four_le]
    have h₃ : 0 ≤ q.ε⁻¹ ^ (2 * N + (A + B)) * seedTrialOpFieldJet q N F z := mul_nonneg (pow_nonneg h₀ _) hΦ
    calc 5 * (q.ε⁻¹ ^ (2 * N + (A + B)) * seedTrialOpFieldJet q N F z) +
          q.ε⁻¹ ^ (2 * N + (A + B)) * seedTrialOpFieldJet q N F z
        = 6 * (q.ε⁻¹ ^ (2 * N + (A + B)) * seedTrialOpFieldJet q N F z) := by ring
      _ ≤ q.ε⁻¹ ^ 2 * (q.ε⁻¹ ^ (2 * N + (A + B)) * seedTrialOpFieldJet q N F z) :=
          mul_le_mul_of_nonneg_right h₂ h₃
      _ = q.ε⁻¹ ^ (2 * N + (A + B) + 2) * seedTrialOpFieldJet q N F z := by ring

/-- Section 5.1. Let `F` be a smooth function which on the unit sphere, for `x` in an open part `U`
of `0.8 K < κ < 1.7 K`, is the outer representation of the field `f` of the ball. At a point over
`U` with `ξ ≥ ξ(x_c)` at which the conditions of order `N + 1` hold, the derivatives of order at
most `N` of `f`, `Ω · ∂_Θ f` and of the chart gradient of `f` in the centered chart are at most `ε ^
(-c)` times the derivatives of order at most `N` of the components of `F`. The exponent depends only
on `N`. -/
theorem exists_smallCenterFrameJet_le_outer (N : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) {U : Set ℝ},
    IsOpen U → U ⊆ q.clampInterval → ∀ z ∈ joinedLinearOrderLocus U, SeedTrialOpPlace (N + 1) q z →
      q.xiCut ≤ q.xi z.1 → ∀ (f : Ball) (F : Smooth), (∀ w ∈ joinedLinearOrderLocus U,
        (F : Outer → ℝ) w = (q.transition f : Outer → ℝ) w) →
          smallCenterFrameJet smallCoordinates q.Ω N f (q.outerPoint z) ≤
            q.ε⁻¹ ^ c * seedTrialOpFieldJet q N F z := by
  obtain ⟨a, ha⟩ := exists_component_le N
  obtain ⟨b, hb⟩ := exists_word_le_transition N
  obtain ⟨C, hC, hword⟩ := exists_smallCenterFrameJet_le_words (Fin 2) N
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine ⟨n + (b + a), fun q U hU hUc z hz hP hξ f F hF => ?_⟩
  have h₀ := hP.inv_nonneg
  have hΦ := seedTrialOpFieldJet_nonneg q N F z
  have hslot (k : Frame) : smallFieldFrame q.ε q.Ω k f = q.ballComponent k f := by
    rcases k with - | - | r <;> rfl
  have h := hword smallCoordinates q.Ω q.eps_pos q.eps_lt_one.le f (q.outerPoint z)
    (Λ := q.ε⁻¹ ^ b * (q.ε⁻¹ ^ a * seedTrialOpFieldJet q N F z)) fun k w hw => by
      rw [hslot]
      change |(ballFieldWord (ballFrameLetter ballCoordinate) w (q.ballComponent k f) : Cell → ℝ) _| ≤ _
      rw [ballFrameLetter_ballCoordinate]
      exact (hb q z hP.good hP.omega hP.norm hξ (q.ballComponent k f) w hw).trans
        (mul_le_mul_of_nonneg_left (ha q hU hUc z hz hP f F hF k) (pow_nonneg h₀ _))
  refine h.trans ?_
  have h₁ : 0 ≤ q.ε⁻¹ ^ b * (q.ε⁻¹ ^ a * seedTrialOpFieldJet q N F z) := by positivity
  refine (mul_le_mul_of_nonneg_right (hn.trans (hP.natCast_le n)) h₁).trans_eq ?_
  ring

end NLW
