module

public import NLW.Radial.SmallProductTransferPoint
public import NLW.Radial.JoinedLinearDefsOperator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The terms of the norm of order `m` across the interface, at a point

Proposition 5.8, step 2 of the proof (the two representations on the overlap). The letters of the
commuted equations are the derivatives in given torus directions `t` and the scaled rotations. With
the two coordinate directions these are the letters `∂_Θ, Y`, and with the single direction `Ω` they
are `D₀` (`∂_Ω` in the paper) and the rotations. They commute with the outer representation. Near
the interface, where the outer field is the representation of the field `g` on the ball, the terms
`∂_x^i Y^b` of `F, F_x, D₀ F` and of the rotations of `F`, `i + |b| ≤ m`, are bounded at a point by
the derivatives of order at most `m` of the frame of `g` in the chart centered at the corresponding
point, with a polynomial loss.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

variable {T : Type*} [Fintype T]

/-- The letters of the calculus `d` are the derivatives in the torus directions `t` and the
rotations divided by `J / ε`, its time derivative is `Ω · ∂_Θ`, and its angular gradient consists of
the rotations. -/
structure SmallJoinedLetters (q : JoinedParams) (t : T → ℝ × ℝ)
    (d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth) : Prop where
  dx : d.dx = joinedSmoothRadial
  torus : ∀ i u, d.Y (Sum.inl i) u = (t i).1 • joinedSmoothLetter q.S (Sum.inl 0) u +
    (t i).2 • joinedSmoothLetter q.S (Sum.inl 1) u
  rotation : ∀ r, d.Y (Sum.inr r) = joinedSmoothLetter q.S (Sum.inr r)
  time : ∀ u, d.D₀ u = q.outerField (some none) u
  rot_torus : ∀ i, d.rot (Sum.inl i) = 0
  rot_rotation : ∀ r, d.rot (Sum.inr r) = 1

/-- The calculus of the joined problem has the coordinate directions. -/
theorem smallJoinedLetters_calculus (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    SmallJoinedLetters q smallCoordinates (q.calculus P₁ τ) where
  dx := rfl
  torus i u := by
    fin_cases i
    · change joinedSmoothLetter q.S (Sum.inl 0) u = (1 : ℝ) • _ + (0 : ℝ) • _
      rw [one_smul, zero_smul, add_zero]
    · change joinedSmoothLetter q.S (Sum.inl 1) u = (0 : ℝ) • _ + (1 : ℝ) • _
      rw [one_smul, zero_smul, zero_add]
  rotation _ := rfl
  time u := congrArg (fun L : Smooth →ₗ[ℝ] Smooth => L u) (q.calculus_frame P₁ τ (some none))
  rot_torus _ := rfl
  rot_rotation _ := rfl

theorem smallTorusField_eq (S : ℝ) (v : ℝ × ℝ) (f : Ball) : smallTorusField v f =
    v.1 • joinedBallLetter S (Sum.inl 0) f + v.2 • joinedBallLetter S (Sum.inl 1) f :=
  Subtype.ext <| funext fun y => by
    change _ = v.1 * fderiv ℝ (f : Cell → ℝ) y (((1, 0), 0) + 0) +
      v.2 * fderiv ℝ (f : Cell → ℝ) y (((0, 1), 0) + 0)
    rw [smallTorusField_apply, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    refine congrArg _ (Prod.ext (Prod.ext ?_ ?_) ?_) <;> simp

namespace SmallJoinedLetters

variable {q : JoinedParams} {t : T → ℝ × ℝ} {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}
  (hd : SmallJoinedLetters q t d)

include hd

/-- The letters commute with the outer representation. -/
theorem letter_transition (j : T ⊕ Fin 3) (f : Ball) :
    d.Y j (q.transition f) = q.transition (smallBallLetter t q.S j f) := by
  rcases j with i | r
  · rw [hd.torus, q.letter_transition, q.letter_transition, ← map_smul q.transition,
      ← map_smul q.transition, ← map_add]
    exact congrArg _ (smallTorusField_eq q.S (t i) f).symm
  · rw [hd.rotation, q.letter_transition]
    rfl

theorem word_transition (b : List (T ⊕ Fin 3)) (f : Ball) :
    d.W b (q.transition f) = q.transition (derivationWord (smallBallLetter t q.S) b f) := by
  induction b with
  | nil => rfl
  | cons j b ih =>
    change d.Y j (d.W b (q.transition f)) = _
    rw [ih, hd.letter_transition]
    rfl

theorem time_transition (f : Ball) :
    d.D₀ (q.transition f) = q.ε • q.transition (ballTimeField q.ε q.Ω f) := by
  rw [hd.time, ballTimeField_eq_letters, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ q.eps_pos.ne', one_mul, one_mul]
  have h (k : Fin 2) : q.transition (joinedLinearBallLetter (Sum.inl k) f) =
      joinedSmoothLetter q.S (Sum.inl k) (q.transition f) := (q.letter_transition (Sum.inl k) f).symm
  rw [h, h]
  rfl

/-- The operations of the calculus preserve the functions which vanish on the unit sphere over
an open set of `x`. -/
theorem letter_eq_zero {U : Set ℝ} (hU : IsOpen U) {u : Smooth}
    (hu : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = 0) (j : T ⊕ Fin 3) :
    ∀ z ∈ joinedLinearOrderLocus U, (d.Y j u : Outer → ℝ) z = 0 := fun z hz => by
  have h (k : Fin 2 ⊕ Fin 3) : (joinedSmoothLetter q.S k u : Outer → ℝ) z = 0 :=
    joinedLinearOrder_letter_eq_zero (S := q.S) hU hu (some k) z hz
  rcases j with i | r
  · rw [hd.torus]
    change (t i).1 * _ + (t i).2 * _ = (0 : ℝ)
    rw [h, h, mul_zero, mul_zero, add_zero]
  · rw [hd.rotation]
    exact h _

theorem derivative_eq_zero {U : Set ℝ} (hU : IsOpen U) {u : Smooth}
    (hu : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = 0) (i : ℕ) (b : List (T ⊕ Fin 3)) :
    ∀ z ∈ joinedLinearOrderLocus U, (d.D i (d.W b u) : Outer → ℝ) z = 0 := by
  have h₁ : ∀ z ∈ joinedLinearOrderLocus U, (d.W b u : Outer → ℝ) z = 0 := by
    induction b with
    | nil => exact hu
    | cons j b ih => exact hd.letter_eq_zero hU ih j
  induction i with
  | zero => exact h₁
  | succ i ih =>
    change ∀ z ∈ _, (d.dx (d.D i (d.W b u)) : Outer → ℝ) z = 0
    rw [hd.dx]
    exact joinedLinearOrder_letter_eq_zero (S := q.S) hU ih none

theorem time_eq_zero {U : Set ℝ} (hU : IsOpen U) {u : Smooth}
    (hu : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = 0) :
    ∀ z ∈ joinedLinearOrderLocus U, (d.D₀ u : Outer → ℝ) z = 0 := fun z hz => by
  rw [d.D₀_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  change d.time j * (d.Y j u : Outer → ℝ) z = 0
  rw [hd.letter_eq_zero hU hu j z hz, mul_zero]

end SmallJoinedLetters

/-- The terms of order `i + |b|` of the norm of order `m` at a point. -/
@[expose] noncomputable def smallOrderPoint (d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth) (F : Smooth)
    (i : ℕ) (b : List (T ⊕ Fin 3)) : Option (Option (Option (T ⊕ Fin 3))) → Smooth
  | none => d.D i (d.W b F)
  | some none => d.D (i + 1) (d.W b F)
  | some (some none) => d.D i (d.D₀ (d.W b F))
  | some (some (some j)) => |d.rot j| • d.D i (d.Y j (d.W b F))

/-- The terms of the norm of order `m` as a sum over their type. -/
theorem orderTerm_eq_sum (d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth) (N : Seminorm ℝ Smooth)
    (F : Smooth) (i : ℕ) (b : List (T ⊕ Fin 3)) :
    d.orderTerm N F i b = ∑ k, N (smallOrderPoint d F i b k) := by
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, JoinedOuterCalculus.orderTerm,
    add_assoc, add_assoc]
  simp only [smallOrderPoint, map_smul_eq_mul, Real.norm_eq_abs, abs_abs]

/-- The terms depend only on the values on the unit sphere over an open set of `x`. -/
theorem SmallJoinedLetters.orderPoint_congr {q : JoinedParams} {t : T → ℝ × ℝ}
    {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth} (hd : SmallJoinedLetters q t d) {U : Set ℝ}
    (hU : IsOpen U) {F G : Smooth}
    (h : ∀ z ∈ joinedLinearOrderLocus U, (F : Outer → ℝ) z = (G : Outer → ℝ) z) (i : ℕ)
    (b : List (T ⊕ Fin 3)) (k : Option (Option (Option (T ⊕ Fin 3)))) :
    ∀ z ∈ joinedLinearOrderLocus U,
      (smallOrderPoint d F i b k : Outer → ℝ) z = (smallOrderPoint d G i b k : Outer → ℝ) z := by
  have h₀ : ∀ z ∈ joinedLinearOrderLocus U, ((F - G : Smooth) : Outer → ℝ) z = 0 :=
    fun z hz => sub_eq_zero.2 (h z hz)
  have hsub {u v : Smooth} {z : Outer} (h : ((u - v : Smooth) : Outer → ℝ) z = 0) :
      (u : Outer → ℝ) z = (v : Outer → ℝ) z := sub_eq_zero.1 h
  intro z hz
  rcases k with - | - | - | j
  · refine hsub ?_
    have h₁ := hd.derivative_eq_zero hU h₀ i b z hz
    rwa [map_sub, map_sub] at h₁
  · refine hsub ?_
    have h₁ := hd.derivative_eq_zero hU h₀ (i + 1) b z hz
    rwa [map_sub, map_sub] at h₁
  · refine hsub ?_
    have h₁ := hd.derivative_eq_zero hU (hd.time_eq_zero hU (hd.derivative_eq_zero hU h₀ 0 b))
      i [] z hz
    change (d.D i (d.D₀ (d.W b (F - G))) : Outer → ℝ) z = 0 at h₁
    rwa [map_sub, map_sub, map_sub] at h₁
  · refine congrArg (|d.rot j| * ·) (hsub ?_)
    have h₁ := hd.derivative_eq_zero hU h₀ i (j :: b) z hz
    change (d.D i (d.Y j (d.W b (F - G))) : Outer → ℝ) z = 0 at h₁
    rwa [map_sub, map_sub, map_sub] at h₁

theorem SmallTransferPoint.norm_outerPoint_le {m : ℕ} {q : JoinedParams} {z : Outer}
    (h : SmallTransferPoint m q z) : ‖(q.outerPoint z).2‖ ≤ q.S := by
  change ‖q.radius z.1 • z.2.2‖ ≤ _
  rw [norm_smul, h.norm, mul_one, Real.norm_of_nonneg (q.radius_pos z.1).le]
  exact h.good.range.sinh_radialXi_le h.good.kappa_bounds.1

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). The terms of
order at most `m` of the outer representation of `g` at a point of the unit sphere near the
interface, in terms of the derivatives of order at most `m` of the frame of `g` in the chart
centered at the corresponding point of the ball. -/
theorem exists_orderPoint_transition_le (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (q : JoinedParams) (z : Outer), SmallTransferPoint m q z →
      ∀ {t : T → ℝ × ℝ}, SmallDirections t q.Ω Ω₀ →
      ∀ {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}, SmallJoinedLetters q t d →
      ∀ (i : ℕ) (b : List (T ⊕ Fin 3)), i + b.length ≤ m → ∀ (g : Ball) k,
        |(smallOrderPoint d (q.transition g) i b k : Outer → ℝ) z| ≤ C * q.ε⁻¹ ^ c *
          (q.amplitude z.1 * smallCenterFrameJet t q.Ω m g (q.outerPoint z)) := by
  obtain ⟨c₁, C₁, hC₁, h₁⟩ := exists_radial_transition_jet_le m
  obtain ⟨c₂, C₂, hC₂, h₂⟩ := exists_transition_jet_le T m hΩ₀
  choose C₃ hC₃ h₃ using fun n => exists_smallCenterJet_field_le T n
  choose C₄ hC₄ h₄ using fun n => exists_smallCenterJet_rotation_le T n
  obtain ⟨C₅, hC₅, h₅⟩ := exists_smallCenterFrameJet_word_le T m hΩ₀
  let D₃ := ∑ n ∈ range (m + 1), C₃ n
  let D₄ := ∑ n ∈ range (m + 1), C₄ n
  have hD₃ : 0 ≤ D₃ := sum_nonneg fun n _ => hC₃ n
  have hD₄ : 0 ≤ D₄ := sum_nonneg fun n _ => hC₄ n
  refine ⟨c₁ + c₂ + 1, C₂ * C₅ * (1 + 5 * C₁ * D₃ + D₃ + D₄), by positivity,
    fun q z hz t hΩ d hd i b hb g k => ?_⟩
  have ht := hz.one_le
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht
  have hmem : i ∈ range (m + 1) := mem_range.2 (by omega)
  have hi₃ : C₃ i ≤ D₃ := single_le_sum (fun n _ => hC₃ n) hmem
  have hi₄ : C₄ i ≤ D₄ := single_le_sum (fun n _ => hC₄ n) hmem
  set y := q.outerPoint z with hy
  set f := derivationWord (smallBallLetter t q.S) b g with hf
  set Φ := smallCenterFrameJet t q.Ω m g y with hΦ
  set a := q.amplitude z.1 with ha
  have hΦ₀ : 0 ≤ Φ := smallCenterFrameJet_nonneg _ _ _ _ _
  have ha₀ : 0 ≤ a := (q.amplitude_pos _).le
  have hfΦ : smallCenterFrameJet t q.Ω i f y ≤ C₅ * Φ :=
    h₅ hΩ hz.good.range.one_le_S y hz.norm_outerPoint_le i b hb g
  -- the representation of a field with a bound at the point
  have hrep {h : Ball} {A : ℝ} (hA : smallCenterJet t i h y ≤ A * (C₅ * Φ)) :
      smallRadialJet z i (q.transition h) ≤ C₂ * q.ε⁻¹ ^ c₂ * (a * (A * (C₅ * Φ))) :=
    (h₂ q z hz hΩ i (by omega) h).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA ha₀) (by positivity))
  have hvalue : smallCenterJet t i f y ≤ 1 * (C₅ * Φ) := by
    rw [one_mul]
    exact (smallCenterJet_le_frame t q.Ω i f y).trans hfΦ
  have hfield (n : Frame) : smallCenterJet t i (smallFieldFrame q.ε q.Ω n f) y ≤
      D₃ * q.ε⁻¹ * (C₅ * Φ) :=
    (h₃ i t q.Ω q.eps_pos q.eps_lt_one.le n f y).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hi₃ ht₀) hfΦ (smallCenterFrameJet_nonneg _ _ _ _ _) (by positivity))
  have hrot (r : Fin 3) : smallCenterJet t i (smallBallLetter t q.S (Sum.inr r) f) y ≤
      D₄ * (C₅ * Φ) :=
    (h₄ i t q.Ω hz.good.range.one_le_S r f y hz.norm_outerPoint_le).trans (mul_le_mul hi₄ hfΦ
      (smallCenterFrameJet_nonneg _ _ _ _ _) hD₄)
  have habs (u : Smooth) : |(d.D i u : Outer → ℝ) z| ≤ smallRadialJet z i u := by
    rw [JoinedOuterCalculus.D, hd.dx]
    exact abs_derivationPower_le le_rfl u
  -- the numerical factors
  have hp (c : ℕ) (hc : c ≤ c₁ + c₂ + 1) : q.ε⁻¹ ^ c ≤ q.ε⁻¹ ^ (c₁ + c₂ + 1) :=
    pow_le_pow_right₀ ht hc
  set P := q.ε⁻¹ ^ (c₁ + c₂ + 1) with hP
  have hP₀ : 0 ≤ P := pow_nonneg ht₀ _
  have hfin {c : ℕ} (hc : c ≤ c₁ + c₂ + 1) {A : ℝ} (hA : 0 ≤ A)
      (hA' : A ≤ 1 + 5 * C₁ * D₃ + D₃ + D₄) : C₂ * C₅ * A * q.ε⁻¹ ^ c * (a * Φ) ≤
        C₂ * C₅ * (1 + 5 * C₁ * D₃ + D₃ + D₄) * P * (a * Φ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hA' (by positivity))
      (hp c hc) (pow_nonneg ht₀ _) (by positivity)) (mul_nonneg ha₀ hΦ₀)
  have hs₁ : 0 ≤ 5 * C₁ * D₃ := by positivity
  rcases k with - | - | - | j
  · change |(d.D i (d.W b (q.transition g)) : Outer → ℝ) z| ≤ _
    rw [hd.word_transition]
    refine ((habs _).trans (hrep hvalue)).trans (le_trans (le_of_eq ?_)
      (hfin (c := c₂) (by omega) zero_le_one (by linarith)))
    ring
  · change |(d.D (i + 1) (d.W b (q.transition g)) : Outer → ℝ) z| ≤ _
    rw [hd.word_transition, JoinedOuterCalculus.D, derivationPower_succ']
    refine ((habs _).trans ?_).trans (hfin (c := c₁ + c₂ + 1) le_rfl hs₁ (by linarith))
    rw [hd.dx]
    refine (h₁ q z hz i (by omega) f).trans ?_
    have hsum := sum_le_card_nsmul univ _ _ fun (n : Frame) _ => hrep (hfield n)
    rw [card_univ, nsmul_eq_mul, show ((Fintype.card (Frame) : ℕ) : ℝ) = 5 by simp] at hsum
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
    ring
  · change |(d.D i (d.D₀ (d.W b (q.transition g))) : Outer → ℝ) z| ≤ _
    rw [hd.word_transition, hd.time_transition, map_smul]
    change |q.ε * _| ≤ _
    rw [abs_mul, abs_of_pos q.eps_pos]
    refine (mul_le_of_le_one_left (abs_nonneg _) q.eps_lt_one.le).trans ?_
    refine ((habs _).trans (hrep (hfield (some none)))).trans (le_trans (le_of_eq ?_)
      (hfin (c := c₂ + 1) (by omega) hD₃ (by linarith)))
    ring
  · change |(|d.rot j|) * (d.D i (d.Y j (d.W b (q.transition g))) : Outer → ℝ) z| ≤ _
    rcases j with j | r
    · rw [hd.rot_torus, abs_zero, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg ha₀ hΦ₀)
    · rw [hd.rot_rotation, abs_one, one_mul, hd.word_transition, hd.letter_transition]
      refine ((habs _).trans (hrep (hrot r))).trans (le_trans (le_of_eq ?_)
        (hfin (c := c₂) (by omega) hD₄ (by linarith)))
      ring

end NLW
