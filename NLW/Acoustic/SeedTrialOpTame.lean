module

public import NLW.Acoustic.SeedTrialOpTransferOperator
public import NLW.Radial.JoinedLinearOrderPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions of the outer variables with polynomially bounded derivatives

Section 5.1. A family of functions of the outer variables is bounded with polynomial loss if at
every point of the unit sphere with `0.8 K < κ < 1.7 K` its derivatives along `∂_x`, the torus and
the scaled rotations are at most `ε ^ (-c)` times the size of the data. The exponent is one number
for all parameters. The class is closed under sums, under products with a member of size one, and
under derivatives, which lose one order.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- A point of the unit sphere near the interface at which the coefficients of the change of
representation are bounded. -/
structure SeedTrialOpPlace (M : ℕ) (q : JoinedParams) (z : Outer) : Prop where
  good : JoinedLinearOrderGood M q z.1
  omega : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹
  norm : ‖z.2.2‖ = 1

namespace SeedTrialOpPlace

variable {M : ℕ} {q : JoinedParams} {z : Outer} (h : SeedTrialOpPlace M q z)

include h

theorem four_le : 4 ≤ q.ε⁻¹ := h.good.range.four_le_inv

theorem one_le : 1 ≤ q.ε⁻¹ := (by norm_num : (1 : ℝ) ≤ 4).trans h.four_le

theorem inv_nonneg : 0 ≤ q.ε⁻¹ := zero_le_one.trans h.one_le

/-- A number is at most a power of `ε⁻¹`. -/
theorem natCast_le (n : ℕ) : (n : ℝ) ≤ q.ε⁻¹ ^ n := by
  have h₁ : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h₁.trans (pow_le_pow_left₀ zero_le_two (by linarith only [h.four_le]) n)

/-- The product rule with polynomial loss. -/
theorem mul_le (n : ℕ) {a u : Smooth} {A : ℝ} (ha : q.orderJet z n a ≤ A) :
    q.orderJet z n (a * u) ≤ q.ε⁻¹ ^ (2 * n) * (A * q.orderJet z n u) := by
  have h₁ := smallJet_mul_le_of_bound (p := joinedLinearPoint z) (D := joinedLinearOrderLetter q.S)
    (joinedLinearPoint_mul_le z) ha u
  have hc : (1 + 2 * (Fintype.card (Option Letters) : ℝ)) = 13 := by
    simp
    norm_num
  rw [hc] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg ((smallJet_nonneg _ _ _ _).trans ha) (smallJet_nonneg _ _ _ _)))
  have h13 : (13 : ℝ) ≤ q.ε⁻¹ ^ 2 := by nlinarith only [h.four_le]
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h13 n

end SeedTrialOpPlace

/-- The derivatives through order `N` of a family depending on data `x` of size `A x` are bounded by
`A x` with a loss polynomial in `ε⁻¹`. -/
@[expose] def SeedTrialOpTame {X : Type*} (M N : ℕ) (A : X → ℝ) (F : JoinedParams → X → Smooth) :
    Prop :=
  ∃ c : ℕ, ∀ q x z, SeedTrialOpPlace M q z → q.orderJet z N (F q x) ≤ q.ε⁻¹ ^ c * A x

namespace SeedTrialOpTame

variable {X : Type*} {M N : ℕ} {A B : X → ℝ} {F G : JoinedParams → X → Smooth}

theorem zero (hA : ∀ x, 0 ≤ A x) : SeedTrialOpTame M N A fun _ _ => 0 :=
  ⟨0, fun q x z _ => by
    rw [JoinedParams.orderJet, smallJet_zero, pow_zero, one_mul]
    exact hA x⟩

theorem congr (hF : SeedTrialOpTame M N A F) (h : ∀ q x, G q x = F q x) :
    SeedTrialOpTame M N A G := by
  rwa [show G = F from funext fun q => funext (h q)]

theorem order_le {N' : ℕ} (hF : SeedTrialOpTame M N A F) (h : N' ≤ N) :
    SeedTrialOpTame M N' A F := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, fun q x z hz => (smallJet_mono _ _ h _).trans (hc q x z hz)⟩

theorem add (hA : ∀ x, 0 ≤ A x) (hF : SeedTrialOpTame M N A F) (hG : SeedTrialOpTame M N A G) :
    SeedTrialOpTame M N A fun q x => F q x + G q x := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c + d + 1, fun q x z hz => ?_⟩
  have h₁ := hz.one_le
  have h₂ : q.ε⁻¹ ^ c ≤ q.ε⁻¹ ^ (c + d) := pow_le_pow_right₀ h₁ (by omega)
  have h₃ : q.ε⁻¹ ^ d ≤ q.ε⁻¹ ^ (c + d) := pow_le_pow_right₀ h₁ (by omega)
  refine (smallJet_add_le _ _ _ _ _).trans ((add_le_add (hc q x z hz) (hd q x z hz)).trans ?_)
  rw [← add_mul, pow_succ]
  refine mul_le_mul_of_nonneg_right ?_ (hA x)
  nlinarith only [h₂, h₃, hz.four_le, pow_nonneg hz.inv_nonneg (c + d)]

theorem sum (hA : ∀ x, 0 ≤ A x) {ι : Type*} (s : Finset ι) {F : ι → JoinedParams → X → Smooth}
    (hF : ∀ i ∈ s, SeedTrialOpTame M N A (F i)) :
    SeedTrialOpTame M N A fun q x => ∑ i ∈ s, F i q x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero hA).congr fun q x => sum_empty
  | insert i s hi ih =>
    refine (add hA (hF i (mem_insert_self i s)) (ih fun j hj => hF j (mem_insert_of_mem hj))).congr
      fun q x => sum_insert hi

theorem mul (hF : SeedTrialOpTame M N (fun _ => 1) F) (hG : SeedTrialOpTame M N A G) :
    SeedTrialOpTame M N A fun q x => F q x * G q x := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨2 * N + (c + d), fun q x z hz => ?_⟩
  have h₁ := hc q x z hz
  rw [mul_one] at h₁
  refine (hz.mul_le N h₁).trans ?_
  rw [pow_add, pow_add, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd q x z hz)
    (pow_nonneg hz.inv_nonneg _)) (pow_nonneg hz.inv_nonneg _)

theorem smul {r : JoinedParams → ℝ} {a : ℕ} (hF : SeedTrialOpTame M N A F)
    (hr : ∀ q z, SeedTrialOpPlace M q z → |r q| ≤ q.ε⁻¹ ^ a) :
    SeedTrialOpTame M N A fun q x => r q • F q x := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨a + c, fun q x z hz => ?_⟩
  rw [JoinedParams.orderJet, smallJet_smul, pow_add, mul_assoc]
  exact mul_le_mul (hr q z hz) (hc q x z hz) (smallJet_nonneg _ _ _ _)
    (pow_nonneg hz.inv_nonneg _)

theorem neg (hF : SeedTrialOpTame M N A F) : SeedTrialOpTame M N A fun q x => -F q x :=
  (hF.smul (r := fun _ => -1) (a := 0) fun q z _ => by simp).congr fun q x =>
    (neg_one_smul ℝ (F q x)).symm

theorem one : SeedTrialOpTame (X := X) M N (fun _ => 1) fun _ _ => 1 := by
  refine ⟨0, fun q x z _ => ?_⟩
  rw [pow_zero, one_mul]
  cases N with
  | zero => exact (abs_one (α := ℝ)).le
  | succ n =>
    rw [JoinedParams.orderJet, smallJet]
    simp only [Derivation.map_one_eq_zero, smallJet_zero, sum_const_zero, add_zero]
    exact (abs_one (α := ℝ)).le

/-- A function of `x` with polynomially bounded derivatives. -/
theorem radial {g : JoinedParams → ℝ → ℝ} (hg : ∀ q, ContDiff ℝ ∞ (g q))
    (h : JoinedLinearOrderPoly N (JoinedLinearOrderGood M) g) :
    SeedTrialOpTame (X := X) M N (fun _ => 1) fun q _ => joinedSmoothRadialFunction (g q) (hg q) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(N + 1) + c, fun q x z hz => ?_⟩
  refine (joinedLinearOrder_jet_radial (hg q) (hc q z.1 hz.good)).trans ?_
  rw [pow_add, mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz.inv_nonneg _)
  exact_mod_cast hz.natCast_le (N + 1)

theorem coordinate (i : Fin 3) :
    SeedTrialOpTame (X := X) M N (fun _ => 1) fun _ _ => seedTrialOpCoord i := by
  refine ⟨2 * N, fun q x z hz => ?_⟩
  refine (joinedLinearOrder_jet_coordinate hz.good.range.one_le_S N i hz.norm).trans ?_
  have h7 : (7 : ℝ) ≤ q.ε⁻¹ ^ 2 := by nlinarith only [hz.four_le]
  rw [mul_one, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) h7 N

/-- A derivative loses one order. -/
theorem letter (hF : SeedTrialOpTame M (N + 1) A F) (j : Option Letters) :
    SeedTrialOpTame M N A fun q x => joinedLinearOrderLetter q.S j (F q x) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, fun q x z hz => (smallJet_field_le _ (joinedLinearOrderLetter q.S) N j _).trans
    (hc q x z hz)⟩

/-- A derivative along the fields of the outer representation loses one order. -/
theorem outerField (hA : ∀ x, 0 ≤ A x) (hF : SeedTrialOpTame M (N + 1) A F)
    (n : Option (Option (Fin 3))) : SeedTrialOpTame M N A fun q x => q.outerField n (F q x) := by
  match n with
  | none => exact hF.letter none
  | some none =>
    have h (i : Fin 2) (r : JoinedParams → ℝ) (hr : ∀ q z, SeedTrialOpPlace M q z → |r q| ≤ q.ε⁻¹) :=
      (hF.letter (some (Sum.inl i))).smul (r := r) (a := 1) fun q z hz => by
        rw [pow_one]
        exact hr q z hz
    exact add hA (h 0 (fun q => q.Ω.1) fun q z hz =>
      (le_add_of_nonneg_right (abs_nonneg _)).trans hz.omega)
        (h 1 (fun q => q.Ω.2) fun q z hz => (le_add_of_nonneg_left (abs_nonneg _)).trans hz.omega)
  | some (some i) => exact hF.letter (some (Sum.inr i))

end SeedTrialOpTame

end NLW
