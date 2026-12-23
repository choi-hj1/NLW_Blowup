module

public import NLW.Acoustic.SeedTrialOpTame
public import NLW.Acoustic.SeedTrialOpFar
public import NLW.Acoustic.SeedTrialOpProjJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions with polynomially bounded derivatives at given points of the outer interval

Proof of Lemma 6.2 on the outer interval. A family of functions of the outer variables which depends
on data `x` is bounded with polynomial loss by a size `A` at the points at which a condition `P`
holds: its derivatives along `∂_x`, the torus and the scaled rotations are at most `ε ^ (-c) A`,
with one exponent for all parameters. The class is closed under sums, under products with a member
of size one, and under derivatives, which lose one order.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

open Classical in
/-- A smooth function of `x` as a function of the outer variables. The value for a function which is
not smooth is zero. -/
@[expose] noncomputable def seedTrialOpRadialOf (g : ℝ → ℝ) : Smooth :=
  if h : ContDiff ℝ ∞ g then joinedSmoothRadialFunction g h else 0

theorem seedTrialOpRadialOf_eq {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) :
    seedTrialOpRadialOf g = joinedSmoothRadialFunction g h := by
  rw [seedTrialOpRadialOf, dite_eq_left h]

theorem coe_seedTrialOpRadialOf {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (z : Outer) :
    (seedTrialOpRadialOf g : Outer → ℝ) z = g z.1 := by
  rw [seedTrialOpRadialOf_eq h]
  rfl

/-- The conditions at a point of the unit sphere used in the product rule. -/
structure SeedTrialOpSpot (q : JoinedParams) (z : Outer) : Prop where
  four_le : 4 ≤ q.ε⁻¹
  one_le_S : 1 ≤ q.S
  omega : |q.Ω.1| + |q.Ω.2| ≤ q.ε⁻¹
  norm : ‖z.2.2‖ = 1

namespace SeedTrialOpSpot

variable {q : JoinedParams} {z : Outer} (h : SeedTrialOpSpot q z)

include h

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

end SeedTrialOpSpot

/-- The derivatives through order `N` of a family depending on data `x` are bounded by the size
`A q x z` with a loss polynomial in `ε⁻¹`, at the points `z` with `P q x z`. -/
@[expose] def SeedTrialOpMild {X : Type*} (P : JoinedParams → X → Outer → Prop) (N : ℕ)
    (A : JoinedParams → X → Outer → ℝ) (F : JoinedParams → X → Smooth) : Prop :=
  ∃ c : ℕ, ∀ q x z, P q x z → q.orderJet z N (F q x) ≤ q.ε⁻¹ ^ c * A q x z

namespace SeedTrialOpMild

variable {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
  {A B : JoinedParams → X → Outer → ℝ} {F G : JoinedParams → X → Smooth}

theorem congr (hF : SeedTrialOpMild P N A F) (h : ∀ q x, G q x = F q x) :
    SeedTrialOpMild P N A G := by
  rwa [show G = F from funext fun q => funext (h q)]

theorem order_le {N' : ℕ} (hF : SeedTrialOpMild P N A F) (h : N' ≤ N) :
    SeedTrialOpMild P N' A F := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, fun q x z hz => (smallJet_mono _ _ h _).trans (hc q x z hz)⟩

variable (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z) (hA : ∀ q x z, P q x z → 0 ≤ A q x z)

include hP

/-- A larger size, up to a power of `ε⁻¹`. -/
theorem mono (hF : SeedTrialOpMild P N A F) {a : ℕ}
    (h : ∀ q x z, P q x z → A q x z ≤ q.ε⁻¹ ^ a * B q x z) : SeedTrialOpMild P N B F := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨c + a, fun q x z hz => (hc q x z hz).trans ?_⟩
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h q x z hz) (pow_nonneg (hP q x z hz).inv_nonneg _)

theorem mul (hF : SeedTrialOpMild P N (fun _ _ _ => 1) F) (hG : SeedTrialOpMild P N A G) :
    SeedTrialOpMild P N A fun q x => F q x * G q x := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨2 * N + (c + d), fun q x z hz => ?_⟩
  have h₁ := hc q x z hz
  have h₀ := (hP q x z hz).inv_nonneg
  rw [mul_one] at h₁
  refine ((hP q x z hz).mul_le N h₁).trans ?_
  rw [pow_add, pow_add, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd q x z hz)
    (pow_nonneg h₀ _)) (pow_nonneg h₀ _)

/-- The product with the small factor first. -/
theorem mul' (hF : SeedTrialOpMild P N A F) (hG : SeedTrialOpMild P N (fun _ _ _ => 1) G) :
    SeedTrialOpMild P N A fun q x => F q x * G q x :=
  (mul hP hG hF).congr fun _ _ => mul_comm _ _

theorem smul {r : JoinedParams → ℝ} {a : ℕ} (hF : SeedTrialOpMild P N A F)
    (hr : ∀ q x z, P q x z → |r q| ≤ q.ε⁻¹ ^ a) :
    SeedTrialOpMild P N A fun q x => r q • F q x := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨a + c, fun q x z hz => ?_⟩
  rw [JoinedParams.orderJet, smallJet_smul, pow_add, mul_assoc]
  exact mul_le_mul (hr q x z hz) (hc q x z hz) (smallJet_nonneg _ _ _ _)
    (pow_nonneg (hP q x z hz).inv_nonneg _)

omit hP in
/-- The product with `α` has the size `α`. -/
theorem alpha_smul (hF : SeedTrialOpMild P N (fun _ _ _ => 1) F) :
    SeedTrialOpMild P N (fun q _ _ => q.α) fun q x => q.α • F q x := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨c, fun q x z hz => ?_⟩
  rw [JoinedParams.orderJet, smallJet_smul, abs_of_pos q.alpha_pos, mul_comm]
  refine mul_le_mul_of_nonneg_right ((hc q x z hz).trans_eq (mul_one _)) q.alpha_pos.le

theorem neg (hF : SeedTrialOpMild P N A F) : SeedTrialOpMild P N A fun q x => -F q x :=
  (smul hP hF (r := fun _ => -1) (a := 0) fun q x z _ => by simp).congr fun q x =>
    (neg_one_smul ℝ (F q x)).symm

omit hP in
theorem one : SeedTrialOpMild P N (fun _ _ _ => 1) fun _ _ => 1 := by
  refine ⟨0, fun q x z _ => ?_⟩
  rw [pow_zero, one_mul]
  cases N with
  | zero => exact (abs_one (α := ℝ)).le
  | succ n =>
    rw [JoinedParams.orderJet, smallJet]
    simp only [Derivation.map_one_eq_zero, smallJet_zero, sum_const_zero, add_zero]
    exact (abs_one (α := ℝ)).le

/-- A function of `x` with polynomially bounded derivatives. -/
theorem radial {G : JoinedParams → ℝ → Prop} {g : JoinedParams → ℝ → ℝ}
    (hg : ∀ q x z, P q x z → ContDiff ℝ ∞ (g q)) (hF : ∀ q x z, P q x z → G q z.1)
    (h : JoinedLinearOrderPoly N G g) :
    SeedTrialOpMild P N (fun _ _ _ => 1) fun q _ => seedTrialOpRadialOf (g q) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(N + 1) + c, fun q x z hz => ?_⟩
  change q.orderJet z N (seedTrialOpRadialOf (g q)) ≤ _ * 1
  rw [seedTrialOpRadialOf_eq (hg q x z hz)]
  refine (joinedLinearOrder_jet_radial (hg q x z hz) (hc q z.1 (hF q x z hz))).trans ?_
  rw [pow_add, mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hP q x z hz).inv_nonneg _)
  exact_mod_cast (hP q x z hz).natCast_le (N + 1)

omit hP in
/-- A derivative loses one order. -/
theorem letter (hF : SeedTrialOpMild P (N + 1) A F) (j : Option Letters) :
    SeedTrialOpMild P N A fun q x => joinedLinearOrderLetter q.S j (F q x) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, fun q x z hz => (smallJet_field_le _ (joinedLinearOrderLetter q.S) N j _).trans
    (hc q x z hz)⟩

include hA

omit hP in
theorem zero : SeedTrialOpMild P N A fun _ _ => 0 :=
  ⟨0, fun q x z hz => by
    rw [JoinedParams.orderJet, smallJet_zero, pow_zero, one_mul]
    exact hA q x z hz⟩

theorem add (hF : SeedTrialOpMild P N A F) (hG : SeedTrialOpMild P N A G) :
    SeedTrialOpMild P N A fun q x => F q x + G q x := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c + d + 1, fun q x z hz => ?_⟩
  have h₁ := (hP q x z hz).one_le
  have h₂ : q.ε⁻¹ ^ c ≤ q.ε⁻¹ ^ (c + d) := pow_le_pow_right₀ h₁ (by omega)
  have h₃ : q.ε⁻¹ ^ d ≤ q.ε⁻¹ ^ (c + d) := pow_le_pow_right₀ h₁ (by omega)
  refine (smallJet_add_le _ _ _ _ _).trans ((add_le_add (hc q x z hz) (hd q x z hz)).trans ?_)
  rw [← add_mul, pow_succ]
  refine mul_le_mul_of_nonneg_right ?_ (hA q x z hz)
  nlinarith only [h₂, h₃, (hP q x z hz).four_le, pow_nonneg (hP q x z hz).inv_nonneg (c + d)]

theorem sub (hF : SeedTrialOpMild P N A F) (hG : SeedTrialOpMild P N A G) :
    SeedTrialOpMild P N A fun q x => F q x - G q x :=
  (add hP hA hF (neg hP hG)).congr fun _ _ => sub_eq_add_neg _ _

theorem sum {ι : Type*} (s : Finset ι) {F : ι → JoinedParams → X → Smooth}
    (hF : ∀ i ∈ s, SeedTrialOpMild P N A (F i)) :
    SeedTrialOpMild P N A fun q x => ∑ i ∈ s, F i q x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero hA).congr fun q x => sum_empty
  | insert i s hi ih =>
    refine (add hP hA (hF i (mem_insert_self i s)) (ih fun j hj =>
      hF j (mem_insert_of_mem hj))).congr fun q x => sum_insert hi

/-- A derivative along the fields of the outer representation loses one order. -/
theorem outerField (hF : SeedTrialOpMild P (N + 1) A F)
    (n : Option (Option (Fin 3))) : SeedTrialOpMild P N A fun q x => q.outerField n (F q x) := by
  match n with
  | none => exact hF.letter none
  | some none =>
    have h (i : Fin 2) (r : JoinedParams → ℝ) (hr : ∀ q x z, P q x z → |r q| ≤ q.ε⁻¹) :=
      smul hP (hF.letter (some (Sum.inl i))) (r := r) (a := 1) fun q x z hz => by
        rw [pow_one]
        exact hr q x z hz
    exact add hP hA (h 0 (fun q => q.Ω.1) fun q x z hz =>
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hP q x z hz).omega)
        (h 1 (fun q => q.Ω.2) fun q x z hz =>
          (le_add_of_nonneg_left (abs_nonneg _)).trans (hP q x z hz).omega)
  | some (some i) => exact hF.letter (some (Sum.inr i))

omit hA in
/-- The derivatives of `u(x, Θ, y / |y|)` in the coordinates near the point. -/
theorem jet (hF : SeedTrialOpMild P N A F) : ∃ c : ℕ, ∀ q x z, P q x z →
    SeedTrialOpJet N (fun w => (F q x : Outer → ℝ) (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
      (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ c * A q x z) := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨C, hC₀, hC⟩ := exists_seedTrialOpProj_le N
  obtain ⟨n, hn⟩ := exists_nat_ge C
  refine ⟨n + c, fun q x z hz => .of_forall_le ?_ fun i hi => ?_⟩
  · have h₁ : seedTrialOpZoom q.S z.2.2 (seedTrialOpZoomPoint z) ∈ seedTrialOpPunctured := by
      rw [seedTrialOpZoom_point]
      exact mem_seedTrialOpPunctured (hP q x z hz).norm
    exact ((joinedSmoothAlgebra_contDiff (F q x)).contDiffAt.comp _
      ((contDiffAt_seedTrialOpProj h₁).comp _ (contDiff_seedTrialOpZoom _ _).contDiffAt)).of_le
        (by exact_mod_cast le_top)
  · refine (hC q.S (hP q x z hz).one_le_S (F q x) z (hP q x z hz).norm i hi).trans ?_
    rw [pow_add, mul_assoc]
    exact mul_le_mul (hn.trans ((hP q x z hz).natCast_le n)) (hc q x z hz) (smallJet_nonneg _ _ _ _)
      (pow_nonneg (hP q x z hz).inv_nonneg _)

end SeedTrialOpMild

end NLW
