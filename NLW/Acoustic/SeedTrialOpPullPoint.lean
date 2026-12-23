module

public import NLW.Acoustic.SeedTrialOpMild
public import NLW.Acoustic.SeedTrialOpPullTame
import NLW.Radial.SmallProductBoundActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The transferred coefficients at one point

Section 5.1. At a point of the outer interval near the interface the derivatives of the coefficients
of the outer representation of an operator on the ball are bounded, with polynomial loss, by the
derivatives of its coefficients at the corresponding point of the ball. Only the bound at this point
is assumed, so that the estimate can be integrated over a unit box.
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

/-- The conditions at a point give those of the product rule. -/
theorem SeedTrialOpPlace.spot {M : ℕ} {q : JoinedParams} {z : Outer} (h : SeedTrialOpPlace M q z) :
    SeedTrialOpSpot q z :=
  ⟨h.four_le, (by norm_num : (1 : ℝ) ≤ 4).trans h.good.range.four_le_S, h.omega, h.norm⟩

/-- The coefficients of an operator on the ball and a number. -/
private abbrev Data : Type :=
  (Option (Fin 3) → Option (Fin 3) → Ball) × (Option (Fin 3) → Ball) × Ball × ℝ

/-- The number bounds the derivatives of the coefficients at the point of the ball. -/
private def Bounded (m : ℕ) (q : JoinedParams) (x : Data) (z : Outer) : Prop :=
  SeedTrialOpPlace (m + 2) q z ∧
    (∀ k l, smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter m (x.1 k l) ≤ x.2.2.2) ∧
    (∀ k, smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter m (x.2.1 k) ≤ x.2.2.2) ∧
    smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter m x.2.2.1 ≤ x.2.2.2

variable {m : ℕ}

private theorem spot (q : JoinedParams) (x : Data) (z : Outer) (h : Bounded m q x z) :
    SeedTrialOpSpot q z := h.1.spot

private theorem size_nonneg (q : JoinedParams) (x : Data) (z : Outer) (h : Bounded m q x z) :
    0 ≤ (fun (_ : JoinedParams) (x : Data) (_ : Outer) => x.2.2.2) q x z :=
  (smallJet_nonneg _ _ _ _).trans h.2.2.2

private theorem of_tame {F : JoinedParams → Data → Smooth}
    (h : SeedTrialOpTame (m + 2) m (fun _ => 1) F) :
    SeedTrialOpMild (Bounded m) m (fun _ _ _ => 1) F := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun q x z hz => hc q x z hz.1⟩

private theorem pull {u : Data → Ball} (hu : ∀ q x z, Bounded m q x z →
    smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter m (u x) ≤ x.2.2.2) :
    SeedTrialOpMild (Bounded m) m (fun _ x _ => x.2.2.2) fun q x => seedTrialOpPull q (u x) := by
  obtain ⟨c, hc⟩ := exists_orderJet_pull_le m
  exact ⟨c, fun q x z hz => (hc q z ⟨hz.1.good.of_le (by omega), hz.1.omega, hz.1.norm⟩ _).trans
    (mul_le_mul_of_nonneg_left (hu q x z hz) (pow_nonneg hz.1.inv_nonneg _))⟩

private theorem mild_transfer (n p : Frame) :
    SeedTrialOpMild (Bounded m) m (fun _ x _ => x.2.2.2)
        (fun q x => seedTrialOpTransferC₂ q x.1 n p) ∧
      SeedTrialOpMild (Bounded m) m (fun _ x _ => x.2.2.2)
        (fun q x => seedTrialOpTransferC₁ q x.1 x.2.1 p) ∧
      SeedTrialOpMild (Bounded m) m (fun _ x _ => x.2.2.2)
        (fun q x => seedTrialOpTransferC₀ q x.1 x.2.1 x.2.2.1) := by
  have h₂ (k l : Option (Fin 3)) := pull (m := m) (u := fun x => x.1 k l) fun q x z h => h.2.1 k l
  have h₁ (k : Option (Fin 3)) := pull (m := m) (u := fun x => x.2.1 k) fun q x z h => h.2.2.1 k
  have h₀ := pull (m := m) (u := fun x => x.2.2.1) fun q x z h => h.2.2.2
  have hm : m + 1 ≤ m + 2 := by omega
  have hcut := of_tame (m := m) (seedTrialOpTame_transferCut (m + 2) m)
  have hscale := of_tame (m := m) (F := fun q _ => seedTrialOpScale q) seedTrialOpTame_scale
  have sum {ι : Type} [Fintype ι] {F : ι → JoinedParams → Data → Smooth}
      (hF : ∀ i, SeedTrialOpMild (Bounded m) m (fun _ x _ => x.2.2.2) (F i)) :
      SeedTrialOpMild (Bounded m) m (fun _ x _ => x.2.2.2) fun q x => ∑ i, F i q x :=
    .sum spot size_nonneg univ fun i _ => hF i
  refine ⟨?_, ?_, ?_⟩
  · refine .mul spot hcut (.mul spot hscale ?_)
    exact sum fun k => sum fun l => .mul' spot (h₂ k l)
      (.mul spot (of_tame (seedTrialOpTame_transfer₁ hm k n)) (of_tame (seedTrialOpTame_transfer₁ hm l p)))
  · refine .mul spot hcut (.mul spot hscale (.add spot size_nonneg ?_ ?_))
    · exact sum fun k => sum fun l => .mul' spot (h₂ k l) (of_tame (seedTrialOpTame_transfer₂₁ le_rfl k l p))
    · exact sum fun k => .mul' spot (h₁ k) (of_tame (seedTrialOpTame_transfer₁ hm k p))
  · refine .mul spot hcut (.mul spot hscale (.add spot size_nonneg (.add spot size_nonneg ?_ ?_) h₀))
    · exact sum fun k => sum fun l => .mul' spot (h₂ k l) (of_tame (seedTrialOpTame_transfer₂₀ le_rfl k l))
    · exact sum fun k => .mul' spot (h₁ k) (of_tame (seedTrialOpTame_transfer₀ hm k))

/-- Section 5.1. If the derivatives of order at most `m` along the torus and the frame of the
coefficients of an operator on the ball are at most `A` at the point corresponding to `z`, then the
derivatives of order at most `m` at `z` of the coefficients of its outer representation are at most
`ε ^ (-c) A`. The exponent depends only on `m`. -/
theorem exists_orderJet_transfer_le (m : ℕ) : ∃ c : ℕ, ∀ (q : JoinedParams) (z : Outer),
    SeedTrialOpPlace (m + 2) q z → ∀ (b₂ : Option (Fin 3) → Option (Fin 3) → Ball)
      (b₁ : Option (Fin 3) → Ball) (b₀ : Ball) (A : ℝ),
        (∀ k l, smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter m (b₂ k l) ≤ A) →
        (∀ k, smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter m (b₁ k) ≤ A) →
        smallJet (joinedLinearPoint (q.outerPoint z)) joinedLinearBallLetter m b₀ ≤ A →
          (∀ n p, q.orderJet z m (seedTrialOpTransferC₂ q b₂ n p) ≤ q.ε⁻¹ ^ c * A) ∧
          (∀ p, q.orderJet z m (seedTrialOpTransferC₁ q b₂ b₁ p) ≤ q.ε⁻¹ ^ c * A) ∧
          q.orderJet z m (seedTrialOpTransferC₀ q b₂ b₁ b₀) ≤ q.ε⁻¹ ^ c * A := by
  choose c₂ hc₂ using fun n p => (mild_transfer (m := m) n p).1
  choose c₁ hc₁ using fun p => (mild_transfer (m := m) none p).2.1
  obtain ⟨c₀, hc₀⟩ := (mild_transfer (m := m) none none).2.2
  have h₂ (n p : Frame) : c₂ n p ≤ ∑ n, ∑ p, c₂ n p :=
    (single_le_sum (f := fun p => c₂ n p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
      (single_le_sum (f := fun n => ∑ p, c₂ n p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ n))
  have h₁ (p : Frame) : c₁ p ≤ ∑ p, c₁ p :=
    single_le_sum (f := fun p => c₁ p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  refine ⟨∑ n, ∑ p, c₂ n p + ∑ p, c₁ p + c₀, fun q z hz b₂ b₁ b₀ A hb₂ hb₁ hb₀ => ?_⟩
  let x : Data := (b₂, b₁, b₀, A)
  have hx : Bounded m q x z := ⟨hz, hb₂, hb₁, hb₀⟩
  have hA : 0 ≤ A := (smallJet_nonneg _ _ _ _).trans hb₀
  have hmono {d : ℕ} (hd : d ≤ ∑ n, ∑ p, c₂ n p + ∑ p, c₁ p + c₀) :
      q.ε⁻¹ ^ d * A ≤ q.ε⁻¹ ^ (∑ n, ∑ p, c₂ n p + ∑ p, c₁ p + c₀) * A :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz.one_le hd) hA
  refine ⟨fun n p => (hc₂ n p q x z hx).trans (hmono ?_), fun p => (hc₁ p q x z hx).trans (hmono ?_),
    (hc₀ q x z hx).trans (hmono ?_)⟩
  · have := h₂ n p
    omega
  · have := h₁ p
    omega
  · omega

end NLW
