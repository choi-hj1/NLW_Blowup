module

public import NLW.Radial.JoinedLinearDefsPoint
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outer operators in the frame

Section 5.1. At each point of a compact set the derivatives of order at most `k` of `L_x F`, of `∂_x
(P₁ F_x)` and of the small operator `E F` on the outer interval are bounded by the derivatives of
order at most `k + 1` of `F, F_x, D₀ F` (`D₀` is `∂_Ω` in the paper) and the scaled rotations of
`F`. Near the interface the small operator applied to the outer representation of a field `f` on the
ball is bounded by the derivatives of order at most `k + 1` of `f, D_a f, E_i f` (`D_a` is the
derivative in the slow time).
-/

public section

open Filter Finset
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams) {Q : Set Outer}

/-- The derivatives of order at most `k` at a point of the components `F, F_x, D₀ F, X_i F`. -/
@[expose] noncomputable def outerFieldJet (k : ℕ) (z : Outer) (F : Smooth) : ℝ :=
  ∑ c, smallJet (joinedLinearPoint z) q.outerLetter k (q.outerComponent c F)

theorem outerFieldJet_nonneg (k : ℕ) (z : Outer) (F : Smooth) : 0 ≤ q.outerFieldJet k z F :=
  sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _

theorem outerFieldJet_le_succ (k : ℕ) (z : Outer) (F : Smooth) :
    q.outerFieldJet k z F ≤ q.outerFieldJet (k + 1) z F :=
  sum_le_sum fun _ _ => smallJet_le_succ _ _ _ _

theorem tame_outerComponent (c : Option (Option (Option (Fin 3)))) :
    JoinedLinearTame Q q.outerLetter q.outerFieldJet 0 (q.outerComponent c) := fun k =>
  ⟨1, zero_le_one, fun z _ F => by
    rw [one_mul]
    exact single_le_sum (f := fun c => smallJet (joinedLinearPoint z) q.outerLetter k
      (q.outerComponent c F)) (fun _ _ => smallJet_nonneg _ _ _ _) (mem_univ c)⟩

/-- A field of the small operator on the outer interval raises the order by one. -/
theorem _root_.NLW.JoinedLinearTame.outerField {X : Type*} {N : ℕ → Outer → X → ℝ} {r : ℕ}
    {T : X → Smooth} (h : JoinedLinearTame Q q.outerLetter N r T) (k : Option (Option (Fin 3))) :
    JoinedLinearTame Q q.outerLetter N (r + 1) fun f => q.outerField k (T f) := by
  match k with
  | none => exact h.field none
  | some none =>
    exact ((h.field (some (Sum.inl 0))).const_smul q.Ω.1).add
      ((h.field (some (Sum.inl 1))).const_smul q.Ω.2)
  | some (some i) => exact h.field (some (Sum.inr i))

theorem smallOuter_apply (E : JoinedSmallOperator) (F : Smooth) : q.smallOuter E F =
    ∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n F) +
      ∑ k, E.outer₁ k * q.outerField k F + E.outer₀ * F := by
  simp only [smallOuter, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

/-- The small operator is of order one relative to the components of a field. -/
theorem tame_smallOuter_comp (hQ : IsCompact Q) (E : JoinedSmallOperator) {X : Type*}
    {N : ℕ → Outer → X → ℝ} {T : X → Smooth} (hN : ∀ k z f, N k z f ≤ N (k + 1) z f)
    (h₀ : JoinedLinearTame Q q.outerLetter N 0 T)
    (h : ∀ k, JoinedLinearTame Q q.outerLetter N 0 fun f => q.outerField k (T f)) :
    JoinedLinearTame Q q.outerLetter N 1 fun f => q.smallOuter E (T f) := by
  simp only [smallOuter_apply]
  refine JoinedLinearTame.add (JoinedLinearTame.add (.sum _ fun k _ => .sum _ fun n _ => ?_)
    (.sum _ fun k _ => ?_)) ?_
  · exact ((h n).outerField q k).mul_left hQ _
  · exact ((h k).mul_left hQ _).mono hN zero_le_one
  · exact (h₀.mul_left hQ _).mono hN zero_le_one

theorem tame_smallOuter (hQ : IsCompact Q) (E : JoinedSmallOperator) :
    JoinedLinearTame Q q.outerLetter q.outerFieldJet 1 (q.smallOuter E) :=
  q.tame_smallOuter_comp hQ E (T := fun F => F) q.outerFieldJet_le_succ (q.tame_outerComponent none)
    fun k => q.tame_outerComponent (some k)

/-- (5.3): the operator `L_x` in the fields `∂_x, D₀` and the rotations. -/
theorem outerOperator_eq (P₁ : Smooth) (τ : ℝ) (F : Smooth) : (q.calculus P₁ τ).L F =
    joinedSmoothRadial (joinedSmoothRadialFunction _ q.contDiff_outerP * q.outerField none F) +
      Real.sqrt (1 + 2 * q.α) • q.outerField (some none) (q.outerField none F) -
      (q.ε * radialConjugationB q.α) • q.outerField none F +
      (1 / 4 : ℝ) • (joinedSmoothRadialFunction _ q.contDiff_outerB *
        ∑ i, q.outerField (some (some i)) (q.outerField (some (some i)) F)) -
      joinedSmoothRadialFunction _ q.contDiff_outerQ * F := by
  have h₁ : (q.calculus P₁ τ).D₀ (joinedSmoothRadial F) =
      q.outerField (some none) (joinedSmoothRadial F) :=
    congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T (joinedSmoothRadial F))
      (q.calculus_frame P₁ τ (some none))
  have h₂ : (q.calculus P₁ τ).lap F =
      ∑ i, q.outerField (some (some i)) (q.outerField (some (some i)) F) := by
    rw [JoinedOuterCalculus.lap_apply]
    simp [calculus, joinedSmoothCalculus, Fintype.sum_sum_type]
    rfl
  rw [JoinedOuterCalculus.L, h₂]
  change _ + _ • (q.calculus P₁ τ).D₀ (joinedSmoothRadial F) - _ + _ - _ = _
  rw [h₁]
  rfl

/-- The operator `L_x` is local. -/
theorem outerOperator_congr (P₁ : Smooth) (τ : ℝ) {F F' : Smooth} {w : Outer}
    (h : (F : Outer → ℝ) =ᶠ[𝓝 w] (F' : Outer → ℝ)) :
    ((q.calculus P₁ τ).L F : Outer → ℝ) w = ((q.calculus P₁ τ).L F' : Outer → ℝ) w := by
  have h₁ (k) := joinedLinearDerivation_congr (q.outerField k) h
  have h₂ (n k) := (joinedLinearDerivation_congr (q.outerField k) (h₁ n)).self_of_nhds
  have h₃ := (joinedLinearDerivation_congr joinedSmoothRadial
    (f := joinedSmoothRadialFunction _ q.contDiff_outerP * q.outerField none F)
    (g := joinedSmoothRadialFunction _ q.contDiff_outerP * q.outerField none F')
    ((h₁ none).mono fun v hv => congrArg (_ * ·) hv)).self_of_nhds
  rw [outerOperator_eq, outerOperator_eq]
  change (joinedSmoothRadial _ : Outer → ℝ) w + _ * _ - _ * (q.outerField none F : Outer → ℝ) w +
      1 / 4 * (_ * (∑ i, q.outerField (some (some i)) (q.outerField (some (some i)) F) :
        Smooth).1 w) - _ * (F : Outer → ℝ) w =
    (joinedSmoothRadial _ : Outer → ℝ) w + _ * _ - _ * (q.outerField none F' : Outer → ℝ) w +
      1 / 4 * (_ * (∑ i, q.outerField (some (some i)) (q.outerField (some (some i)) F') :
        Smooth).1 w) - _ * (F' : Outer → ℝ) w
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, h₂, h₃, (h₁ none).self_of_nhds,
    h.self_of_nhds]

/-- The operator `L_x` is of order one relative to the components. -/
theorem tame_outerOperator (hQ : IsCompact Q) (P₁ : Smooth) (τ : ℝ) :
    JoinedLinearTame Q q.outerLetter q.outerFieldJet 1 (q.calculus P₁ τ).L := by
  have hc (k : Option (Option (Fin 3))) : JoinedLinearTame Q q.outerLetter q.outerFieldJet 0
      (q.outerField k) := q.tame_outerComponent (some k)
  have hm {T : Smooth → Smooth} (h : JoinedLinearTame Q q.outerLetter q.outerFieldJet 0 T) :
      JoinedLinearTame Q q.outerLetter q.outerFieldJet 1 T :=
    h.mono q.outerFieldJet_le_succ zero_le_one
  refine JoinedLinearTame.congr (T := fun F => _) ?_ fun _ _ F => Eventually.of_forall fun w =>
    congrArg (fun u : Smooth => (u : Outer → ℝ) w) (q.outerOperator_eq P₁ τ F)
  exact ((((((hc none).mul_left hQ _).field none).add (((hc none).outerField q (some none)).const_smul
    _)).sub ((hm (hc none)).const_smul _)).add (((JoinedLinearTame.sum _ fun i _ =>
      (hc (some (some i))).outerField q (some (some i))).mul_left hQ _).const_smul _)).sub
        ((hm (q.tame_outerComponent none)).mul_left hQ _)

/-- The large perturbation at width zero. -/
theorem calculus_T_zero (P₁ F : Smooth) :
    (q.calculus P₁ 0).T 0 F = joinedSmoothRadial (P₁ * q.outerField none F) := by
  have h (u : Smooth) : (q.calculus P₁ 0).av u = u :=
    congrArg (fun T : Smooth →ₗ[ℝ] Smooth => T u) (joinedLinearOuterAverage_zero q.S)
  rw [JoinedOuterCalculus.T, h, h, zero_smul, add_zero]
  rfl

theorem tame_large (hQ : IsCompact Q) (P₁ : Smooth) :
    JoinedLinearTame Q q.outerLetter q.outerFieldJet 1 fun F => (q.calculus P₁ 0).T 0 F := by
  simp only [calculus_T_zero]
  exact ((q.tame_outerComponent (some none)).mul_left hQ P₁).field none

section Transition

/-- The components of the outer representation of a field on the ball. -/
theorem tame_transition_component (hQ : IsCompact Q) (hQ' : ∀ z ∈ Q, z.1 ∈ q.clampInterval)
    (c : Option (Option (Option (Fin 3)))) : JoinedLinearTame Q q.outerLetter
      (fun k z f => q.ballFieldJet k (q.outerPoint z) f) 0
        fun f => q.outerComponent c (q.transition f) := by
  have hQ₁ : IsCompact (q.outerPoint '' Q) := hQ.image q.continuous_outerPoint
  have h {S : Ball → Ball} (hS : JoinedLinearTame (q.outerPoint '' Q) joinedLinearBallLetter
      q.ballFieldJet 0 S) : JoinedLinearTame Q q.outerLetter
        (fun k z f => q.ballFieldJet k (q.outerPoint z) f) 0 fun f => q.transition (S f) := fun k => by
    obtain ⟨C, hC, h⟩ := q.boundAt_transition hQ hQ' k
    obtain ⟨C', hC', hS⟩ := hS k
    refine ⟨C * C', mul_nonneg hC hC', fun z hz f => (h z hz _).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hS _ ⟨z, hz, rfl⟩ f) hC
  have hR (i : Fin 3) := h (JoinedLinearTame.rotation (T := fun f => f) hQ₁
    (fun i => q.tame_ballField (some i)) q.S i)
  have hD := h (q.tame_ballField none)
  match c with
  | none => exact h q.tame_ball_id
  | some none =>
    refine JoinedLinearTame.congr ?_ fun z hz f => q.radial_transition_eventuallyEq f (hQ' z hz)
    exact (((h q.tame_ball_id).mul_left hQ _).add (hD.mul_left hQ _)).add
      ((h (JoinedLinearTame.euler (T := fun f => f) hQ₁ fun i =>
        q.tame_ballField (some i))).mul_left hQ _)
  | some (some none) =>
    have h₁ (f : Ball) : q.outerComponent (some (some none)) (q.transition f) =
        q.ε • q.transition (q.ballField none f) := by
      have ht : q.ballField none f = q.ε⁻¹ • (q.Ω.1 • joinedBallLetter q.S (Sum.inl 0) f +
          q.Ω.2 • joinedBallLetter q.S (Sum.inl 1) f) := by
        rw [smul_add, smul_smul, smul_smul]
        exact ballTimeField_eq_letters q.ε q.Ω f
      rw [ht, map_smul, smul_smul, mul_inv_cancel₀ q.eps_pos.ne', one_smul, map_add, map_smul,
        map_smul, ← q.letter_transition, ← q.letter_transition]
      rfl
    simp only [h₁]
    exact hD.const_smul _
  | some (some (some i)) =>
    have h₁ (f : Ball) : q.outerComponent (some (some (some i))) (q.transition f) =
        q.transition (joinedBallLetter q.S (Sum.inr i) f) := q.letter_transition (Sum.inr i) f
    simp only [h₁]
    exact hR i

/-- Near the interface the small operator applied to the outer representation of `f` is bounded by
one more derivative of the components of `f`. -/
theorem tame_smallOuter_transition (hQ : IsCompact Q) (hQ' : ∀ z ∈ Q, z.1 ∈ q.clampInterval)
    (E : JoinedSmallOperator) : JoinedLinearTame Q q.outerLetter
      (fun k z f => q.ballFieldJet k (q.outerPoint z) f) 1
        fun f => q.smallOuter E (q.transition f) :=
  q.tame_smallOuter_comp hQ E (fun _ _ _ => q.ballFieldJet_le_succ _ _ _)
    (q.tame_transition_component hQ hQ' none) fun k => q.tame_transition_component hQ hQ' (some k)

end Transition

end JoinedParams

end NLW
