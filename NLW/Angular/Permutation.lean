module

public import NLW.Angular.Cubic
public import NLW.Angular.TripleSum
import NLW.Angular.PhaseChoice
import Mathlib.Tactic.Ring

/-! # Signed sums over the permutations of angular triples -/

public section

open scoped BigOperators

namespace NLW

/-- With the last two arguments interchangeable, each output position contributes
twice. The sign is positive when the first argument is the output of the sum. -/
theorem sum_signed_angular_label_indicators {N : ℕ} (hN : 1 ≤ N)
    (W : AngularIndex N → AngularIndex N → AngularIndex N → ℝ)
    (hsymm : ∀ i j k, W i j k = W i k j) :
    (∑ i, ∑ j, ∑ k, W i j k *
      (((if angularLabel N j + angularLabel N k = angularLabel N i then (1 : ℝ) else 0) -
        (if angularLabel N i + angularLabel N j = angularLabel N k then 1 else 0) -
        (if angularLabel N i + angularLabel N k = angularLabel N j then 1 else 0)) / 4)) =
    ∑ a : Fin N, ∑ b : Fin N,
      (let i : AngularIndex N := .inl a
       let j : AngularIndex N := .inr (.inl b)
       let k : AngularIndex N := .inr (.inr (angularSumIndex a b))
       (W k i j - W i j k - W j i k) / 2) := by
  let F (i j k : AngularIndex N) : ℝ :=
    if angularLabel N j + angularLabel N k = angularLabel N i then W i j k / 4
    else -W i j k / 4
  calc
    _ = ∑ i, ∑ j, ∑ k,
        ((if angularLabel N i + angularLabel N j = angularLabel N k then F i j k else 0) +
         (if angularLabel N i + angularLabel N k = angularLabel N j then F i j k else 0) +
         (if angularLabel N j + angularLabel N k = angularLabel N i then F i j k else 0)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      by_cases h : angularLabel N j + angularLabel N k = angularLabel N i
      · obtain ⟨h₁, h₂⟩ := angular_label_add_ne_of_add_eq hN h
        have h₁' : angularLabel N i + angularLabel N j ≠ angularLabel N k :=
          fun he => h₁ ((add_comm _ _).trans he)
        have h₂' : angularLabel N i + angularLabel N k ≠ angularLabel N j :=
          fun he => h₂ ((add_comm _ _).trans he)
        simp [F, h, h₁', h₂', div_eq_mul_inv]
      · by_cases h₁ : angularLabel N i + angularLabel N j = angularLabel N k <;>
          by_cases h₂ : angularLabel N i + angularLabel N k = angularLabel N j <;>
          simp [F, h, h₁, h₂] <;> ring
    _ = ∑ a : Fin N, ∑ b : Fin N,
        (let i : AngularIndex N := .inl a
         let j : AngularIndex N := .inr (.inl b)
         let k : AngularIndex N := .inr (.inr (angularSumIndex a b))
         (F i j k + F i k j + F k i j) + (F j i k + F j k i + F k j i)) :=
      sum_angular_label_add_eq_permutations hN F
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      let i : AngularIndex N := .inl a
      let j : AngularIndex N := .inr (.inl b)
      let k : AngularIndex N := .inr (.inr (angularSumIndex a b))
      have h : angularLabel N i + angularLabel N j = angularLabel N k :=
        angular_label_inl_add_inr_inl a b
      obtain ⟨h₁, h₂⟩ := angular_label_add_ne_of_add_eq hN h
      have h' : angularLabel N j + angularLabel N i = angularLabel N k :=
        (add_comm _ _).trans h
      have h₁' : angularLabel N k + angularLabel N i ≠ angularLabel N j :=
        fun he => h₁ ((add_comm _ _).trans he)
      have h₂' : angularLabel N k + angularLabel N j ≠ angularLabel N i :=
        fun he => h₂ ((add_comm _ _).trans he)
      change (F i j k + F i k j + F k i j) + (F j i k + F j k i + F k j i) =
        (W k i j - W i j k - W j i k) / 2
      simp only [F, h, h', h₁, h₂, h₁', h₂', ite_true, ite_false, hsymm i k j,
        hsymm j k i, hsymm k j i]
      ring

/-- Summing the signed cubic weights over all ordered angular triples gives one
three-wave coefficient for each pair of input indices. -/
theorem sum_angular_cubic_weight_signed_indicators_eq_sum_three_wave_coefficient
    {N : ℕ} (hN : 1 ≤ N) (a : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    let W (i j k : AngularIndex N) :=
      angularCubicWeight a (angularWaveVector N Λ i) (angularWaveVector N Λ j)
        (angularWaveVector N Λ k) (angularTemporal N i) (angularTemporal N j)
        (angularTemporal N k)
    (∑ i, ∑ j, ∑ k, W i j k *
      (((if angularLabel N j + angularLabel N k = angularLabel N i then (1 : ℝ) else 0) -
        (if angularLabel N i + angularLabel N j = angularLabel N k then 1 else 0) -
        (if angularLabel N i + angularLabel N k = angularLabel N j then 1 else 0)) / 4)) =
      ∑ i : Fin N, ∑ j : Fin N, threeWaveCoefficient a Λ
        (angularWaveVector N Λ (.inl i)) (angularWaveVector N Λ (.inr (.inl j))) := by
  intro W
  have hsymm (i j k : AngularIndex N) : W i j k = W i k j :=
    angular_cubic_weight_swap_last a _ _ _ _ _ _
  rw [sum_signed_angular_label_indicators hN W hsymm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    angular_indexed_cubic_sum_eq_three_wave_coefficient hN a hΛ i j

end NLW
