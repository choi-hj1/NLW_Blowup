module

public import NLW.Scalar.WeightedYoung
public import Mathlib.Algebra.BigOperators.Fin

import NLW.Scalar.AbsoluteConvolution
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring

/-! # Iterated weighted Young inequality

The output weight advances by one at each convolution. The `L¹` masses
multiply, and the weighted `L²` estimate has one summand per input position.
-/

public section

namespace NLW

open MeasureTheory
open scoped BigOperators

private noncomputable def sumWeightedProducts {α : Type*} (mass weighted : α → ℝ)
    (gs : List α) : ℝ :=
  ∑ i : Fin gs.length, weighted gs[i] * ((gs.eraseIdx i).map mass).prod

private theorem sumWeightedProducts_nil {α : Type*} (mass weighted : α → ℝ) :
    sumWeightedProducts mass weighted [] = 0 := by
  have : IsEmpty (Fin ([] : List α).length) := inferInstanceAs (IsEmpty (Fin 0))
  exact Finset.sum_of_isEmpty _

private theorem sumWeightedProducts_cons {α : Type*} (mass weighted : α → ℝ)
    (g : α) (gs : List α) :
    sumWeightedProducts mass weighted (g :: gs) =
      weighted g * (gs.map mass).prod + mass g * sumWeightedProducts mass weighted gs := by
  unfold sumWeightedProducts
  refine (Fin.sum_univ_succ (fun i : Fin (gs.length + 1) =>
    weighted (g :: gs)[i] * (((g :: gs).eraseIdx i).map mass).prod)).trans ?_
  rw [Finset.mul_sum]
  simp only [Fin.val_zero, List.eraseIdx_cons_zero, Fin.val_succ, List.eraseIdx_cons_succ,
    List.map_cons, List.prod_cons]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem sumWeightedProducts_append_singleton {α : Type*} (mass weighted : α → ℝ)
    (gs : List α) (g : α) :
    sumWeightedProducts mass weighted (gs ++ [g]) =
      sumWeightedProducts mass weighted gs * mass g + (gs.map mass).prod * weighted g := by
  induction gs with
  | nil =>
    simp only [List.nil_append, sumWeightedProducts_cons, sumWeightedProducts_nil,
      List.map_nil, List.prod_nil, mul_one, mul_zero, add_zero, zero_mul, zero_add, one_mul]
  | cons f gs ih =>
    simp only [List.cons_append, sumWeightedProducts_cons, ih, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring

private theorem lpNorm_one_eq_integral_of_nonneg {f : Space → ℝ} (hf : Integrable f)
    (h₀ : ∀ᵐ x : Space, 0 ≤ f x) : lpNorm f 1 volume = ∫ x, f x := by
  rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  exact integral_congr_ae (h₀.mono fun _ hx => Real.norm_of_nonneg hx)

/-- At an appended convolution step, the defining integrand is integrable for almost
every output frequency. This holds for any length of the integrable prefix. -/
theorem ae_integrable_foldl_realConvolution_integrand
    {g₀ g : Space → ℝ} {gs : List (Space → ℝ)} (hg₀ : Integrable g₀)
    (hgs : ∀ f ∈ gs, Integrable f) (hg : Integrable g) :
    ∀ᵐ x : Space, Integrable (fun y => gs.foldl realConvolution g₀ y * g (x - y)) :=
  ae_integrable_realConvolution_integrand (integrable_foldl_realConvolution hg₀ hgs) hg

/-- The left fold of nonnegative integrable inputs is integrable and nonnegative almost
everywhere, with `L¹` norm equal to the product of the input norms. Its output-weighted
profile belongs to `L²` and satisfies the sum-of-products bound with one weighted norm
per summand. The sum is indexed by list positions, so repeated inputs contribute separately. -/
theorem weighted_young_foldl_realConvolution {V : ℕ → Space → ℝ}
    (hVm : ∀ j : ℕ, 1 ≤ j → Measurable (V j))
    (hV : ∀ j : ℕ, 1 ≤ j → ∀ x, 0 ≤ V j x)
    (hmax : ∀ j : ℕ, 1 ≤ j → ∀ x y, V (j + 1) (x + y) ≤ max (V j x) (V 1 y))
    {g₀ : Space → ℝ} {gs : List (Space → ℝ)}
    (hg₀ : Integrable g₀) (hg₀_nonneg : ∀ᵐ x : Space, 0 ≤ g₀ x)
    (hg₀_weighted : MemLp (fun x => V 1 x * g₀ x) 2 volume)
    (hgs : ∀ g ∈ gs, Integrable g ∧ (∀ᵐ x : Space, 0 ≤ g x) ∧
      MemLp (fun x => V 1 x * g x) 2 volume) :
    let mass := fun g : Space → ℝ => lpNorm g 1 volume
    let weighted := fun g : Space → ℝ => lpNorm (fun x => V 1 x * g x) 2 volume
    let G := gs.foldl realConvolution g₀
    Integrable G ∧ (∀ᵐ x : Space, 0 ≤ G x) ∧
      mass G = ((g₀ :: gs).map mass).prod ∧
      MemLp (fun x => V (gs.length + 1) x * G x) 2 volume ∧
      lpNorm (fun x => V (gs.length + 1) x * G x) 2 volume ≤
        ∑ i : Fin (g₀ :: gs).length,
          weighted (g₀ :: gs)[i] * (((g₀ :: gs).eraseIdx i).map mass).prod := by
  intro mass weighted
  suffices h : let G := gs.foldl realConvolution g₀
      Integrable G ∧ (∀ᵐ x : Space, 0 ≤ G x) ∧
        mass G = ((g₀ :: gs).map mass).prod ∧
        MemLp (fun x => V (gs.length + 1) x * G x) 2 volume ∧
        lpNorm (fun x => V (gs.length + 1) x * G x) 2 volume ≤
          sumWeightedProducts mass weighted (g₀ :: gs) by
    exact h
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨hg₀, hg₀_nonneg, ?_, hg₀_weighted, ?_⟩
    · simp only [List.foldl_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    · change weighted g₀ ≤ sumWeightedProducts mass weighted [g₀]
      simp only [sumWeightedProducts_cons, sumWeightedProducts_nil, List.map_nil, List.prod_nil,
        mul_one, mul_zero, add_zero, le_refl]
  | append_singleton gs g ih =>
    have hprefix : ∀ f ∈ gs, Integrable f ∧ (∀ᵐ x : Space, 0 ≤ f x) ∧
        MemLp (fun x => V 1 x * f x) 2 volume := fun f hf =>
      hgs f (List.mem_append_left _ hf)
    obtain ⟨hg, hg_nonneg, hg_weighted⟩ := hgs g (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨hG, hG_nonneg, hmass, hG_weighted, hnorm⟩ := ih hprefix
    let G := gs.foldl realConvolution g₀
    have hnew := integrable_foldl_realConvolution hg₀ (fun f hf => (hgs f hf).1)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hnew
    have hnew_nonneg : ∀ᵐ x : Space, 0 ≤ realConvolution G g x :=
      .of_forall (realConvolution_nonneg hG_nonneg hg_nonneg)
    have hmassG : mass G = ∫ x, G x := lpNorm_one_eq_integral_of_nonneg hG hG_nonneg
    have hmassg : mass g = ∫ x, g x := lpNorm_one_eq_integral_of_nonneg hg hg_nonneg
    have hj : 1 ≤ gs.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hj' : 1 ≤ gs.length + 1 + 1 := hj.trans (Nat.le_succ _)
    obtain ⟨hnew_weighted, hbinary⟩ := weighted_young_convolution_two hG hg hG_nonneg hg_nonneg
      (hVm _ hj') (hVm _ hj) (hVm 1 le_rfl) (hV _ hj') (hV _ hj) (hV 1 le_rfl)
      (hmax _ hj) hG_weighted hg_weighted
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add]
    refine ⟨hnew, hnew_nonneg, ?_, hnew_weighted, ?_⟩
    · change mass (realConvolution G g) = _
      rw [show mass (realConvolution G g) = ∫ x, realConvolution G g x from
        lpNorm_one_eq_integral_of_nonneg hnew hnew_nonneg,
        integral_realConvolution hG hg, ← hmassG, ← hmassg, hmass]
      simp only [← List.cons_append, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    · rw [← List.cons_append, sumWeightedProducts_append_singleton]
      rw [← hmassG, ← hmassg, hmass] at hbinary
      exact hbinary.trans (add_le_add
        (mul_le_mul_of_nonneg_right hnorm (show 0 ≤ mass g from lpNorm_nonneg)) le_rfl)

end NLW
