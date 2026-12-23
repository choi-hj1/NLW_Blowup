module

public import NLW.Acoustic.VanishCloseLowActualQuadratic

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The quadratic form of a reconstructed field

Step 2 of the proof of Lemma 8.11: when `Op(a₂) x` is the sum of the fields `Op(s_i) Y_i`, the
quadratic form of `x` with a symbol supported where `a₂ = 1` is the sum of the sesquilinear forms of
the fields `Y_i` with the symbols `a s_i s̄_j`.

* `exists_lowActual_gram_le`: the identity up to a small error.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

variable {K : Set Space} {y₀ : Space}

private theorem inner_le {u v : FT → ℂ} {a b : ℝ} (hu : Le 0 u a) (hv : Le 0 v b) :
    ‖⟪u, v⟫ₗ‖ ≤ a * b :=
  norm_vanishCloseLowActualInner_le hu (by rwa [neg_zero])

private theorem inner_add_left {u u' v : FT → ℂ} {a b c : ℝ} (hu : Le 0 u a) (hu' : Le 0 u' b)
    (hv : Le 0 v c) : ⟪fun x ↦ u x + u' x, v⟫ₗ = ⟪u, v⟫ₗ + ⟪u', v⟫ₗ :=
  vanishCloseLowActualInner_add_left hu hu' (by rwa [neg_zero])

private theorem inner_add_right {u v v' : FT → ℂ} {a b c : ℝ} (hu : Le 0 u a) (hv : Le 0 v b)
    (hv' : Le 0 v' c) : ⟪u, fun x ↦ v x + v' x⟫ₗ = ⟪u, v⟫ₗ + ⟪u, v'⟫ₗ :=
  vanishCloseLowActualInner_add_right hu (by rwa [neg_zero]) (by rwa [neg_zero])

/-- Step 2 of the proof of Lemma 8.11. For symbols of order zero with common bounds and fields which
are bounded in `L²` and small in the weight of order minus one: if `Op(s₊) Y₊ + Op(s₋) Y₋ - Op(a₂)
x` is small in `L²` and `a |a₂|² = a`, then the quadratic form of `a` in `x` is the sum of the forms
of `a s_i s̄_j` in `Y_i`, `Y_j`, up to a small error. -/
theorem exists_lowActual_gram_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a a₂ : Sym} {s : Bool → Sym} {x : FT → ℂ} {Y : Bool → FT → ℂ} {N ε : ℝ},
      VanishCloseLowActualSymbol K y₀ 0 M a → VanishCloseLowActualSymbol K y₀ 0 M a₂ →
      (∀ i, VanishCloseLowActualSymbol K y₀ 0 M (s i)) →
      (∀ t y ξ, a t y ξ * a₂ t y ξ * conj (a₂ t y ξ) = a t y ξ) →
      VanishCloseLowActualBounded x → Le 0 x N → Le (-1) x ε →
      (∀ i, VanishCloseLowActualBounded (Y i) ∧ Le 0 (Y i) N ∧ Le (-1) (Y i) ε) →
      Le 0 (fun z ↦ Op y₀ (s true) (Y true) z + Op y₀ (s false) (Y false) z - Op y₀ a₂ x z) ε →
      ‖⟪Op y₀ a x, x⟫ₗ - ∑ i, ∑ j,
        ⟪Op y₀ (fun t y ξ ↦ a t y ξ * s i t y ξ * conj (s j t y ξ)) (Y i), Y j⟫ₗ‖ ≤ C * (ε * N) := by
  obtain ⟨C₀, hC₀, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM
    (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, hquad⟩ := exists_lowActual_quadratic_le hK hy₀ hM
  refine ⟨C₁ + (C₀ * C₀ + C₀ * (C₀ + C₀)) + 4 * C₁, by positivity,
    fun {a a₂ s x Y N ε} ha ha₂ hs haa hxb hx hx₁ hY he ↦ ?_⟩
  let z := Op y₀ a₂ x
  let w (i : Bool) := Op y₀ (s i) (Y i)
  let z' : FT → ℂ := fun x ↦ w true x + w false x
  have hz : Le 0 z (C₀ * N) := hop ha₂ hx
  have hw (i : Bool) : Le 0 (w i) (C₀ * N) := hop (hs i) (hY i).2.1
  have hwb (i : Bool) : VanishCloseLowActualBounded (w i) :=
    (hs i).op_bounded hK hy₀ le_rfl (hY i).1
  have hz' : Le 0 z' (C₀ * N + C₀ * N) := (hw true).add (hw false)
  have hz'b : VanishCloseLowActualBounded z' := (hwb true).add (hwb false)
  have hzb : VanishCloseLowActualBounded z := ha₂.op_bounded hK hy₀ le_rfl hxb
  let d : FT → ℂ := fun x ↦ z' x - z x
  have hd : Le 0 d ε := he
  have hdb : VanishCloseLowActualBounded d := by
    have h := hz'b.add (hzb.smul (c := fun _ ↦ (-1 : ℂ)) measurable_const)
    refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp h
    simp only [d]
    ring
  -- the form of `x`
  have e₁ := hquad ha ha₂ ha₂ hxb hx hx₁ hx
  have haa' : (fun t y ξ ↦ a t y ξ * a₂ t y ξ * conj (a₂ t y ξ)) = a :=
    funext fun t ↦ funext fun y ↦ funext fun ξ ↦ haa t y ξ
  rw [haa'] at e₁
  -- the change of the reconstructed field
  have hsplit : z' = fun x ↦ z x + d x := funext fun x ↦ (add_sub_cancel _ _).symm
  have e₂ : ⟪Op y₀ a z', z'⟫ₗ - ⟪Op y₀ a z, z⟫ₗ = ⟪Op y₀ a d, z⟫ₗ + ⟪Op y₀ a z', d⟫ₗ := by
    have h₁ : ⟪Op y₀ a z', z'⟫ₗ = ⟪Op y₀ a z', z⟫ₗ + ⟪Op y₀ a z', d⟫ₗ := by
      conv_lhs => rw [show ⟪Op y₀ a z', z'⟫ₗ = ⟪Op y₀ a z', fun x ↦ z x + d x⟫ₗ from
        congrArg (fun v ↦ ⟪Op y₀ a z', v⟫ₗ) hsplit]
      exact inner_add_right (hop ha hz') hz hd
    have h₂ : Op y₀ a z' = fun x ↦ Op y₀ a z x + Op y₀ a d x := by
      rw [hsplit]
      exact funext fun x ↦ ha.op_add hK hy₀ (by norm_num) hzb hdb x
    have h₃ : ⟪Op y₀ a z', z⟫ₗ = ⟪Op y₀ a z, z⟫ₗ + ⟪Op y₀ a d, z⟫ₗ := by
      rw [h₂]
      exact inner_add_left (hop ha hz) (hop ha hd) hz
    rw [h₁, h₃]
    ring
  have e₂' : ‖⟪Op y₀ a z', z'⟫ₗ - ⟪Op y₀ a z, z⟫ₗ‖ ≤
      C₀ * ε * (C₀ * N) + C₀ * (C₀ * N + C₀ * N) * ε := by
    rw [e₂]
    exact (norm_add_le _ _).trans (add_le_add (inner_le (hop ha hd) hz) (inner_le (hop ha hz') hd))
  -- the forms of the pairs
  have e₃ : ⟪Op y₀ a z', z'⟫ₗ = ∑ i, ∑ j, ⟪Op y₀ a (w i), w j⟫ₗ := by
    have h₂ : Op y₀ a z' = fun x ↦ Op y₀ a (w true) x + Op y₀ a (w false) x :=
      funext fun x ↦ ha.op_add hK hy₀ (by norm_num) (hwb true) (hwb false) x
    have h₁ (i : Bool) : ⟪Op y₀ a (w i), z'⟫ₗ =
        ⟪Op y₀ a (w i), w true⟫ₗ + ⟪Op y₀ a (w i), w false⟫ₗ :=
      inner_add_right (hop ha (hw i)) (hw true) (hw false)
    rw [h₂, inner_add_left (hop ha (hw true)) (hop ha (hw false)) hz', h₁, h₁]
    simp only [Fintype.sum_bool]
  have e₄ (i j : Bool) := hquad ha (hs i) (hs j) (hY i).1 (hY i).2.1 (hY i).2.2 (hY j).2.1
  have e₅ : ‖(∑ i, ∑ j, ⟪Op y₀ a (w i), w j⟫ₗ) - ∑ i, ∑ j,
      ⟪Op y₀ (fun t y ξ ↦ a t y ξ * s i t y ξ * conj (s j t y ξ)) (Y i), Y j⟫ₗ‖ ≤
        4 * (C₁ * (ε * N)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ e₄ i j)).trans (le_of_eq ?_))
    simp only [Fintype.sum_bool]
    ring
  have hall : ⟪Op y₀ a x, x⟫ₗ - ∑ i, ∑ j,
      ⟪Op y₀ (fun t y ξ ↦ a t y ξ * s i t y ξ * conj (s j t y ξ)) (Y i), Y j⟫ₗ =
      -(⟪Op y₀ a z, z⟫ₗ - ⟪Op y₀ a x, x⟫ₗ) - (⟪Op y₀ a z', z'⟫ₗ - ⟪Op y₀ a z, z⟫ₗ) +
        ((∑ i, ∑ j, ⟪Op y₀ a (w i), w j⟫ₗ) - ∑ i, ∑ j,
          ⟪Op y₀ (fun t y ξ ↦ a t y ξ * s i t y ξ * conj (s j t y ξ)) (Y i), Y j⟫ₗ) := by
    rw [e₃]
    ring
  rw [hall]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_neg _).trans_le e₁) e₂')) e₅).trans (le_of_eq ?_))
  ring

end NLW
