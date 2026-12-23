module

public import NLW.Acoustic.VanishCloseLowActualAdjoint
public import NLW.Acoustic.VanishCloseLowActualForcing

import NLW.Acoustic.VanishCloseLowActualCoordinate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forms of the energy identity of one signed field

Step 3 of the proof of Lemma 8.11. The energy identity of `Y_i` is a sum of forms in `(Y_i, Y_i)`
and in the pair with the other field. Here it is compared with the four forms of the limiting
identity, whose symbols are `g` on the diagonal and `n` off the diagonal.

* `lowEvolutionForm`: the symbols of the limiting identity.
* `norm_lowActual_evolution_le`: the comparison.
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

/-- The symbols of the limiting identity of the field `i`: the pair of indices is the index of the
field on the left and of the field on the right of the form. -/
@[expose] def lowEvolutionForm (i : Bool) (g n : Sym) (a b : Bool) : Sym := fun t y ξ ↦
  if a = i then (if b = i then g t y ξ else conj (n t y ξ)) else (if b = i then n t y ξ else 0)

variable {K : Set Space} {y₀ : Space} {M N : ℝ}

theorem lowEvolutionForm_symbol {i : Bool} {g n : Sym} (hg : VanishCloseLowActualSymbol K y₀ 0 M g)
    (hn : VanishCloseLowActualSymbol K y₀ 0 M n) (a b : Bool) :
    VanishCloseLowActualSymbol K y₀ 0 M (lowEvolutionForm i g n a b) := by
  have h₀ : VanishCloseLowActualSymbol K y₀ 0 M fun _ _ _ ↦ 0 :=
    (vanishCloseLowActualSymbol_const K y₀ 0).mono (by rw [norm_zero]; exact hg.nonneg)
  have hc := hn.conj_symbol
  cases a <;> cases b <;> cases i <;> first | exact hg | exact hc | exact hn | exact h₀

section Linear

variable {a b : Sym} {u v : FT → ℂ}

private theorem form_add (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M' : ℝ}
    (ha : VanishCloseLowActualSymbol K y₀ 0 M a) (hb : VanishCloseLowActualSymbol K y₀ 0 M' b)
    (hub : VanishCloseLowActualBounded u) (hu : Le 0 u N) (hv : Le 0 v N) :
    ⟪Op y₀ (fun t y ξ ↦ a t y ξ + b t y ξ) u, v⟫ₗ = ⟪Op y₀ a u, v⟫ₗ + ⟪Op y₀ b u, v⟫ₗ := by
  obtain ⟨_, _, h₁⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) ha.nonneg
    (by norm_num) (by norm_num)
  obtain ⟨_, _, h₂⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hb.nonneg
    (by norm_num) (by norm_num)
  rw [← vanishCloseLowActualInner_add_left (r := 0) (h₁ ha hu) (h₂ hb hu) (by rwa [neg_zero])]
  exact congrArg (fun w ↦ ⟪w, v⟫ₗ) (funext fun x ↦
    vanishCloseLowActualOp_amp_add ha hb hK hy₀ (by norm_num) (by norm_num) hub x)

private theorem form_neg (a : Sym) (u v : FT → ℂ) :
    ⟪Op y₀ (fun t y ξ ↦ -1 * a t y ξ) u, v⟫ₗ = -⟪Op y₀ a u, v⟫ₗ := by
  have h : Op y₀ (fun t y ξ ↦ -1 * a t y ξ) u = fun x ↦ -1 * Op y₀ a u x := funext fun x ↦
    vanishCloseLowActualOp_amp_smul y₀ (fun _ ↦ -1) a u x
  rw [h]
  unfold vanishCloseLowActualInner
  rw [← integral_neg]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

private theorem form_conj (hK : IsCompact K) (hy₀ : y₀ ∉ K) (ha : VanishCloseLowActualSymbol K y₀ 0 M a)
    (hu : Le 0 u N) (hv : Le 0 v N) :
    ⟪Op y₀ (fun t y ξ ↦ conj (a t y ξ)) v, u⟫ₗ = conj ⟪Op y₀ a u, v⟫ₗ := by
  rw [ha.inner_op hK hy₀ hu hv, conj_vanishCloseLowActualInner]

private theorem form_zero (u v : FT → ℂ) : ⟪Op y₀ (fun _ _ _ ↦ 0) u, v⟫ₗ = 0 := by
  have h : Op y₀ (fun _ _ _ ↦ 0) u = fun _ ↦ 0 := funext fun x ↦
    (vanishCloseLowActualSymbolOp_multiplier y₀ (fun _ _ ↦ 0) u x).trans (zero_mul _)
  rw [h]
  unfold vanishCloseLowActualInner
  simp only [zero_mul, integral_zero]

end Linear

/-- Step 3 of the proof of Lemma 8.11. The sum of the forms of the limiting identity is bounded by
the energy identity, the form of the difference of the diagonal symbols, and twice the form of the
difference of the symbols off the diagonal. -/
theorem norm_lowActual_evolution_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {a p g n : Sym} {m : Bool → Sym}
    (ha : VanishCloseLowActualSymbol K y₀ 0 M a) (hp : VanishCloseLowActualSymbol K y₀ 0 M p)
    (hm : ∀ j, VanishCloseLowActualSymbol K y₀ 0 M (m j)) (hg : VanishCloseLowActualSymbol K y₀ 0 M g)
    (hn : VanishCloseLowActualSymbol K y₀ 0 M n) {Y : Bool → FT → ℂ}
    (hYb : ∀ j, VanishCloseLowActualBounded (Y j)) (hY : ∀ j, Le 0 (Y j) N) (i : Bool) :
    let S := ∑ j, ⟪Op y₀ (m j) (Y j), Y i⟫ₗ
    ‖∑ j, ∑ l, ⟪Op y₀ (lowEvolutionForm i g n j l) (Y j), Y l⟫ₗ‖ ≤
      ‖⟪Op y₀ a (Y i), Y i⟫ₗ + ⟪Op y₀ p (Y i), Y i⟫ₗ + S + conj S‖ +
        ‖⟪Op y₀ (fun t y ξ ↦ (a t y ξ + p t y ξ + (m i t y ξ + conj (m i t y ξ))) + -1 * g t y ξ)
          (Y i), Y i⟫ₗ‖ +
        2 * ‖⟪Op y₀ (fun t y ξ ↦ m (!i) t y ξ + -1 * n t y ξ) (Y !i), Y i⟫ₗ‖ := by
  intro S
  let F (s : Sym) (j l : Bool) : ℂ := ⟪Op y₀ s (Y j), Y l⟫ₗ
  have hneg {s : Sym} (hs : VanishCloseLowActualSymbol K y₀ 0 M s) :
      VanishCloseLowActualSymbol K y₀ 0 (1 * M) fun t y ξ ↦ -1 * s t y ξ :=
    hs.const_mul (c := fun _ ↦ -1) measurable_const fun _ ↦ by simp
  let w := F (fun t y ξ ↦ m (!i) t y ξ + -1 * n t y ξ) (!i) i
  let D := F (fun t y ξ ↦ (a t y ξ + p t y ξ + (m i t y ξ + conj (m i t y ξ))) + -1 * g t y ξ) i i
  have hw : w = F (m !i) (!i) i - F n (!i) i := by
    have h₁ := form_add hK hy₀ (hm !i) (hneg hn) (hYb !i) (hY !i) (hY i)
    have h₂ : ⟪Op y₀ (fun t y ξ ↦ -1 * n t y ξ) (Y !i), Y i⟫ₗ = -F n (!i) i := form_neg n _ _
    rw [h₂] at h₁
    exact h₁
  have hc : F (fun t y ξ ↦ conj (m i t y ξ)) i i = conj (F (m i) i i) :=
    form_conj hK hy₀ (hm i) (hY i) (hY i)
  have hD : D = F a i i + F p i i + (F (m i) i i + conj (F (m i) i i)) - F g i i := by
    have h₁ := form_add hK hy₀ ((ha.add hp).add ((hm i).add (hm i).conj_symbol)) (hneg hg) (hYb i)
      (hY i) (hY i)
    have h₂ := form_add hK hy₀ (ha.add hp) ((hm i).add (hm i).conj_symbol) (hYb i) (hY i) (hY i)
    have h₃ := form_add hK hy₀ ha hp (hYb i) (hY i) (hY i)
    have h₄ := form_add hK hy₀ (hm i) (hm i).conj_symbol (hYb i) (hY i) (hY i)
    have h₅ : ⟪Op y₀ (fun t y ξ ↦ -1 * g t y ξ) (Y i), Y i⟫ₗ = -F g i i := form_neg g _ _
    have h₆ : ⟪Op y₀ (fun t y ξ ↦ conj (m i t y ξ)) (Y i), Y i⟫ₗ = conj (F (m i) i i) := hc
    rw [h₂, h₃, h₄, h₅, h₆] at h₁
    exact h₁
  have hS : S = F (m i) i i + F (m !i) (!i) i := by
    cases i
    · exact (Fintype.sum_bool _).trans (add_comm _ _)
    · exact Fintype.sum_bool _
  have hn' : F (fun t y ξ ↦ conj (n t y ξ)) i (!i) = conj (F n (!i) i) :=
    form_conj hK hy₀ hn (hY !i) (hY i)
  have hT : ∑ j, ∑ l, F (lowEvolutionForm i g n j l) j l = F g i i + F n (!i) i + conj (F n (!i) i) := by
    have h₀ (j l : Bool) : F (fun _ _ _ ↦ 0) j l = 0 := form_zero _ _
    rw [← hn']
    simp only [Fintype.sum_bool]
    cases i
    · change F (fun _ _ _ ↦ 0) true true + F n true false + (F (fun t y ξ ↦ conj (n t y ξ)) false true +
        F g false false) = F g false false + F n true false + F (fun t y ξ ↦ conj (n t y ξ)) false true
      rw [h₀]
      ring
    · change F g true true + F (fun t y ξ ↦ conj (n t y ξ)) true false + (F n false true +
        F (fun _ _ _ ↦ 0) false false) = F g true true + F n false true +
          F (fun t y ξ ↦ conj (n t y ξ)) true false
      rw [h₀]
      ring
  have hid : F g i i + F n (!i) i + conj (F n (!i) i) =
      (F a i i + F p i i + S + conj S) - D - (w + conj w) := by
    rw [hD, hw, hS, map_add, map_sub]
    ring
  change ‖∑ j, ∑ l, F (lowEvolutionForm i g n j l) j l‖ ≤ ‖F a i i + F p i i + S + conj S‖ + ‖D‖ + 2 * ‖w‖
  rw [hT, hid]
  refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
  refine (norm_add_le _ _).trans_eq ?_
  rw [Complex.norm_conj, two_mul]

end NLW
