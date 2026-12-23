module

public import NLW.Acoustic.VanishCloseLowActualQuadratic

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sesquilinear form of two reconstructed fields

Step 4 of the proof of Lemma 8.11. When a field `x'` is the sum of the fields `Op(s'_i) Y_i` and
`Op(a₂) x` is the sum of the fields `Op(s_i) Y_i`, the form of `x'` and `x` with a symbol supported
where `a₂ = 1` is the sum of the forms of the fields `Y_i`, `Y_j` with the symbols `a s'_i s̄_j`, up
to a small error.

* `exists_lowActual_pair_le`: the identity up to a small error.
* `exists_lowActual_pair_im_le`: the imaginary part when `s'_i s̄_j - s_i s̄'_j` is `2 i` times the
  diagonal matrix of the signs.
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

private theorem inner_sub_right {u v v' : FT → ℂ} {a b c : ℝ} (hu : Le 0 u a) (hv : Le 0 v b)
    (hv' : Le 0 v' c) : ⟪u, fun x ↦ v x - v' x⟫ₗ = ⟪u, v⟫ₗ - ⟪u, v'⟫ₗ :=
  vanishCloseLowActualInner_sub_right hu (by rwa [neg_zero]) (by rwa [neg_zero])

/-- Step 4 of the proof of Lemma 8.11. For symbols of order zero with common bounds and fields which
are bounded in `L²` and small in the weight of order minus one: if `Op(s'₊) Y₊ + Op(s'₋) Y₋ - x'`
and `Op(s₊) Y₊ + Op(s₋) Y₋ - Op(a₂) x` are small in `L²` and `a ā₂ = a`, then the form of `a` in
`x'`, `x` is the sum of the forms of `a s'_i s̄_j` in `Y_i`, `Y_j`, up to a small error. -/
theorem exists_lowActual_pair_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a a₂ : Sym} {s s' : Bool → Sym} {x x' : FT → ℂ} {Y : Bool → FT → ℂ}
      {N ε : ℝ}, VanishCloseLowActualSymbol K y₀ 0 M a → VanishCloseLowActualSymbol K y₀ 0 M a₂ →
      (∀ i, VanishCloseLowActualSymbol K y₀ 0 M (s i)) →
      (∀ i, VanishCloseLowActualSymbol K y₀ 0 M (s' i)) →
      (∀ t y ξ, a t y ξ * conj (a₂ t y ξ) = a t y ξ) →
      VanishCloseLowActualBounded x → Le 0 x N → Le (-1) x ε →
      VanishCloseLowActualBounded x' → Le 0 x' N →
      (∀ i, VanishCloseLowActualBounded (Y i) ∧ Le 0 (Y i) N ∧ Le (-1) (Y i) ε) →
      Le 0 (fun z ↦ Op y₀ (s true) (Y true) z + Op y₀ (s false) (Y false) z - Op y₀ a₂ x z) ε →
      Le 0 (fun z ↦ Op y₀ (s' true) (Y true) z + Op y₀ (s' false) (Y false) z - x' z) ε →
      ‖⟪Op y₀ a x', x⟫ₗ - ∑ i, ∑ j,
        ⟪Op y₀ (fun t y ξ ↦ a t y ξ * s' i t y ξ * conj (s j t y ξ)) (Y i), Y j⟫ₗ‖ ≤
          C * (ε * N) := by
  obtain ⟨C₀, hC₀, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM
    (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, hquad⟩ := exists_lowActual_quadratic_le hK hy₀ hM
  obtain ⟨C₂, hC₂, hcomp⟩ := exists_lowActual_symbol_comp_bounded_le hK hy₀ (j := 0) (k := 0)
    (r := 0) (r' := -1) hM (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C₂ + (C₀ * C₀ + C₀ * (C₀ + C₀)) + 4 * C₁, by positivity,
    fun {a a₂ s s' x x' Y N ε} ha ha₂ hs hs' haa hxb hx hx₁ hx'b hx' hY he he' ↦ ?_⟩
  let z := Op y₀ a₂ x
  let w (i : Bool) := Op y₀ (s i) (Y i)
  let w' (i : Bool) := Op y₀ (s' i) (Y i)
  let z₁ : FT → ℂ := fun x ↦ w true x + w false x
  let z' : FT → ℂ := fun x ↦ w' true x + w' false x
  have hz : Le 0 z (C₀ * N) := hop ha₂ hx
  have hw (i : Bool) : Le 0 (w i) (C₀ * N) := hop (hs i) (hY i).2.1
  have hw' (i : Bool) : Le 0 (w' i) (C₀ * N) := hop (hs' i) (hY i).2.1
  have hw'b (i : Bool) : VanishCloseLowActualBounded (w' i) :=
    (hs' i).op_bounded hK hy₀ le_rfl (hY i).1
  have hz₁ : Le 0 z₁ (C₀ * N + C₀ * N) := (hw true).add (hw false)
  have hz' : Le 0 z' (C₀ * N + C₀ * N) := (hw' true).add (hw' false)
  have hz'b : VanishCloseLowActualBounded z' := (hw'b true).add (hw'b false)
  let d : FT → ℂ := fun x ↦ z₁ x - z x
  let d' : FT → ℂ := fun x ↦ z' x - x' x
  have hd : Le 0 d ε := he
  have hd' : Le 0 d' ε := he'
  have hd'b : VanishCloseLowActualBounded d' := by
    have h := hz'b.add (hx'b.smul (c := fun _ ↦ (-1 : ℂ)) measurable_const)
    refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp h
    simp only [d']
    ring
  -- the second factor is cut off
  have e₁ : ‖⟪Op y₀ a x', z⟫ₗ - ⟪Op y₀ a x', x⟫ₗ‖ ≤ N * (C₂ * ε) := by
    have hac := ha.conj_symbol
    have h₁ := hcomp hac ha₂ hxb hx₁
    have h₂ : (fun t y ξ ↦ conj (a t y ξ) * a₂ t y ξ : Sym) = fun t y ξ ↦ conj (a t y ξ) :=
      funext fun t ↦ funext fun y ↦ funext fun ξ ↦ by
        have h := congrArg conj (haa t y ξ)
        rwa [map_mul, Complex.conj_conj] at h
    rw [h₂] at h₁
    rw [ha.inner_op hK hy₀ hx' hz, ha.inner_op hK hy₀ hx' hx,
      ← inner_sub_right hx' (hop hac hz) (hop hac hx)]
    exact inner_le hx' h₁
  -- the two reconstructed fields
  have e₂ : ⟪Op y₀ a z', z₁⟫ₗ - ⟪Op y₀ a x', z⟫ₗ = ⟪Op y₀ a d', z⟫ₗ + ⟪Op y₀ a z', d⟫ₗ := by
    have hsplit : z₁ = fun x ↦ z x + d x := funext fun x ↦ (add_sub_cancel _ _).symm
    have hsplit' : z' = fun x ↦ x' x + d' x := funext fun x ↦ (add_sub_cancel _ _).symm
    have h₁ : ⟪Op y₀ a z', z₁⟫ₗ = ⟪Op y₀ a z', z⟫ₗ + ⟪Op y₀ a z', d⟫ₗ :=
      (congrArg (fun v ↦ ⟪Op y₀ a z', v⟫ₗ) hsplit).trans (inner_add_right (hop ha hz') hz hd)
    have h₂ : Op y₀ a z' = fun x ↦ Op y₀ a x' x + Op y₀ a d' x := by
      rw [hsplit']
      exact funext fun x ↦ ha.op_add hK hy₀ (by norm_num) hx'b hd'b x
    have h₃ : ⟪Op y₀ a z', z⟫ₗ = ⟪Op y₀ a x', z⟫ₗ + ⟪Op y₀ a d', z⟫ₗ := by
      rw [h₂]
      exact inner_add_left (hop ha hx') (hop ha hd') hz
    rw [h₁, h₃]
    ring
  have e₂' : ‖⟪Op y₀ a z', z₁⟫ₗ - ⟪Op y₀ a x', z⟫ₗ‖ ≤
      C₀ * ε * (C₀ * N) + C₀ * (C₀ * N + C₀ * N) * ε := by
    rw [e₂]
    exact (norm_add_le _ _).trans (add_le_add (inner_le (hop ha hd') hz) (inner_le (hop ha hz') hd))
  -- the forms of the pairs
  have e₃ : ⟪Op y₀ a z', z₁⟫ₗ = ∑ i, ∑ j, ⟪Op y₀ a (w' i), w j⟫ₗ := by
    have h₂ : Op y₀ a z' = fun x ↦ Op y₀ a (w' true) x + Op y₀ a (w' false) x :=
      funext fun x ↦ ha.op_add hK hy₀ (by norm_num) (hw'b true) (hw'b false) x
    have h₁ (i : Bool) : ⟪Op y₀ a (w' i), z₁⟫ₗ =
        ⟪Op y₀ a (w' i), w true⟫ₗ + ⟪Op y₀ a (w' i), w false⟫ₗ :=
      inner_add_right (hop ha (hw' i)) (hw true) (hw false)
    rw [h₂, inner_add_left (hop ha (hw' true)) (hop ha (hw' false)) hz₁, h₁, h₁]
    simp only [Fintype.sum_bool]
  have e₄ (i j : Bool) := hquad ha (hs' i) (hs j) (hY i).1 (hY i).2.1 (hY i).2.2 (hY j).2.1
  have e₅ : ‖(∑ i, ∑ j, ⟪Op y₀ a (w' i), w j⟫ₗ) - ∑ i, ∑ j,
      ⟪Op y₀ (fun t y ξ ↦ a t y ξ * s' i t y ξ * conj (s j t y ξ)) (Y i), Y j⟫ₗ‖ ≤
        4 * (C₁ * (ε * N)) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ e₄ i j)).trans (le_of_eq ?_))
    simp only [Fintype.sum_bool]
    ring
  have hall : ⟪Op y₀ a x', x⟫ₗ - ∑ i, ∑ j,
      ⟪Op y₀ (fun t y ξ ↦ a t y ξ * s' i t y ξ * conj (s j t y ξ)) (Y i), Y j⟫ₗ =
      -(⟪Op y₀ a x', z⟫ₗ - ⟪Op y₀ a x', x⟫ₗ) - (⟪Op y₀ a z', z₁⟫ₗ - ⟪Op y₀ a x', z⟫ₗ) +
        ((∑ i, ∑ j, ⟪Op y₀ a (w' i), w j⟫ₗ) - ∑ i, ∑ j,
          ⟪Op y₀ (fun t y ξ ↦ a t y ξ * s' i t y ξ * conj (s j t y ξ)) (Y i), Y j⟫ₗ) := by
    rw [e₃]
    ring
  rw [hall]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_neg _).trans_le e₁) e₂')) e₅).trans (le_of_eq ?_))
  ring

/-- Step 4 of the proof of Lemma 8.11: the current. If in addition `a` is real and the antisymmetric
part of `s'_i s̄_j` is `2 i` times the sign on the diagonal where `a` does not vanish, then the
imaginary part of the form of `x'` and `x` is the difference of the forms of `Y₊` and `Y₋`.
-/
theorem exists_lowActual_pair_im_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a a₂ : Sym} {s s' : Bool → Sym} {x x' : FT → ℂ} {Y : Bool → FT → ℂ}
      {N ε : ℝ}, VanishCloseLowActualSymbol K y₀ 0 M a → VanishCloseLowActualSymbol K y₀ 0 M a₂ →
      (∀ i, VanishCloseLowActualSymbol K y₀ 0 M (s i)) →
      (∀ i, VanishCloseLowActualSymbol K y₀ 0 M (s' i)) →
      (∀ t y ξ, a t y ξ * conj (a₂ t y ξ) = a t y ξ) → (∀ t y ξ, conj (a t y ξ) = a t y ξ) →
      (∀ t y ξ, a t y ξ ≠ 0 → ∀ i j, s' i t y ξ * conj (s j t y ξ) - s i t y ξ * conj (s' j t y ξ) =
        if i = j then 2 * Complex.I * lowSheetSign i else 0) →
      VanishCloseLowActualBounded x → Le 0 x N → Le (-1) x ε →
      VanishCloseLowActualBounded x' → Le 0 x' N →
      (∀ i, VanishCloseLowActualBounded (Y i) ∧ Le 0 (Y i) N ∧ Le (-1) (Y i) ε) →
      Le 0 (fun z ↦ Op y₀ (s true) (Y true) z + Op y₀ (s false) (Y false) z - Op y₀ a₂ x z) ε →
      Le 0 (fun z ↦ Op y₀ (s' true) (Y true) z + Op y₀ (s' false) (Y false) z - x' z) ε →
      |(⟪Op y₀ a x', x⟫ₗ).im - ((⟪Op y₀ a (Y true), Y true⟫ₗ).re -
        (⟪Op y₀ a (Y false), Y false⟫ₗ).re)| ≤ C * (ε * N) := by
  obtain ⟨C, hC, hpair⟩ := exists_lowActual_pair_le hK hy₀ hM
  refine ⟨C, hC, fun {a a₂ s s' x x' Y N ε} ha ha₂ hs hs' haa har hcur hxb hx hx₁ hx'b hx' hY he
    he' ↦ ?_⟩
  have h := hpair ha ha₂ hs hs' haa hxb hx hx₁ hx'b hx' hY he he'
  let q (i j : Bool) : Sym := fun t y ξ ↦ a t y ξ * s' i t y ξ * conj (s j t y ξ)
  let S := ∑ i, ∑ j, ⟪Op y₀ (q i j) (Y i), Y j⟫ₗ
  have hq (i j : Bool) : VanishCloseLowActualSymbol K y₀ 0 (2 ^ 14 * (2 ^ 14 * (M * M) * M)) (q i j) := by
    have h := (ha.mul (hs' i)).mul (hs j).conj_symbol
    simpa only [add_zero] using h
  have hconj (i j : Bool) : conj (⟪Op y₀ (q i j) (Y i), Y j⟫ₗ) =
      ⟪Op y₀ (fun t y ξ ↦ conj (q i j t y ξ)) (Y j), Y i⟫ₗ := by
    rw [conj_vanishCloseLowActualInner, (hq i j).conj_symbol.inner_op hK hy₀ (hY j).2.1 (hY i).2.1]
    simp only [Complex.conj_conj]
  obtain ⟨C₀, -, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0)
    (hq true true).nonneg (by norm_num) (by norm_num)
  -- the antisymmetric part of one pair
  have hanti (i j : Bool) : ⟪Op y₀ (q i j) (Y i), Y j⟫ₗ - conj (⟪Op y₀ (q j i) (Y j), Y i⟫ₗ) =
      (if i = j then 2 * Complex.I * lowSheetSign i else 0) * ⟪Op y₀ a (Y i), Y j⟫ₗ := by
    have h₀ : Le (-0) (Y j) N := by rw [neg_zero]; exact (hY j).2.1
    rw [hconj, ← vanishCloseLowActualInner_sub_left (hop (hq i j) (hY i).2.1)
      (hop (hq j i).conj_symbol (hY i).2.1) h₀]
    let c : ℂ := if i = j then 2 * Complex.I * lowSheetSign i else 0
    have h₁ : (fun x ↦ Op y₀ (q i j) (Y i) x - Op y₀ (fun t y ξ ↦ conj (q j i t y ξ)) (Y i) x) =
        fun x ↦ c * Op y₀ a (Y i) x := by
      funext x
      have h₂ : Op y₀ (fun t y ξ ↦ q i j t y ξ + -1 * conj (q j i t y ξ)) (Y i) x =
          Op y₀ (q i j) (Y i) x + Op y₀ (fun t y ξ ↦ -1 * conj (q j i t y ξ)) (Y i) x :=
        vanishCloseLowActualOp_amp_add (hq i j) ((hq j i).conj_symbol.const_mul (c := fun _ ↦ -1)
          measurable_const (D := 1) fun _ ↦ by simp) hK hy₀ (by norm_num) (by norm_num) (hY i).1 x
      have h₃ : Op y₀ (fun t y ξ ↦ -1 * conj (q j i t y ξ)) (Y i) x =
          -1 * Op y₀ (fun t y ξ ↦ conj (q j i t y ξ)) (Y i) x :=
        vanishCloseLowActualOp_amp_smul y₀ (fun _ ↦ -1) (fun t y ξ ↦ conj (q j i t y ξ)) (Y i) x
      have h₄ : Op y₀ (fun t y ξ ↦ c * a t y ξ) (Y i) x = c * Op y₀ a (Y i) x :=
        vanishCloseLowActualOp_amp_smul y₀ (fun _ ↦ c) a (Y i) x
      rw [h₃] at h₂
      refine Eq.trans ?_ ((h₂.symm.trans (congrArg (fun s : Sym ↦ Op y₀ s (Y i) x) (funext fun t ↦
        funext fun y ↦ funext fun ξ ↦ ?_))).trans h₄)
      · ring
      · by_cases hz : a t y ξ = 0
        · simp only [q, hz, zero_mul, map_zero, mul_zero, add_zero]
        · have h₅ := hcur t y ξ hz i j
          simp only [q, map_mul, Complex.conj_conj, har]
          linear_combination (a t y ξ) * h₅
    rw [h₁]
    simp only [vanishCloseLowActualInner, mul_assoc, c]
    exact integral_const_mul _ _
  have hsum : S - conj S = 2 * Complex.I * (⟪Op y₀ a (Y true), Y true⟫ₗ - ⟪Op y₀ a (Y false), Y false⟫ₗ) := by
    have h₁ := hanti true true
    have h₂ := hanti true false
    have h₃ := hanti false true
    have h₄ := hanti false false
    simp only [reduceCtorEq, ite_true, ite_false, zero_mul, lowSheetSign, Bool.false_eq_true] at h₁ h₂ h₃ h₄
    simp only [S, Fintype.sum_bool, map_add]
    push_cast at h₁ h₄
    linear_combination h₁ + h₂ + h₃ + h₄
  have him : S.im = (⟪Op y₀ a (Y true), Y true⟫ₗ).re - (⟪Op y₀ a (Y false), Y false⟫ₗ).re := by
    have h₁ := congrArg Complex.im hsum
    simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re] at h₁
    linarith only [h₁]
  rw [← him, ← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans h

end NLW
