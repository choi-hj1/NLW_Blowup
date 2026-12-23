module

public import NLW.Scalar.Decay
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.InsertIdx
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed-time prefactor in the nonlinear product estimate

The coefficient and field terms in the weighted spatial product estimate share the time-dependent
majorant from Section 9.4 after rescaling the field masses.
-/

public section

namespace NLW

open scoped BigOperators

/-- The product over the positions of a list other than `i` equals the mapped
product of the list with its entry at `i` removed. -/
theorem prod_erase_fin_eq_list_prod_eraseIdx {α M : Type*} [CommMonoid M]
    (xs : List α) (m : α → M) (i : Fin xs.length) :
    (∏ j ∈ Finset.univ.erase i, m xs[j.val]) = ((xs.eraseIdx i.val).map m).prod := by
  let r := List.finRange xs.length
  let φ : Fin xs.length → M := fun j => m xs[j.val]
  have hmap : r.map φ = xs.map m := by
    rw [← List.ofFn_eq_map, List.ofFn_getElem_eq_map]
  have hget : r[i.val]'(by simp [r]) = i := by simp [r]
  have herase : (r.erase i).toFinset = Finset.univ.erase i := by
    ext j
    simp [r, (List.nodup_finRange xs.length).mem_erase_iff, and_comm]
  have hnodup : (r.erase i).Nodup := (List.nodup_finRange xs.length).erase _
  have hperm : (r.erase i).Perm (r.eraseIdx i.val) := by
    simpa only [hget] using List.erase_getElem (l := r) (i := i.val)
      (by simp [r])
  change (Finset.univ.erase i).prod φ = _
  rw [← herase, List.prod_toFinset φ hnodup, (hperm.map φ).prod_eq,
    ← List.eraseIdx_map, hmap, List.eraseIdx_map]

/-- The fixed-time coefficient and field contributions from the threshold product estimate,
multiplied by `L^(1/4) H^(-2)`, are bounded by the Section 9.4 prefactor times the product and the
single-weighted-field sum. Here `m` consists of the unweighted field masses, `g` of the weighted
field norms, and `c₁` and `c₂` are the unweighted and weighted coefficient norms. -/
theorem threshold_weighted_product_prefactor_le {h δ a C c₁ c₂ : ℝ} {p l : ℕ}
    (hh : 0 < h) (hH₁ : h * Real.exp (-δ * a) ≤ 1) (hC : 0 ≤ C)
    (hc₁ : c₁ ≤ C) (hc₂ : c₂ ≤ C * Real.exp (100 * δ * a))
    (m g : Fin l → ℝ) (hm : ∀ i, 0 ≤ m i) (hg : ∀ i, 0 ≤ g i) :
    let H := h * Real.exp (-δ * a)
    let L := Real.log (1 / H)
    let f : Fin l → ℝ := fun i => Real.exp (100 * δ * a) * H ^ (20 : ℕ) * m i
    L ^ (1 / 4 : ℝ) * H ^ (-2 : ℝ) *
        (((p : ℝ) + 1) ^ 4 * H ^ (-(1 / 32) : ℝ) *
          (c₂ * (∏ i, m i) + c₁ * ∑ i, g i * ∏ j ∈ Finset.univ.erase i, m j)) ≤
      (((p : ℝ) + 1) ^ 4 * nonproductWeight h δ l a) * C *
        ((∏ i, f i) + ∑ i, g i * ∏ j ∈ Finset.univ.erase i, f j) := by
  intro H L f
  let x := 100 * δ * a
  let E := Real.exp x
  let q := Real.exp (-x) * H ^ (-(20 : ℝ))
  let S := L ^ (1 / 4 : ℝ) * H ^ (-2 : ℝ) * (((p : ℝ) + 1) ^ 4 * H ^ (-(1 / 32) : ℝ))
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hE : 0 < E := Real.exp_pos _
  have hq : 0 < q := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hH _)
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hH).2 (by
    rw [one_mul]
    exact hH₁))
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hf (i : Fin l) : 0 ≤ f i :=
    mul_nonneg (mul_nonneg hE.le (pow_nonneg hH.le _)) (hm i)
  have hEq : E * q = H ^ (-(20 : ℝ)) := by
    dsimp only [E, q]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hone : 1 ≤ E * q := by
    rw [hEq, ← Real.rpow_zero H]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hscale (i : Fin l) : q * f i = m i := by
    change q * (E * H ^ (20 : ℕ) * m i) = m i
    rw [← mul_assoc, ← mul_assoc, mul_comm q E, hEq, ← Real.rpow_natCast,
      ← Real.rpow_add hH]
    norm_num
  have hprod (s : Finset (Fin l)) :
      (∏ i ∈ s, m i) = q ^ s.card * ∏ i ∈ s, f i := by
    simp_rw [← hscale, Finset.prod_mul_distrib, Finset.prod_const]
  have hfull : (∏ i, m i) = q ^ l * ∏ i, f i := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hprod Finset.univ
  have hfield (i : Fin l) :
      (∏ j ∈ Finset.univ.erase i, m j) ≤
        (E * q ^ l) * ∏ j ∈ Finset.univ.erase i, f j := by
    have hsplit : q * q ^ (Finset.univ.erase i).card = q ^ l := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.mul_prod_erase Finset.univ (fun _ : Fin l => q) (Finset.mem_univ i)
    have hpow : q ^ (Finset.univ.erase i).card ≤ E * q ^ l := calc
      _ ≤ (E * q) * q ^ (Finset.univ.erase i).card :=
        le_mul_of_one_le_left (pow_nonneg hq.le _) hone
      _ = _ := by rw [mul_assoc, hsplit]
    rw [hprod]
    exact mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun j _ => hf j)
  have hsum :
      (∑ i, g i * ∏ j ∈ Finset.univ.erase i, m j) ≤
        (E * q ^ l) * ∑ i, g i * ∏ j ∈ Finset.univ.erase i, f j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ g i * ((E * q ^ l) * ∏ j ∈ Finset.univ.erase i, f j) :=
        mul_le_mul_of_nonneg_left (hfield i) (hg i)
      _ = _ := by ac_rfl
  have hcoeff : E * q ^ l =
      H ^ (-20 * (l : ℝ)) * Real.exp (-((l : ℝ) - 1) * x) := by
    dsimp only [E, q]
    rw [mul_pow, ← Real.exp_natCast_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul hH.le, ← mul_assoc, ← Real.exp_add, mul_comm]
    congr 2
    ring
  have hweight : S * (E * q ^ l) = ((p : ℝ) + 1) ^ 4 * nonproductWeight h δ l a := by
    rw [hcoeff]
    unfold nonproductWeight
    change S * (H ^ (-20 * (l : ℝ)) * Real.exp (-((l : ℝ) - 1) * x)) =
      ((p : ℝ) + 1) ^ 4 *
        (L ^ (1 / 4 : ℝ) * H ^ (-2 - 1 / 32 - 20 * (l : ℝ)) *
          Real.exp (-((l : ℝ) - 1) * (100 * δ) * a))
    rw [show -((l : ℝ) - 1) * (100 * δ) * a = -((l : ℝ) - 1) * x by dsimp [x]; ring,
      show (-2 - 1 / 32 - 20 * (l : ℝ) : ℝ) = -2 + -(1 / 32) + -20 * (l : ℝ) by ring,
      Real.rpow_add hH, Real.rpow_add hH]
    dsimp only [S]
    ac_rfl
  let T := ∑ i, g i * ∏ j ∈ Finset.univ.erase i, f j
  have hmassBound : c₂ * (∏ i, m i) ≤ C * (E * q ^ l) * ∏ i, f i := calc
    _ ≤ (C * E) * ∏ i, m i :=
      mul_le_mul_of_nonneg_right hc₂ (Finset.prod_nonneg fun i _ => hm i)
    _ = _ := by rw [hfull]; ac_rfl
  have hfieldBound : c₁ * (∑ i, g i * ∏ j ∈ Finset.univ.erase i, m j) ≤
      C * (E * q ^ l) * T := calc
    _ ≤ C * (∑ i, g i * ∏ j ∈ Finset.univ.erase i, m j) :=
      mul_le_mul_of_nonneg_right hc₁ (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hg i) (Finset.prod_nonneg fun j _ => hm j))
    _ ≤ C * ((E * q ^ l) * T) := mul_le_mul_of_nonneg_left hsum hC
    _ = _ := (mul_assoc _ _ _).symm
  calc
    _ = S * (c₂ * (∏ i, m i) + c₁ * ∑ i, g i * ∏ j ∈ Finset.univ.erase i, m j) := by
      dsimp only [S]
      ring
    _ ≤ S * (C * (E * q ^ l) * (∏ i, f i) + C * (E * q ^ l) * T) :=
      mul_le_mul_of_nonneg_left (add_le_add hmassBound hfieldBound) hS
    _ = (S * (E * q ^ l)) * C * ((∏ i, f i) + T) := by ring
    _ = _ := by rw [hweight]

/-- The prefactor bound in the list form of
`threshold_weighted_spatial_product_with_coefficient`. It takes the list of
field profiles, their unweighted mass function, and their position-indexed
weighted norms, and returns the product and sum over field positions. -/
theorem threshold_weighted_product_list_prefactor_le {α : Type*}
    {h δ a C c₁ c₂ : ℝ} {p : ℕ}
    (hh : 0 < h) (hH₁ : h * Real.exp (-δ * a) ≤ 1) (hC : 0 ≤ C)
    (hc₁ : c₁ ≤ C) (hc₂ : c₂ ≤ C * Real.exp (100 * δ * a))
    (xs : List α) (m : α → ℝ) (g : Fin xs.length → ℝ)
    (hm : ∀ x ∈ xs, 0 ≤ m x) (hg : ∀ i, 0 ≤ g i) :
    let H := h * Real.exp (-δ * a)
    let L := Real.log (1 / H)
    let f : Fin xs.length → ℝ := fun i => Real.exp (100 * δ * a) * H ^ (20 : ℕ) * m xs[i.val]
    L ^ (1 / 4 : ℝ) * H ^ (-2 : ℝ) *
        (((p : ℝ) + 1) ^ 4 * H ^ (-(1 / 32) : ℝ) *
          (c₂ * (xs.map m).prod +
            c₁ * ∑ i, g i * ((xs.eraseIdx i.val).map m).prod)) ≤
      (((p : ℝ) + 1) ^ 4 * nonproductWeight h δ xs.length a) * C *
        ((∏ i, f i) + ∑ i, g i * ∏ j ∈ Finset.univ.erase i, f j) := by
  simpa only [Fin.prod_univ_fun_getElem, prod_erase_fin_eq_list_prod_eraseIdx] using
    (threshold_weighted_product_prefactor_le (p := p) hh hH₁ hC hc₁ hc₂
      (fun i : Fin xs.length => m xs[i.val]) g
      (fun i => hm _ (List.getElem_mem i.isLt)) hg)

end NLW
