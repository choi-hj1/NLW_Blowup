module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Weighted jets under composition with characteristic labels -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {S : Set E} {T : Set F} {g : E → F} {f : F → G}

/-- The ordered-partition form of Faà di Bruno gives an operator norm bound at a point.
Every inner derivative in the bound has positive order. At order zero the product of
inner jet norms is empty. -/
theorem norm_iteratedFDerivWithin_comp_le_sum_orderedFinpartition
    {n : ℕ} {x : E} (hf : ContDiffWithinAt 𝕜 n f T (g x))
    (hg : ContDiffWithinAt 𝕜 n g S x) (hT : UniqueDiffOn 𝕜 T) (hS : UniqueDiffOn 𝕜 S)
    (hx : x ∈ S) (hmap : MapsTo g S T) :
    ‖iteratedFDerivWithin 𝕜 n (f ∘ g) S x‖ ≤
      ∑ c : OrderedFinpartition n, ‖iteratedFDerivWithin 𝕜 c.length f T (g x)‖ *
        ∏ i : Fin c.length, ‖iteratedFDerivWithin 𝕜 (c.partSize i) g S x‖ := by
  rw [iteratedFDerivWithin_comp hf hg hT hS hx hmap le_rfl]
  unfold FormalMultilinearSeries.taylorComp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  exact c.norm_compAlongOrderedFinpartition_le _ _

/-- A common size weight on the outer jets pulls back through the inner map. If
each positive-order inner jet costs a factor `v x`, the order-`n` composition
costs at most `v x ^ n`. The constant is uniform on the source set. -/
theorem exists_bound_iteratedFDerivWithin_comp_of_weight
    {n : ℕ} (hf : ContDiffOn 𝕜 n f T) (hg : ContDiffOn 𝕜 n g S)
    (hT : UniqueDiffOn 𝕜 T) (hS : UniqueDiffOn 𝕜 S) (hmap : MapsTo g S T)
    {w : F → ℝ} {v : E → ℝ} {A B : ℕ → ℝ}
    (hw : ∀ y ∈ T, 0 ≤ w y) (hv : ∀ x ∈ S, 1 ≤ v x)
    (hA : ∀ i ≤ n, 0 ≤ A i) (hB : ∀ i, 0 < i → i ≤ n → 0 ≤ B i)
    (hfJet : ∀ i ≤ n, ∀ y ∈ T, ‖iteratedFDerivWithin 𝕜 i f T y‖ ≤ A i * w y)
    (hgJet : ∀ i, 0 < i → i ≤ n → ∀ x ∈ S,
      ‖iteratedFDerivWithin 𝕜 i g S x‖ ≤ B i * v x) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ S,
      ‖iteratedFDerivWithin 𝕜 n (f ∘ g) S x‖ ≤ C * (w (g x) * v x ^ n) := by
  let C := ∑ c : OrderedFinpartition n, A c.length * ∏ i, B (c.partSize i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun c _ ↦
    mul_nonneg (hA _ c.length_le)
      (Finset.prod_nonneg fun i _ ↦ hB _ (c.partSize_pos i) (c.partSize_le i))
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hxT := hmap hx
  refine (norm_iteratedFDerivWithin_comp_le_sum_orderedFinpartition
    (hf _ hxT) (hg x hx) hT hS hx hmap).trans ?_
  dsimp only [C]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  calc
    _ ≤ (A c.length * w (g x)) * ∏ i, (B (c.partSize i) * v x) :=
      mul_le_mul (hfJet _ c.length_le _ hxT)
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          hgJet _ (c.partSize_pos i) (c.partSize_le i) x hx)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg (hA _ c.length_le) (hw _ hxT))
    _ = (A c.length * ∏ i, B (c.partSize i)) * (w (g x) * v x ^ c.length) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_mul_mul_comm]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hv x hx) c.length_le) (hw _ hxT))
        (mul_nonneg (hA _ c.length_le)
          (Finset.prod_nonneg fun i _ ↦ hB _ (c.partSize_pos i) (c.partSize_le i)))

/-- Uniformly bounded positive-order inner jets preserve the outer size weight
at every order after pulling it back by the inner map. -/
theorem exists_bound_iteratedFDerivWithin_comp_weighted
    (hf : ContDiffOn 𝕜 ∞ f T) (hg : ContDiffOn 𝕜 ∞ g S)
    (hT : UniqueDiffOn 𝕜 T) (hS : UniqueDiffOn 𝕜 S) (hmap : MapsTo g S T)
    {w : F → ℝ} (hw : ∀ y ∈ T, 0 ≤ w y)
    (hfJet : ∀ i : ℕ, ∃ A ≥ (0 : ℝ), ∀ y ∈ T, ‖iteratedFDerivWithin 𝕜 i f T y‖ ≤ A * w y)
    (hgJet : ∀ i : ℕ, 0 < i → ∃ B ≥ (0 : ℝ), ∀ x ∈ S, ‖iteratedFDerivWithin 𝕜 i g S x‖ ≤ B) :
    ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ S,
      ‖iteratedFDerivWithin 𝕜 n (f ∘ g) S x‖ ≤ C * w (g x) := by
  intro n
  choose A hA hAf using hfJet
  choose B hB hBg using fun j : ℕ ↦ hgJet (j + 1) (Nat.succ_pos j)
  have hgBound (i : ℕ) (hi : 0 < i) (x : E) (hx : x ∈ S) :
      ‖iteratedFDerivWithin 𝕜 i g S x‖ ≤ B (i - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    exact hBg j x hx
  simpa only [one_pow, mul_one] using
    (exists_bound_iteratedFDerivWithin_comp_of_weight (n := n)
      (hf.of_le (by simp)) (hg.of_le (by simp)) hT hS hmap (v := fun _ ↦ 1)
      (B := fun i ↦ B (i - 1)) hw (fun _ _ ↦ le_rfl)
      (fun i _ ↦ hA i) (fun i _ _ ↦ hB (i - 1)) (fun i _ ↦ hAf i)
      (fun i hi _ x hx ↦ (hgBound i hi x hx).trans_eq (mul_one _).symm))

/-- A time-preserving map with polynomially growing positive-order jets
preserves rapid decay of all within derivatives. The input decay exponent
may be increased by the output order times the largest inner growth exponent
needed at that order. -/
theorem exists_bound_iteratedFDerivWithin_comp_rapid
    (hf : ContDiffOn 𝕜 ∞ f T) (hg : ContDiffOn 𝕜 ∞ g S)
    (hT : UniqueDiffOn 𝕜 T) (hS : UniqueDiffOn 𝕜 S) (hmap : MapsTo g S T)
    {timeS : E → ℝ} {timeT : F → ℝ} (htime : ∀ x ∈ S, timeT (g x) = timeS x)
    (ht₀ : ∀ y ∈ T, 0 ≤ timeT y)
    (hfJet : ∀ i p : ℕ, ∃ A ≥ (0 : ℝ), ∀ y ∈ T,
      (1 + timeT y) ^ p * ‖iteratedFDerivWithin 𝕜 i f T y‖ ≤ A)
    (hgJet : ∀ i : ℕ, 0 < i → ∃ (M : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ x ∈ S,
      ‖iteratedFDerivWithin 𝕜 i g S x‖ ≤ B * (1 + timeS x) ^ M) :
    ∀ n p : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ S,
      (1 + timeS x) ^ p * ‖iteratedFDerivWithin 𝕜 n (f ∘ g) S x‖ ≤ C := by
  intro n p
  choose M B hB hBg using fun j : ℕ ↦ hgJet (j + 1) (Nat.succ_pos j)
  let L := (Finset.range n).sup M
  have hbaseT (y : F) (hy : y ∈ T) : 1 ≤ 1 + timeT y := le_add_of_nonneg_right (ht₀ y hy)
  have hbaseS (x : E) (hx : x ∈ S) : 1 ≤ 1 + timeS x := by
    rw [← htime x hx]
    exact hbaseT _ (hmap hx)
  choose A hA hAf using fun i : ℕ ↦ hfJet i (p + L * n)
  obtain ⟨C, hC, hcomp⟩ := exists_bound_iteratedFDerivWithin_comp_of_weight (n := n)
    (hf.of_le (by simp)) (hg.of_le (by simp)) hT hS hmap
    (w := fun y ↦ ((1 + timeT y) ^ (p + L * n))⁻¹) (v := fun x ↦ (1 + timeS x) ^ L)
    (B := fun i ↦ B (i - 1))
    (fun y hy ↦ inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hbaseT y hy)) _))
    (fun x hx ↦ one_le_pow₀ (hbaseS x hx)) (fun i _ ↦ hA i)
    (fun i _ _ ↦ hB (i - 1))
    (fun i _ y hy ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (zero_lt_one.trans_le (hbaseT y hy)) _), mul_comm]
      exact hAf i y hy)
    (fun i hi hin x hx ↦ by
      have hindex : i - 1 < n := by
        apply Nat.lt_of_succ_le
        change i - 1 + 1 ≤ n
        rwa [Nat.sub_one_add_one_eq_of_pos hi]
      have hM : M (i - 1) ≤ L :=
        Finset.le_sup (f := M) (Finset.mem_range.mpr hindex)
      have hjet : ‖iteratedFDerivWithin 𝕜 i g S x‖ ≤ B (i - 1) * (1 + timeS x) ^ M (i - 1) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
        exact hBg j x hx
      exact hjet.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (hbaseS x hx) hM) (hB (i - 1))))
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h := hcomp x hx
  rw [htime x hx, ← pow_mul, pow_add, mul_inv, mul_assoc (_⁻¹),
    inv_mul_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le (hbaseS x hx)).ne'), mul_one] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (zero_lt_one.trans_le (hbaseS x hx)) _), mul_comm] at h
  exact h

end NLW
