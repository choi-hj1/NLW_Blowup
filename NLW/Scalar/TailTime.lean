module

public import NLW.Scalar.TailProduct

import NLW.Scalar.MixedTime
import NLW.Scalar.ProductIndex
import NLW.Scalar.SliceMeasurable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Time integration of the high-frequency product estimate

At order `k`, the `H⁻⁴` output tail uses one `H⁻²` input tail in
`L²` in time. Each other input contributes its loss from the
essentially bounded time profile of its spatial Fourier `L¹` norm.
-/

public section

namespace NLW

open MeasureTheory FourierTransform
open scoped BigOperators ENNReal

/-- The fixed-time tail estimate in position-indexed form. The convolution
represents the product of the inverse Fourier transforms. In each summand
only the input at the specified position carries the tail weight. -/
theorem tail_weighted_spatial_product_fin {H : ℝ} (hH : 0 < H) (k n : ℕ)
    (f : Fin (n + 1) → Space → ℂ) (hscale : (↑(n + 1) : ℝ) * H ^ 2 ≤ 1)
    (hinput : ∀ i, Integrable (f i) ∧
      MemLp (fun x => bracketTailWeight (H ^ (-2 : ℝ)) k x • f i x) 2 volume) :
    let F := (List.ofFn (fun i : Fin n => f i.succ)).foldl complexConvolution (f 0)
    let U := bracketTailWeight (H ^ (-4 : ℝ)) k
    Integrable F ∧ (∀ x, 𝓕⁻ F x = ∏ i, 𝓕⁻ (f i) x) ∧
      MemLp (fun x => U x • F x) 2 volume ∧
      lpNorm (fun x => U x • F x) 2 volume ≤ (↑(n + 1) : ℝ) ^ k *
        ∑ i, lpNorm (fun x => bracketTailWeight (H ^ (-2 : ℝ)) k x • f i x) 2 volume *
          ∏ j ∈ Finset.univ.erase i, lpNorm (f j) 1 volume := by
  let fs := List.ofFn (fun i : Fin n => f i.succ)
  have hlist : f 0 :: fs = List.ofFn f := (List.ofFn_succ (f := f)).symm
  have hlength : fs.length = n := List.length_ofFn
  obtain ⟨hF, hInv, hTail, hle⟩ :=
    tail_weighted_spatial_product hH k (f := f 0) (fs := fs)
      (by rwa [hlength]) (by rw [hlist]; exact List.forall_mem_ofFn_iff.mpr hinput)
  refine ⟨hF, ?_, hTail, ?_⟩
  · intro x
    rw [hInv, prod_map_ofFn_eq_prod, Fin.prod_univ_succ]
  · let W := fun g : Space → ℂ =>
      lpNorm (fun x => bracketTailWeight (H ^ (-2 : ℝ)) k x • g x) 2 volume
    let M := fun g : Space → ℂ => lpNorm g 1 volume
    have hreindex := congrArg (fun gs : List (Space → ℂ) =>
      ∑ i : Fin gs.length, W gs[i] * ((gs.eraseIdx i).map M).prod) hlist
    rw [sum_mul_prod_map_eraseIdx_ofFn_eq_sum_mul_prod_erase] at hreindex
    change _ ≤ (↑(fs.length + 1) : ℝ) ^ k *
      ∑ i : Fin (f 0 :: fs).length, W (f 0 :: fs)[i] * (((f 0 :: fs).eraseIdx i).map M).prod
      at hle
    rw [hlength, hreindex] at hle
    exact hle

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

private theorem measurable_rpow_fixed (r : ℝ) : Measurable (fun x : ℝ => x ^ r) := by
  have h : ContinuousOn (fun x : ℝ => x ^ r) ({0} : Set ℝ)ᶜ :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl hx)
  exact h.measurable_of_countable_compl (by simpa only [compl_compl] using Set.countable_singleton 0)

private theorem measurable_bracket_tail_family {H : T → ℝ} (hH : Measurable H)
    (r : ℝ) (k : ℕ) :
    Measurable (Function.uncurry fun t x => bracketTailWeight (H t ^ r) k x) := by
  have hbr : Measurable (fun z : T × Space => japaneseBracket z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hcut : Measurable (fun z : T × Space => H z.1 ^ r) :=
    ((measurable_rpow_fixed r).comp hH).comp measurable_fst
  exact (hbr.pow_const k).ite (measurableSet_le hcut hbr) measurable_const

/-- The weighted `L²` time estimate for the `H⁻⁴` tail of a product of
`n + 1` inverse Fourier transforms. The output weight is `H⁻ᵐ H⁻ᵇ`,
where `b` can account for an external prefactor. Input `j` has spatial
Fourier `L¹` norm of size `H⁻ᵈʲ` in `L∞` in time. The weighted
`H⁻²` tail at position `i` pays exactly `m + b + ∑_{j ≠ i} d j`.
In particular, a common mass loss `d` costs `n * d` in each term. -/
theorem tail_weighted_spatial_product_memLp_time {H : T → ℝ} (hH : Measurable H)
    (k n : ℕ) (f : Fin (n + 1) → T → Space → ℂ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hscale : ∀ᵐ t ∂μ, 0 < H t ∧ (↑(n + 1) : ℝ) * H t ^ 2 ≤ 1)
    (hinput : ∀ᵐ t ∂μ, ∀ i, Integrable (f i t) ∧
      MemLp (fun x => bracketTailWeight (H t ^ (-2 : ℝ)) k x • f i t x) 2 volume)
    (m b : ℝ) (d : Fin (n + 1) → ℝ) :
    let A := fun i t => H t ^ (-(m + b + ∑ j ∈ Finset.univ.erase i, d j)) *
      lpNorm (fun x => bracketTailWeight (H t ^ (-2 : ℝ)) k x • f i t x) 2 volume
    let B := fun i t => H t ^ d i * lpNorm (f i t) 1 volume
    (∀ i, MemLp (A i) 2 μ) → (∀ i, MemLp (B i) ∞ μ) →
    let F := fun t => (List.ofFn (fun i : Fin n => f i.succ t)).foldl complexConvolution (f 0 t)
    let Y := fun t => H t ^ (-(m + b)) *
      lpNorm (fun x => bracketTailWeight (H t ^ (-4 : ℝ)) k x • F t x) 2 volume
    MemLp Y 2 μ ∧ lpNorm Y 2 μ ≤ (↑(n + 1) : ℝ) ^ k *
      ∑ i, lpNorm (A i) 2 μ * ∏ j ∈ Finset.univ.erase i, lpNorm (B j) ∞ μ := by
  intro A B hA hB F Y
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : T × Space =>
      (List.ofFn (fun i : Fin n => f i.succ z.1)).foldl complexConvolution (f 0 z.1) z.2)
    simpa only [List.ofFn_eq_map] using
      (measurable_foldl_complexConvolution (List.finRange n) (hf 0)
        (g := fun i : Fin n => f i.succ) (fun i _ => hf i.succ))
  have hY : Measurable Y :=
    ((measurable_rpow_fixed _).comp hH).mul
      (measurable_weighted_lpNorm_slice (measurable_bracket_tail_family hH _ k) hF 2)
  let Q : Fin (n + 1) → T → ℝ := fun i t => A i t * ∏ j ∈ Finset.univ.erase i, B j t
  have hBbound : ∀ᵐ t ∂μ, ∀ i, ‖B i t‖ ≤ lpNorm (B i) ∞ μ :=
    ae_all_iff.mpr fun i => ae_le_lpNorm_exponent_top (hB i)
  have hQ (i : Fin (n + 1)) : MemLp (Q i) 2 μ ∧
      lpNorm (Q i) 2 μ ≤ lpNorm (A i) 2 μ * ∏ j ∈ Finset.univ.erase i, lpNorm (B j) ∞ μ :=
    memLp_mul_finset_prod_and_lpNorm_le (Finset.univ.erase i) (hA i)
      (fun j _ => (hB j).aestronglyMeasurable) (fun _ _ => lpNorm_nonneg)
      (hBbound.mono fun _ ht j _ => ht j)
  let C : ℝ := (↑(n + 1) : ℝ) ^ k
  have hC : 0 ≤ C := pow_nonneg (Nat.cast_nonneg _) _
  have hS : MemLp (∑ i, Q i) 2 μ :=
    memLp_finsetSum' Finset.univ (fun i _ => (hQ i).1)
  have hdom : ∀ᵐ t ∂μ, ‖Y t‖ ≤ C * (∑ i, Q i) t := by
    filter_upwards [hscale, hinput] with t ht hi
    have hpow : 0 ≤ H t ^ (-(m + b)) := Real.rpow_nonneg ht.1.le _
    have hY₀ : 0 ≤ Y t := mul_nonneg hpow lpNorm_nonneg
    have hterm (i : Fin (n + 1)) : Q i t =
        H t ^ (-(m + b)) *
          (lpNorm (fun x => bracketTailWeight (H t ^ (-2 : ℝ)) k x • f i t x) 2 volume *
            ∏ j ∈ Finset.univ.erase i, lpNorm (f j t) 1 volume) := by
      dsimp only [Q, A, B]
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos ht.1]
      rw [show ∀ a z c p : ℝ, a * z * (c * p) = (a * c) * (z * p)
        from fun _ _ _ _ => by ac_rfl, ← Real.rpow_add ht.1, neg_add, neg_add_cancel_right]
    rw [Real.norm_of_nonneg hY₀, Finset.sum_apply]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (tail_weighted_spatial_product_fin ht.1 k n
      (fun i => f i t) ht.2 hi).2.2.2 hpow
  have hCS := hS.const_mul C
  have hYmem : MemLp Y 2 μ := hCS.mono' hY.aestronglyMeasurable hdom
  refine ⟨hYmem, ?_⟩
  calc
    lpNorm Y 2 μ ≤ lpNorm (fun t => C * (∑ i, Q i) t) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hCS.eLpNorm_ne_top
        (eLpNorm_mono_ae_real hY.aestronglyMeasurable hdom)
    _ = C * lpNorm (∑ i, Q i) 2 μ := by
      change lpNorm (C • (∑ i, Q i)) 2 μ = _
      simpa only [coe_nnNorm, Real.norm_of_nonneg hC] using
        lpNorm_const_smul C (∑ i, Q i) μ (p := 2)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((lpNorm_sum_le (fun i _ => (hQ i).1) one_le_two).trans
        (Finset.sum_le_sum fun i _ => (hQ i).2)) hC

/-- Closure of the high-frequency product under every positive inverse power of `H`, as used in
Section 9.4. Here `b = 2` covers the prefactor of the nonlinear source, and `d = 0` covers uniformly
bounded Fourier masses. -/
theorem tail_weighted_spatial_product_memLp_time_all_weights {H : T → ℝ} (hH : Measurable H)
    (k n : ℕ) (f : Fin (n + 1) → T → Space → ℂ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hscale : ∀ᵐ t ∂μ, 0 < H t ∧ (↑(n + 1) : ℝ) * H t ^ 2 ≤ 1)
    (hinput : ∀ᵐ t ∂μ, ∀ i, Integrable (f i t) ∧
      MemLp (fun x => bracketTailWeight (H t ^ (-2 : ℝ)) k x • f i t x) 2 volume)
    {b : ℝ} (hb : 0 ≤ b) {d : Fin (n + 1) → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hmass : ∀ i, MemLp (fun t => H t ^ d i * lpNorm (f i t) 1 volume) ∞ μ)
    (htail : ∀ i (a : ℝ), 0 < a → MemLp (fun t => H t ^ (-a) *
      lpNorm (fun x => bracketTailWeight (H t ^ (-2 : ℝ)) k x • f i t x) 2 volume) 2 μ) :
    let F := fun t => (List.ofFn (fun i : Fin n => f i.succ t)).foldl complexConvolution (f 0 t)
    ∀ m : ℝ, 0 < m → MemLp (fun t => H t ^ (-m) * (H t ^ (-b) *
      lpNorm (fun x => bracketTailWeight (H t ^ (-4 : ℝ)) k x • F t x) 2 volume)) 2 μ := by
  intro F m hm
  have hA (i : Fin (n + 1)) : 0 < m + b + ∑ j ∈ Finset.univ.erase i, d j :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hm hb) (Finset.sum_nonneg fun j _ => hd j)
  have hY := (tail_weighted_spatial_product_memLp_time hH k n f hf hscale hinput m b d
    (fun i => htail i _ (hA i)) hmass).1
  apply hY.ae_eq
  filter_upwards [hscale] with t ht
  rw [neg_add, Real.rpow_add ht.1, mul_assoc]

end NLW
