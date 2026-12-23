module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-! # Derivative budgets and products in the symmetric-system estimate

The count selects one derivative factor for the square-integrable norm. The other factors
use essential supremum bounds at orders with three spare derivatives. All measure estimates
apply to arbitrary measures, including the weighted measures used for local energies.
-/

public section

namespace NLW

open MeasureTheory
open scoped BigOperators ENNReal NNReal

/-- In the products in Step 1 of the proof of Lemma B.4, each position other than a chosen maximal
position has at least three spare orders. Positions may carry equal orders. -/
theorem add_three_le_of_maximal_derivative_order {ι : Type*} {s : Finset ι}
    {d : ι → ℕ} {m : ℕ} (hm : 8 ≤ m) (htotal : ∑ i ∈ s, d i ≤ m + 1)
    {j : ι} (hj : j ∈ s) (hmax : ∀ i ∈ s, d i ≤ d j)
    {i : ι} (hi : i ∈ s) (hij : i ≠ j) : d i + 3 ≤ m := by
  classical
  have hpair : d i + d j ≤ ∑ k ∈ s, d k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
      (fun _ _ _ ↦ Nat.zero_le _)
  have hle := hmax i hi
  omega

/-- A nonempty finite derivative budget has a maximal position and all other
positions have three spare orders. The individual cap also holds at the maximal position. -/
theorem exists_maximal_derivative_order {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    {m : ℕ} (hs : s.Nonempty) (hm : 8 ≤ m) (htotal : ∑ i ∈ s, d i ≤ m + 1)
    (hcap : ∀ i ∈ s, d i ≤ m) :
    ∃ j ∈ s, d j ≤ m ∧ (∀ i ∈ s, d i ≤ d j) ∧
      (∀ i ∈ s, i ≠ j → d i + 3 ≤ m) := by
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image d hs
  exact ⟨j, hj, hcap j hj, hmax,
    fun _ hi hij ↦ add_three_le_of_maximal_derivative_order hm htotal hj hmax hi hij⟩

section Product

variable {α ι 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A bounded scalar coefficient multiplies an `L²` field with operator bound given by
the essential supremum of the coefficient. This holds for vector-valued fields and
places no square-integrability requirement on the coefficient. -/
theorem memLp_two_smul_of_memLp_top {a : α → 𝕜} {u : α → E}
    (ha : MemLp a ∞ μ) (hu : MemLp u 2 μ) :
    MemLp (a • u) 2 μ ∧
      eLpNorm (a • u) 2 μ ≤ eLpNorm a ∞ μ * eLpNorm u 2 μ :=
  ⟨ha.smul hu, eLpNorm_smul_le_mul_eLpNorm ha.aestronglyMeasurable hu.aestronglyMeasurable⟩

/-- A finite product of essentially bounded factors with common bound `B` has bound
`B ^ s.card`, including the empty product. -/
theorem memLp_top_finset_prod_of_eLpNorm_le (s : Finset ι) (f : ι → α → 𝕜)
    (B : ℝ≥0) (hf : ∀ i ∈ s, MemLp (f i) ∞ μ)
    (hB : ∀ i ∈ s, eLpNorm (f i) ∞ μ ≤ B) :
    MemLp (fun x ↦ ∏ i ∈ s, f i x) ∞ μ ∧
      eLpNorm (fun x ↦ ∏ i ∈ s, f i x) ∞ μ ≤ (B : ℝ≥0∞) ^ s.card := by
  have hm := s.aestronglyMeasurable_fun_prod fun i hi ↦ (hf i hi).aestronglyMeasurable
  have hae : ∀ᵐ x ∂μ, ∀ i ∈ s, ‖f i x‖₊ ≤ B := by
    apply (s.eventually_all).mpr
    intro i hi
    filter_upwards [eNorm_ae_le_eLpNormEssSup (f i) μ] with x hx
    rw [← eLpNorm_exponent_top (hf i hi).aestronglyMeasurable] at hx
    exact ENNReal.coe_le_coe.mp ((show (‖f i x‖₊ : ℝ≥0∞) ≤ _ from hx).trans (hB i hi))
  have hnorm : eLpNorm (fun x ↦ ∏ i ∈ s, f i x) ∞ μ ≤ (B : ℝ≥0∞) ^ s.card := by
    rw [eLpNorm_exponent_top hm, ← ENNReal.coe_pow]
    apply eLpNormEssSup_le_of_ae_nnNorm_bound
    filter_upwards [hae] with x hx
    exact (s.nnNorm_prod_le (fun i ↦ f i x)).trans
      (by simpa only [Finset.prod_const] using Finset.prod_le_prod hx)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr
    (hnorm.trans_lt (ENNReal.pow_lt_top ENNReal.coe_lt_top)), hnorm⟩

/-- Isolate any distinguished `L²` position. Every other position contributes only
one factor of the common essential supremum bound. -/
theorem memLp_two_finset_prod_of_memLp_top [DecidableEq ι] (s : Finset ι)
    (f : ι → α → 𝕜) {j : ι} (hj : j ∈ s) (B : ℝ≥0) (h₂ : MemLp (f j) 2 μ)
    (hTop : ∀ i ∈ s.erase j, MemLp (f i) ∞ μ)
    (hB : ∀ i ∈ s.erase j, eLpNorm (f i) ∞ μ ≤ B) :
    MemLp (fun x ↦ ∏ i ∈ s, f i x) 2 μ ∧
      eLpNorm (fun x ↦ ∏ i ∈ s, f i x) 2 μ ≤
        (B : ℝ≥0∞) ^ (s.card - 1) * eLpNorm (f j) 2 μ := by
  obtain ⟨hg, hgB⟩ := memLp_top_finset_prod_of_eLpNorm_le (s.erase j) f B hTop hB
  have hprod : (fun x ↦ (∏ i ∈ s.erase j, f i x) • f j x) =
      (fun x ↦ ∏ i ∈ s, f i x) := by
    funext x
    exact s.prod_erase_mul (fun i ↦ f i x) hj
  obtain ⟨hp, hpB⟩ := memLp_two_smul_of_memLp_top hg h₂
  change MemLp (fun x ↦ (∏ i ∈ s.erase j, f i x) • f j x) 2 μ at hp
  change eLpNorm (fun x ↦ (∏ i ∈ s.erase j, f i x) • f j x) 2 μ ≤ _ at hpB
  rw [hprod] at hp hpB
  rw [Finset.card_erase_of_mem hj] at hgB
  exact ⟨hp, hpB.trans (mul_le_mul' hgB le_rfl)⟩

/-- A bounded coefficient on an arbitrary measure space contributes its essential supremum
to a product with a distinguished square-integrable factor. -/
theorem memLp_two_smul_finset_prod_of_memLp_top [DecidableEq ι] (s : Finset ι)
    (f : ι → α → 𝕜) {j : ι} (hj : j ∈ s) (B : ℝ≥0) (h₂ : MemLp (f j) 2 μ)
    (hTop : ∀ i ∈ s.erase j, MemLp (f i) ∞ μ)
    (hB : ∀ i ∈ s.erase j, eLpNorm (f i) ∞ μ ≤ B)
    {a : α → 𝕜} (ha : MemLp a ∞ μ) :
    MemLp (fun x ↦ a x * ∏ i ∈ s, f i x) 2 μ ∧
      eLpNorm (fun x ↦ a x * ∏ i ∈ s, f i x) 2 μ ≤
        eLpNorm a ∞ μ * ((B : ℝ≥0∞) ^ (s.card - 1) * eLpNorm (f j) 2 μ) := by
  obtain ⟨hp, hpB⟩ := memLp_two_finset_prod_of_memLp_top s f hj B h₂ hTop hB
  obtain ⟨hap, hapB⟩ := memLp_two_smul_of_memLp_top ha hp
  exact ⟨hap, hapB.trans (mul_le_mul' le_rfl hpB)⟩

/-- The product estimate in Step 1 of the proof of Lemma B.4, on a nonempty list of derivative
orders. The same constant works for every list of a given length, and repeated orders are tracked by
their positions. -/
theorem memLp_two_prod_of_derivative_orders (d : List ℕ) (hd : d ≠ [])
    {m : ℕ} (hm : 8 ≤ m) (htotal : d.sum ≤ m + 1) (hcap : ∀ k ∈ d, k ≤ m)
    (f : Fin d.length → α → 𝕜) (B : ℝ≥0)
    (h₂ : ∀ i, d.get i ≤ m → MemLp (f i) 2 μ)
    (hTop : ∀ i, d.get i + 3 ≤ m → MemLp (f i) ∞ μ)
    (hB : ∀ i, d.get i + 3 ≤ m → eLpNorm (f i) ∞ μ ≤ B) :
    ∃ j : Fin d.length, (∀ i, d.get i ≤ d.get j) ∧
      (∀ i, i ≠ j → d.get i + 3 ≤ m) ∧ MemLp (fun x ↦ ∏ i, f i x) 2 μ ∧
      eLpNorm (fun x ↦ ∏ i, f i x) 2 μ ≤
        (B : ℝ≥0∞) ^ (d.length - 1) * eLpNorm (f j) 2 μ := by
  have hs : (Finset.univ : Finset (Fin d.length)).Nonempty :=
    ⟨⟨0, List.length_pos_iff.mpr hd⟩, Finset.mem_univ _⟩
  have hsum : (∑ i : Fin d.length, d.get i) ≤ m + 1 := by
    change (∑ i : Fin d.length, d[i.val]) ≤ m + 1
    rwa [Fin.sum_univ_getElem]
  obtain ⟨j, hj, hjcap, hmax, hspare⟩ := exists_maximal_derivative_order
    Finset.univ d.get hs hm hsum (fun i _ ↦ hcap _ (List.get_mem d i))
  have hlow (i : Fin d.length) (hi : i ∈ Finset.univ.erase j) : d.get i + 3 ≤ m :=
    hspare i (Finset.mem_univ _) (Finset.ne_of_mem_erase hi)
  obtain ⟨hp, hpB⟩ := memLp_two_finset_prod_of_memLp_top Finset.univ f hj B
    (h₂ j hjcap) (fun i hi ↦ hTop i (hlow i hi)) (fun i hi ↦ hB i (hlow i hi))
  exact ⟨j, fun i ↦ hmax i (Finset.mem_univ _), fun i ↦ hspare i (Finset.mem_univ _),
    hp, by simpa only [Finset.card_univ, Fintype.card_fin] using hpB⟩

end Product

section Composition

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A Lipschitz bound in the field variable controls a composition difference by the
integrable field difference. The reference composition can be the value at the zero
field, even on a space of infinite measure. -/
theorem memLp_two_composition_sub_of_ae_bound {F : α → ℝ → ℝ} {u v : α → ℝ} {C : ℝ}
    (huv : MemLp (u - v) 2 μ)
    (hF : AEStronglyMeasurable (fun x ↦ F x (u x) - F x (v x)) μ)
    (hC : ∀ᵐ x ∂μ, ‖F x (u x) - F x (v x)‖ ≤ C * ‖u x - v x‖) :
    MemLp (fun x ↦ F x (u x) - F x (v x)) 2 μ ∧
      eLpNorm (fun x ↦ F x (u x) - F x (v x)) 2 μ ≤
        ENNReal.ofReal C * eLpNorm (u - v) 2 μ :=
  ⟨huv.of_le_mul hF hC, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hF hC 2⟩

/-- On a common essential bound `B`, the degree-`n` real monomial has `L²` difference
bound `n * B ^ (n - 1)` times the `L²` distance of the inputs. This includes degree zero. -/
theorem memLp_two_pow_sub_pow_of_ae_bound {u v : α → ℝ} {B : ℝ}
    (n : ℕ) (huv : MemLp (u - v) 2 μ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (huB : ∀ᵐ x ∂μ, ‖u x‖ ≤ B) (hvB : ∀ᵐ x ∂μ, ‖v x‖ ≤ B) :
    MemLp (fun x ↦ u x ^ n - v x ^ n) 2 μ ∧
      eLpNorm (fun x ↦ u x ^ n - v x ^ n) 2 μ ≤
        ENNReal.ofReal ((n : ℝ) * B ^ (n - 1)) * eLpNorm (u - v) 2 μ := by
  refine memLp_two_composition_sub_of_ae_bound (F := fun _ z ↦ z ^ n) huv
    (((continuous_pow n).comp_aestronglyMeasurable hu).sub
      ((continuous_pow n).comp_aestronglyMeasurable hv)) ?_
  filter_upwards [huB, hvB] with x hx hy
  simp only [Real.norm_eq_abs] at hx hy ⊢
  have hpow := pow_le_pow_left₀ ((abs_nonneg (u x)).trans (le_max_left _ _))
    (max_le hx hy) (n - 1)
  calc
    _ ≤ |u x - v x| * (n : ℝ) * max |u x| |v x| ^ (n - 1) := abs_pow_sub_pow_le _ _ n
    _ ≤ |u x - v x| * (n : ℝ) * B ^ (n - 1) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg n))
    _ = _ := by rw [mul_assoc, mul_comm |u x - v x|]

end Composition

end NLW
