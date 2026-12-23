module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Mixed time estimates for finite products

In each product, one factor is controlled in `L²` and the remaining factors
are controlled almost everywhere by constants. The time measure is arbitrary.
-/

public section

namespace NLW

open MeasureTheory
open scoped BigOperators ENNReal

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {q : ℝ≥0∞}

private theorem memLp_and_lpNorm_le_of_ae_bound {u v : T → ℝ}
    (hu : AEStronglyMeasurable u μ) (hv : MemLp v q μ)
    (h : ∀ᵐ t ∂μ, ‖u t‖ ≤ v t) :
    MemLp u q μ ∧ lpNorm u q μ ≤ lpNorm v q μ := by
  refine ⟨hv.mono' hu h, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae_real hu h)

private theorem lpNorm_const_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : T → ℝ) :
    lpNorm (fun t => c * u t) q μ = c * lpNorm u q μ := by
  change lpNorm (c • u) q μ = _
  simpa only [coe_nnNorm, Real.norm_of_nonneg hc] using lpNorm_const_smul c u μ (p := q)

/-- Multiplying an `L^q` function by a finite product of essentially bounded functions
preserves `MemLp` and costs at most the product of the bounds. -/
theorem memLp_mul_finset_prod_and_lpNorm_le {ι : Type*} (s : Finset ι)
    {u : T → ℝ} {f : ι → T → ℝ} {B : ι → ℝ} (hu : MemLp u q μ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hbound : ∀ᵐ t ∂μ, ∀ i ∈ s, ‖f i t‖ ≤ B i) :
    MemLp (fun t => u t * ∏ i ∈ s, f i t) q μ ∧
      lpNorm (fun t => u t * ∏ i ∈ s, f i t) q μ ≤ lpNorm u q μ * ∏ i ∈ s, B i := by
  have hprod := Finset.prod_nonneg hB
  have hdom : ∀ᵐ t ∂μ, ‖u t * ∏ i ∈ s, f i t‖ ≤ (∏ i ∈ s, B i) * ‖u t‖ := by
    filter_upwards [hbound] with t ht
    rw [norm_mul, norm_prod, mul_comm (∏ i ∈ s, B i)]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (f i t)) ht)
      (norm_nonneg (u t))
  obtain ⟨hm, hle⟩ := memLp_and_lpNorm_le_of_ae_bound
    (hu.aestronglyMeasurable.mul (s.aestronglyMeasurable_fun_prod hf))
    (hu.norm.const_mul (∏ i ∈ s, B i)) hdom
  refine ⟨hm, ?_⟩
  rw [lpNorm_const_mul_of_nonneg hprod, lpNorm_norm hu.aestronglyMeasurable,
    mul_comm (∏ i ∈ s, B i) (lpNorm u q μ)] at hle
  exact hle

/-- A nonnegative time profile dominated by an ordinary product and a sum of products
with one replaced factor is square integrable. A common bound for the two input
`L²` norms at each index and the ordinary factor's pointwise value gives the total
bound with the number of products as a multiplier. Zero bounds are allowed. -/
theorem mixed_time_memLp_and_lpNorm_le {l : ℕ} (hl : 0 < l)
    {Y : T → ℝ} {f g : Fin l → T → ℝ} {B : Fin l → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hY : AEStronglyMeasurable Y μ) (hY₀ : ∀ᵐ t ∂μ, 0 ≤ Y t)
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (hf₂ : ∀ i, lpNorm (f i) 2 μ ≤ B i) (hg₂ : ∀ i, lpNorm (g i) 2 μ ≤ B i)
    (hf_bound : ∀ i, ∀ᵐ t ∂μ, 0 ≤ f i t ∧ f i t ≤ B i)
    (hY_bound : ∀ᵐ t ∂μ, Y t ≤ A * ((∏ i, f i t) +
      ∑ i, g i t * ∏ j ∈ Finset.univ.erase i, f j t)) :
    MemLp Y 2 μ ∧ lpNorm Y 2 μ ≤ A * ((l : ℝ) + 1) * ∏ i, B i := by
  have hB (i : Fin l) : 0 ≤ B i := lpNorm_nonneg.trans (hf₂ i)
  have hf_abs : ∀ᵐ t ∂μ, ∀ i, ‖f i t‖ ≤ B i := by
    refine ae_all_iff.mpr fun i => (hf_bound i).mono fun t ht => ?_
    simpa only [Real.norm_of_nonneg ht.1] using ht.2
  have hterm (i : Fin l) {u : T → ℝ} (hu : MemLp u 2 μ) (hu₂ : lpNorm u 2 μ ≤ B i) :
      MemLp (fun t => u t * ∏ j ∈ Finset.univ.erase i, f j t) 2 μ ∧
        lpNorm (fun t => u t * ∏ j ∈ Finset.univ.erase i, f j t) 2 μ ≤ ∏ j, B j := by
    let s := Finset.univ.erase i
    obtain ⟨hm, hle⟩ := memLp_mul_finset_prod_and_lpNorm_le s hu
      (fun j _ => (hf j).aestronglyMeasurable) (fun j _ => hB j)
      (hf_abs.mono fun _ ht j _ => ht j)
    refine ⟨hm, hle.trans ?_⟩
    calc
      _ ≤ B i * ∏ j ∈ s, B j := mul_le_mul_of_nonneg_right hu₂ (Finset.prod_nonneg fun j _ => hB j)
      _ = ∏ j, B j := Finset.mul_prod_erase _ B (Finset.mem_univ i)
  let P : T → ℝ := fun t => ∏ i, f i t
  let Q : Fin l → T → ℝ := fun i t => g i t * ∏ j ∈ Finset.univ.erase i, f j t
  let i₀ : Fin l := ⟨0, hl⟩
  have hP_eq : (fun t => f i₀ t * ∏ j ∈ Finset.univ.erase i₀, f j t) = P := by
    funext t
    exact Finset.mul_prod_erase _ (fun j => f j t) (Finset.mem_univ i₀)
  have hP : MemLp P 2 μ ∧ lpNorm P 2 μ ≤ ∏ i, B i := by
    rw [← hP_eq]
    exact hterm i₀ (hf i₀) (hf₂ i₀)
  have hQ (i : Fin l) : MemLp (Q i) 2 μ ∧ lpNorm (Q i) 2 μ ≤ ∏ j, B j :=
    hterm i (hg i) (hg₂ i)
  have hS : MemLp (∑ i, Q i) 2 μ := memLp_finsetSum' Finset.univ (fun i _ => (hQ i).1)
  have hdom : ∀ᵐ t ∂μ, ‖Y t‖ ≤ A * (P + ∑ i, Q i) t := by
    filter_upwards [hY₀, hY_bound] with t ht hbound
    rw [Real.norm_of_nonneg ht]
    simpa only [Pi.add_apply, Finset.sum_apply, P, Q] using hbound
  obtain ⟨hm, hle⟩ := memLp_and_lpNorm_le_of_ae_bound hY ((hP.1.add hS).const_mul A) hdom
  have hq : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have hsum : lpNorm (∑ i, Q i) 2 μ ≤ ∑ i, lpNorm (Q i) 2 μ :=
    lpNorm_sum_le (fun i _ => (hQ i).1) hq
  refine ⟨hm, ?_⟩
  calc
    lpNorm Y 2 μ ≤ A * lpNorm (P + ∑ i, Q i) 2 μ :=
      hle.trans_eq (lpNorm_const_mul_of_nonneg hA (P + ∑ i, Q i))
    _ ≤ A * (lpNorm P 2 μ + ∑ i, lpNorm (Q i) 2 μ) :=
      mul_le_mul_of_nonneg_left
        ((lpNorm_add_le hP.1 hq).trans (add_le_add_right
          hsum _)) hA
    _ ≤ A * ((∏ i, B i) + ∑ _i : Fin l, ∏ j, B j) :=
      mul_le_mul_of_nonneg_left (add_le_add hP.2 (Finset.sum_le_sum fun i _ => (hQ i).2)) hA
    _ = A * ((l : ℝ) + 1) * ∏ i, B i := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc,
        add_mul, one_mul, add_comm]

end NLW
