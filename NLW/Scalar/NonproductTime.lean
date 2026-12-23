module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.Decay
public import NLW.Scalar.ShiftWeight
public import NLW.Scalar.Thresholds
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import NLW.Scalar.WeightedProduct
import NLW.Scalar.NonproductTailBound
import NLW.Scalar.ProductPrefactor
import NLW.Scalar.ProductIndex
import NLW.Scalar.MixedTime
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.ThresholdSchedule

/-! # The mixed time estimate for a coefficient times a product of fields

The weighted spatial convolution estimate yields the Fourier mixed norm in Section 9.4, with one
time-square-integrable factor in each product.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private theorem continuous_nonproductWeight {h δ : ℝ} (hh : 0 < h) (l : ℕ) :
    Continuous (nonproductWeight h δ l) := by
  have hH : Continuous (fun a : ℝ => h * Real.exp (-δ * a)) := by fun_prop
  have hH₀ (a : ℝ) : h * Real.exp (-δ * a) ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have h_inv := continuous_const.div hH hH₀ (f := fun _ : ℝ => (1 : ℝ))
  have hL := h_inv.log (fun a => one_div_ne_zero (hH₀ a))
  exact ((hL.rpow_const (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).mul
    (hH.rpow_const (fun a => Or.inl (hH₀ a)))).mul (by fun_prop)

private theorem bddAbove_range_nonproductWeight_Ioi {h δ t : ℝ} (hh : 0 < h)
    (hδ : 0 < δ) {l : ℕ} (hl : 2 ≤ l) :
    BddAbove (range (fun a : Ioi t => nonproductWeight h δ l a)) := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp (eventually_nonproductWeight_le_iSup hh hδ hl)
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image
    (K := Icc t s) (continuous_nonproductWeight (δ := δ) hh l).continuousOn
  refine ⟨max D (⨆ a : Ioi s, nonproductWeight h δ l a), ?_⟩
  rintro _ ⟨a, rfl⟩
  by_cases ha : s < (a : ℝ)
  · exact ((hs s le_rfl a ha).2).trans (le_max_right _ _)
  · exact (hD (mem_image_of_mem _ ⟨a.property.le, le_of_not_gt ha⟩)).trans (le_max_left _ _)

/-- The Section 9.4 Fourier mixed norm on `(t, ∞)`. The coefficient has a uniform spatial `L¹` bound
and a `𝒲₊ ϖ₄`-weighted spatial `L²` bound of size `D exp (100 δ a)`. For each field, `B i` bounds
the time `L²` norm of its `𝒲_{4 C_b} ϖ₄`-weighted spatial `L²` profile and both the time `L²` and
essential supremum of its rescaled spatial mass. Active levels may vary with time. The product
profile is the spatial complex convolution in Mathlib's Fourier normalization. -/
theorem nonproduct_time_memLp_and_lpNorm_le
    {h δ C t D : ℝ} {p l : ℕ} {K : ℕ → ℝ}
    {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}
    {c : ℝ → Space → ℂ} {q : Fin l → ℝ → Space → ℂ} {B : Fin l → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hl : 2 ≤ l) (hlp : l ≤ p)
    (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hactive : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0))
    (hc : Measurable (Function.uncurry c)) (hq : ∀ i, Measurable (Function.uncurry (q i))) :
    let μ := volume.restrict (Ioi t)
    let H := fun a : ℝ => h * Real.exp (-δ * a)
    let E := fun a : ℝ => Real.exp (100 * δ * a)
    let U := fun a (x : Space) =>
      thresholdWeightPlus (levels a) K (fun i => Δ i a) (100 * δ * a) C (H a)
        (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x)
    let V := fun a (x : Space) =>
      thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a) C (H a)
        (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x)
    let f := fun (i : Fin l) a => E a * H a ^ (20 : ℕ) * lpNorm (q i a) 1 volume
    let g := fun (i : Fin l) a => lpNorm (fun x => V a x • q i a x) 2 volume
    let F := fun a => (List.ofFn (fun i => q i a)).foldl complexConvolution (c a)
    let Y := fun a => Real.log (1 / H a) ^ (1 / 4 : ℝ) * H a ^ (-2 : ℝ) *
      lpNorm (fun x => U a x • F a x) 2 volume
    (∀ᵐ a ∂μ, ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a) →
    (∀ᵐ a ∂μ, Integrable (c a) ∧ MemLp (fun x => U a x • c a x) 2 volume ∧
      lpNorm (c a) 1 volume ≤ D ∧ lpNorm (fun x => U a x • c a x) 2 volume ≤ D * E a) →
    (∀ i, ∀ᵐ a ∂μ, Integrable (q i a) ∧ MemLp (fun x => V a x • q i a x) 2 volume) →
    (∀ i, MemLp (f i) 2 μ) → (∀ i, MemLp (g i) 2 μ) →
    (∀ i, lpNorm (f i) 2 μ ≤ B i) → (∀ i, lpNorm (g i) 2 μ ≤ B i) →
    (∀ i, ∀ᵐ a ∂μ, f i a ≤ B i) →
    MemLp Y 2 μ ∧ lpNorm Y 2 μ ≤
      ((((p : ℝ) + 1) ^ 4 * D) * ((l : ℝ) + 1)) *
        (⨆ a : Ioi t, nonproductWeight h δ l a) * ∏ i, B i := by
  intro μ H E U V f g F Y hΔ hcoeff hfields hf hg hf₂ hg₂ hfBound
  have hH : Continuous H := by dsimp only [H]; fun_prop
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₁ (a : ℝ) (ha : 0 ≤ a) : H a ≤ 1 := by
    have he : Real.exp (-δ * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ.le ha))
    exact (mul_le_of_le_one_right hh.le he).trans hh₁
  have hL (a : ℝ) (ha : 0 ≤ a) : 0 ≤ Real.log (1 / H a) :=
    Real.log_nonneg ((le_div_iff₀ (hHpos a)).mpr (by rw [one_mul]; exact hH₁ a ha))
  have hbase : Measurable (fun a : ℝ => 100 * δ * a) := by fun_prop
  have hd₄ : Measurable (fun z : ℝ × Space => thresholdD4 (H z.1) (japaneseBracket z.2)) := by
    have hj : Measurable (fun z : ℝ × Space => japaneseBracket z.2) :=
      (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
    unfold thresholdD4
    exact measurable_const.add
      ((((hH.measurable.comp measurable_fst).pow_const 5).mul hj).pow_const 4)
  have hU : Measurable (Function.uncurry U) :=
    (measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C
      hactive hbase hH.measurable).mul hd₄
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : ℝ × Space =>
      ((List.ofFn (fun i => q i z.1)).foldl complexConvolution (c z.1)) z.2)
    simp_rw [List.ofFn_eq_map]
    exact measurable_foldl_complexConvolution (List.finRange l) hc (fun i _ => hq i)
  have hY : Measurable Y := by
    have h_inv := continuous_const.div hH (fun a => (hHpos a).ne')
      (f := fun _ : ℝ => (1 : ℝ))
    have h_log := h_inv.log (fun a => one_div_ne_zero (hHpos a).ne')
    exact (((h_log.rpow_const (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).mul
      (hH.rpow_const (fun a => Or.inl (hHpos a).ne'))).measurable).mul
        (measurable_weighted_lpNorm_slice hU hF 2)
  let S : ℝ := ⨆ a : Ioi t, nonproductWeight h δ l a
  have hs (a : ℝ) (ha : t < a) : nonproductWeight h δ l a ≤ S :=
    le_ciSup (bddAbove_range_nonproductWeight_Ioi hh hδ hl) ⟨a, ha⟩
  have hweight (a : ℝ) (ha : 0 ≤ a) : 0 ≤ nonproductWeight h δ l a :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hL a ha) _)
      (Real.rpow_nonneg (hHpos a).le _)) (Real.exp_pos _).le
  have ht₁ : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
  have hS : 0 ≤ S := (hweight _ (ht.trans ht₁.le)).trans (hs _ ht₁)
  let A := (((p : ℝ) + 1) ^ 4 * S) * D
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hae : ∀ᵐ a ∂μ, a ∈ Ioi t := ae_restrict_mem measurableSet_Ioi
  have hY₀ : ∀ᵐ a ∂μ, 0 ≤ Y a := hae.mono fun a ha =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hL a (ht.trans ha.le)) _)
      (Real.rpow_nonneg (hHpos a).le _)) lpNorm_nonneg
  have hf₀ (i : Fin l) (a : ℝ) : 0 ≤ f i a :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hHpos a).le _)) lpNorm_nonneg
  have hbound : ∀ᵐ a ∂μ, Y a ≤ A * ((∏ i, f i a) +
      ∑ i, g i a * ∏ j ∈ Finset.univ.erase i, f j a) := by
    filter_upwards [hae, hΔ, hcoeff, ae_all_iff.mpr hfields] with a ha hΔa hca hqa
    have ha₀ := ht.trans ha.le
    have hp : 1 ≤ p := (by decide : 1 ≤ 2).trans (hl.trans hlp)
    have hcard : (List.ofFn (fun i => q i a)).length + 1 ≤ p + 1 := by
      rw [List.length_ofFn]
      exact Nat.succ_le_succ hlp
    have hinputs (u : Space → ℂ) (hu : u ∈ List.ofFn (fun i => q i a)) :
        Integrable u ∧ MemLp (fun x =>
          meanWeight (levels a) K (fun i => Δ i a) (100 * δ * a) C (H a) 1 x • u x)
          2 volume := by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      simpa only [meanWeight_one, V] using hqa i
    obtain ⟨_, _, _, _, hspatial⟩ :=
      threshold_weighted_spatial_product_with_coefficient hcard hp hC hh hh₁ hδ.le ha₀
        hK hgap hΔa hca.1 hca.2.1 hinputs
    simp_rw [meanWeight_one] at hspatial
    let m := fun i : Fin l => lpNorm (q i a) 1 volume
    let c₁ := lpNorm (c a) 1 volume
    let c₂ := lpNorm (fun x => U a x • c a x) 2 volume
    have hspatial' : lpNorm (fun x => U a x • F a x) 2 volume ≤
        (((p : ℝ) + 1) ^ 4 * H a ^ (-(1 / 32) : ℝ)) *
          (c₂ * (∏ i, m i) + c₁ * ∑ i, g i a * ∏ j ∈ Finset.univ.erase i, m j) := by
      refine hspatial.trans_eq (congrArg (fun r : ℝ =>
        (((p : ℝ) + 1) ^ 4 * H a ^ (-(1 / 32) : ℝ)) * r) ?_)
      exact coefficient_mul_prod_add_mul_sum_eraseIdx_ofFn_eq (c a) (fun i => q i a)
        (fun u => lpNorm u 1 volume) (fun u => lpNorm (fun x => U a x • u x) 2 volume)
        (fun u => lpNorm u 1 volume) (fun u => lpNorm (fun x => V a x • u x) 2 volume)
    have hfactor := threshold_weighted_product_prefactor_le (p := p) hh (hH₁ a ha₀) hD
      hca.2.2.1 hca.2.2.2 m (fun i => g i a) (fun _ => lpNorm_nonneg) (fun _ => lpNorm_nonneg)
    have hmain := (mul_le_mul_of_nonneg_left hspatial'
      (mul_nonneg (Real.rpow_nonneg (hL a ha₀) _) (Real.rpow_nonneg (hHpos a).le _))).trans hfactor
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs a ha) (by positivity)) hD
    · exact add_nonneg (Finset.prod_nonneg fun i _ => hf₀ i a)
        (Finset.sum_nonneg fun i _ => mul_nonneg lpNorm_nonneg
          (Finset.prod_nonneg fun j _ => hf₀ j a))
  obtain ⟨hm, hb⟩ := mixed_time_memLp_and_lpNorm_le (lt_of_lt_of_le (by decide : 0 < 2) hl)
    hA hY.aestronglyMeasurable hY₀ hf hg hf₂ hg₂
    (fun i => (hfBound i).mono fun a ha => ⟨hf₀ i a, ha⟩) hbound
  refine ⟨hm, hb.trans_eq ?_⟩
  change ((((p : ℝ) + 1) ^ 4 * S) * D) * ((l : ℝ) + 1) * (∏ i, B i) =
    ((((p : ℝ) + 1) ^ 4 * D) * ((l : ℝ) + 1)) * S * ∏ i, B i
  ac_rfl

end NLW
