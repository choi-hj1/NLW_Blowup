module

public import NLW.Scalar.SourceNorm
public import NLW.Scalar.NonproductTime

import NLW.Scalar.SliceMeasurable
import NLW.Scalar.WeightedProduct
import Mathlib.MeasureTheory.Integral.Prod

/-! # The source norm of the nonproduct convolution

The spatial slice estimates and the mixed time bound of Section 9.4 give joint weighted square
integrability by Tonelli. Threshold saturation transfers this bound to the two terms of the source
norm.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

private theorem eLpNorm_two_rpow_two {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V]
    {ρ : Measure A} {v : A → V} (hv : AEStronglyMeasurable v ρ) :
    eLpNorm v 2 ρ ^ (2 : ℝ) = ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂ρ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hv

/-- For jointly measurable profiles with square-integrable spatial slices almost
everywhere, square integrability of the real slice norm gives joint square
integrability and equality of the joint and mixed norms. -/
theorem memLp_prod_two_and_lpNorm_eq_of_slice
    {T S E : Type*} [MeasurableSpace T] [MeasurableSpace S]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure T} {ν : Measure S} [SFinite ν] {u : T × S → E}
    (hu : Measurable u)
    (hslice : ∀ᵐ a ∂μ, MemLp (fun x => u (a, x)) 2 ν)
    (htime : MemLp (fun a => lpNorm (fun x => u (a, x)) 2 ν) 2 μ) :
    MemLp u 2 (μ.prod ν) ∧
      lpNorm u 2 (μ.prod ν) = lpNorm (fun a => lpNorm (fun x => u (a, x)) 2 ν) 2 μ := by
  have heq : eLpNorm u 2 (μ.prod ν) =
      eLpNorm (fun a => lpNorm (fun x => u (a, x)) 2 ν) 2 μ := by
    apply ENNReal.rpow_left_injective (show (2 : ℝ) ≠ 0 by norm_num)
    change eLpNorm u 2 (μ.prod ν) ^ (2 : ℝ) =
      eLpNorm (fun a => lpNorm (fun x => u (a, x)) 2 ν) 2 μ ^ (2 : ℝ)
    rw [eLpNorm_two_rpow_two hu.aestronglyMeasurable, eLpNorm_two_rpow_two htime.aestronglyMeasurable]
    have hm : Measurable (fun z => ‖u z‖ₑ ^ (2 : ℝ)) :=
      ENNReal.continuous_rpow_const.measurable.comp hu.eNorm
    rw [lintegral_prod _ hm.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hslice] with a ha
    rw [← eLpNorm_two_rpow_two ha.aestronglyMeasurable, Real.eNorm_of_nonneg lpNorm_nonneg,
      lpNorm, ENNReal.ofReal_toReal ha.eLpNorm_ne_top]
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_, congrArg ENNReal.toReal heq⟩
  rw [heq]
  exact htime.eLpNorm_lt_top

/-- The full source estimate of Section 9.4 for the Fourier convolution scaled by `H⁻²`. The active
threshold cap is the schedule condition used to saturate the high-frequency weight. All source
memberships are joint in time and frequency, and the constant is twice the one in the mixed time
estimate. -/
theorem nonproduct_source_memLp_and_le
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
    let F₀ := fun a : ℝ => 100 * δ * a
    let W := sourcePlusWeight levels K Δ F₀ H C
    let G := fun z : ℝ × Space => (H z.1 ^ (-2 : ℝ)) • F z.1 z.2
    let ρ := μ.prod (volume : Measure Space)
    (∀ᵐ a ∂μ, ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a) →
    (∀ᵐ a ∂μ, Integrable (c a) ∧ MemLp (fun x => U a x • c a x) 2 volume ∧
      lpNorm (c a) 1 volume ≤ D ∧ lpNorm (fun x => U a x • c a x) 2 volume ≤ D * E a) →
    (∀ i, ∀ᵐ a ∂μ, Integrable (q i a) ∧ MemLp (fun x => V a x • q i a x) 2 volume) →
    (∀ i, MemLp (f i) 2 μ) → (∀ i, MemLp (g i) 2 μ) →
    (∀ i, lpNorm (f i) 2 μ ≤ B i) → (∀ i, lpNorm (g i) 2 μ ≤ B i) →
    (∀ i, ∀ᵐ a ∂μ, f i a ≤ B i) →
    (∀ᵐ a ∂μ, ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ)) →
    MemLp (sourceX0Profile H W G) 2 ρ ∧
      MemLp (sourceLowProfile H W G) 2 ρ ∧
      MemLp (sourceHighProfile H (sourceFullExponent levels Δ F₀) G) 2 ρ ∧
      sourceX ρ H (sourceFullExponent levels Δ F₀) W G ≤
        2 * (((((p : ℝ) + 1) ^ 4 * D) * ((l : ℝ) + 1)) *
          (⨆ a : Ioi t, nonproductWeight h δ l a) * ∏ i, B i) := by
  intro μ H E U V f g F F₀ W G ρ hΔ hcoeff hfields hf hg hf₂ hg₂ hfBound hcap
  have hH : Continuous H := by dsimp only [H]; fun_prop
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₁ (a : ℝ) (ha : 0 ≤ a) : H a ≤ 1 := by
    have he : Real.exp (-δ * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ.le ha))
    exact (mul_le_of_le_one_right hh.le he).trans hh₁
  have hae : ∀ᵐ a ∂μ, a ∈ Ioi t := ae_restrict_mem measurableSet_Ioi
  have hF₀ : Measurable F₀ := by dsimp only [F₀]; fun_prop
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : ℝ × Space =>
      ((List.ofFn (fun i => q i z.1)).foldl complexConvolution (c z.1)) z.2)
    simp_rw [List.ofFn_eq_map]
    exact measurable_foldl_complexConvolution (List.finRange l) hc (fun i _ => hq i)
  have hscale : Continuous (fun a => H a ^ (-2 : ℝ)) :=
    hH.rpow_const (fun a => Or.inl (hHpos a).ne')
  have hG : Measurable G := (hscale.measurable.comp measurable_fst).smul hF
  have hW : Measurable W :=
    measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C
      hactive hF₀ hH.measurable
  have hj : Measurable (fun z : ℝ × Space => japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hd₄ : Measurable (fun z : ℝ × Space => d4 (H z.1) (japaneseBracket z.2)) :=
    measurable_const.add ((((hH.measurable.comp measurable_fst).pow_const 5).mul hj).pow_const 4)
  have hT : Continuous (sourceTimeWeight H) := by
    unfold sourceTimeWeight
    exact ((hH.inv₀ (fun a => (hHpos a).ne')).log
      (fun a => inv_ne_zero (hHpos a).ne')).rpow_const
      (fun _ => Or.inr (by norm_num))
  let P := sourceD4Profile H W G
  have hP : Measurable P :=
    (hT.measurable.comp measurable_fst).smul ((hW.mul hd₄).smul hG)
  have hspatial : ∀ᵐ a ∂μ, MemLp (fun x => U a x • F a x) 2 volume := by
    filter_upwards [hae, hΔ, hcoeff, ae_all_iff.mpr hfields] with a ha hΔa hca hqa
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
    exact (threshold_weighted_spatial_product_with_coefficient hcard hp hC hh hh₁ hδ.le
      (ht.trans ha.le) hK hgap hΔa hca.1 hca.2.1 hinputs).2.2.2.1
  let k := fun a => sourceTimeWeight H a * H a ^ (-2 : ℝ)
  have hPslice (a : ℝ) : (fun x => P (a, x)) = k a • (fun x => U a x • F a x) := by
    funext x
    change sourceTimeWeight H a • (U a x) • (H a ^ (-2 : ℝ)) • F a x =
      k a • (U a x) • F a x
    simp only [← mul_smul, k]
    rw [← mul_assoc, mul_right_comm (sourceTimeWeight H a)]
  have hPslice_mem : ∀ᵐ a ∂μ, MemLp (fun x => P (a, x)) 2 volume :=
    hspatial.mono fun a ha => by rw [hPslice]; exact ha.const_smul (k a)
  let Y := fun a => Real.log (1 / H a) ^ (1 / 4 : ℝ) * H a ^ (-2 : ℝ) *
    lpNorm (fun x => U a x • F a x) 2 volume
  have hslice_norm : (fun a => lpNorm (fun x => P (a, x)) 2 volume) =ᵐ[μ] Y := by
    filter_upwards [hae] with a ha
    have hlog : 0 ≤ Real.log (H a)⁻¹ :=
      Real.log_nonneg ((one_le_inv₀ (hHpos a)).2 (hH₁ a (ht.trans ha.le)))
    have hk : 0 ≤ k a :=
      mul_nonneg (Real.rpow_nonneg hlog _) (Real.rpow_nonneg (hHpos a).le _)
    change lpNorm (fun x => P (a, x)) 2 volume = Y a
    rw [hPslice, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hk]
    simp only [Y, k, sourceTimeWeight, one_div]
  obtain ⟨hY, hYbound⟩ := nonproduct_time_memLp_and_lpNorm_le
    hh hh₁ hδ ht hC hD hl hlp hK hgap hactive hc hq hΔ hcoeff hfields hf hg hf₂ hg₂ hfBound
  obtain ⟨hPmem, hPnorm⟩ := memLp_prod_two_and_lpNorm_eq_of_slice hP hPslice_mem
    (MemLp.ae_eq hslice_norm.symm (show MemLp Y 2 μ from hY))
  have hH_ae : ∀ᵐ a ∂μ, 0 < H a ∧ H a ≤ 1 :=
    hae.mono fun a ha => ⟨hHpos a, hH₁ a (ht.trans ha.le)⟩
  have hK_ae : ∀ᵐ a ∂μ, ∀ i ∈ levels a, C⁻¹ * K i ≤ (H a)⁻¹ := by
    filter_upwards [hH_ae, hcap] with a ha hKa i hi
    exact source_threshold_le_inv_of_le_log_rpow hC ha.1 ha.2 (hKa i hi)
  have hfst : QuasiMeasurePreserving Prod.fst ρ μ := Measure.quasiMeasurePreserving_fst
  obtain ⟨h0, hhigh, hX⟩ := sourceX_le_two_of_memLp_d4 levels K Δ C hH.measurable hF₀
    hactive hG.aestronglyMeasurable (hfst.ae hH_ae) (hfst.ae hK_ae) hPmem
  refine ⟨h0, memLp_sourceLowProfile hH.measurable h0, hhigh, hX.trans ?_⟩
  change 2 * lpNorm P 2 ρ ≤ _
  rw [hPnorm, show lpNorm _ 2 μ = lpNorm Y 2 μ from
    congrArg ENNReal.toReal (eLpNorm_congr_ae hslice_norm)]
  exact mul_le_mul_of_nonneg_left hYbound (by norm_num)

end NLW
