module

public import NLW.Scalar.AnnularSeparation
public import NLW.Scalar.AnnularTail
public import NLW.Scalar.LevelReconstruction
public import NLW.Scalar.WeylCompose

import NLW.Scalar.ThresholdMonotone
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separated annular Weyl operators

A frequency support condition on the symbol becomes a midpoint condition on
its Fourier kernel. The bad output set of a level lies below the enlarged
annulus for that level and for every higher cutoff.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ENNReal ContDiff

local notation "norm₂" => (fun f : Space → ℂ ↦ lpNorm f 2 volume)

/-- The Fourier Weyl action written as an integral in the input frequency. -/
theorem weylFourierOp_eq_integral_midpoint (q : Space → Space → ℂ) (u : Space → ℂ)
    (ξ : Space) :
    weylFourierOp volume q u ξ = ∫ η, q (ξ - η) ((1 / 2 : ℝ) • (ξ + η)) * u η := by
  unfold weylFourierOp
  rw [← integral_sub_left_eq_self
    (fun η ↦ q (ξ - η) ((1 / 2 : ℝ) • (ξ + η)) * u η) volume ξ]
  apply integral_congr_ae
  filter_upwards [] with η
  rw [sub_sub_cancel]
  congr 2
  rw [smul_add, smul_sub, ← add_sub_assoc, ← add_smul]
  norm_num

/-- Projecting to a measurable low output region gives an arbitrary power of
the scale for Weyl symbols supported in the inner annulus. The constant is
fixed by the spatial support, annulus and differentiation orders. -/
theorem memLp_low_output_weyl {S : Set Space} (hS : IsCompact S)
    {K C : ℝ} (hK : 0 < K) (hC : 1 ≤ C) {s t m d : ℕ} (hd : s + t + m + 5 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B : ℝ}, 0 < H → 0 ≤ B →
      ∀ {E : Set Space}, MeasurableSet E →
      (∀ ξ ∈ E, H * japaneseBracket ξ < K / (2 * C)) →
      ∀ {q : Space → Space → ℂ}, Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S) →
      (∀ y z, z ∉ annularBand H K C → q y z = 0) →
      (∀ k ≤ 2 * d, ∀ y z,
        ‖iteratedFDeriv ℝ k (fun x ↦ q x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {u : Space → ℂ}, Measurable u →
      MemLp (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) 2 volume →
      let v := E.indicator (fun ξ ↦ japaneseBracket ξ ^ t •
        weylFourierOp volume (windowSpatialFourier q) u ξ)
      (∀ᵐ ξ ∂(volume : Measure Space), ξ ∈ E →
        Integrable (fun η ↦ windowSpatialFourier q (ξ - η) ((1 / 2 : ℝ) • (ξ + η)) * u η)) ∧
      MemLp v 2 volume ∧
        norm₂ v ≤ D * B * H ^ m *
          norm₂ (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) := by
  obtain ⟨D, hD, htail⟩ := memLp_localizedWeylFourierKernel hS hK hC hd
  refine ⟨D, hD, ?_⟩
  intro H B hH hB E hE hlow q hq hqd hqs hfreq hb u hu hu₂ v
  let χ : Space → Space → ℂ := fun ξ η ↦
    E.indicator (fun _ ↦ (1 : ℂ)) ξ *
    (annularBand H K C).indicator (fun _ ↦ (1 : ℂ)) ((1 / 2 : ℝ) • (ξ + η))
  have hmid : Measurable (fun p : Space × Space ↦ (1 / 2 : ℝ) • (p.1 + p.2)) :=
    (continuous_const_smul (1 / 2 : ℝ)).measurable.comp (measurable_fst.add measurable_snd)
  have hχ : Measurable (Function.uncurry χ) :=
    ((measurable_const.indicator hE).comp measurable_fst).mul
      ((measurable_const.indicator (measurableSet_annularBand H K C)).comp hmid)
  have hχ₁ (ξ η : Space) : ‖χ ξ η‖ ≤ 1 := by
    by_cases hx : ξ ∈ E
    · by_cases hm : (1 / 2 : ℝ) • (ξ + η) ∈ annularBand H K C
      · simp only [χ, indicator_of_mem hx, indicator_of_mem hm, mul_one, norm_one, le_refl]
      · simp only [χ, indicator_of_notMem hm, mul_zero, norm_zero, zero_le_one]
    · simp only [χ, indicator_of_notMem hx, zero_mul, norm_zero, zero_le_one]
  have hsep (ξ η : Space) (h : χ ξ η ≠ 0) : AnnularlySeparated H K C ξ η := by
    have hx : ξ ∈ E := by
      by_contra hx
      exact h (by simp only [χ, indicator_of_notMem hx, zero_mul])
    have hm : (1 / 2 : ℝ) • (ξ + η) ∈ annularBand H K C := by
      by_contra hm
      exact h (by simp only [χ, indicator_of_notMem hm, mul_zero])
    exact Or.inr (Or.inr ⟨hm, Or.inl fun hξ ↦ (not_lt_of_ge hξ.1) (hlow ξ hx)⟩)
  obtain ⟨hi, hm, hn⟩ := htail hH hB hχ hχ₁ hsep hq hqd hqs hb hu hu₂
  have hkernel (ξ : Space) (hx : ξ ∈ E) (η : Space) :
      localizedWeylFourierKernel χ q ξ η =
        windowSpatialFourier q (ξ - η) ((1 / 2 : ℝ) • (ξ + η)) := by
    by_cases hz : (1 / 2 : ℝ) • (ξ + η) ∈ annularBand H K C
    · simp only [localizedWeylFourierKernel, χ, indicator_of_mem hx,
        indicator_of_mem hz, one_mul]
    · have hzero : (fun y ↦ q y ((1 / 2 : ℝ) • (ξ + η))) = 0 :=
        funext fun y ↦ hfreq y _ hz
      simp only [localizedWeylFourierKernel, χ, indicator_of_notMem hz, mul_zero,
        windowSpatialFourier, hzero, Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero]
  have heq : (fun ξ ↦ japaneseBracket ξ ^ t •
      ∫ η, localizedWeylFourierKernel χ q ξ η * u η) = v := by
    funext ξ
    by_cases hx : ξ ∈ E
    · rw [show v ξ = japaneseBracket ξ ^ t •
          weylFourierOp volume (windowSpatialFourier q) u ξ from indicator_of_mem hx _,
        weylFourierOp_eq_integral_midpoint]
      congr 1
      simp only [hkernel ξ hx]
    · simp [v, localizedWeylFourierKernel, χ, hx]
  refine ⟨?_, heq ▸ hm, heq ▸ hn⟩
  filter_upwards [hi] with ξ hξ hx
  simpa only [hkernel ξ hx] using hξ

private theorem mul_output_bound {a : Space → ℝ} {c : ℝ} {v : Space → ℂ}
    (ha : Measurable a) (hc : 0 ≤ c) (hb : ∀ ξ, 0 ≤ a ξ ∧ a ξ ≤ c)
    (hv : MemLp v 2 volume) :
    MemLp (fun ξ ↦ a ξ • v ξ) 2 volume ∧
      norm₂ (fun ξ ↦ a ξ • v ξ) ≤ c * norm₂ v := by
  have hcmem : MemLp (c • v) 2 volume := hv.const_smul c
  have hnorm (ξ : Space) : ‖a ξ • v ξ‖ ≤ ‖(c • v) ξ‖ := by
    change ‖a ξ • v ξ‖ ≤ ‖c • v ξ‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hb ξ).1, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hb ξ).2 (norm_nonneg _)
  refine ⟨hcmem.of_le (ha.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (ae_of_all _ hnorm), ?_⟩
  have h := lpNorm_mono_real hcmem.norm hnorm
  rwa [lpNorm_norm hcmem.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg hc] at h

private theorem one_le_log_inv_of_small {H : ℝ} (hH : 0 < H)
    (hsmall : H ≤ Real.exp (-1)) : 1 ≤ Real.log H⁻¹ := by
  have h := Real.log_le_log hH hsmall
  rw [Real.log_exp] at h
  rw [Real.log_inv]
  linarith only [h]

/-- A spatially constant part of a Weyl symbol acts as a diagonal
multiplier. If its frequency profile vanishes below the cutoff threshold,
it contributes zero on the bad output set, including for the next cutoff. -/
theorem levelBadOutput_add_high_multiplier {n i j : ℕ} {K Δ : ℕ → ℝ} {F₀ C H L : ℝ}
    (hj : j ≤ n) (hji : j ≤ i) (hK : Monotone K) (hC : 0 < C) (hΔ : ∀ l, 0 ≤ Δ l)
    {a u v : Space → ℂ} (ha : ∀ ξ, H * japaneseBracket ξ < K i / C → a ξ = 0) :
    let Fplus := fun ξ ↦ Real.log
      (thresholdWeightPlus (Finset.Icc 1 n) K Δ F₀ C H (japaneseBracket ξ))
    let F := F₀ + ∑ l ∈ Finset.Icc 1 j, Δ l
    levelBadOutput L F Fplus (fun ξ ↦ v ξ + a ξ * u ξ) = levelBadOutput L F Fplus v := by
  intro Fplus F
  funext ξ
  by_cases hx : Fplus ξ < F
  · have hlow := (level_bad_output_below_threshold hj hK hC hΔ hx).2
    have hz := ha ξ (hlow.trans_le (div_le_div_of_nonneg_right (hK hji) hC.le))
    simp [levelBadOutput, levelWeightedOutput, hx, hz]
  · simp [levelBadOutput, hx]

/-- One separated bad-output term of Section 9.2 with the actual level weights and any measurable
output multiplier in `[0,1]`, including velocity saturation. The linear estimate with `k = 3`
supplies the reconstruction bound. The squared estimate with `k = 1` gives an `H²` gain directly. -/
theorem memLp_levelBadOutput_weyl {S : Set Space} (hS : IsCompact S)
    {n i : ℕ} {K : ℕ → ℝ} {C : ℝ} (hK : Monotone K) (hiK : 0 < K i)
    (hC : 2 ≤ C) {s t k d : ℕ} (hd : s + t + (n + 2 + k) + 5 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ : ℝ}, 0 < H → H ≤ Real.exp (-1) → 0 ≤ B →
      ∀ {j : ℕ}, j ≤ n → j ≤ i →
      ∀ {Δ : ℕ → ℝ}, (∀ l, 0 ≤ Δ l) →
      (∀ l ∈ Finset.Icc 1 n, Δ l ≤ Real.log H⁻¹ / 32) →
      ∀ {q : Space → Space → ℂ}, Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S) →
      (∀ y z, z ∉ annularBand H (K i) (C / 2) → q y z = 0) →
      (∀ l ≤ 2 * d, ∀ y z,
        ‖iteratedFDeriv ℝ l (fun x ↦ q x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {w w' U u : Space → ℂ}, Measurable u →
      MemLp (fun ξ ↦ annularTailPlus (Finset.Icc 1 n) K Δ F₀ C H ξ •
        (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity (Finset.Icc 1 n) K Δ F₀ C H ξ • w' ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 n) K Δ F₀ C H ξ • U ξ) 2 volume →
      MemLp (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) 2 volume →
      norm₂ (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) ≤ annularTailMass w w' U →
      ∀ {a : Space → ℝ}, Measurable a → (∀ ξ, 0 ≤ a ξ ∧ a ξ ≤ 1) →
      let Fplus := fun ξ ↦ Real.log
        (thresholdWeightPlus (Finset.Icc 1 n) K Δ F₀ C H (japaneseBracket ξ))
      let F := F₀ + ∑ l ∈ Finset.Icc 1 j, Δ l
      let v := levelBadOutput (Real.log H⁻¹) F Fplus (fun ξ ↦
        a ξ • (japaneseBracket ξ ^ t • weylFourierOp volume (windowSpatialFourier q) u ξ))
      let X := annularTailX (Finset.Icc 1 n) K Δ F₀ C H w w'
      let Y := annularTailY (Finset.Icc 1 n) K Δ F₀ C H U
      MemLp v 2 volume ∧ (norm₂ v ≤ 2 * D * B * H ^ k * (X + Y)) ∧
        norm₂ v ^ 2 ≤ 8 * (D * B) ^ 2 * H ^ (2 * k) * (X ^ 2 + Y ^ 2) := by
  have hC' : 1 ≤ C / 2 := by linarith only [hC]
  have hC₀ : 0 < C := by linarith only [hC]
  obtain ⟨D, hD, htail⟩ := memLp_low_output_weyl hS hiK hC' hd
  refine ⟨D, hD, ?_⟩
  intro H B F₀ hH hsmall hB j hj hji Δ hΔ hcap q hq hqd hqs hfreq hb
    w w' U u hu hw hw' hU hu₂ huMass a ha ha₁ Fplus F v X Y
  let E : Set Space := {ξ | Fplus ξ < F}
  have hFp : Measurable Fplus :=
    Real.measurable_log.comp
      ((measurable_thresholdWeight (Finset.Icc 1 n) K Δ F₀ C⁻¹ H).comp
        lipschitzWith_japaneseBracket.continuous.measurable)
  have hE : MeasurableSet E := measurableSet_lt hFp measurable_const
  have hlow (ξ : Space) (hx : ξ ∈ E) : H * japaneseBracket ξ < K i / (2 * (C / 2)) := by
    have h := (level_bad_output_below_threshold hj hK hC₀ hΔ hx).2
    rw [show 2 * (C / 2) = C by ring]
    exact h.trans_le (div_le_div_of_nonneg_right (hK hji) hC₀.le)
  obtain ⟨_, hm, hn⟩ := htail hH hB hE hlow hq hqd hqs hfreq hb hu hu₂
  let b : Space → ℝ := fun ξ ↦ (Real.log H⁻¹) ^ (-1 / 4 : ℝ) * Real.exp (-Fplus ξ) * a ξ
  have hbMeas : Measurable b :=
    (measurable_const.mul (Real.measurable_exp.comp hFp.neg)).mul ha
  have hlog := one_le_log_inv_of_small hH hsmall
  have hpow₀ : 0 ≤ (Real.log H⁻¹) ^ (-1 / 4 : ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans hlog) _
  have hpow₁ : (Real.log H⁻¹) ^ (-1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog (by norm_num)
  have hbBound (ξ : Space) : 0 ≤ b ξ ∧ b ξ ≤ Real.exp (-F₀) := by
    have hbase : F₀ ≤ Fplus ξ := by
      dsimp only [Fplus, thresholdWeightPlus, thresholdWeight]
      rw [Real.log_exp]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ hΔ l)
    exact ⟨mul_nonneg (mul_nonneg hpow₀ (Real.exp_pos _).le) (ha₁ ξ).1,
      (mul_le_of_le_one_right (mul_nonneg hpow₀ (Real.exp_pos _).le) (ha₁ ξ).2).trans
        ((mul_le_of_le_one_left (Real.exp_pos _).le hpow₁).trans
          (Real.exp_le_exp.mpr (neg_le_neg hbase)))⟩
  obtain ⟨hv, hvBound⟩ := mul_output_bound hbMeas (Real.exp_pos _).le hbBound hm
  have heq : (fun ξ ↦ b ξ • E.indicator (fun ζ ↦ japaneseBracket ζ ^ t •
      weylFourierOp volume (windowSpatialFourier q) u ζ) ξ) = v := by
    funext ξ
    by_cases hx : Fplus ξ < F
    · simp [v, levelBadOutput, levelWeightedOutput, b, E, hx, mul_assoc]
    · simp [v, levelBadOutput, b, E, hx]
  rw [heq] at hv hvBound
  have hF := (annular_tail_reweight (levels := Finset.Icc 1 n) k hH hsmall
    (le_refl F₀) hcap hw hw' hU).2.2.2
  have hcard : (Finset.Icc 1 n).card = n := by simp [Nat.card_Icc]
  rw [hcard] at hF
  have hlinear : norm₂ v ≤ 2 * D * B * H ^ k * (X + Y) := by
    refine hvBound.trans ?_
    calc
      _ ≤ Real.exp (-F₀) * (D * B * H ^ (n + 2 + k) * annularTailMass w w' U) :=
        mul_le_mul_of_nonneg_left
          (hn.trans (mul_le_mul_of_nonneg_left huMass (by positivity))) (Real.exp_pos _).le
      _ = (D * B) * (Real.exp (-F₀) * H ^ (n + 2 + k) * annularTailMass w w' U) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hF (mul_nonneg hD hB)).trans_eq (by
        change (D * B) * (2 * H ^ k * (X + Y)) = _
        ring)
  refine ⟨hv, hlinear, ?_⟩
  calc
    _ ≤ (2 * D * B * H ^ k * (X + Y)) ^ 2 :=
      pow_le_pow_left₀ lpNorm_nonneg hlinear 2
    _ = (4 * (D * B) ^ 2 * H ^ (2 * k)) * (X + Y) ^ 2 := by
      rw [Nat.mul_comm 2 k, pow_mul]
      ring
    _ ≤ (4 * (D * B) ^ 2 * H ^ (2 * k)) * (2 * (X ^ 2 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (X - Y)]) (by positivity)
    _ = _ := by ring

/-- Two time weights and a reciprocal loss through order fourteen leave a
quadratic `H²` gain for a separated Weyl term paired with unweighted data.
The constant is chosen from the compact support, the annulus and the orders
before the scale, time weights and symbol derivative bound. -/
theorem annular_weyl_quadratic_tail {S : Set Space} (hS : IsCompact S)
    {K₀ C₀ : ℝ} (hK₀ : 0 < K₀) (hC₀ : 1 ≤ C₀) {n s t d : ℕ}
    (hd : s + t + (2 * n + 20) + 5 ≤ d) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H B F₀ F G C : ℝ}, 0 < H → H ≤ Real.exp (-1) → 0 ≤ B → F₀ ≤ F → F₀ ≤ G →
      ∀ {levels : Finset ℕ}, levels.card = n →
      ∀ {K Δ : ℕ → ℝ}, (∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32) →
      ∀ {χ q : Space → Space → ℂ}, Measurable (Function.uncurry χ) →
      (∀ ξ η, ‖χ ξ η‖ ≤ 1) →
      (∀ ξ η, χ ξ η ≠ 0 → AnnularlySeparated H K₀ C₀ ξ η) →
      Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * d : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S) →
      (∀ l ≤ 2 * d, ∀ y z,
        ‖iteratedFDeriv ℝ l (fun x ↦ q x z) y‖ ≤ B * H ^ (-(d : ℤ))) →
      ∀ {w w' U u g : Space → ℂ}, Measurable u →
      MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
        (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • w' ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
      MemLp (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) 2 volume →
      MemLp g 2 volume →
      norm₂ (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) ≤ annularTailMass w w' U →
      norm₂ g ≤ annularTailMass w w' U →
      ∀ {loss : ℕ}, loss ≤ 14 →
      let v := fun ξ ↦ japaneseBracket ξ ^ t •
        ∫ η, localizedWeylFourierKernel χ q ξ η * u η
      MemLp v 2 volume ∧
        Real.exp (-F) * Real.exp (-G) * (H ^ loss)⁻¹ * (∫ ξ, ‖v ξ‖ * ‖g ξ‖) ≤
          8 * D * B * H ^ 2 * (annularTailX levels K Δ F₀ C H w w' ^ 2 +
            annularTailY levels K Δ F₀ C H U ^ 2) := by
  obtain ⟨D, hD, htail⟩ := memLp_localizedWeylFourierKernel hS hK₀ hC₀ hd
  refine ⟨D, hD, ?_⟩
  intro H B F₀ F G C hH hsmall hB hF hG levels hcard K Δ hcap
    χ q hχ hχ₁ hsep hq hqd hqs hb w w' U u g hu hw hw' hU hu₂ hg huMass hgMass loss hloss v
  obtain ⟨_, hv, hvNorm⟩ := htail hH hB hχ hχ₁ hsep hq hqd hqs hb hu hu₂
  change MemLp v 2 volume at hv
  have hquad := annular_tail_weighted_quadratic hloss hH hsmall hF hG hcap hw hw' hU
  rw [hcard] at hquad
  have hM : 0 ≤ annularTailMass w w' U := lpNorm_nonneg.trans hgMass
  have hCS : (∫ ξ, ‖v ξ‖ * ‖g ξ‖) ≤ norm₂ v * norm₂ g := by
    have hp : (2 : ℝ).HolderConjugate 2 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hp₂ : ENNReal.ofReal 2 = 2 := by norm_num
    have hv₂ : MemLp v (ENNReal.ofReal 2) volume := hp₂.symm ▸ hv
    have hg₂ : MemLp g (ENNReal.ofReal 2) volume := hp₂.symm ▸ hg
    have h := integral_mul_norm_le_Lp_mul_Lq hp hv₂ hg₂
    change (∫ ξ, ‖v ξ‖ * ‖g ξ‖) ≤ lpNorm v 2 volume * lpNorm g 2 volume
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hv.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hg.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, one_div] using h
  refine ⟨hv, ?_⟩
  calc
    _ ≤ (Real.exp (-F) * Real.exp (-G) * (H ^ loss)⁻¹) * (norm₂ v * norm₂ g) :=
      mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ (Real.exp (-F) * Real.exp (-G) * (H ^ loss)⁻¹) *
          ((D * B * H ^ (2 * n + 20) * annularTailMass w w' U) * annularTailMass w w' U) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul
        (hvNorm.trans (mul_le_mul_of_nonneg_left huMass (by positivity)))
        hgMass lpNorm_nonneg (by positivity)
    _ = (D * B) * (Real.exp (-F) * Real.exp (-G) * H ^ (2 * n + 20) *
          (H ^ loss)⁻¹ * annularTailMass w w' U ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hquad (mul_nonneg hD hB)).trans_eq (by ring)

end NLW
