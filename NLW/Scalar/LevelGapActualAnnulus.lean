module

public import NLW.Scalar.LevelPhysicalGapEnergy

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Annular localization of physical gap products

The cut is made in the sum of the absolute Fourier shifts. This controls both
outside frequencies even when the two shifts almost cancel.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "sh" => (fun p : Space × Space ↦ ‖Prod.fst p‖ + ‖Prod.snd p‖)

private theorem norm_half_smul_le' (z : Space) : ‖(1 / 2 : ℝ) • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith only [norm_nonneg z]

/-- If the common midpoint or either product midpoint belongs to the physical
annulus, both endpoints belong to the enlarged physical annulus for small total shift. -/
theorem weyl_product_endpoints_mem_enlargedAnnularBand {H K C : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C) (p : Space × Space) (y : Space)
    (hsmall : sh p < (K / (2 * C)) / H)
    (hsupp : y ∈ annularBand H K C ∨
      y + (1 / 2 : ℝ) • p.2 ∈ annularBand H K C ∨
      y - (1 / 2 : ℝ) • p.1 ∈ annularBand H K C) :
    y - (1 / 2 : ℝ) • (p.1 + p.2) ∈ enlargedAnnularBand H K C ∧
      y + (1 / 2 : ℝ) • (p.1 + p.2) ∈ enlargedAnnularBand H K C := by
  have close (v z : Space) (hv : v ∈ annularBand H K C) (hd : ‖v - z‖ ≤ sh p) :
      z ∈ enlargedAnnularBand H K C := by
    by_contra hn
    have hgap := annular_gap_le_norm_sub hH hK hC hv hn
    exact (not_lt_of_ge hgap) ((mul_le_mul_of_nonneg_left hd hH.le).trans_lt
      ((mul_comm H _).trans_lt ((lt_div_iff₀ hH).mp hsmall)))
  have hs : ‖(1 / 2 : ℝ) • (p.1 + p.2)‖ ≤ sh p :=
    (norm_half_smul_le' _).trans (norm_add_le _ _)
  have hhalf (z : Space) : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
    rw [← add_smul]
    norm_num
  rcases hsupp with h | h | h
  · exact ⟨close _ _ h (by rwa [sub_sub_cancel]), close _ _ h (by rwa [sub_add_cancel_left, norm_neg])⟩
  · constructor
    · apply close _ _ h
      have he : y + (1 / 2 : ℝ) • p.2 - (y - (1 / 2 : ℝ) • (p.1 + p.2)) =
          (1 / 2 : ℝ) • p.1 + p.2 := by
        rw [smul_add]
        conv_rhs => rw [← hhalf p.2]
        abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (norm_half_smul_le' p.1) le_rfl)
    · apply close _ _ h
      have he : y + (1 / 2 : ℝ) • p.2 - (y + (1 / 2 : ℝ) • (p.1 + p.2)) =
          -((1 / 2 : ℝ) • p.1) := by rw [smul_add]; abel
      rw [he, norm_neg]
      exact (norm_half_smul_le' p.1).trans (le_add_of_nonneg_right (norm_nonneg p.2))
  · constructor
    · apply close _ _ h
      have he : y - (1 / 2 : ℝ) • p.1 - (y - (1 / 2 : ℝ) • (p.1 + p.2)) =
          (1 / 2 : ℝ) • p.2 := by rw [smul_add]; abel
      rw [he]
      exact (norm_half_smul_le' p.2).trans (le_add_of_nonneg_left (norm_nonneg p.1))
    · apply close _ _ h
      have he : y - (1 / 2 : ℝ) • p.1 - (y + (1 / 2 : ℝ) • (p.1 + p.2)) =
          -(p.1 + (1 / 2 : ℝ) • p.2) := by
        rw [smul_add]
        conv_rhs => rw [← hhalf p.1]
        abel
      rw [he, norm_neg]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_half_smul_le' p.2))

private theorem pair_integrable_ae {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {a : Space × Space → Space → ℂ} {B : Space × Space → ℝ}
    (ha : Measurable (Function.uncurry a)) (hB : Measurable B) (hi : Integrable B (μ.prod ν))
    (hd : ∀ p y, ‖a p y‖ ≤ B p) (u : L²) :
    ∀ᵐ x ∂(volume : Measure Space), Integrable (fun p : Space × Space ↦
      a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u (x - (p.1 + p.2))) (μ.prod ν) := by
  have hM : Measurable (fun xp : Space × (Space × Space) ↦
      (xp.2, xp.1 - (1 / 2 : ℝ) • (xp.2.1 + xp.2.2))) := by fun_prop
  have hS : Measurable (fun xp : Space × (Space × Space) ↦ xp.1 - (xp.2.1 + xp.2.2)) := by
    fun_prop
  exact (memLp_integral_of_norm_le_parametric_shift (g := ⇑u)
    (K := fun x p ↦ a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u (x - (p.1 + p.2)))
    (measurable_fst.add measurable_snd)
    ((ha.comp hM).mul ((Lp.stronglyMeasurable u).measurable.comp hS))
    hB hi (fun p ↦ (norm_nonneg _).trans (hd p 0))
    (Lp.stronglyMeasurable u).measurable (Lp.memLp u) (fun x p ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hd _ _) (norm_nonneg _))).1

/-- The sharp Fourier projection onto a measurable set, acting on square-integrable data. -/
def levelGapFrequencyProjection {J : Set Space} (hJ : MeasurableSet J) (u : L²) : L² :=
  ((Lp.memLp u).indicator hJ.nullMeasurableSet).toLp (J.indicator (⇑u))

private theorem levelGapFrequencyProjection_ae {J : Set Space} (hJ : MeasurableSet J) (u : L²) :
    levelGapFrequencyProjection hJ u =ᵐ[volume] J.indicator (⇑u) :=
  ((Lp.memLp u).indicator hJ.nullMeasurableSet).coeFn_toLp

/-- The Fourier-side projection used in the product estimates is the transform
of the physical enlarged-annulus projection. -/
theorem levelGapFrequencyProjection_fourierTransform (C H K : ℝ) (u : L²) :
    levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
        (Lp.fourierTransformₗᵢ Space ℂ u) =
      Lp.fourierTransformₗᵢ Space ℂ (enlargedThresholdProjection C H K u) := by
  apply Lp.ext
  have h := levelGapFrequencyProjection_ae (measurableSet_enlargedAnnularBand H K C)
    (Lp.fourierTransformₗᵢ Space ℂ u)
  filter_upwards [h, fourierTransform_enlargedThresholdProjection_ae C H K u] with ξ h₁ h₂
  rw [h₁, h₂]
  change (enlargedAnnularBand H K C).indicator _ ξ =
    (((enlargedAnnularBand H K C).indicator (fun _ ↦ 1) ξ : ℝ) : ℂ) • _
  by_cases hξ : ξ ∈ enlargedAnnularBand H K C
  · rw [indicator_of_mem hξ, indicator_of_mem hξ, Complex.ofReal_one, one_smul]
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, Complex.ofReal_zero, zero_smul]

/-- A product defect with an annular midpoint anchor splits at the absolute shift
threshold. Every extra shift moment gives a power of the scale on the separated part.
The local part acts on the enlarged projection on both sides of the pairing. -/
theorem exists_level_gap_annular_split {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H K C : ℝ} (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C)
    {a : Space × Space → Space → ℂ} {B : Space × Space → ℝ}
    (ha : Measurable (Function.uncurry a)) (hB : Measurable B)
    (hi : Integrable B (μ.prod ν)) (hbound : ∀ p y, ‖a p y‖ ≤ H * B p)
    (hsupp : ∀ p y, a p y ≠ 0 → y ∈ annularBand H K C ∨
      y + (1 / 2 : ℝ) • p.2 ∈ annularBand H K C ∨
      y - (1 / 2 : ℝ) • p.1 ∈ annularBand H K C) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    ∃ R E : L² →L[ℂ] L²,
      (∀ u : L², (R u + E u : L²) =ᵐ[volume] weylPairIntegral μ ν a u) ∧
      (∀ u v : L², ⟪v, R u⟫_ℂ = ⟪P v, R (P u)⟫_ℂ) ∧
      ‖R‖ ≤ H * ∫ p, B p ∂(μ.prod ν) ∧
      ∀ n : ℕ, Integrable (fun p ↦ sh p ^ n * B p) (μ.prod ν) →
        ‖E‖ ≤ H * (H / (K / (2 * C))) ^ n * ∫ p, sh p ^ n * B p ∂(μ.prod ν) := by
  intro P
  let ρ := K / (2 * C)
  let far := {p : Space × Space | ρ / H ≤ sh p}
  let J := enlargedAnnularBand H K C
  let r (p : Space × Space) (y : Space) := farᶜ.indicator (fun s ↦ a s y) p
  let e (p : Space × Space) (y : Space) := far.indicator (fun s ↦ a s y) p
  let D (p : Space × Space) := H * B p
  have hJ : MeasurableSet J := measurableSet_enlargedAnnularBand H K C
  have hρ : 0 < ρ := div_pos hK (mul_pos (by norm_num) (zero_lt_one.trans_le hC))
  have hsh : Measurable sh := measurable_fst.norm.add measurable_snd.norm
  have hfar : MeasurableSet far := measurableSet_le measurable_const hsh
  have hD : Measurable D := measurable_const.mul hB
  have hDi : Integrable D (μ.prod ν) := hi.const_mul _
  have hD₀ (p) : 0 ≤ D p := (norm_nonneg _).trans (hbound p 0)
  have hr : Measurable (Function.uncurry r) := ha.indicator (hfar.compl.preimage measurable_fst)
  have he : Measurable (Function.uncurry e) := ha.indicator (hfar.preimage measurable_fst)
  have hrB (p y) : ‖r p y‖ ≤ D p := by
    by_cases hp : p ∈ farᶜ
    · simpa only [r, indicator_of_mem hp] using hbound p y
    · simpa only [r, indicator_of_notMem hp, norm_zero] using hD₀ p
  have heB (p y) : ‖e p y‖ ≤ far.indicator D p := by
    by_cases hp : p ∈ far
    · simpa only [e, indicator_of_mem hp] using hbound p y
    · simp only [e, indicator_of_notMem hp, norm_zero, le_refl]
  obtain ⟨R, hR, hRn⟩ := exists_weyl_pair_integral_clm hr hD hDi hrB
  obtain ⟨E, hE, hEn⟩ := exists_weyl_pair_integral_clm he (hD.indicator hfar)
    (hDi.indicator hfar) heB
  have hrSupp (p y) (hp : r p y ≠ 0) :
      y - (1 / 2 : ℝ) • (p.1 + p.2) ∈ J ∧ y + (1 / 2 : ℝ) • (p.1 + p.2) ∈ J := by
    have hn : p ∈ farᶜ := by
      by_contra hn
      exact hp (indicator_of_notMem hn _)
    exact weyl_product_endpoints_mem_enlargedAnnularBand hH hK hC p y
      (lt_of_not_ge hn) (hsupp _ _ (by simpa only [r, indicator_of_mem hn] using hp))
  refine ⟨R, E, ?_, ?_, by simpa only [D, integral_const_mul] using hRn, ?_⟩
  · intro u
    filter_upwards [hR u, hE u, Lp.coeFn_add (R u) (E u),
      pair_integrable_ae hr hD hDi hrB u,
      pair_integrable_ae he (hD.indicator hfar) (hDi.indicator hfar) heB u] with x hxR hxE hx hiR hiE
    rw [hx, Pi.add_apply, hxR, hxE, weylPairIntegral, weylPairIntegral, ← integral_add hiR hiE,
      weylPairIntegral]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ far
    · simp only [r, e, indicator_of_mem hp, indicator_of_notMem (show p ∉ farᶜ from not_not_intro hp),
        zero_mul, zero_add]
    · simp only [r, e, indicator_of_mem (show p ∈ farᶜ from hp), indicator_of_notMem hp,
        zero_mul, add_zero]
  · intro u v
    have hin (x : Space) (p : Space × Space) :
        x - (1 / 2 : ℝ) • (p.1 + p.2) - (1 / 2 : ℝ) • (p.1 + p.2) =
          x - (p.1 + p.2) := by module
    have hinsert : R u = R (P u) := by
      apply Lp.ext
      have heq := weyl_pair_integral_congr_ae (μ := μ) (ν := ν) (a := r)
        (Lp.stronglyMeasurable (P u)).measurable
        ((Lp.stronglyMeasurable u).measurable.indicator hJ)
        (levelGapFrequencyProjection_ae hJ u)
      filter_upwards [hR u, hR (P u), heq] with x hx hx' heqx
      rw [hx, hx', heqx, weylPairIntegral, weylPairIntegral]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      by_cases hp : r p (x - (1 / 2 : ℝ) • (p.1 + p.2)) = 0
      · simp only [hp, zero_mul]
      · have hm := (hrSupp _ _ hp).1
        rw [hin] at hm
        simp only [indicator_of_mem hm]
    have hout (x : Space) (hx : x ∉ J) : weylPairIntegral μ ν r u x = 0 := by
      unfold weylPairIntegral
      refine integral_eq_zero_of_ae (.of_forall fun p ↦ ?_)
      have hz : r p (x - (1 / 2 : ℝ) • (p.1 + p.2)) = 0 := by
        by_contra hn
        exact hx (by simpa only [sub_add_cancel] using (hrSupp _ _ hn).2)
      simp only [hz, zero_mul, Pi.zero_apply]
    rw [show R (P u) = R u from hinsert.symm, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hR u, levelGapFrequencyProjection_ae hJ v] with x hu hv
    by_cases hx : x ∈ J
    · rw [hv, indicator_of_mem hx]
    · rw [hu, hout x hx, inner_zero_right, inner_zero_right]
  · intro n hn
    refine hEn.trans ?_
    rw [← integral_const_mul]
    apply integral_mono (hDi.indicator hfar) (hn.const_mul _)
    intro p
    by_cases hp : p ∈ far
    · rw [indicator_of_mem hp]
      have ht : 1 ≤ H / ρ * sh p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ, one_mul, mul_comm H]
        exact (div_le_iff₀ hH).mp hp
      calc
        D p ≤ (H / ρ * sh p) ^ n * D p :=
          le_mul_of_one_le_left (hD₀ p) (one_le_pow₀ ht)
        _ = _ := by dsimp only [D]; rw [mul_pow]; ring
    · rw [indicator_of_notMem hp]
      have hBp := nonneg_of_mul_nonneg_right (hD₀ p) hH
      positivity

private theorem norm_product_increment (a b c d : ℂ) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  simpa only [norm_mul] using norm_add_le ((a - c) * b) (c * (b - d))

/-- A common-midpoint subtraction gains one power of the scale when one factor
has annular frequency support. The other factor can grow quadratically in the
scaled covector, as in either order of the physical Hill generator product. -/
theorem norm_level_gap_product_defect_le {H K C Q F : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hCK : 0 ≤ C * K) (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    {q f : Space → Space → ℂ} (p : Space × Space) (y : Space)
    (hq : ∀ x, ‖q p.1 x‖ ≤ Q * (1 + H * ‖x‖) ^ 2)
    (hf : ∀ x, ‖f p.2 x‖ ≤ F * (1 + H * ‖x‖) ^ 2)
    (hqLip : ∀ x y, ‖q p.1 x - q p.1 y‖ ≤ H * Q * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖)
    (hfLip : ∀ x y, ‖f p.2 x - f p.2 y‖ ≤ H * F * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖)
    (hsupp : (∀ x, q p.1 x ≠ 0 → x ∈ annularBand H K C) ∨
      (∀ x, f p.2 x ≠ 0 → x ∈ annularBand H K C)) :
    ‖weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y‖ ≤
      H * (Q * F * (2 + 2 * C * K) ^ 4 * (1 + sh p) ^ 5) := by
  let x := y + (1 / 2 : ℝ) • p.2
  let w := y - (1 / 2 : ℝ) • p.1
  let s := sh p
  let L := (2 + 2 * C * K) * (1 + s)
  change ‖q p.1 x * f p.2 w - q p.1 y * f p.2 y‖ ≤ _
  by_cases hz : q p.1 x * f p.2 w - q p.1 y * f p.2 y = 0
  · rw [hz, norm_zero]
    positivity
  have ha : x ∈ annularBand H K C ∨ y ∈ annularBand H K C ∨ w ∈ annularBand H K C := by
    rcases hsupp with h | h
    · by_cases hx : q p.1 x = 0
      · exact Or.inr (Or.inl (h _ (fun hy ↦ hz (by rw [hx, hy, zero_mul, zero_mul, sub_self]))))
      · exact Or.inl (h _ hx)
    · by_cases hw : f p.2 w = 0
      · exact Or.inr (Or.inl (h _ (fun hy ↦ hz (by rw [hw, hy, mul_zero, mul_zero, sub_self]))))
      · exact Or.inr (Or.inr (h _ hw))
  have hx : ‖x - y‖ ≤ ‖p.2‖ := by
    simpa only [x, add_sub_cancel_left] using norm_half_smul_le' p.2
  have hw : ‖w - y‖ ≤ ‖p.1‖ := by
    simpa only [w, sub_sub_cancel_left, norm_neg] using norm_half_smul_le' p.1
  have hdist : ‖x - w‖ ≤ s := by
    simpa only [s, add_comm ‖p.1‖, norm_sub_rev y w] using
      (norm_sub_le_norm_sub_add_norm_sub x y w).trans
        (add_le_add hx (by rwa [norm_sub_rev]))
  have hs₀ : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hanchor (v z : Space) (hv : v ∈ annularBand H K C) (hd : ‖z - v‖ ≤ s) :
      H * ‖z‖ ≤ C * K + s := by
    have hvt := (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket v) hH.le).trans hv.2
    have hdt := (mul_le_mul_of_nonneg_left hd hH.le).trans
      (mul_le_of_le_one_left hs₀ hH₁)
    have hnorm : ‖z‖ ≤ ‖z - v‖ + ‖v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z - v) v
    have ht := mul_le_mul_of_nonneg_left hnorm hH.le
    rw [mul_add] at ht
    linarith only [hvt, hdt, ht]
  have hx' : ‖x - y‖ ≤ s := hx.trans (le_add_of_nonneg_left (norm_nonneg _))
  have hw' : ‖w - y‖ ≤ s := hw.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hrefl (v : Space) : ‖v - v‖ ≤ s := by rwa [sub_self, norm_zero]
  have ⟨hxx, hyy, hww⟩ : H * ‖x‖ ≤ C * K + s ∧ H * ‖y‖ ≤ C * K + s ∧ H * ‖w‖ ≤ C * K + s := by
    rcases ha with h | h | h
    · exact ⟨hanchor _ _ h (hrefl _), hanchor _ _ h (by rwa [norm_sub_rev]),
        hanchor _ _ h (by rwa [norm_sub_rev])⟩
    · exact ⟨hanchor _ _ h hx', hanchor _ _ h (hrefl _), hanchor _ _ h hw'⟩
    · exact ⟨hanchor _ _ h hdist, hanchor _ _ h (by rwa [norm_sub_rev]), hanchor _ _ h (hrefl _)⟩
  have hL : 1 + 2 * (C * K + s) ≤ L := by
    dsimp only [L]
    nlinarith only [hCK, hs₀, mul_nonneg hCK hs₀]
  have hqD : ‖q p.1 x - q p.1 y‖ ≤ H * Q * L ^ 2 * ‖p.2‖ :=
    (hqLip _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith only [hxx, hyy, hL]) 2) (mul_nonneg hH.le hQ))
      hx (norm_nonneg _) (by positivity))
  have hfD : ‖f p.2 w - f p.2 y‖ ≤ H * F * L ^ 2 * ‖p.1‖ :=
    (hfLip _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith only [hww, hyy, hL]) 2) (mul_nonneg hH.le hF))
      hw (norm_nonneg _) (by positivity))
  have hbase : 0 ≤ C * K + s := add_nonneg hCK hs₀
  have hqb : ‖q p.1 y‖ ≤ Q * L ^ 2 :=
    (hq _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hyy, hL, hbase]) _) hQ)
  have hfb : ‖f p.2 w‖ ≤ F * L ^ 2 :=
    (hf _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hww, hL, hbase]) _) hF)
  calc
    _ ≤ ‖q p.1 x - q p.1 y‖ * ‖f p.2 w‖ + ‖q p.1 y‖ * ‖f p.2 w - f p.2 y‖ :=
      norm_product_increment _ _ _ _
    _ ≤ (H * Q * L ^ 2 * ‖p.2‖) * (F * L ^ 2) +
        (Q * L ^ 2) * (H * F * L ^ 2 * ‖p.1‖) :=
      add_le_add (mul_le_mul hqD hfb (norm_nonneg _) (by positivity))
        (mul_le_mul hqb hfD (norm_nonneg _) (by positivity))
    _ = H * (Q * F * (2 + 2 * C * K) ^ 4) * ((1 + s) ^ 4 * s) := by dsimp only [L, s]; ring
    _ ≤ H * (Q * F * (2 + 2 * C * K) ^ 4) * ((1 + s) ^ 4 * (1 + s)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
        (by positivity)
    _ = _ := by dsimp only [s]; ring

/-- An actual midpoint-product error has an enlarged-annulus quadratic estimate.
The constants use the low shift moment and the chosen higher moment, and hence
can be fixed from the stage data before choosing the activation time. -/
theorem level_gap_product_quadratic_bound {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H K C : ℝ} {Q F : Space → ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hK : 0 < K) (hC : 1 ≤ C)
    (hQM : Measurable Q) (hFM : Measurable F) (hQ : ∀ z, 0 ≤ Q z) (hF : ∀ z, 0 ≤ F z) {q f : Space → Space → ℂ}
    (hqM : Measurable (Function.uncurry q)) (hfM : Measurable (Function.uncurry f))
    (hq : ∀ z x, ‖q z x‖ ≤ Q z * (1 + H * ‖x‖) ^ 2)
    (hf : ∀ z x, ‖f z x‖ ≤ F z * (1 + H * ‖x‖) ^ 2)
    (hqLip : ∀ z x y, ‖q z x - q z y‖ ≤ H * Q z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖)
    (hfLip : ∀ z x y, ‖f z x - f z y‖ ≤ H * F z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖)
    (hsupp : (∀ z x, q z x ≠ 0 → x ∈ annularBand H K C) ∨
      (∀ z x, f z x ≠ 0 → x ∈ annularBand H K C))
    (h₀ : Integrable (fun p : Space × Space ↦ Q p.1 * F p.2 * (1 + sh p) ^ 5) (μ.prod ν))
    (n : ℕ) (hn : Integrable (fun p : Space × Space ↦ sh p ^ n * (Q p.1 * F p.2 * (1 + sh p) ^ 5)) (μ.prod ν)) :
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
    let B := fun p : Space × Space ↦ Q p.1 * F p.2 * (2 + 2 * C * K) ^ 4 * (1 + sh p) ^ 5
    let a := fun p : Space × Space ↦ fun y ↦
      weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y
    ∃ R E : L² →L[ℂ] L²,
      (∀ u : L², (R u + E u : L²) =ᵐ[volume] weylPairIntegral μ ν a u) ∧
      (∀ u v : L², ⟪v, R u⟫_ℂ = ⟪P v, R (P u)⟫_ℂ) ∧
      ∀ u v : L², ‖⟪v, R u + E u⟫_ℂ‖ ≤
        (∫ p, B p ∂(μ.prod ν)) * H * (‖P v‖ ^ 2 + ‖P u‖ ^ 2) / 2 +
        ((K / (2 * C))⁻¹ ^ n * ∫ p, sh p ^ n * B p ∂(μ.prod ν)) *
          H ^ (n + 1) * (‖v‖ ^ 2 + ‖u‖ ^ 2) / 2 := by
  intro P B a
  have hCK : 0 ≤ C * K := mul_nonneg (zero_le_one.trans hC) hK.le
  have h₁ : Measurable (fun py : (Space × Space) × Space ↦
      (py.1.1, py.2 + (1 / 2 : ℝ) • py.1.2)) := by fun_prop
  have h₂ : Measurable (fun py : (Space × Space) × Space ↦
      (py.1.2, py.2 - (1 / 2 : ℝ) • py.1.1)) := by fun_prop
  have h₃ : Measurable (fun py : (Space × Space) × Space ↦ (py.1.1, py.2)) := by fun_prop
  have h₄ : Measurable (fun py : (Space × Space) × Space ↦ (py.1.2, py.2)) := by fun_prop
  have ha : Measurable (Function.uncurry a) :=
    ((hqM.comp h₁).mul (hfM.comp h₂)).sub ((hqM.comp h₃).mul (hfM.comp h₄))
  have hsh : Measurable sh := measurable_fst.norm.add measurable_snd.norm
  have hB : Measurable B :=
    ((((hQM.comp measurable_fst).mul (hFM.comp measurable_snd)).mul measurable_const).mul
      ((measurable_const.add hsh).pow_const 5))
  have hi : Integrable B (μ.prod ν) := by
    convert h₀.const_mul ((2 + 2 * C * K) ^ 4) using 1
    ext p
    dsimp only [B]
    ring
  have hbn : Integrable (fun p ↦ sh p ^ n * B p) (μ.prod ν) := by
    convert hn.const_mul ((2 + 2 * C * K) ^ 4) using 1
    ext p
    dsimp only [B]
    ring
  have hs (p : Space × Space) (y : Space) (hp : a p y ≠ 0) : y ∈ annularBand H K C ∨
      y + (1 / 2 : ℝ) • p.2 ∈ annularBand H K C ∨
      y - (1 / 2 : ℝ) • p.1 ∈ annularBand H K C := by
    by_cases hy : y ∈ annularBand H K C
    · exact Or.inl hy
    · rcases hsupp with h | h
      · right
        left
        by_contra hx
        have hqx : q p.1 (y + (1 / 2 : ℝ) • p.2) = 0 := by
          by_contra hn
          exact hx (h _ _ hn)
        have hqy : q p.1 y = 0 := by
          by_contra hn
          exact hy (h _ _ hn)
        exact hp (by simp only [a, weylComposeAmplitude, hqx, hqy, zero_mul, sub_zero])
      · right
        right
        by_contra hw
        have hfw : f p.2 (y - (1 / 2 : ℝ) • p.1) = 0 := by
          by_contra hn
          exact hw (h _ _ hn)
        have hfy : f p.2 y = 0 := by
          by_contra hn
          exact hy (h _ _ hn)
        exact hp (by simp only [a, weylComposeAmplitude, hfw, hfy, mul_zero, sub_zero])
  obtain ⟨R, E, hRE, hP, hR, hE⟩ := exists_level_gap_annular_split hH hK hC ha hB hi
    (fun p y ↦ norm_level_gap_product_defect_le hH hH₁ hCK (hQ p.1) (hF p.2) p y
      (hq p.1) (hf p.2) (hqLip p.1) (hfLip p.2)
      (hsupp.imp (fun h ↦ h p.1) (fun h ↦ h p.2))) hs
  refine ⟨R, E, hRE, hP, fun u v ↦ ?_⟩
  have estimate (T : L² →L[ℂ] L²) (a b : L²) (M : ℝ) (ht : ‖T‖ ≤ M) :
      ‖⟪a, T b⟫_ℂ‖ ≤ M * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
    have hm := (norm_nonneg _).trans ht
    calc
      _ ≤ ‖a‖ * ‖T b‖ := norm_inner_le_norm _ _
      _ ≤ ‖a‖ * (M * ‖b‖) := mul_le_mul_of_nonneg_left
        ((T.le_opNorm b).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _)
      _ = M * (‖a‖ * ‖b‖) := by ring
      _ ≤ M * (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖a‖ - ‖b‖)]) hm
  rw [inner_add_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hP]
    convert estimate R (P v) (P u) _ hR using 1
    ring
  · convert estimate E v u _ (hE n hbn) using 1
    rw [div_pow, div_eq_mul_inv, inv_pow, pow_succ]
    ring

/-- A physical cutoff in metric radius gives an annulus in the Japanese bracket.
The upper margin absorbs the constant term of the bracket at scale `H`. -/
theorem mem_annularBand_of_metric_radius {H K C m M r lo hi : ℝ} {ξ : Space}
    (hH : 0 ≤ H) (hm : 0 < m) (hM : 0 < M)
    (hlo : M * (K / C) ≤ lo) (hhi : H + hi / m ≤ C * K)
    (hl : m * (H * ‖ξ‖) ≤ r) (hu : r ≤ M * (H * ‖ξ‖)) (hr : r ∈ Icc lo hi) :
    ξ ∈ annularBand H K C := by
  have hbr : japaneseBracket ξ ≤ 1 + ‖ξ‖ := by
    simpa only [zero_add, japaneseBracket, norm_zero, pow_two, mul_zero, add_zero, Real.sqrt_one]
      using japaneseBracket_add_le (0 : Space) ξ
  refine ⟨?_, ?_⟩
  · exact (le_of_mul_le_mul_left (hlo.trans (hr.1.trans hu)) hM).trans
      (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ) hH)
  · calc
      H * japaneseBracket ξ ≤ H * (1 + ‖ξ‖) := mul_le_mul_of_nonneg_left hbr hH
      _ = H + H * ‖ξ‖ := by rw [mul_add, mul_one]
      _ ≤ H + hi / m := add_le_add_right ((le_div_iff₀ hm).2
        (by simpa only [mul_comm _ m] using hl.trans hr.2)) _
      _ ≤ C * K := hhi

/-- Spatial Fourier transformation preserves a common frequency support, even
when the radial cutoff that gives the support depends on spatial position. -/
theorem windowSpatialFourier_support_frequency {J : Set Space} {q : Space → Space → ℂ}
    (hq : ∀ y ξ, q y ξ ≠ 0 → ξ ∈ J) (p ξ : Space) :
    windowSpatialFourier q p ξ ≠ 0 → ξ ∈ J := by
  intro hnonzero
  by_contra hn
  apply hnonzero
  have hz : (fun y ↦ q y ξ) = (0 : Space → ℂ) := funext fun y ↦
    by by_contra hy; exact hn (hq y ξ hy)
  unfold windowSpatialFourier
  rw [hz]
  simp [Real.fourier_eq]

/-- The actual scaled coordinate monomials of the lower Hill generator entry
satisfy the quadratic symbol bounds with the absolute coefficient as shift density. -/
theorem level_gap_generator_monomial_bounds {H : ℝ} (hH : 0 ≤ H)
    (c : Space → ℂ) (i j : Fin 3) :
    let f := fun z (x : Space) ↦ c z * (H * x i : ℝ) * (H * x j : ℝ)
    (∀ z x, ‖f z x‖ ≤ ‖c z‖ * (1 + H * ‖x‖) ^ 2) ∧
    ∀ z x y, ‖f z x - f z y‖ ≤ H * ‖c z‖ * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖ := by
  intro f
  let k (i : Fin 3) (x : Space) : ℂ := (H * x i : ℝ)
  have hk (i : Fin 3) (x : Space) : ‖k i x‖ ≤ H * ‖x‖ := by
    rw [show k i x = ((H * x i : ℝ) : ℂ) from rfl, Complex.norm_real, norm_mul,
      Real.norm_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) hH
  have hkD (i : Fin 3) (x y : Space) : ‖k i x - k i y‖ ≤ H * ‖x - y‖ := by
    have he : k i x - k i y = k i (x - y) := by
      simp only [k, PiLp.sub_apply, mul_sub, Complex.ofReal_sub]
    exact he ▸ hk i (x - y)
  constructor
  · intro z x
    change ‖c z * k i x * k j x‖ ≤ _
    rw [norm_mul, norm_mul]
    have hb : H * ‖x‖ ≤ 1 + H * ‖x‖ := le_add_of_nonneg_left zero_le_one
    have hh := fun l ↦ (hk l x).trans hb
    calc
      _ ≤ (‖c z‖ * (1 + H * ‖x‖)) * (1 + H * ‖x‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hh i) (norm_nonneg _))
          (hh j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · intro z x y
    change ‖c z * k i x * k j x - c z * k i y * k j y‖ ≤ _
    rw [mul_assoc, mul_assoc, ← mul_sub, norm_mul]
    have ha : 0 ≤ H * ‖x‖ + H * ‖y‖ := by positivity
    have hl : H * ‖x‖ + H * ‖y‖ ≤ (1 + H * ‖x‖ + H * ‖y‖) ^ 2 := by
      nlinarith only [ha, sq_nonneg (H * ‖x‖ + H * ‖y‖)]
    calc
      _ ≤ ‖c z‖ * (‖k i x - k i y‖ * ‖k j x‖ + ‖k i y‖ * ‖k j x - k j y‖) :=
        mul_le_mul_of_nonneg_left (norm_product_increment _ _ _ _) (norm_nonneg _)
      _ ≤ ‖c z‖ * ((H * ‖x - y‖) * (H * ‖x‖) + (H * ‖y‖) * (H * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (hkD i x y) (hk j x) (norm_nonneg _) (by positivity))
          (mul_le_mul (hk i y) (hkD j x y) (norm_nonneg _) (by positivity))) (norm_nonneg _)
      _ = (‖c z‖ * (H * ‖x - y‖)) * (H * ‖x‖ + H * ‖y‖) := by ring
      _ ≤ (‖c z‖ * (H * ‖x - y‖)) * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring

/-- A bounded semiclassical entry, including either localized square factor or a
constant generator entry, fits the same symbol bounds as the quadratic entries. -/
theorem level_gap_bounded_symbol_bounds {H : ℝ} (hH : 0 ≤ H)
    {q : Space → Space → ℂ} {Q : Space → ℝ} (hQ : ∀ z, 0 ≤ Q z)
    (hq : ∀ z x, ‖q z x‖ ≤ Q z) (hLip : ∀ z x y, ‖q z x - q z y‖ ≤ H * Q z * ‖x - y‖) :
    (∀ z x, ‖q z x‖ ≤ Q z * (1 + H * ‖x‖) ^ 2) ∧
    ∀ z x y, ‖q z x - q z y‖ ≤ H * Q z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖ := by
  constructor
  · intro z x
    exact (hq z x).trans (le_mul_of_one_le_right (hQ z)
      (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hH (norm_nonneg x)))))
  · intro z x y
    refine (hLip z x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hbase : 1 ≤ 1 + H * ‖x‖ + H * ‖y‖ :=
      (le_add_of_nonneg_right (mul_nonneg hH (norm_nonneg x))).trans
        (le_add_of_nonneg_right (mul_nonneg hH (norm_nonneg y)))
    exact le_mul_of_one_le_right (mul_nonneg hH (hQ z)) (one_le_pow₀ hbase)

/-- The localized physical metric and the two square factors all have a cutoff
in the physical metric radius. Its annular support survives spatial quantization. -/
theorem windowSpatialFourier_physical_gap_support {H K C m M lo hi θ : ℝ}
    (hH : 0 ≤ H) (hm : 0 < m) (hM : 0 < M)
    (hlo : M * (K / C) ≤ lo) (hhi : H + hi / m ≤ C * K)
    (g : Fin 3 → Fin 3 → Space → ℝ) (χ : ℝ × ℝ → ℝ) (b : Space → Space → ℂ)
    (hχ : ∀ k, χ (k, θ) ≠ 0 → k ∈ Icc lo hi)
    (hg : ∀ y ξ,
      m * (H * ‖ξ‖) ≤ annularPhysicalMagnitude (fun i j ↦ g i j y) H ξ ∧
      annularPhysicalMagnitude (fun i j ↦ g i j y) H ξ ≤ M * (H * ‖ξ‖))
    (p ξ : Space) :
    windowSpatialFourier (fun y η ↦
      (χ (annularPhysicalMagnitude (fun i j ↦ g i j y) H η, θ) : ℂ) * b y η) p ξ ≠ 0 →
      ξ ∈ annularBand H K C := by
  apply windowSpatialFourier_support_frequency
  intro y η hnonzero
  have hcut : χ (annularPhysicalMagnitude (fun i j ↦ g i j y) H η, θ) ≠ 0 := by
    intro hz
    exact hnonzero (by rw [hz, Complex.ofReal_zero, zero_mul])
  exact mem_annularBand_of_metric_radius hH hm hM hlo hhi (hg y η).1 (hg y η).2 (hχ _ hcut)

/-- On bounded measurable Fourier data the midpoint error is exactly the
composition of the two Weyl operators minus the common-midpoint action.
Absolute integrability follows from the shift densities and quadratic growth. -/
theorem weyl_fourier_comp_sub_midpoint_eq {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1) {Q F : Space → ℝ}
    (hQ : ∀ z, 0 ≤ Q z) (hF : ∀ z, 0 ≤ F z)
    {q f : Space → Space → ℂ}
    (hqM : Measurable (Function.uncurry q)) (hfM : Measurable (Function.uncurry f))
    (hq : ∀ z x, ‖q z x‖ ≤ Q z * (1 + H * ‖x‖) ^ 2)
    (hf : ∀ z x, ‖f z x‖ ≤ F z * (1 + H * ‖x‖) ^ 2)
    (hm : Integrable (fun p : Space × Space ↦ Q p.1 * F p.2 * (1 + sh p) ^ 5) (μ.prod ν))
    {u : Space → ℂ} (hu : Measurable u) {U : ℝ} (huB : ∀ x, ‖u x‖ ≤ U) (x : Space) :
    weylFourierOp μ q (weylFourierOp ν f u) x -
        weylPairIntegral μ ν (fun p y ↦ q p.1 y * f p.2 y) u x =
      weylPairIntegral μ ν (fun p y ↦
        weylComposeAmplitude q f p.1 p.2 y - q p.1 y * f p.2 y) u x := by
  let mid (p : Space × Space) := x - (1 / 2 : ℝ) • (p.1 + p.2)
  have hmid (p : Space × Space) : ‖mid p‖ ≤ ‖x‖ + sh p := by
    exact (norm_sub_le _ _).trans (add_le_add_right
      ((norm_half_smul_le' _).trans (norm_add_le p.1 p.2)) _)
  have hA (p : Space × Space) : ‖mid p + (1 / 2 : ℝ) • p.2‖ ≤ ‖x‖ + 2 * sh p := by
    have ht := (norm_add_le (mid p) ((1 / 2 : ℝ) • p.2)).trans
      (add_le_add (hmid p) (norm_half_smul_le' p.2))
    linarith only [ht, norm_nonneg p.1]
  have hB (p : Space × Space) : ‖mid p - (1 / 2 : ℝ) • p.1‖ ≤ ‖x‖ + 2 * sh p := by
    have ht := (norm_sub_le (mid p) ((1 / 2 : ℝ) • p.1)).trans
      (add_le_add (hmid p) (norm_half_smul_le' p.1))
    linarith only [ht, norm_nonneg p.2]
  have hU : 0 ≤ U := (norm_nonneg _).trans (huB 0)
  have hj (v w : (Space × Space) → Space) (hv : Measurable v) (hw : Measurable w)
      (hvB : ∀ p, ‖v p‖ ≤ ‖x‖ + 2 * sh p) (hwB : ∀ p, ‖w p‖ ≤ ‖x‖ + 2 * sh p) :
      Integrable (fun p : Space × Space ↦ q p.1 (v p) * f p.2 (w p) * u (x - (p.1 + p.2)))
        (μ.prod ν) := by
    refine (hm.const_mul ((2 + ‖x‖) ^ 4 * U)).mono' ?_ (.of_forall fun p ↦ ?_)
    · exact (((hqM.comp (measurable_fst.prodMk hv)).mul (hfM.comp (measurable_snd.prodMk hw))).mul
        (hu.comp (measurable_const.sub (measurable_fst.add measurable_snd)))).aestronglyMeasurable
    · have hs : 0 ≤ sh p := add_nonneg (norm_nonneg p.1) (norm_nonneg p.2)
      let D := (2 + ‖x‖) * (1 + sh p)
      have hD (z : Space) (hz : ‖z‖ ≤ ‖x‖ + 2 * sh p) : 1 + H * ‖z‖ ≤ D := by
        have hzz := (mul_le_of_le_one_left (norm_nonneg z) hH₁).trans hz
        dsimp only [D]
        nlinarith only [hzz, mul_nonneg (norm_nonneg x) hs]
      have hq' := (hq p.1 (v p)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hD _ (hvB p)) 2) (hQ _))
      have hf' := (hf p.2 (w p)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hD _ (hwB p)) 2) (hF _))
      have hq₀ := mul_nonneg (hQ p.1) (sq_nonneg D)
      have hf₀ := mul_nonneg (hF p.2) (sq_nonneg D)
      rw [norm_mul, norm_mul]
      calc
        _ ≤ (Q p.1 * D ^ 2) * (F p.2 * D ^ 2) * U :=
          mul_le_mul (mul_le_mul hq' hf' (norm_nonneg _) hq₀) (huB _)
            (norm_nonneg _) (mul_nonneg hq₀ hf₀)
        _ = ((2 + ‖x‖) ^ 4 * U) * (Q p.1 * F p.2) * (1 + sh p) ^ 4 := by
          dsimp only [D]
          ring
        _ ≤ ((2 + ‖x‖) ^ 4 * U) * (Q p.1 * F p.2) * (1 + sh p) ^ 5 := by
          have he : (1 + sh p) ^ 4 ≤ (1 + sh p) ^ 5 := by
            rw [pow_succ]
            exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hs)
          exact mul_le_mul_of_nonneg_left he
            (mul_nonneg (mul_nonneg (by positivity) hU) (mul_nonneg (hQ _) (hF _)))
        _ = _ := by ring
  have hmM : Measurable mid := by
    dsimp only [mid]
    fun_prop
  have hA' : Measurable (fun p : Space × Space ↦ mid p + (1 / 2 : ℝ) • p.2) := by fun_prop
  have hB' : Measurable (fun p : Space × Space ↦ mid p - (1 / 2 : ℝ) • p.1) := by fun_prop
  have hi := hj _ _ hA' hB' hA hB
  have hmB (p : Space × Space) : ‖mid p‖ ≤ ‖x‖ + 2 * sh p := by
    have hs : 0 ≤ sh p := add_nonneg (norm_nonneg p.1) (norm_nonneg p.2)
    linarith only [hmid p, hs]
  have hc := hj mid mid hmM hmM hmB hmB
  rw [weyl_fourier_op_comp_of_integrable q f u x hi]
  unfold weylPairIntegral
  simp only [weylComposeAmplitude]
  dsimp only [mid] at hi hc
  rw [← integral_sub hi hc]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by simp only [sub_mul]

/-- Product measure moments use a high moment of just one factor at a time.
This retains a scale gain when high derivatives grow but the low moments are uniform. -/
theorem level_gap_product_shift_moment {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {Q F : Space → ℝ} (hQM : Measurable Q) (hFM : Measurable F)
    (hQ : ∀ z, 0 ≤ Q z) (hF : ∀ z, 0 ≤ F z) (n : ℕ)
    (hμ₀ : Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ 5) μ)
    (hν₀ : Integrable (fun z ↦ F z * (1 + ‖z‖) ^ 5) ν)
    (hμ : Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ (n + 5)) μ)
    (hν : Integrable (fun z ↦ F z * (1 + ‖z‖) ^ (n + 5)) ν) :
    Integrable (fun p : Space × Space ↦ sh p ^ n * (Q p.1 * F p.2 * (1 + sh p) ^ 5)) (μ.prod ν) ∧
      (∫ p : Space × Space, sh p ^ n * (Q p.1 * F p.2 * (1 + sh p) ^ 5) ∂(μ.prod ν)) ≤
        2 ^ n * ((∫ z, Q z * (1 + ‖z‖) ^ (n + 5) ∂μ) * (∫ z, F z * (1 + ‖z‖) ^ 5 ∂ν) +
          (∫ z, Q z * (1 + ‖z‖) ^ 5 ∂μ) * (∫ z, F z * (1 + ‖z‖) ^ (n + 5) ∂ν)) := by
  let b (p : Space × Space) := sh p ^ n * (Q p.1 * F p.2 * (1 + sh p) ^ 5)
  let d₁ (p : Space × Space) :=
    (Q p.1 * (1 + ‖p.1‖) ^ (n + 5)) * (F p.2 * (1 + ‖p.2‖) ^ 5)
  let d₂ (p : Space × Space) :=
    (Q p.1 * (1 + ‖p.1‖) ^ 5) * (F p.2 * (1 + ‖p.2‖) ^ (n + 5))
  have hi₁ : Integrable d₁ (μ.prod ν) := hμ.mul_prod hν₀
  have hi₂ : Integrable d₂ (μ.prod ν) := hμ₀.mul_prod hν
  have hi := (hi₁.add hi₂).const_mul (2 ^ n : ℝ)
  have hsh : Measurable sh := measurable_fst.norm.add measurable_snd.norm
  have hb : Measurable b := (hsh.pow_const n).mul
    (((hQM.comp measurable_fst).mul (hFM.comp measurable_snd)).mul
      ((measurable_const.add hsh).pow_const 5))
  have hb₀ (p) : 0 ≤ b p := by
    exact mul_nonneg (pow_nonneg (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2)) _)
      (mul_nonneg (mul_nonneg (hQ _) (hF _)) (by positivity))
  have hbd (p : Space × Space) : b p ≤ 2 ^ n * (d₁ p + d₂ p) := by
    let a := 1 + ‖p.1‖
    let c := 1 + ‖p.2‖
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hs : 0 ≤ sh p := add_nonneg (norm_nonneg p.1) (norm_nonneg p.2)
    have ht : 1 + sh p ≤ a * c := by
      change 1 + (‖p.1‖ + ‖p.2‖) ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖)
      nlinarith only [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]
    have hs' : sh p ^ n ≤ 2 ^ n * (a ^ n + c ^ n) := by
      rcases le_total a c with h | h
      · have hsC : sh p ≤ 2 * c := by
          change 1 + ‖p.1‖ ≤ 1 + ‖p.2‖ at h
          change ‖p.1‖ + ‖p.2‖ ≤ 2 * (1 + ‖p.2‖)
          linarith only [h]
        calc
          _ ≤ (2 * c) ^ n := pow_le_pow_left₀ hs hsC _
          _ ≤ _ := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) (by positivity)
      · have hsA : sh p ≤ 2 * a := by
          change 1 + ‖p.2‖ ≤ 1 + ‖p.1‖ at h
          change ‖p.1‖ + ‖p.2‖ ≤ 2 * (1 + ‖p.1‖)
          linarith only [h]
        calc
          _ ≤ (2 * a) ^ n := pow_le_pow_left₀ hs hsA _
          _ ≤ _ := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hc _)) (by positivity)
    have hQF := mul_nonneg (hQ p.1) (hF p.2)
    calc
      b p ≤ (2 ^ n * (a ^ n + c ^ n)) * (Q p.1 * F p.2 * (a * c) ^ 5) :=
        mul_le_mul hs' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) hQF)
          (mul_nonneg hQF (by positivity)) (by positivity)
      _ = _ := by dsimp only [a, c, d₁, d₂]; rw [mul_pow, pow_add, pow_add]; ring
  have hib : Integrable b (μ.prod ν) := hi.mono' hb.aestronglyMeasurable
    (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hb₀ p)]; exact hbd p)
  refine ⟨hib, (integral_mono hib hi hbd).trans_eq ?_⟩
  simp only [integral_const_mul, Pi.add_apply, integral_add hi₁ hi₂]
  rw [show (∫ p, d₁ p ∂(μ.prod ν)) = _ from
    integral_prod_mul (fun z ↦ Q z * (1 + ‖z‖) ^ (n + 5)) (fun z ↦ F z * (1 + ‖z‖) ^ 5),
    show (∫ p, d₂ p ∂(μ.prod ν)) = _ from
      integral_prod_mul (fun z ↦ Q z * (1 + ‖z‖) ^ 5) (fun z ↦ F z * (1 + ‖z‖) ^ (n + 5))]

end NLW
