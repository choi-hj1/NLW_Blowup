module

public import NLW.Scalar.LevelGapReverseAction
public import NLW.Scalar.LevelGapPhysicalInterval

import all NLW.Scalar.AnnularCost
import all NLW.Scalar.LevelGapCommutatorDecomposition
import all NLW.Scalar.LevelGapPhysicalLowerBound
import all NLW.Scalar.LevelGapProjectedTransport
import all NLW.Scalar.LevelGapStrongDerivative
import all NLW.Scalar.LevelScheduleBadOutput
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical realizations for the integrated level-gap squares -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Matrix Matrix.Norms.Elementwise InnerProductSpace ComplexConjugate

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PairL²" => WithLp 2 (L² × L²)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "CT" => ScalarCoordinates 3
local notation "norm₂" => fun f : Space → ℂ ↦ lpNorm f 2 volume

/-- The principal product and the scalar defect operators construct the
physical output of the ordered matrix composition. This supplies the L²
domain fact for the ordered Hill terms from their exact Fourier formulas. -/
theorem exists_physical_gap_ordered_composition_rows
    (a b : GapMatrixShiftKernel) {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (A B : Fin 2 → Fin 2 → Space → ℝ)
    (hA : ∀ i k z, 0 ≤ A i k z) (hB : ∀ k j z, 0 ≤ B k j z)
    (haM : ∀ i k, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i k))
    (hbM : ∀ k j, Measurable (Function.uncurry fun z ξ ↦ b.amplitude z ξ k j))
    (ha : ∀ i k z x, ‖a.amplitude z x i k‖ ≤ A i k z * (1 + H * ‖x‖) ^ 2)
    (hb : ∀ k j z x, ‖b.amplitude z x k j‖ ≤ B k j z * (1 + H * ‖x‖) ^ 2)
    (hm : ∀ i k j, Integrable (fun p : Space × Space ↦
      A i k p.1 * B k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) (a.measure.prod b.measure))
    (f : Fin 2 → Sc) (z p : PairL²)
    (hf : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j)
    (hp : ∀ i, (T (physicalGapRow p i) : L²) =ᵐ[volume]
      a.principalProductAction b (fun j ↦ f j) i)
    (D : Fin 2 → Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hD : ∀ i k j u, (D i k j u : L²) =ᵐ[volume]
      gapOrderedDefect a.measure b.measure (fun s ξ ↦ a.amplitude s ξ i k)
        (fun s ξ ↦ b.amplitude s ξ k j) u) :
    (∃ v : PairL², ∀ i, (T (physicalGapRow v i) : L²) =ᵐ[volume]
      a.action (b.action (fun j ↦ f j)) i) ∧
      ∀ i, MemLp (a.action (b.action (fun j ↦ f j)) i) 2 volume := by
  let u : Fin 2 → L² := fun j ↦ T (physicalGapRow z j)
  let d (i : Fin 2) : L² := ∑ k, ∑ j, D i k j (u j)
  let q (i : Fin 2) : L² := T (physicalGapRow p i) + d i
  let v : PairL² := WithLp.toLp 2 ((T).symm (q 0), (T).symm (q 1))
  have hrow (i : Fin 2) : T (physicalGapRow v i) = q i := by
    have he : physicalGapRow v i = (T).symm (q i) := by fin_cases i <;> rfl
    rw [he, LinearIsometryEquiv.apply_symm_apply]
  have hd (i : Fin 2) : (d i : Space → ℂ) =ᵐ[volume] (fun ξ ↦
      ∑ k, ∑ j, gapOrderedDefect a.measure b.measure
        (fun s x ↦ a.amplitude s x i k) (fun s x ↦ b.amplitude s x k j) (f j) ξ) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have he (k j : Fin 2) := (hD i k j (u j)).trans
      (gap_ordered_defect_congr_ae (fun s ξ ↦ a.amplitude s ξ i k)
        (fun s ξ ↦ b.amplitude s ξ k j) (hf j))
    have hinner (k : Fin 2) := Lp.coeFn_finsetSum Finset.univ (fun j ↦ D i k j (u j))
    filter_upwards [eventually_all.mpr hinner, eventually_all.mpr fun k ↦
      eventually_all.mpr (he k)] with ξ hinnerξ heξ
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (hinnerξ k).trans (by
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ heξ k j)
  have hq (i : Fin 2) : (q i : Space → ℂ) =ᵐ[volume] a.action (b.action (fun j ↦ f j)) i := by
    filter_upwards [Lp.coeFn_add (T (physicalGapRow p i)) (d i), hp i, hd i] with ξ hqξ hpξ hdξ
    rw [hqξ, Pi.add_apply, hpξ, hdξ,
      ← gap_matrix_ordered_difference_eq a b hH hH₁ A B hA hB haM hbM ha hb hm f i ξ,
      add_sub_cancel]
  refine ⟨⟨v, fun i ↦ ?_⟩, fun i ↦ (Lp.memLp (q i)).ae_eq (hq i)⟩
  rw [hrow]
  exact hq i


/-- Entrywise Weyl quantization and the real physical matrix block have
the same rows after Fourier conjugation. -/
theorem fourier_physical_gap_weyl_block_rows
    (a : GapMatrixShiftKernel) (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j (u : L²), Q i j u =ᵐ[volume]
      weylFourierOp a.measure (fun z ξ ↦ a.amplitude z ξ i j) u)
    (z : PairL²) {f : Fin 2 → Space → ℂ} (hf : ∀ j, Measurable (f j))
    (hz : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) :
    ∀ i, (T (physicalGapRow (levelGapWeylBlock Q z) i) : L²) =ᵐ[volume] a.action f i := by
  let u : Fin 2 → L² := fun j ↦ T (physicalGapRow z j)
  have hent (i j : Fin 2) :
      levelGapWeylBlockEntry i j (Q i j) z =
        (WithLp.prodContinuousLinearEquiv 2 ℂ L² L²).symm
          (![ContinuousLinearMap.inl ℂ L² L², ContinuousLinearMap.inr ℂ L² L²] i
            ((T).symm (Q i j (u j)))) := by
    fin_cases j <;> rfl
  have hs (i : Fin 2) : T (physicalGapRow (levelGapWeylBlock Q z) i) =
      ∑ j, Q i j (u j) := by
    have h₀ (j : Fin 2) : levelGapWeylBlockEntry 0 j (Q 0 j) z =
        WithLp.toLp 2 ((T).symm (Q 0 j (u j)), 0) := hent 0 j
    have h₁ (j : Fin 2) : levelGapWeylBlockEntry 1 j (Q 1 j) z =
        WithLp.toLp 2 (0, (T).symm (Q 1 j (u j))) := hent 1 j
    fin_cases i <;>
      simp only [levelGapWeylBlock, Fin.sum_univ_two, add_apply, h₀, h₁, physicalGapRow,
        WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        zero_add, add_zero]
    · change T ((T).symm (Q 0 0 (u 0)) + (T).symm (Q 0 1 (u 1))) =
        Q 0 0 (u 0) + Q 0 1 (u 1)
      rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    · change T ((T).symm (Q 1 0 (u 0)) + (T).symm (Q 1 1 (u 1))) =
        Q 1 0 (u 0) + Q 1 1 (u 1)
      rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  intro i
  rw [hs]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  let : SFinite a.measure := inferInstance
  have he (j : Fin 2) := (hQ i j (u j)).trans
    (level_midpoint_shift_integral_congr_ae (σ := a.measure) (s := id)
      (a := fun p ξ ↦ a.amplitude p ξ i j) measurable_id
      ((Lp.stronglyMeasurable (u j)).measurable) (hf j) (hz j))
  filter_upwards [eventually_all.mpr he] with x hx
  simp only [Finset.sum_apply, GapMatrixShiftKernel.action]
  exact Finset.sum_congr rfl fun j _ ↦ hx j


/-- A common-midpoint product of two Hill factors has physical Fourier
rows. At least one factor lies in the stage's annulus, so the other can
have quadratic growth. -/
theorem exists_physical_gap_principal_composition_rows
    (a b : GapMatrixShiftKernel) {H K C : ℝ} (hH : 0 ≤ H)
    (A B : Fin 2 → Fin 2 → Space → ℝ)
    (hAm : ∀ i k, Measurable (A i k)) (hBm : ∀ k j, Measurable (B k j))
    (hA : ∀ i k z, 0 ≤ A i k z) (hB : ∀ k j z, 0 ≤ B k j z)
    (haM : ∀ i k, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i k))
    (hbM : ∀ k j, Measurable (Function.uncurry fun z ξ ↦ b.amplitude z ξ k j))
    (ha : ∀ i k z x, ‖a.amplitude z x i k‖ ≤ A i k z * (1 + H * ‖x‖) ^ 2)
    (hb : ∀ k j z x, ‖b.amplitude z x k j‖ ≤ B k j z * (1 + H * ‖x‖) ^ 2)
    (hs : ∀ i k j, (∀ z x, a.amplitude z x i k ≠ 0 → x ∈ annularBand H K C) ∨
      (∀ z x, b.amplitude z x k j ≠ 0 → x ∈ annularBand H K C))
    (hm : ∀ i k j, Integrable (fun p : Space × Space ↦
      A i k p.1 * B k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) (a.measure.prod b.measure))
    (f : Fin 2 → Sc) :
    ∃ p : PairL², ∀ i, (T (physicalGapRow p i) : L²) =ᵐ[volume]
      a.principalProductAction b (fun j ↦ f j) i := by
  let B₀ (i k j : Fin 2) (p : Space × Space) := A i k p.1 * B k j p.2
  let E (p : Space × Space) := (1 + C * K) ^ 4 * ∑ i, ∑ j, ∑ k, B₀ i k j p
  let d (p : Space × Space) (ξ : Space) := a.amplitude p.1 ξ * b.amplitude p.2 ξ
  have hB₀ (i k j : Fin 2) (p : Space × Space) : 0 ≤ B₀ i k j p := mul_nonneg (hA i k _) (hB k j _)
  have hB₀m (i k j : Fin 2) : Measurable (B₀ i k j) :=
    ((hAm i k).comp measurable_fst).mul ((hBm k j).comp measurable_snd)
  have hB₀i (i k j : Fin 2) : Integrable (B₀ i k j) (a.measure.prod b.measure) := by
    apply (hm i k j).mono' (hB₀m i k j).aestronglyMeasurable
    refine .of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (hB₀ i k j p)]
    exact le_mul_of_one_le_right (hB₀ i k j p)
      (one_le_pow₀ (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))))
  have hEm : Measurable E :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ hB₀m i k j)
  have hEi : Integrable E (a.measure.prod b.measure) :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hB₀i i k j).const_mul _
  have hE (p : Space × Space) : 0 ≤ E p := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hB₀ i k j p)
  have hdm (i j : Fin 2) :
      Measurable (Function.uncurry fun p ξ ↦ d p ξ i j) := by
    simp only [d, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      ((haM i k).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        ((hbM k j).comp (measurable_fst.snd.prodMk measurable_snd))
  have hprod (i k j : Fin 2) (p : Space × Space) (ξ : Space) :
      ‖a.amplitude p.1 ξ i k * b.amplitude p.2 ξ k j‖ ≤ (1 + C * K) ^ 4 * B₀ i k j p := by
    by_cases hz : a.amplitude p.1 ξ i k * b.amplitude p.2 ξ k j = 0
    · rw [hz, norm_zero]
      exact mul_nonneg (by positivity) (hB₀ i k j p)
    have hξ : ξ ∈ annularBand H K C := by
      rcases hs i k j with hs | hs
      · exact hs p.1 ξ (left_ne_zero_of_mul hz)
      · exact hs p.2 ξ (right_ne_zero_of_mul hz)
    have hξ' : 1 + H * ‖ξ‖ ≤ 1 + C * K := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ) hH).trans hξ.2)
    have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + H * ‖ξ‖ by positivity) hξ' 2
    rw [norm_mul]
    calc
      _ ≤ (A i k p.1 * (1 + C * K) ^ 2) * (B k j p.2 * (1 + C * K) ^ 2) :=
        mul_le_mul ((ha i k _ _).trans (mul_le_mul_of_nonneg_left hpow (hA i k _)))
          ((hb k j _ _).trans (mul_le_mul_of_nonneg_left hpow (hB k j _)))
          (norm_nonneg _) (mul_nonneg (hA i k _) (sq_nonneg _))
      _ = _ := by dsimp only [B₀]; ring
  have hd (i j : Fin 2) (p : Space × Space) (ξ : Space) : ‖d p ξ i j‖ ≤ E p := by
    dsimp only [d, E, Matrix.mul_apply]
    calc
      _ ≤ ∑ k, ‖a.amplitude p.1 ξ i k * b.amplitude p.2 ξ k j‖ := norm_sum_le _ _
      _ ≤ ∑ k, (1 + C * K) ^ 4 * B₀ i k j p := Finset.sum_le_sum fun k _ ↦ hprod i k j p ξ
      _ = (1 + C * K) ^ 4 * ∑ k, B₀ i k j p := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (f := fun j ↦ ∑ k, B₀ i k j p)
          (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hB₀ i k j p) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
            Finset.sum_nonneg fun k _ ↦ hB₀ i k j p) (Finset.mem_univ i))) (by positivity)
  exact (exists_physical_gap_midpoint_rows (μ := a.measure.prod b.measure)
    (fun p : Space × Space ↦ p.1 + p.2) (measurable_fst.add measurable_snd) d hdm E hEm hEi hE hd f).1


/-- The signed principal rows used in the fast Hill cancellation retain
the unsigned common-midpoint product in each of the four energy terms. -/
theorem physical_gap_principal_rows_of_fast_clock_action
    (fast a q c r : GapMatrixShiftKernel) (f : Fin 2 → Sc)
    (zfast : PairL²) (p : Fin 4 → PairL²)
    (h : ∀ k i, (T (physicalGapRow (![zfast, p 0, p 1, -p 2, -p 3] k) i) : L²) =ᵐ[volume]
      fun ξ ↦ ∑ j, ∫ s : Space × Space,
        gapPrincipalAmplitude fast a q c r k s
          (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) i j * f j (ξ - (s.1 + s.2))
          ∂(gapPrincipalMeasure fast a q c r k)) :
    ∀ t i, (T (physicalGapRow (p t) i) : L²) =ᵐ[volume]
      (gapOrderedFactors a q c r t).1.principalProductAction
        (gapOrderedFactors a q c r t).2 (fun j ↦ f j) i := by
  intro t i
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> decide
  rcases ht with rfl | rfl | rfl | rfl
  · exact h 1 i
  · exact h 2 i
  · have hneg : physicalGapRow (-p 2) i = -physicalGapRow (p 2) i := by fin_cases i <;> rfl
    have hv := h 3 i
    change (T (physicalGapRow (-p 2) i) : L²) =ᵐ[volume] _ at hv
    rw [hneg, map_neg] at hv
    filter_upwards [hv, Lp.coeFn_neg (T (physicalGapRow (p 2) i))] with ξ hξ hn
    change (-(T (physicalGapRow (p 2) i)) : L²) ξ = ∑ j, ∫ s : Space × Space,
      (-(c.adjoint.amplitude s.1 (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) *
        c.amplitude s.2 (ξ - (1 / 2 : ℝ) • (s.1 + s.2)))) i j *
      f j (ξ - (s.1 + s.2)) ∂(c.adjoint.measure.prod c.measure) at hξ
    simp only [Matrix.neg_apply, neg_mul, integral_neg, Finset.sum_neg_distrib, hn, Pi.neg_apply] at hξ
    exact neg_injective hξ
  · have hneg : physicalGapRow (-p 3) i = -physicalGapRow (p 3) i := by fin_cases i <;> rfl
    have hv := h 4 i
    change (T (physicalGapRow (-p 3) i) : L²) =ᵐ[volume] _ at hv
    rw [hneg, map_neg] at hv
    filter_upwards [hv, Lp.coeFn_neg (T (physicalGapRow (p 3) i))] with ξ hξ hn
    change (-(T (physicalGapRow (p 3) i)) : L²) ξ = ∑ j, ∫ s : Space × Space,
      (-(r.adjoint.amplitude s.1 (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) *
        r.amplitude s.2 (ξ - (1 / 2 : ℝ) • (s.1 + s.2)))) i j *
      f j (ξ - (s.1 + s.2)) ∂(r.adjoint.measure.prod r.measure) at hξ
    simp only [Matrix.neg_apply, neg_mul, integral_neg, Finset.sum_neg_distrib, hn, Pi.neg_apply] at hξ
    exact neg_injective hξ

/-- At a selected stage, the four ordered Hill and square compositions
have physical Fourier representatives. Their actual difference from the
four principal rows obeys the stage's annular and separated bounds. -/
theorem exists_physical_gap_stage_ordered_rows
    (a q c r : GapMatrixShiftKernel) {H K C : ℝ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hK : 0 < K) (hC : 1 ≤ C)
    (A B : Fin 4 → Fin 2 → Fin 2 → Space → ℝ) (n : ℕ) :
    let l := fun t ↦ (gapOrderedFactors a q c r t).1
    let s := fun t ↦ (gapOrderedFactors a q c r t).2
    let μ := fun t ↦ (l t).measure.prod (s t).measure
    let M := fun t i k j (p : Space × Space) ↦
      A t i k p.1 * B t k j p.2 * (2 + 2 * C * K) ^ 4 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5
    let P := enlargedThresholdProjection C H K
    (∀ t i k, Measurable (A t i k)) →
    (∀ t k j, Measurable (B t k j)) →
    (∀ t i k z, 0 ≤ A t i k z) →
    (∀ t k j z, 0 ≤ B t k j z) →
    (∀ t i k, Measurable (Function.uncurry fun z η ↦ (l t).amplitude z η i k)) →
    (∀ t k j, Measurable (Function.uncurry fun z η ↦ (s t).amplitude z η k j)) →
    (∀ t i k z x, ‖(l t).amplitude z x i k‖ ≤ A t i k z * (1 + H * ‖x‖) ^ 2) →
    (∀ t k j z x, ‖(s t).amplitude z x k j‖ ≤ B t k j z * (1 + H * ‖x‖) ^ 2) →
    (∀ t i k z x y, ‖(l t).amplitude z x i k - (l t).amplitude z y i k‖ ≤
      H * A t i k z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖) →
    (∀ t k j z x y, ‖(s t).amplitude z x k j - (s t).amplitude z y k j‖ ≤
      H * B t k j z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖) →
    (∀ t i k j, (∀ z x, (l t).amplitude z x i k ≠ 0 → x ∈ annularBand H K C) ∨
      (∀ z x, (s t).amplitude z x k j ≠ 0 → x ∈ annularBand H K C)) →
    (∀ t i k j, Integrable (fun p : Space × Space ↦
      A t i k p.1 * B t k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) (μ t)) →
    (∀ t i k j, Integrable (fun p : Space × Space ↦
      (‖p.1‖ + ‖p.2‖) ^ n *
        (A t i k p.1 * B t k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) (μ t)) →
    ∀ (f : Fin 2 → Sc) (z : PairL²) (p : Fin 4 → PairL²),
      (∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) →
        (∀ t i, (T (physicalGapRow (p t) i) : L²) =ᵐ[volume]
        (l t).principalProductAction (s t) (fun j ↦ f j) i) →
      ∃ v : Fin 4 → PairL²,
        (∀ t i, (T (physicalGapRow (v t) i) : L²) =ᵐ[volume]
          (l t).action ((s t).action (fun j ↦ f j)) i) ∧
        (∀ t i, MemLp ((l t).action ((s t).action (fun j ↦ f j)) i) 2 volume) ∧
        H⁻¹ * |gapSignedSum (fun t ↦ inner ℝ z (v t - p t))| ≤
        ∑ t, ∑ i, ∑ k, ∑ j,
          ((∫ o, M t i k j o ∂(μ t)) * (‖P (physicalGapRow z i)‖ ^ 2 +
            ‖P (physicalGapRow z j)‖ ^ 2) / 2 +
          ((K / (2 * C))⁻¹ ^ n * ∫ o, (‖o.1‖ + ‖o.2‖) ^ n * M t i k j o ∂(μ t)) *
            H ^ n * (‖physicalGapRow z i‖ ^ 2 + ‖physicalGapRow z j‖ ^ 2) / 2) := by
  intro l s μ M P hAM hBM hA hB haM hbM ha hb haL hbL hsupp h₀ hn f z p hf hp
  obtain ⟨D, hD, _⟩ := gap_signed_ordered_defects_quadratic_bound a q c r hH hH₁ hK hC
    A B n hAM hBM hA hB haM hbM ha hb haL hbL hsupp h₀ hn
  have hact (t : Fin 4) := exists_physical_gap_ordered_composition_rows (l t) (s t)
    hH.le hH₁ (A t) (B t) (hA t) (hB t) (haM t) (hbM t) (ha t) (hb t) (h₀ t)
    f z (p t) hf (hp t) (D t) (hD t)
  choose v hv using fun t ↦ (hact t).1
  refine ⟨v, hv, fun t ↦ (hact t).2, ?_⟩
  exact physical_gap_signed_matrix_defects_bound a q c r hH hH₁ hK hC A B n
    hAM hBM hA hB haM hbM ha hb haL hbL hsupp h₀ hn f z v p hf hv hp

/-- The actual fast-clock Hill factors supply the principal cancellation,
the four ordered physical rows, and their stage error bound in one slice.
The selected transition and the cutoff profiles fix the four symbols. -/
theorem exists_fast_clock_gap_stage_rows
    (h δ t : ℝ) (V₀ : ℝ → ℝ) {P : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hpos : ∀ k, χ k ≠ 0 → ∀ θ, (annularEnergyMatrix (P ∘ Prod.snd)
      (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef)
    (g : Fin 3 → Fin 3 → ST → ℝ) (y₀ : Space)
    (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → Sc)
    (hg : ∀ i j y, (g i j (t, y) : ℂ) = g₀ i j + g₁ i j y)
    (hmetric : ∀ y (ν : Space), 0 ≤ ∑ i, ∑ j, g i j (t, y) * ν i * ν j)
    {K C : ℝ} (hK : 0 < K) (hC : 1 ≤ C)
    (A B : Fin 4 → Fin 2 → Fin 2 → Space → ℝ) (n : ℕ)
    (f : Fin 2 → Sc) (z zfast : PairL²)
    (hf : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) :
    let H := sourceScheduleScale h δ t
    let θ := levelGapFastPhase h δ
    let m := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let prof : Fin 4 → Space → Space → Matrix (Fin 2) (Fin 2) ℝ := ![
      levelGapPhysicalProfile V₀ (deriv P) χ 0 m (sourceScheduleScale h δ) θ t,
      levelGapPhysicalProfile V₀ P χ 0 m (sourceScheduleScale h δ) θ t,
      levelGapPhysicalProfile V₀ P χ 1 m (sourceScheduleScale h δ) θ t,
      levelGapPhysicalProfile V₀ P χ 2 m (sourceScheduleScale h δ) θ t]
    let a := annularHillMatrixKernel H (V₀ (θ t)) g₀ g₁
    let W := fun k ↦ levelGapPhysicalMatrixKernel (prof k) y₀
    let F := gapPrincipalAmplitude (W 0) a (W 1) (W 2) (W 3)
    let σ := gapPrincipalMeasure (W 0) a (W 1) (W 2) (W 3)
    let l := fun j ↦ (gapOrderedFactors a (W 1) (W 2) (W 3) j).1
    let s := fun j ↦ (gapOrderedFactors a (W 1) (W 2) (W 3) j).2
    let μ := fun j ↦ (l j).measure.prod (s j).measure
    let M := fun t i k j (p : Space × Space) ↦
      A t i k p.1 * B t k j p.2 * (2 + 2 * C * K) ^ 4 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5
    let P₀ := enlargedThresholdProjection C H K
    0 < H → H ≤ 1 →
    (∀ i, (T (physicalGapRow zfast i) : L²) =ᵐ[volume] (W 0).action (fun j ↦ f j) i) →
    (∀ k i j ξ, ContDiff ℝ 8 (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) →
    (∀ k i j ξ, HasCompactSupport (fun y ↦ (prof k y ξ i j : ℂ) - (prof k y₀ ξ i j : ℂ))) →
    (∀ ξ i j, Integrable (fun s ↦ a.amplitude s ξ i j) a.measure) →
    (∀ k ξ i j, Integrable (fun s ↦ (W k).amplitude s ξ i j) (W k).measure) →
    (∀ k i j, Measurable (Function.uncurry fun s ξ ↦ F k s ξ i j)) →
    ∀ E : Fin 5 → Space × Space → ℝ,
      (∀ k, Measurable (E k)) →
      (∀ k, Integrable (E k) (σ k)) →
      (∀ k s, 0 ≤ E k s) →
      (∀ k i j s ξ, ‖F k s ξ i j‖ ≤ E k s) →
    (∀ t i k, Measurable (A t i k)) →
    (∀ t k j, Measurable (B t k j)) →
    (∀ t i k z, 0 ≤ A t i k z) →
    (∀ t k j z, 0 ≤ B t k j z) →
    (∀ t i k, Measurable (Function.uncurry fun z η ↦ (l t).amplitude z η i k)) →
    (∀ t k j, Measurable (Function.uncurry fun z η ↦ (s t).amplitude z η k j)) →
    (∀ t i k z x, ‖(l t).amplitude z x i k‖ ≤ A t i k z * (1 + H * ‖x‖) ^ 2) →
    (∀ t k j z x, ‖(s t).amplitude z x k j‖ ≤ B t k j z * (1 + H * ‖x‖) ^ 2) →
    (∀ t i k z x y, ‖(l t).amplitude z x i k - (l t).amplitude z y i k‖ ≤
      H * A t i k z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖) →
    (∀ t k j z x y, ‖(s t).amplitude z x k j - (s t).amplitude z y k j‖ ≤
      H * B t k j z * (1 + H * ‖x‖ + H * ‖y‖) ^ 2 * ‖x - y‖) →
    (∀ t i k j, (∀ z x, (l t).amplitude z x i k ≠ 0 → x ∈ annularBand H K C) ∨
      (∀ z x, (s t).amplitude z x k j ≠ 0 → x ∈ annularBand H K C)) →
    (∀ t i k j, Integrable (fun p : Space × Space ↦
      A t i k p.1 * B t k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5) (μ t)) →
    (∀ t i k j, Integrable (fun p : Space × Space ↦
      (‖p.1‖ + ‖p.2‖) ^ n *
        (A t i k p.1 * B t k j p.2 * (1 + (‖p.1‖ + ‖p.2‖)) ^ 5)) (μ t)) →
    ∃ p v : Fin 4 → PairL²,
      inner ℝ z (zfast + p 0 + p 1) = inner ℝ z (p 2 + p 3) ∧
      (∀ j i, (T (physicalGapRow (p j) i) : L²) =ᵐ[volume]
        (l j).principalProductAction (s j) (fun k ↦ f k) i) ∧
      (∀ j i, (T (physicalGapRow (v j) i) : L²) =ᵐ[volume]
        (l j).action ((s j).action (fun k ↦ f k)) i) ∧
      (∀ j i, MemLp ((l j).action ((s j).action (fun k ↦ f k)) i) 2 volume) ∧
      H⁻¹ * |gapSignedSum (fun t ↦ inner ℝ z (v t - p t))| ≤
        ∑ t, ∑ i, ∑ k, ∑ j,
          ((∫ o, M t i k j o ∂(μ t)) * (‖P₀ (physicalGapRow z i)‖ ^ 2 +
            ‖P₀ (physicalGapRow z j)‖ ^ 2) / 2 +
          ((K / (2 * C))⁻¹ ^ n * ∫ o, (‖o.1‖ + ‖o.2‖) ^ n * M t i k j o ∂(μ t)) *
            H ^ n * (‖physicalGapRow z i‖ ^ 2 + ‖physicalGapRow z j‖ ^ 2) / 2) := by
  intro H θ m prof a W F σ l s μ M P₀ hH hH₁ hfast hps hpc ha hW hFm E
    hEm hEi hE hEb hAM hBM hA hB haM hbM haB hbB haL hbL hsupp h₀ hn
  have h₀fast (i : Fin 2) : (T (physicalGapRow zfast i) : L²) =ᵐ[volume]
      fun ξ ↦ ∑ j, ∫ s : Space × Space,
        F 0 s (ξ - (1 / 2 : ℝ) • (s.1 + s.2)) i j * f j (ξ - (s.1 + s.2)) ∂(σ 0) := by
    refine (hfast i).trans (.of_forall fun ξ ↦ ?_)
    unfold GapMatrixShiftKernel.action
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he := level_gap_pair_action_dirac_zero (W 0).measure
      (fun z η ↦ (W 0).amplitude z η i j) (f j)
    exact congrFun he.symm ξ
  obtain ⟨p, hp, hcancel⟩ := exists_physical_gap_fast_clock_principal_rows h δ t V₀ hP hpos
    g y₀ g₀ g₁ hg hmetric f z zfast (hf 0) (hf 1) hps hpc ha hW hFm E hEm hEi hE hEb h₀fast
  have hp' := physical_gap_principal_rows_of_fast_clock_action (W 0) a (W 1) (W 2) (W 3) f zfast p hp
  obtain ⟨v, hv, hvL, hbound⟩ := exists_physical_gap_stage_ordered_rows a (W 1) (W 2) (W 3)
    hH hH₁ hK hC A B n hAM hBM hA hB haM hbM haB hbB haL hbL hsupp h₀ hn f z p hf hp'
  exact ⟨p, v, hcancel, hp', hv, hvL, hbound⟩


/-- Absolute integrability of a shifted pairing follows from one absolute
shift moment and two Fourier L² inputs. -/
theorem integrable_level_gap_shift_pairing_of_dominated
    {μ : Measure Space} [SFinite μ] {F : Space × Space → ℂ}
    (hF : Measurable F) {B : Space → ℝ} (hBm : Measurable B) (hBi : Integrable B μ)
    (hB : ∀ z, 0 ≤ B z) {u v : Space → ℂ}
    (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hdom : ∀ p : Space × Space, ‖F p‖ ≤ B p.1 * (‖u (p.2 - p.1)‖ * ‖v p.2‖)) :
    Integrable F (μ.prod volume) := by
  let U : Space → ℝ := fun x ↦ ‖u x‖ ^ 2
  let V : Space → ℝ := fun x ↦ ‖v x‖ ^ 2
  let G : Space × Space → ℝ := fun p ↦ B p.1 * (U (p.2 - p.1) + V p.2) / 2
  have hUm : Measurable U := hum.norm.pow_const 2
  have hVm : Measurable V := hvm.norm.pow_const 2
  have hUi : Integrable U := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hVi : Integrable V := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have hGm : Measurable G :=
    (((hBm.comp measurable_fst).mul
      ((hUm.comp (measurable_snd.sub measurable_fst)).add (hVm.comp measurable_snd))).div_const 2)
  have hGi : Integrable G (μ.prod volume) := by
    apply (integrable_prod_iff hGm.aestronglyMeasurable).2
    refine ⟨.of_forall (fun z ↦ ?_), ?_⟩
    · have hU' := (measurePreserving_sub_right volume z).integrable_comp_of_integrable hUi
      exact ((hU'.add hVi).const_mul (B z)).div_const 2
    · have he : (fun z ↦ ∫ x, ‖G (z, x)‖) = fun z ↦
          B z * ((∫ x, U x) + ∫ x, V x) / 2 := by
        funext z
        have hU' : Integrable (fun x : Space ↦ U (x - z)) :=
          (measurePreserving_sub_right volume z).integrable_comp_of_integrable hUi
        have hz (x : Space) : ‖G (z, x)‖ = B z * (U (x - z) + V x) / 2 :=
          Real.norm_of_nonneg (div_nonneg (mul_nonneg (hB z)
            (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))
        simp_rw [hz]
        rw [integral_div, integral_const_mul, integral_add hU' hVi,
          integral_sub_right_eq_self U z]
      rw [he]
      exact (hBi.mul_const _).div_const 2
  refine hGi.mono' hF.aestronglyMeasurable (.of_forall fun p ↦ (hdom p).trans ?_)
  have h := sq_nonneg (‖u (p.2 - p.1)‖ - ‖v p.2‖)
  dsimp only [G, U, V]
  have hab : ‖u (p.2 - p.1)‖ * ‖v p.2‖ ≤
      (‖u (p.2 - p.1)‖ ^ 2 + ‖v p.2‖ ^ 2) / 2 := by nlinarith only [h]
  exact (mul_le_mul_of_nonneg_left hab (hB p.1)).trans_eq (by ring)


/-- Either endpoint may carry the polynomial Fourier weight in a Hill
pairing. The shifted midpoint costs at most two absolute shift moments. -/
theorem integrable_level_gap_paired_action
    {μ : Measure Space} [SFinite μ] {q : Space → Space → ℂ}
    (hqM : Measurable (Function.uncurry q))
    {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    {B : Space → ℝ} (hBm : Measurable B) (hB : ∀ z, 0 ≤ B z)
    (hBi : Integrable (fun z ↦ B z * (1 + ‖z‖) ^ 2) μ)
    (hq : ∀ z x, ‖q z x‖ ≤ B z * (1 + H * ‖x‖) ^ 2)
    {u v : Space → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hweight : MemLp (fun x ↦ ((1 + ‖x‖) ^ 2 : ℝ) • u x) 2 volume ∨
      MemLp (fun x ↦ ((1 + ‖x‖) ^ 2 : ℝ) • v x) 2 volume) :
    Integrable (fun p : Space × Space ↦ q p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      u (p.2 - p.1) * conj (v p.2)) (μ.prod volume) := by
  let w (x : Space) := (1 + ‖x‖) ^ (2 : ℕ)
  let D (z : Space) := B z * w z
  let F (p : Space × Space) :=
    q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * u (p.2 - p.1) * conj (v p.2)
  have hwm : Measurable w := (measurable_const.add continuous_norm.measurable).pow_const 2
  have hw (x : Space) : 0 ≤ w x := sq_nonneg _
  have hDm : Measurable D := hBm.mul hwm
  have hD (z : Space) : 0 ≤ D z := mul_nonneg (hB z) (hw z)
  have hFm : Measurable F :=
    ((hqM.comp (measurable_fst.prodMk (measurable_snd.sub
      (measurable_fst.const_smul (1 / 2 : ℝ))))).mul
      (hum.comp (measurable_snd.sub measurable_fst))).mul
      (Complex.continuous_conj.measurable.comp (hvm.comp measurable_snd))
  have hbound (z ξ x : Space) (hx : ‖ξ - (1 / 2 : ℝ) • z‖ ≤ ‖x‖ + ‖z‖) :
      ‖q z (ξ - (1 / 2 : ℝ) • z)‖ ≤ D z * w x := by
    have h₁ := (mul_le_of_le_one_left (norm_nonneg (ξ - (1 / 2 : ℝ) • z)) hH₁).trans hx
    have h₂ : 1 + H * ‖ξ - (1 / 2 : ℝ) • z‖ ≤ (1 + ‖z‖) * (1 + ‖x‖) := by
      nlinarith only [h₁, mul_nonneg (norm_nonneg z) (norm_nonneg x)]
    exact ((hq z _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₂ 2) (hB z))).trans_eq
      (by dsimp only [D, w]; rw [mul_pow, mul_assoc])
  have hhalf (z : Space) : ‖(1 / 2 : ℝ) • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have hsub (z ξ : Space) : ‖ξ - (1 / 2 : ℝ) • z‖ ≤ ‖ξ‖ + ‖z‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hhalf z))
  have hadd (z ξ : Space) : ‖ξ - (1 / 2 : ℝ) • z‖ ≤ ‖ξ - z‖ + ‖z‖ := by
    rw [show ξ - (1 / 2 : ℝ) • z = (ξ - z) + (1 / 2 : ℝ) • z by module]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hhalf z))
  rcases hweight with hU | hV
  · refine integrable_level_gap_shift_pairing_of_dominated (u := fun x ↦ w x • u x)
      hFm hDm hBi hD (hwm.smul hum) hvm hU hv fun p ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_smul, Real.norm_of_nonneg (hw _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hbound _ _ _ (hadd _ _)) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  · refine integrable_level_gap_shift_pairing_of_dominated (v := fun x ↦ w x • v x)
      hFm hDm hBi hD hum (hwm.smul hvm) hu hV fun p ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_smul, Real.norm_of_nonneg (hw _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hbound _ _ _ (hsub _ _)) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)


private theorem integrable_level_gap_bounded_pairing
    {μ : Measure Space} [SFinite μ] {q : Space → Space → ℂ}
    (hqM : Measurable (Function.uncurry q))
    {B : Space → ℝ} (hBm : Measurable B) (hB : ∀ z, 0 ≤ B z)
    (hBi : Integrable B μ) (hq : ∀ z x, ‖q z x‖ ≤ B z)
    {u v : Space → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun p : Space × Space ↦ q p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      u (p.2 - p.1) * conj (v p.2)) (μ.prod volume) := by
  refine integrable_level_gap_shift_pairing_of_dominated ?_ hBm hBi hB hum hvm hu hv fun p ↦ ?_
  · exact ((hqM.comp (measurable_fst.prodMk (measurable_snd.sub
      (measurable_fst.const_smul (1 / 2 : ℝ))))).mul
      (hum.comp (measurable_snd.sub measurable_fst))).mul
      (Complex.continuous_conj.measurable.comp (hvm.comp measurable_snd))
  · simp only [norm_mul, Complex.norm_conj]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hq _ _) (norm_nonneg _)) (norm_nonneg _)

/-- The Hilbert adjoint of a bounded physical Weyl block is represented by
the reflected, transposed shift action. Consequently the two square terms
use the same ordered symbols as the composition-defect estimate. -/
theorem fourier_physical_gap_weyl_block_adjoint
    (a : GapMatrixShiftKernel) (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j (u : L²), Q i j u =ᵐ[volume]
      weylFourierOp a.measure (fun z ξ ↦ a.amplitude z ξ i j) u)
    (E : Fin 2 → Fin 2 → Space → ℝ)
    (hEm : ∀ i j, Measurable (E i j)) (hE : ∀ i j z, 0 ≤ E i j z)
    (hEi : ∀ i j, Integrable (E i j) a.measure)
    (haM : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i j))
    (hEa : ∀ i j z ξ, ‖a.amplitude z ξ i j‖ ≤ E i j z)
    (z : PairL²) {f : Fin 2 → Space → ℂ} (hf : ∀ j, Measurable (f j))
    (hz : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) :
    ∀ i, (T (physicalGapRow ((levelGapWeylBlock Q).adjoint z) i) : L²) =ᵐ[volume]
      a.adjoint.action f i := by
  let b := a.adjoint
  let E' (i j : Fin 2) (z : Space) := E j i (-z)
  have hE'm (i j : Fin 2) : Measurable (E' i j) := (hEm j i).comp measurable_neg
  have hE'i (i j : Fin 2) : Integrable (E' i j) b.measure := by
    have hn := (integrable_map_measure (μ := a.measure) (hE'm i j).aestronglyMeasurable
      (measurable_neg : Measurable (fun z : Space ↦ -z)).aemeasurable).2
    apply hn
    have he : E' i j ∘ (fun z : Space ↦ -z) = E j i := by
      funext z
      simp only [Function.comp_apply, E', neg_neg]
    simpa only [he] using hEi j i
  have hbM (i j : Fin 2) : Measurable (Function.uncurry fun z ξ ↦ b.amplitude z ξ i j) :=
    Complex.continuous_conj.measurable.comp
      ((haM j i).comp (measurable_fst.neg.prodMk measurable_snd))
  have hEb (i j : Fin 2) (z ξ : Space) : ‖b.amplitude z ξ i j‖ ≤ E' i j z := by
    change ‖conj (a.amplitude (-z) ξ j i)‖ ≤ E j i (-z)
    simpa only [Complex.norm_conj] using hEa j i (-z) ξ
  choose R hR _ using fun i j ↦
    exists_level_midpoint_shift_clm (σ := b.measure) (s := id)
      measurable_id (hbM i j) (hE'm i j) (hE'i i j) (hEb i j)
  have hrepR (w : PairL²) {g : Fin 2 → Space → ℂ} (hg : ∀ j, Measurable (g j))
      (hw : ∀ j, (T (physicalGapRow w j) : L²) =ᵐ[volume] g j) :
      ∀ i, (T (physicalGapRow (levelGapWeylBlock R w) i) : L²) =ᵐ[volume] b.action g i :=
    fourier_physical_gap_weyl_block_rows b R hR w hg hw
  have he : (levelGapWeylBlock Q).adjoint z = levelGapWeylBlock R z := by
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    let u (j : Fin 2) := (T (physicalGapRow w j) : L²)
    let v (j : Fin 2) := (T (physicalGapRow z j) : L²)
    have hu (j : Fin 2) : Measurable (u j : Space → ℂ) := (Lp.stronglyMeasurable (u j)).measurable
    have hv (j : Fin 2) : Measurable (v j : Space → ℂ) := (Lp.stronglyMeasurable (v j)).measurable
    exact physical_gap_inner_eq_adjoint_kernel a w z (levelGapWeylBlock Q w)
      (levelGapWeylBlock R z) (fun j ↦ u j) (fun j ↦ v j)
      (fun _ ↦ .rfl) (fun _ ↦ .rfl)
      (fourier_physical_gap_weyl_block_rows a Q hQ w hu (fun _ ↦ .rfl))
      (hrepR z hv (fun _ ↦ .rfl))
      (fun i j ↦ integrable_level_gap_bounded_pairing (haM i j) (hEm i j) (hE i j)
        (hEi i j) (hEa i j) (hu j) (hv i) (Lp.memLp (u j)) (Lp.memLp (v i)))
      (fun i j ↦ integrable_level_gap_bounded_pairing (hbM i j) (hE'm i j)
        (fun x ↦ hE j i (-x)) (hE'i i j) (hEb i j) (hv j) (hu i)
        (Lp.memLp (v j)) (Lp.memLp (u i)))
  rw [he]
  exact hrepR z hf hz


private theorem measurable_gap_matrix_action (a : GapMatrixShiftKernel)
    (ha : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i j))
    {f : Fin 2 → Space → ℂ} (hf : ∀ i, Measurable (f i)) (i : Fin 2) :
    Measurable (a.action f i) := by
  exact Finset.measurable_sum _ fun j _ ↦ lower_gap_weyl_measurable (ha i j) (hf j)

private theorem physical_gap_eq_of_fourier_rows {u v : PairL²}
    (h : ∀ i, (T (physicalGapRow u i) : L²) =ᵐ[volume] T (physicalGapRow v i)) :
    u = v := by
  have he (i : Fin 2) : physicalGapRow u i = physicalGapRow v i := (T).injective (Lp.ext (h i))
  apply WithLp.ofLp_injective
  exact Prod.ext (he 0) (he 1)

/-- The squares from the physical evolution agree with the composed
matrix rows used to estimate the stage defects. -/
theorem physical_gap_weyl_square_eq_of_fourier_rows
    (a : GapMatrixShiftKernel) (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j (u : L²), Q i j u =ᵐ[volume]
      weylFourierOp a.measure (fun z ξ ↦ a.amplitude z ξ i j) u)
    (E : Fin 2 → Fin 2 → Space → ℝ)
    (hEm : ∀ i j, Measurable (E i j)) (hE : ∀ i j z, 0 ≤ E i j z)
    (hEi : ∀ i j, Integrable (E i j) a.measure)
    (haM : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i j))
    (hEa : ∀ i j z ξ, ‖a.amplitude z ξ i j‖ ≤ E i j z)
    (z v : PairL²) {f : Fin 2 → Space → ℂ} (hf : ∀ j, Measurable (f j))
    (hz : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j)
    (hv : ∀ j, (T (physicalGapRow v j) : L²) =ᵐ[volume] a.adjoint.action (a.action f) j) :
    (levelGapWeylBlock Q).adjoint (levelGapWeylBlock Q z) = v := by
  apply physical_gap_eq_of_fourier_rows
  intro i
  exact (fourier_physical_gap_weyl_block_adjoint a Q hQ E hEm hE hEi haM hEa
    (levelGapWeylBlock Q z) (measurable_gap_matrix_action a haM hf)
    (fourier_physical_gap_weyl_block_rows a Q hQ z hf hz) i).trans (hv i).symm

/-- The second ordered Hill term uses the actual physical Hill output
before the bounded cutoff is applied. -/
theorem physical_gap_weyl_after_hill_eq_of_fourier_rows
    (a q : GapMatrixShiftKernel) (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j (u : L²), Q i j u =ᵐ[volume]
      weylFourierOp q.measure (fun z ξ ↦ q.amplitude z ξ i j) u)
    (haM : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i j))
    (Az v : PairL²) {f : Fin 2 → Space → ℂ} (hf : ∀ j, Measurable (f j))
    (hAz : ∀ j, (T (physicalGapRow Az j) : L²) =ᵐ[volume] a.action f j)
    (hv : ∀ j, (T (physicalGapRow v j) : L²) =ᵐ[volume] q.action (a.action f) j) :
    levelGapWeylBlock Q Az = v := by
  apply physical_gap_eq_of_fourier_rows
  intro i
  exact (fourier_physical_gap_weyl_block_rows q Q hQ Az
    (measurable_gap_matrix_action a haM hf) hAz i).trans (hv i).symm


private theorem memLp_polynomial_schwartz (f : Sc) :
    MemLp (fun x ↦ ((1 + ‖x‖) ^ 2 : ℝ) • f x) 2 volume := by
  let g (x : Space) : ℝ := (1 + ‖x‖ ^ 2) ^ (1 : ℝ)
  have hg : g.HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow Space 1
  let G := SchwartzMap.smulLeftCLM ℂ (fun x ↦ (g x : ℂ)) f
  have hG (x : Space) : G x = (g x : ℂ) • f x :=
    SchwartzMap.smulLeftCLM_apply_apply (Complex.hasTemperateGrowth_ofReal.comp hg) _ _
  apply ((G.memLp 2 (by norm_num) volume).const_smul (2 : ℝ)).mono
  · exact (((measurable_const.add continuous_norm.measurable).pow_const 2).smul
      f.continuous.measurable).aestronglyMeasurable
  · refine .of_forall fun x ↦ ?_
    change ‖((1 + ‖x‖) ^ 2 : ℝ) • f x‖ ≤ ‖(2 : ℝ) • G x‖
    rw [hG, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), Complex.norm_real]
    have hg₀ : 0 ≤ g x := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hg₀, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [g, Real.rpow_one]
    nlinarith only [sq_nonneg (‖x‖ - 1)]

/-- The unbounded Hill factor may be paired with a cutoff output in L².
The initial physical test rows supply the two powers of Fourier weight
needed on either side of the adjoint identity. -/
theorem physical_gap_hill_pairing_of_ordered_rows
    (a : GapMatrixShiftKernel) (z qz Az s : PairL²)
    {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (E : Fin 2 → Fin 2 → Space → ℝ)
    (hEm : ∀ i j, Measurable (E i j)) (hE : ∀ i j z, 0 ≤ E i j z)
    (hEi : ∀ i j, Integrable (fun z ↦ E i j z * (1 + ‖z‖) ^ 2) a.measure)
    (haM : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i j))
    (hEa : ∀ i j z ξ, ‖a.amplitude z ξ i j‖ ≤ E i j z * (1 + H * ‖ξ‖) ^ 2)
    (f : Fin 2 → Sc) (v : Fin 2 → Space → ℂ)
    (hv : ∀ j, Measurable (v j))
    (hz : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j)
    (hqz : ∀ j, (T (physicalGapRow qz j) : L²) =ᵐ[volume] v j)
    (hAz : ∀ j, (T (physicalGapRow Az j) : L²) =ᵐ[volume] a.action (fun j ↦ f j) j)
    (hs : ∀ j, (T (physicalGapRow s j) : L²) =ᵐ[volume] a.adjoint.action v j) :
    inner ℝ Az qz = inner ℝ z s := by
  let b := a.adjoint
  let E' (i j : Fin 2) (z : Space) := E j i (-z)
  have hE'm (i j : Fin 2) : Measurable (E' i j) := (hEm j i).comp measurable_neg
  have hE'i (i j : Fin 2) : Integrable (fun z ↦ E' i j z * (1 + ‖z‖) ^ 2) b.measure := by
    let G (z : Space) := E' i j z * (1 + ‖z‖) ^ (2 : ℕ)
    have hG : Measurable G := (hE'm i j).mul ((measurable_const.add continuous_norm.measurable).pow_const 2)
    have hn := (integrable_map_measure (μ := a.measure) hG.aestronglyMeasurable
      (measurable_neg : Measurable (fun z : Space ↦ -z)).aemeasurable).2
    apply hn
    have he : G ∘ (fun z : Space ↦ -z) = fun z ↦ E j i z * (1 + ‖z‖) ^ 2 := by
      funext z
      simp only [Function.comp_apply, G, E', neg_neg, norm_neg]
    simpa only [he] using hEi j i
  have hbM (i j : Fin 2) : Measurable (Function.uncurry fun z ξ ↦ b.amplitude z ξ i j) :=
    Complex.continuous_conj.measurable.comp
      ((haM j i).comp (measurable_fst.neg.prodMk measurable_snd))
  have hEb (i j : Fin 2) (z ξ : Space) :
      ‖b.amplitude z ξ i j‖ ≤ E' i j z * (1 + H * ‖ξ‖) ^ 2 := by
    change ‖conj (a.amplitude (-z) ξ j i)‖ ≤ E j i (-z) * (1 + H * ‖ξ‖) ^ 2
    simpa only [Complex.norm_conj] using hEa j i (-z) ξ
  have hv₂ (j : Fin 2) : MemLp (v j) 2 volume :=
    (Lp.memLp (T (physicalGapRow qz j))).ae_eq (hqz j)
  exact physical_gap_inner_eq_adjoint_kernel a z qz Az s (fun i ↦ f i) v hz hqz hAz hs
    (fun i j ↦ integrable_level_gap_paired_action (haM i j) hH hH₁ (hEm i j) (hE i j)
      (hEi i j) (hEa i j) (f j).continuous.measurable (hv i)
      ((f j).memLp 2 (by norm_num) volume) (hv₂ i) (Or.inl (memLp_polynomial_schwartz (f j))))
    (fun i j ↦ integrable_level_gap_paired_action (hbM i j) hH hH₁ (hE'm i j)
      (fun x ↦ hE j i (-x)) (hE'i i j) (hEb i j) (hv j) (f i).continuous.measurable
      (hv₂ j) ((f i).memLp 2 (by norm_num) volume) (Or.inr (memLp_polynomial_schwartz (f i))))


/-- The signed defect computed from the four ordered Fourier rows is
the signed defect in the physical energy derivative. -/
theorem physical_gap_stage_hill_defects_eq
    (a q c r : GapMatrixShiftKernel) {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1)
    (Q C R : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j (u : L²), Q i j u =ᵐ[volume]
      weylFourierOp q.measure (fun z ξ ↦ q.amplitude z ξ i j) u)
    (hC : ∀ i j (u : L²), C i j u =ᵐ[volume]
      weylFourierOp c.measure (fun z ξ ↦ c.amplitude z ξ i j) u)
    (hR : ∀ i j (u : L²), R i j u =ᵐ[volume]
      weylFourierOp r.measure (fun z ξ ↦ r.amplitude z ξ i j) u)
    (E₁ E₂ E₃ : Fin 2 → Fin 2 → Space → ℝ)
    (hE₁m : ∀ i j, Measurable (E₁ i j)) (hE₁ : ∀ i j z, 0 ≤ E₁ i j z)
    (hE₁i : ∀ i j, Integrable (fun z ↦ E₁ i j z * (1 + ‖z‖) ^ 2) a.measure)
    (haM : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i j))
    (ha : ∀ i j z ξ, ‖a.amplitude z ξ i j‖ ≤ E₁ i j z * (1 + H * ‖ξ‖) ^ 2)
    (hqM : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ q.amplitude z ξ i j))
    (hE₂m : ∀ i j, Measurable (E₂ i j)) (hE₂ : ∀ i j z, 0 ≤ E₂ i j z)
    (hE₂i : ∀ i j, Integrable (E₂ i j) c.measure)
    (hcM : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ c.amplitude z ξ i j))
    (hc : ∀ i j z ξ, ‖c.amplitude z ξ i j‖ ≤ E₂ i j z)
    (hE₃m : ∀ i j, Measurable (E₃ i j)) (hE₃ : ∀ i j z, 0 ≤ E₃ i j z)
    (hE₃i : ∀ i j, Integrable (E₃ i j) r.measure)
    (hrM : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ r.amplitude z ξ i j))
    (hr : ∀ i j z ξ, ‖r.amplitude z ξ i j‖ ≤ E₃ i j z)
    (f : Fin 2 → Sc) (z Az : PairL²) (v p : Fin 4 → PairL²)
    (hz : ∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j)
    (hAz : ∀ j, (T (physicalGapRow Az j) : L²) =ᵐ[volume] a.action (fun j ↦ f j) j)
    (hv : ∀ t i, (T (physicalGapRow (v t) i) : L²) =ᵐ[volume]
      (gapOrderedFactors a q c r t).1.action ((gapOrderedFactors a q c r t).2.action (fun j ↦ f j)) i) :
    inner ℝ Az (levelGapWeylBlock Q z) = inner ℝ z (v 0) ∧
    gapSignedSum (fun j ↦ inner ℝ z (v j - p j)) =
      inner ℝ z (v 0 - p 0) + inner ℝ z (levelGapWeylBlock Q Az - p 1) -
        inner ℝ z ((levelGapWeylBlock C).adjoint (levelGapWeylBlock C z) - p 2) -
        inner ℝ z ((levelGapWeylBlock R).adjoint (levelGapWeylBlock R z) - p 3) := by
  have hf (j : Fin 2) : Measurable (f j : Space → ℂ) := (f j).continuous.measurable
  have hqz := fourier_physical_gap_weyl_block_rows q Q hQ z hf hz
  have h₀ := physical_gap_hill_pairing_of_ordered_rows a z (levelGapWeylBlock Q z) Az (v 0)
    hH hH₁ E₁ hE₁m hE₁ hE₁i haM ha f (q.action (fun j ↦ f j))
    (measurable_gap_matrix_action q hqM hf) hz hqz hAz (hv 0)
  have h₁ := physical_gap_weyl_after_hill_eq_of_fourier_rows a q Q hQ haM Az (v 1)
    hf hAz (hv 1)
  have h₂ := physical_gap_weyl_square_eq_of_fourier_rows c C hC E₂ hE₂m hE₂ hE₂i hcM hc z (v 2)
    hf hz (hv 2)
  have h₃ := physical_gap_weyl_square_eq_of_fourier_rows r R hR E₃ hE₃m hE₃ hE₃i hrM hr z (v 3)
    hf hz (hv 3)
  exact ⟨h₀, by rw [h₁, h₂, h₃, gapSignedSum]⟩


/-- The physical drift terms in the integrated identity are skew on
the scheduled test rows. The Fourier domain condition on the quadratic
pairing uses the same drift density as the stage symbol estimates. -/
theorem physical_gap_stage_drift_skew
    (B : Fin 3 → ST → ℝ) (t : ℝ) (z q Bz BQz : PairL²)
    (b : Fin 3 → Sc) (hb : ∀ i y, b i y = (B i (t, y) : ℂ))
    (f : Fin 2 → Sc) (v : Fin 2 → Space → ℂ) (hv : ∀ i, Measurable (v i))
    (hz : ∀ i, (T (physicalGapRow z i) : L²) =ᵐ[volume] f i)
    (hq : ∀ i, (T (physicalGapRow q i) : L²) =ᵐ[volume] v i)
    (hBz : ∀ i, (T (physicalGapRow Bz i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action (fun j ↦ f j) i)
    (hBQz : ∀ i, (T (physicalGapRow BQz i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action v i)
    (hE : Integrable (fun z ↦ levelGapDriftDensity B t z * (1 + ‖z‖) ^ 2)) :
    inner ℝ Bz q = -inner ℝ z BQz := by
  let a := levelGapTransportKernel B t
  let D := levelGapDriftDensity B t
  let d := levelScaledGraphDriftAmplitude B t 1
  obtain ⟨hdm, hDm⟩ := measurable_level_gap_physical_drift (H := 1) b hb
  have hD (z : Space) : 0 ≤ D z := by
    unfold D levelGapDriftDensity
    positivity
  have haM (i j : Fin 2) : Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i j) := by
    change Measurable (fun p : Space × Space ↦
      (d p.1 p.2 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j)
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact hdm.mul measurable_const
  have hAd (i j : Fin 2) (z ξ : Space) :
      ‖a.amplitude z ξ i j‖ ≤ D z * (1 + (1 : ℝ) * ‖ξ‖) ^ 2 := by
    have he := (level_gap_scaled_drift_symbol_bounds B t (H := 1) zero_le_one).1 z ξ
    change ‖(d z ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j‖ ≤ _
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using he
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, norm_zero]
      exact mul_nonneg (hD z) (sq_nonneg _)
  have hv₂ (i : Fin 2) : MemLp (v i) 2 volume := (Lp.memLp (T (physicalGapRow q i))).ae_eq (hq i)
  exact physical_gap_drift_pairing B t z q Bz BQz (fun i ↦ f i) v hz hq hBz hBQz
    (fun i j ↦ integrable_level_gap_paired_action (haM i j) zero_le_one le_rfl hDm hD
      hE (hAd i j) (f j).continuous.measurable (hv i) ((f j).memLp 2 (by norm_num) volume)
      (hv₂ i) (Or.inl (memLp_polynomial_schwartz (f j))))
    (fun i j ↦ integrable_level_gap_paired_action (haM i j) zero_le_one le_rfl hDm hD
      hE (hAd i j) (hv j) (f i).continuous.measurable (hv₂ j)
      ((f i).memLp 2 (by norm_num) volume) (Or.inr (memLp_polynomial_schwartz (f i))))


/-- Two shift moments of the cutoff preserve the Fourier weight needed
to apply the scheduled drift to the cutoff output. Both rows have
physical L² representatives, even though the drift is unbounded. -/
theorem exists_physical_gap_drift_after_weyl_rows
    (B : Fin 3 → ST → ℝ) (t : ℝ) (b : Fin 3 → Sc)
    (hb : ∀ i y, b i y = (B i (t, y) : ℂ))
    (hD : Integrable (fun z ↦ levelGapDriftDensity B t z * japaneseBracket z ^ (2 : ℝ)))
    (q : GapMatrixShiftKernel) (E : Fin 2 → Fin 2 → Space → ℝ)
    (hqm : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ q.amplitude z ξ i j))
    (hEi : ∀ i j, Integrable (fun z ↦ E i j z * japaneseBracket z ^ (2 : ℝ)) q.measure)
    (hq : ∀ i j z ξ, ‖q.amplitude z ξ i j‖ ≤ E i j z)
    (f : Fin 2 → Sc) :
    (∃ v : PairL², ∀ i, (T (physicalGapRow v i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action (q.action (fun j ↦ f j)) i) ∧
    ∀ i, MemLp ((levelGapTransportKernel B t).action (q.action (fun j ↦ f j)) i) 2 volume := by
  let a := levelGapTransportKernel B t
  let D := levelGapDriftDensity B t
  have hpow (z : Space) : (2 * japaneseBracket z) ^ (2 : ℝ) = 4 * japaneseBracket z ^ (2 : ℝ) := by
    simp only [Real.rpow_two]
    ring
  have hf (j : Fin 2) : MemLp (fun x ↦ japaneseBracket x ^ (2 : ℝ) • f j x) 2 volume := by
    apply (memLp_polynomial_schwartz (f j)).mono
    · exact ((continuous_japaneseBracket_rpow 2).measurable.smul
        (f j).continuous.measurable).aestronglyMeasurable
    · refine .of_forall fun x ↦ ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _),
        Real.norm_of_nonneg (sq_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.rpow_two]
      change (√(1 + ‖x‖ ^ 2)) ^ 2 ≤ _
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [norm_nonneg x]
  have hqw (i : Fin 2) :
      MemLp (fun x ↦ japaneseBracket x ^ (2 : ℝ) • q.action (fun j ↦ f j) i x) 2 volume := by
    have hentry (j : Fin 2) :
        MemLp (fun x ↦ japaneseBracket x ^ (2 : ℝ) •
          weylFourierOp q.measure (fun z ξ ↦ q.amplitude z ξ i j) (f j) x) 2 volume := by
      obtain ⟨_, hh, _⟩ := memLp_weylShiftIntegral 2 0 (hqm i j)
        (.of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hq i j z ξ)
        (by
          simp only [sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_zero, add_zero, hpow]
          convert (hEi i j).const_mul (4 : ℝ) using 1
          ext z
          ring) (hf j)
      simpa only [sub_zero, weylShiftIntegral, weylFourierOp] using hh
    convert (hentry 0).add (hentry 1) using 1
    funext x
    simp only [GapMatrixShiftKernel.action, Fin.sum_univ_two, Pi.add_apply, smul_add]
  obtain ⟨hdm, _⟩ := measurable_level_gap_physical_drift (H := 1) b hb
  have hDpos (z : Space) : 0 ≤ D z := by unfold D levelGapDriftDensity; positivity
  have haM (i j : Fin 2) : Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i j) := by
    change Measurable (fun p : Space × Space ↦
      (levelScaledGraphDriftAmplitude B t 1 p.1 p.2 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j)
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact hdm.mul measurable_const
  have ha (i j : Fin 2) (z ξ : Space) :
      ‖a.amplitude z ξ i j‖ ≤ (4 * D z) * japaneseBracket ξ ^ (2 : ℝ) := by
    have hb₂ : 1 + ‖ξ‖ ≤ 2 * japaneseBracket ξ := by
      rw [two_mul]
      exact add_le_add (one_le_japaneseBracket ξ) (norm_le_japaneseBracket ξ)
    have he := (level_gap_scaled_drift_symbol_bounds B t (H := 1) zero_le_one).1 z ξ
    change ‖(levelScaledGraphDriftAmplitude B t 1 z ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j‖ ≤ _
    by_cases hij : i = j
    · subst j
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Real.rpow_two]
      rw [one_mul] at he
      exact he.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hb₂ 2) (hDpos z)).trans_eq (by ring))
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (hDpos z))
        (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
  have haI : Integrable (fun z ↦ (4 * D z) * (2 * japaneseBracket z) ^ (2 : ℝ)) a.measure := by
    change Integrable _ volume
    simp only [hpow]
    convert hD.const_mul (16 : ℝ) using 1
    ext z
    change 4 * D z * (4 * _) = 16 * (D z * _)
    ring
  have hav (i : Fin 2) : MemLp (a.action (q.action (fun j ↦ f j)) i) 2 volume := by
    have hentry (j : Fin 2) :
        MemLp (weylFourierOp a.measure (fun z ξ ↦ a.amplitude z ξ i j)
          (q.action (fun j ↦ f j) j)) 2 volume := by
      obtain ⟨_, hh, _⟩ := memLp_weylShiftIntegral 2 2 (haM i j) (.of_forall (ha i j))
        (by simpa only [sub_self, abs_zero, zero_add, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
          using haI) (hqw j)
      change MemLp (fun x ↦ japaneseBracket x ^ ((2 : ℝ) - 2) •
        weylFourierOp a.measure (fun z ξ ↦ a.amplitude z ξ i j)
          (q.action (fun j ↦ f j) j) x) 2 volume at hh
      simpa only [sub_self, Real.rpow_zero, one_smul] using hh
    convert (hentry 0).add (hentry 1) using 1
    funext x
    change (∑ j, weylFourierOp a.measure (fun z ξ ↦ a.amplitude z ξ i j)
      (q.action (fun j ↦ f j) j) x) = _
    rw [Fin.sum_univ_two, Pi.add_apply]
  let v : PairL² := WithLp.toLp 2 ((T).symm ((hav 0).toLp _), (T).symm ((hav 1).toLp _))
  refine ⟨⟨v, fun i ↦ ?_⟩, hav⟩
  have hrow : physicalGapRow v i = (T).symm ((hav i).toLp _) := by fin_cases i <;> rfl
  rw [hrow, LinearIsometryEquiv.apply_symm_apply]
  exact (hav i).coeFn_toLp


/-- The adjacent weighted Hill squares for a compact physical test follow
from the actual fast-clock Hill rows and the reflected cutoff
compositions. The error integral uses the same physical rows as the
stage symbol estimates. -/
theorem integral_fast_clock_gap_squares_of_ordered_rows
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hB : ∀ j, ContDiff ℝ ∞ (B j))
    {a b h δ γ : ℝ} (hab : a ≤ b) (hh : 0 < h) (hδ : 0 ≤ δ)
    {A widths : ℕ → ℝ} (ht : ∀ j, 0 < widths j) (i : ℕ)
    (ha : ∀ y, (a, y) ∉ tsupport w) (hb : ∀ y, (b, y) ∉ tsupport w)
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (V₀ : ℝ → ℝ) (g₀ : ℝ → Fin 3 → Fin 3 → ℂ)
    (g₁ : ℝ → Fin 3 → Fin 3 → Sc) (q : ℝ → GapMatrixShiftKernel)
    (E : ℝ → Fin 2 → Fin 2 → Space → ℝ) (bs : ℝ → Fin 3 → Sc)
    (Q Qfast Qslow C Sroot : ℝ → Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQreg : ∀ i j, Differentiable ℝ (fun t ↦ Q t i j) ∧
      Continuous (deriv (fun t ↦ Q t i j)))
    (hCreg : ∀ i j, Continuous (fun t ↦ C t i j))
    (hSreg : ∀ i j, Continuous (fun t ↦ Sroot t i j))
    (v p : Fin 4 → ℝ → PairL²) (Az Bz u : ℝ → PairL²)
    (Eq : ℝ → Fin 2 → Fin 2 → Space → ℝ) :
    let H := sourceScheduleScale h δ
    let z : ℝ → PairL² := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t,
      spacetimeSchwartzSliceL2 p₂ t)
    let f : ℝ → Fin 2 → Sc := fun t ↦ ![𝓕 (physicalGapSchwartzSlice p₁ t),
      𝓕 (physicalGapSchwartzSlice p₂ t)]
    let K := fun t ↦ annularHillMatrixKernel (H t) (V₀ (levelGapFastPhase h δ t)) (g₀ t) (g₁ t)
    let Qp := fun t ↦ levelGapWeylBlock (Q t)
    let Cp := fun t ↦ levelGapWeylBlock (C t)
    let Sp := fun t ↦ levelGapWeylBlock (Sroot t)
    let r := levelRamp (A i) (Real.sqrt (A i))
    let F := smoothLevel γ (δ / 32) A widths i
    let G := smoothLevel γ (δ / 32) A widths (i + 1)
    (∀ t ∈ uIcc a b, H t ≤ 1) →
    (∀ t ∈ uIcc a b, HasDerivAt z ((H t)⁻¹ • Az t + u t - Bz t) t) →
    (∀ t, HasDerivAt Qp ((H t)⁻¹ • levelGapWeylBlock (Qfast t) +
      levelGapWeylBlock (Qslow t)) t) →
    (∀ t i j (x : L²), Q t i j x =ᵐ[volume]
      weylFourierOp (q t).measure (fun z ξ ↦ (q t).amplitude z ξ i j) x) →
    (∀ t i j, Measurable (Function.uncurry fun z ξ ↦ (q t).amplitude z ξ i j)) →
    (∀ t i j, Measurable (E t i j)) →
    (∀ t i j z, 0 ≤ E t i j z) →
    (∀ t i j, Integrable (fun z ↦ E t i j z * (1 + ‖z‖) ^ 2) (K t).measure) →
    (∀ t i j z ξ, ‖(K t).amplitude z ξ i j‖ ≤ E t i j z * (1 + H t * ‖ξ‖) ^ 2) →
    (∀ t i y, bs t i y = (B i (t, y) : ℂ)) →
    (∀ t, Integrable (fun z ↦ levelGapDriftDensity B t z * (1 + ‖z‖) ^ 2)) →
    (∀ t i, (T (physicalGapRow (Az t) i) : L²) =ᵐ[volume] (K t).action (fun j ↦ f t j) i) →
    (∀ t i, (T (physicalGapRow (Bz t) i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action (fun j ↦ f t j) i) →
    (∀ t i, (T (physicalGapRow (v 0 t) i) : L²) =ᵐ[volume]
      (K t).adjoint.action ((q t).action (fun j ↦ f t j)) i) →
    (∀ t i j, Integrable (fun z ↦ Eq t i j z * japaneseBracket z ^ (2 : ℝ)) (q t).measure) →
    (∀ t i j z ξ, ‖(q t).amplitude z ξ i j‖ ≤ Eq t i j z) →
    (∀ t, inner ℝ (z t) (levelGapWeylBlock (Qfast t) (z t) + p 0 t + p 1 t) =
      inner ℝ (z t) (p 2 t + p 3 t)) →
    ∃ BQz : ℝ → PairL²,
    (∀ t i, (T (physicalGapRow (BQz t) i) : L²) =ᵐ[volume]
      (levelGapTransportKernel B t).action ((q t).action (fun j ↦ f t j)) i) ∧
    (∀ t i, MemLp ((levelGapTransportKernel B t).action ((q t).action (fun j ↦ f t j)) i) 2 volume) ∧
    let errors := physicalGapSignedError H r F δ z Az (v 0) Bz BQz u p Qp
      (fun t ↦ levelGapWeylBlock (Qslow t)) Cp Sp
    IntervalIntegrable errors volume a b ∧
      ∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
        (∫ t in a..b, r t ^ 2 * Real.exp (-J t) ^ 2 * H t ^ (1 / 2 : ℝ) *
          (H t)⁻¹ * ‖Cp t (z t)‖ ^ 2) ≤ -(∫ t in a..b, errors t) := by
  intro H z f K Qp Cp Sp r F G hsmall hderiv hQd hQ hqM hEm hE hEi hEa hbs hBi
    hAz hBz hv hEqi hEq hcancel
  have hd (t : ℝ) :
      Integrable (fun z ↦ levelGapDriftDensity B t z * japaneseBracket z ^ (2 : ℝ)) := by
    refine (hBi t).mono' ?_ (.of_forall fun z ↦ ?_)
    · exact ((measurable_level_gap_physical_drift (H := 1) (bs t) (hbs t)).2.mul
        (continuous_japaneseBracket_rpow 2).measurable).aestronglyMeasurable
    · have hpos : 0 ≤ levelGapDriftDensity B t z := by unfold levelGapDriftDensity; positivity
      rw [Real.rpow_two, Real.norm_of_nonneg (mul_nonneg hpos (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ hpos
      change (√(1 + ‖z‖ ^ 2)) ^ 2 ≤ _
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [norm_nonneg z]
  have hBQ (t : ℝ) := exists_physical_gap_drift_after_weyl_rows B t (bs t) (hbs t) (hd t)
    (q t) (Eq t) (hqM t) (hEqi t) (hEq t) (f t)
  let BQz (t : ℝ) := (hBQ t).1.choose
  have hBQz (t : ℝ) := (hBQ t).1.choose_spec
  refine ⟨BQz, hBQz, fun t ↦ (hBQ t).2, ?_⟩
  let errors := physicalGapSignedError H r F δ z Az (v 0) Bz BQz u p Qp
    (fun t ↦ levelGapWeylBlock (Qslow t)) Cp Sp
  change IntervalIntegrable errors volume a b ∧ _
  have hf (t : ℝ) (j : Fin 2) : Measurable (f t j : Space → ℂ) :=
    (f t j).continuous.measurable
  have hz (t : ℝ) (j : Fin 2) : (T (physicalGapRow (z t) j) : L²) =ᵐ[volume] f t j := by
    have hslice (p : 𝓢(ST, ℂ)) : spacetimeSchwartzSliceL2 p t = (physicalGapSchwartzSlice p t).toLp 2 volume := by
      apply Lp.ext
      have he : ((spacetimeSchwartzSliceL2 p t : L²) : Space → ℂ) =ᵐ[volume] fun y ↦ p (t, y) :=
        (memLp_spacetimeSchwartz_slice p t).coeFn_toLp
      exact he.trans (((physicalGapSchwartzSlice p t).coeFn_toLp two_ne_zero volume).trans
        (.of_forall (physicalGapSchwartzSlice_apply p t))).symm
    fin_cases j
    · change (T (spacetimeSchwartzSliceL2 p₁ t) : L²) =ᵐ[volume] (𝓕 (physicalGapSchwartzSlice p₁ t) : Sc)
      rw [hslice]
      change (𝓕 ((physicalGapSchwartzSlice _ t).toLp 2 volume) : L²) =ᵐ[volume] _
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 (physicalGapSchwartzSlice p₁ t) : Sc).coeFn_toLp two_ne_zero volume
    · change (T (spacetimeSchwartzSliceL2 p₂ t) : L²) =ᵐ[volume] (𝓕 (physicalGapSchwartzSlice p₂ t) : Sc)
      rw [hslice]
      change (𝓕 ((physicalGapSchwartzSlice _ t).toLp 2 volume) : L²) =ᵐ[volume] _
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 (physicalGapSchwartzSlice p₂ t) : Sc).coeFn_toLp two_ne_zero volume
  have hqz (t : ℝ) := fourier_physical_gap_weyl_block_rows (q t) (Q t) (hQ t) (z t) (hf t) (hz t)
  have hAE (t : ℝ) (ht : t ∈ uIcc a b) :
      inner ℝ (Az t) (Qp t (z t)) = inner ℝ (z t) (v 0 t) := by
    exact physical_gap_hill_pairing_of_ordered_rows (K t) (z t) (Qp t (z t)) (Az t) (v 0 t)
      (mul_nonneg hh.le (Real.exp_pos _).le) (hsmall t ht) (E t) (hEm t) (hE t) (hEi t)
      (measurable_level_gap_hill_kernel (H t) (V₀ (levelGapFastPhase h δ t)) (g₀ t) (g₁ t))
      (hEa t) (f t) ((q t).action (fun j ↦ f t j))
      (measurable_gap_matrix_action (q t) (hqM t) (hf t))
      (hz t) (hqz t) (hAz t) (hv t)
  have hDE (t : ℝ) (_ : t ∈ uIcc a b) :
      inner ℝ (Bz t) (Qp t (z t)) = -inner ℝ (z t) (BQz t) :=
    physical_gap_stage_drift_skew B t (z t) (Qp t (z t)) (Bz t) (BQz t) (bs t) (hbs t)
      (f t) ((q t).action (fun j ↦ f t j))
      (measurable_gap_matrix_action (q t) (hqM t) (hf t)) (hz t) (hqz t) (hBz t) (hBQz t) (hBi t)
  obtain ⟨hI, hsq⟩ := integral_physical_gap_neighboring_squares_le_of_weyl_blocks hw hB hab hh hδ ht i
    ha hb p₁ p₂ hp₁ hp₂ Az (v 0) Bz BQz u p Q Qfast Qslow C Sroot hQreg hCreg hSreg
    hderiv hQd hAE hDE (fun t _ ↦ hcancel t)
  refine ⟨hI, fun J hJ ↦ ?_⟩
  have he (t : ℝ) : r t ^ 2 * Real.exp (-J t) ^ 2 * H t ^ (1 / 2 : ℝ) * (H t)⁻¹ =
      (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2 := by
    have hex : Real.exp (-2 * J t) = Real.exp (-J t) ^ 2 := by
      rw [show -2 * J t = -J t + -J t by ring, Real.exp_add, pow_two]
    have hk := annular_gap_squared_ramp_div_scale (r t) (J t) (H t) (mul_pos hh (Real.exp_pos _))
    rw [hex] at hk
    exact hk
  simp_rw [he]
  exact hsq J hJ


private theorem gap_stage_threshold_inverse_memLp {s : Finset ℕ}
    {K Δ : ℕ → ℝ} {F C H : ℝ} (hΔ : ∀ i, 0 ≤ Δ i) {u : Space → ℂ}
    (hu : MemLp u 2 volume) :
    MemLp (fun ξ ↦ (thresholdWeight s K Δ F C H (japaneseBracket ξ))⁻¹ • u ξ) 2 volume := by
  have hm := (measurable_thresholdWeight s K Δ F C H).comp
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  refine (hu.const_smul (Real.exp (-F))).norm.mono'
    (hm.inv.aestronglyMeasurable.smul hu.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
  have hpos : 0 < thresholdWeight s K Δ F C H (japaneseBracket ξ) := Real.exp_pos _
  have hle : (thresholdWeight s K Δ F C H (japaneseBracket ξ))⁻¹ ≤ Real.exp (-F) := by
    rw [thresholdWeight, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hΔ j))
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- The slice norms in the graph join are the annular-tail norms at the
actual set of started levels. The three weighted components have
genuine Fourier L² membership, including the original adjoint output. -/
theorem physical_gap_scheduled_source_slice_norms
    {A t K width : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    {h δ a γ C r b : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    let H := sourceScheduleScale h δ
    let J := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs a
    let Δ := fun i ↦ smoothStageIncrement A t δ i a
    let U := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let Ud := fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
    let Y := fun ξ ↦ weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := fun ξ ↦ weightedLevelFrequencyWeight hs t K γ h δ C⁻¹ (a, ξ)
    let Wminus := fun ξ ↦ weightedLevelFrequencyWeight hs t K γ h δ C (a, ξ)
    MemLp (fun ξ ↦ annularTailPlus J K Δ (γ * a) C (H a) ξ •
      (japaneseBracket ξ • U ξ)) 2 volume ∧
    MemLp (fun ξ ↦ annularTailVelocity J K Δ (γ * a) C (H a) ξ • Ud ξ) 2 volume ∧
    MemLp (fun ξ ↦ annularTailMinus J K Δ (γ * a) C (H a) ξ • Y ξ) 2 volume ∧
    lpNorm (levelWeightedOutput (levelDelayLog h δ a)
      (fun ξ ↦ Real.log (Wplus ξ)) (q 0 a)) 2 volume =
      annularTailX J K Δ (γ * a) C (H a) U Ud ∧
    lpNorm (fun ξ ↦ (Wminus ξ)⁻¹ • Y ξ) 2 volume =
      annularTailY J K Δ (γ * a) C (H a) Y := by
  intro H J Δ U Ud Y kernels q Wplus Wminus
  have hH : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₁ : H a ≤ 1 := (mul_le_of_le_one_right hh.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  have hlog : 0 ≤ Real.log (H a)⁻¹ := Real.log_nonneg ((one_le_inv₀ hH).2 hH₁)
  have hΔ (i : ℕ) : 0 ≤ Δ i := (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ ha).1
  have hU : MemLp (fun ξ ↦ japaneseBracket ξ • U ξ) 2 volume := by
    simpa only [zpow_one] using Fourier_test_bracket_memLp hw hwc a 1 (by norm_num)
  obtain ⟨hds, hdsub⟩ := physicalLevelTimeDerivative_test hw
  have hdc := hwc.of_isClosed_subset (isClosed_tsupport _) hdsub
  have hUd : MemLp Ud 2 volume := by
    simpa only [zpow_zero, one_smul] using Fourier_test_bracket_memLp hds hdc a 0 (by norm_num)
  obtain ⟨hPs, hPsub⟩ := physicalLevelOperator_test hB hg hV b hw
  have hPc := hwc.of_isClosed_subset (isClosed_tsupport _) hPsub
  have hY : MemLp Y 2 volume := by
    simpa only [zpow_zero, one_smul] using Fourier_test_bracket_memLp hPs hPc a 0 (by norm_num)
  have hplus {f : Space → ℂ} (hf : MemLp f 2 volume) :
      MemLp (fun ξ ↦ annularTailPlus J K Δ (γ * a) C (H a) ξ • f ξ) 2 volume := by
    have he := (gap_stage_threshold_inverse_memLp (s := J) (K := K)
      (F := γ * a) (C := C⁻¹) (H := H a) hΔ hf).const_smul
        ((Real.log (H a)⁻¹ ^ (1 / 4 : ℝ))⁻¹)
    change MemLp (fun ξ ↦ (Real.log (H a)⁻¹ ^ (1 / 4 : ℝ))⁻¹ •
      (thresholdWeight J K Δ (γ * a) C⁻¹ (H a) (japaneseBracket ξ))⁻¹ • f ξ) 2 volume at he
    simpa only [annularTailPlus, thresholdWeightPlus, mul_smul] using he
  have hVel : MemLp (fun ξ ↦ annularTailVelocity J K Δ (γ * a) C (H a) ξ • Ud ξ) 2 volume := by
    apply (hplus hUd).mono
    · have hm : Measurable (fun ξ : Space ↦ min 1 (H a * japaneseBracket ξ)) :=
        measurable_const.min (measurable_const.mul
          (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable)
      have he : (fun ξ ↦ annularTailVelocity J K Δ (γ * a) C (H a) ξ • Ud ξ) =
          fun ξ ↦ min 1 (H a * japaneseBracket ξ) •
            (annularTailPlus J K Δ (γ * a) C (H a) ξ • Ud ξ) := by
        funext ξ
        rw [annularTailVelocity, smul_smul, mul_comm]
      rw [he]
      exact hm.aestronglyMeasurable.smul (hplus hUd).aestronglyMeasurable
    · refine .of_forall fun ξ ↦ ?_
      rw [annularTailVelocity, mul_comm, mul_smul, norm_smul,
        Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg hH.le (japaneseBracket_pos ξ).le))]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  have hMinus : MemLp (fun ξ ↦ annularTailMinus J K Δ (γ * a) C (H a) ξ • Y ξ) 2 volume :=
    gap_stage_threshold_inverse_memLp (s := J) (K := K) (C := C) (H := H a) hΔ hY
  refine ⟨hplus hU, hVel, hMinus, ?_, rfl⟩
  rw [show q 0 a = levelIdentityPair (H a) U Ud from physicalLevelTestPairs_zero_eq_identity H A _ w a]
  exact lpNorm_levelIdentityPair_weighted J K Δ (γ * a) C hlog (hplus hU) hVel

/-- The graph scheduler's actual separation assumptions suffice for the
projected bracket displacement, time derivative, and source estimate.
The proof uses one smooth increment on the enlarged annulus. -/
theorem scheduled_gap_annular_bracket_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C h δ a : ℝ} (hC : 1 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) (w dw U : L²)
    (hLambda : MemLp (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume) :
    let H := sourceScheduleScale h δ a
    let L := Real.log H⁻¹
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let Wplus := fun ξ : Space ↦ thresholdWeightPlus levels K Δ (γ * a) C H (japaneseBracket ξ)
    let Wminus := fun ξ : Space ↦ thresholdWeightMinus levels K Δ (γ * a) C H (japaneseBracket ξ)
    let lambdaW := (Lp.fourierTransformₗᵢ Space ℂ).symm (hLambda.toLp _)
    let X := Real.sqrt
      (lpNorm (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (Wplus ξ)⁻¹) • T lambdaW ξ) 2 volume ^ 2 +
       lpNorm (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (Wplus ξ)⁻¹ *
         min 1 (H * japaneseBracket ξ)) • T dw ξ) 2 volume ^ 2)
    let Y := lpNorm (fun ξ ↦ (Wminus ξ)⁻¹ • T U ξ) 2 volume
    let P := enlargedThresholdProjection C H (K i)
    Real.exp (-smoothLevel γ (δ / 32) A t i a) * (‖P lambdaW‖ + ‖P dw‖ + ‖P U‖) ≤
      2 * (L ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (X + Y) := by
  intro H L levels Δ Wplus Wminus lambdaW X Y P
  let F := smoothLevel γ (δ / 32) A t (i + 1) a
  let q := L ^ (-(1 / 4) : ℝ)
  let r (ξ : Space) := min 1 (H * japaneseBracket ξ)
  let x₁ := lpNorm (fun ξ ↦ (q * (Wplus ξ)⁻¹) • T lambdaW ξ) 2 volume
  let x₂ := lpNorm (fun ξ ↦ (q * (Wplus ξ)⁻¹ * r ξ) • T dw ξ) 2 volume
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 < q := Real.rpow_pos_of_pos hLpos _
  have hqinv : q⁻¹ = L ^ (1 / 4 : ℝ) := by
    dsimp only [q]
    rw [Real.rpow_neg hLpos.le, inv_inv]
  have hLpow : 1 ≤ L ^ (1 / 4 : ℝ) := by
    calc
      1 = (1 : ℝ) ^ (1 / 4 : ℝ) := (Real.one_rpow _).symm
      _ ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow zero_le_one hL (by norm_num)
  have hΔ : ∀ j, 0 ≤ Δ j :=
    fun j ↦ (smoothStageIncrement_nonneg_le (ht j) (hA j) hδ ha).1
  have hlocal : ∀ ξ ∈ enlargedThresholdAnnulus C H (K i),
      r ξ = 1 ∧ Wplus ξ ≤ Real.exp F ∧ Wminus ξ ≤ Real.exp F := by
    intro ξ hξ
    exact scheduled_gap_annular_weight_bounds ht hA hB hC hK hsep hδ ha γ i hξ.1 hξ.2
  have hLambdaProj : ‖P lambdaW‖ ≤ q⁻¹ * Real.exp F * x₁ := by
    simpa only [P, x₁, Wplus, thresholdWeightPlus, mul_one] using
      norm_enlargedThresholdProjection_le_thresholdWeight
      (s := C⁻¹) (F₀ := γ * a) (q := q) (b := fun _ ↦ 1) hΔ hq measurable_const
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun ξ hξ ↦ ⟨rfl, (hlocal ξ hξ).2.1⟩) lambdaW
  have hdproj : ‖P dw‖ ≤ q⁻¹ * Real.exp F * x₂ := by
    exact norm_enlargedThresholdProjection_le_thresholdWeight
      (s := C⁻¹) (F₀ := γ * a) hΔ hq
      (measurable_const.min (measurable_const.mul measurable_japaneseBracket_annular))
      (fun ξ ↦ le_min zero_le_one (mul_nonneg hH.le (japaneseBracket_pos ξ).le))
      (fun _ ↦ min_le_left _ _) (fun ξ hξ ↦ ⟨(hlocal ξ hξ).1, (hlocal ξ hξ).2.1⟩) dw
  have hUproj : ‖P U‖ ≤ Real.exp F * Y := by
    simpa only [P, Y, Wminus, thresholdWeightMinus, inv_one, one_mul, mul_one] using
      norm_enlargedThresholdProjection_le_thresholdWeight
        (s := C) (F₀ := γ * a) (q := 1) (b := fun _ ↦ 1) hΔ zero_lt_one measurable_const
        (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun ξ hξ ↦ ⟨rfl, (hlocal ξ hξ).2.2⟩) U
  have hX₁ : x₁ ≤ X := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg x₂))
  have hX₂ : x₂ ≤ X := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg x₁))
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := lpNorm_nonneg
  have hsum : ‖P lambdaW‖ + ‖P dw‖ + ‖P U‖ ≤
      (L ^ (1 / 4 : ℝ) * Real.exp F) * (2 * X + Y) := by
    rw [hqinv] at hLambdaProj hdproj
    have hfactor := mul_nonneg (Real.rpow_nonneg hLpos.le (1 / 4 : ℝ)) (Real.exp_pos F).le
    have hsource : Real.exp F * Y ≤ (L ^ (1 / 4 : ℝ) * Real.exp F) * Y :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos F).le hLpow) hY
    calc
      _ ≤ (L ^ (1 / 4 : ℝ) * Real.exp F) * X +
          (L ^ (1 / 4 : ℝ) * Real.exp F) * X + (L ^ (1 / 4 : ℝ) * Real.exp F) * Y :=
        add_le_add (add_le_add (hLambdaProj.trans (mul_le_mul_of_nonneg_left hX₁ hfactor))
          (hdproj.trans (mul_le_mul_of_nonneg_left hX₂ hfactor))) (hUproj.trans hsource)
      _ = _ := by ring
  let Fprev := smoothLevel γ (δ / 32) A t i a
  have hcost : Real.exp (F - Fprev) ≤ H ^ (-(1 / 32) : ℝ) :=
    exp_smooth_annular_increment_le (ht i) (hA i) hh hh₁ hδ ha γ
  calc
    _ ≤ Real.exp (-Fprev) * ((L ^ (1 / 4 : ℝ) * Real.exp F) * (2 * X + Y)) :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = (L ^ (1 / 4 : ℝ) * Real.exp (F - Fprev)) * (2 * X + Y) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ (L ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (2 * X + Y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (Real.rpow_nonneg hLpos.le _))
        (add_nonneg (mul_nonneg (by norm_num) hX) hY)
    _ ≤ (L ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (2 * (X + Y)) :=
      mul_le_mul_of_nonneg_left (show 2 * X + Y ≤ 2 * (X + Y) by linarith only [hY])
        (mul_nonneg (Real.rpow_nonneg hLpos.le _) (Real.rpow_nonneg hH.le _))
    _ = _ := by ring

private theorem scheduled_gap_bracket_sum_sq {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C h δ a : ℝ} (hC : 1 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ) (w dw U : L²)
    (hΛ : MemLp (fun ξ ↦ japaneseBracket ξ • T w ξ) 2 volume) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let F := smoothLevel γ (δ / 32) A t i a
    let P := enlargedThresholdProjection C H (K i)
    let bracketW := (Lp.fourierTransformₗᵢ Space ℂ).symm (hΛ.toLp _)
    let X := annularTailX levels K Δ (γ * a) C H (T w) (T dw)
    let Y := annularTailY levels K Δ (γ * a) C H (T U)
    Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (‖P bracketW‖ + ‖P dw‖ + ‖P U‖) ^ 2 ≤
      16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro H levels Δ F P bracketW X Y
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 :=
    (one_le_inv₀ hH).mp ((Real.log_nonneg_iff (inv_pos.mpr hH)).mp (zero_le_one.trans hL))
  have hc := scheduled_gap_annular_bracket_cost ht hA hB hC hK hsep hh hh₁ hδ ha hL γ i w dw U hΛ
  dsimp only at hc
  have hlog : 0 ≤ Real.log H⁻¹ := zero_le_one.trans hL
  have hpow : Real.log H⁻¹ ^ (-(1 / 4) : ℝ) = (Real.log H⁻¹ ^ (1 / 4 : ℝ))⁻¹ :=
    Real.rpow_neg hlog _
  have he : (fun ξ ↦ (Real.log H⁻¹ ^ (-(1 / 4) : ℝ) *
      (thresholdWeightPlus levels K Δ (γ * a) C H (japaneseBracket ξ))⁻¹) • T bracketW ξ) =ᵐ[volume]
      (fun ξ ↦ annularTailPlus levels K Δ (γ * a) C H ξ • (japaneseBracket ξ • T w ξ)) := by
    dsimp only [bracketW]
    rw [(Lp.fourierTransformₗᵢ Space ℂ).apply_symm_apply]
    filter_upwards [hΛ.coeFn_toLp] with ξ hξ
    rw [hξ]
    rw [hpow, annularTailPlus]
  have hc' : Real.exp (-F) * (‖P bracketW‖ + ‖P dw‖ + ‖P U‖) ≤
      2 * (Real.log H⁻¹ ^ (1 / 4 : ℝ) * H ^ (-(1 / 32) : ℝ)) * (X + Y) := by
    dsimp only [X, Y, annularTailX, annularTailY]
    have he₂ := lpNorm_congr_of_ae he
    dsimp only at he₂
    rw [← he₂]
    unfold annularTailVelocity annularTailPlus annularTailMinus
    rw [← hpow]
    exact hc
  exact annular_gap_local_cost hH hH₁ (Real.exp_pos _).le
    (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) hc'

/-- With the actual threshold separation, the projected physical
transport row has the local annular cost and the explicit separated
drift moment at the active count. -/
theorem scheduled_gap_projected_transport_squared_cost {A t K : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (hA : ∀ j, 0 ≤ A j)
    (hB : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C h δ a : ℝ} (hC : 1 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i extra : ℕ) {B : Fin 3 → ST → ℝ} {v : CT → ℂ}
    (b : Fin 3 → Sc) (s st : Sc) (U : L²)
    (hBd : ∀ j, ContDiff ℝ ∞ (B j)) (hv : ContDiff ℝ ∞ v)
    (hb : ∀ j y, b j y = (B j (a, y) : ℂ))
    (hs : ∀ y, s y = v (scalarSliceMap a y))
    (hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y)) :
    let H := sourceScheduleScale h δ a
    let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a
    let Δ := fun j ↦ smoothStageIncrement A t δ j a
    let F := smoothLevel γ (δ / 32) A t i a
    let G := l2FourierProjection (annularBand H (K i) C) (measurableSet_annularBand H (K i) C)
    let D := st + adjointSpatialDriftSlice b s
    let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2)) (T (st.toLp 2))
    let Y := annularTailY levels K Δ (γ * a) C H (T U)
    let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
    let m := levels.card + 5 + extra
    let N := (K i / (2 * C) / 2)⁻¹ ^ m *
      (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) *
      H ^ extra
    (∀ y, D y = scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates) v (scalarSliceMap a y)) ∧
      Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) *
        (H⁻¹ * ‖G (s.toLp 2)‖ + ‖G (D.toLp 2)‖ + ‖G U‖) ^ 2 ≤
        (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) := by
  intro H levels Δ F G D X Y M m N
  let P := enlargedThresholdProjection C H (K i)
  let w := s.toLp 2
  let dw := st.toLp 2
  let W := fun x ↦ japaneseBracket x • T w x
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hsmall : H ≤ Real.exp (-1) := by
    rw [← Real.log_le_log_iff hH (Real.exp_pos _), Real.log_exp]
    rw [Real.log_inv] at hL
    linarith only [hL]
  have hC₁ := hC
  have hC₀ := zero_lt_one.trans_le hC
  have hK₀ (j : ℕ) : 0 < K j := (mul_pos two_pos hC₀).trans ((lt_div_iff₀ hC₀).mp (hK j))
  have hK₁ : 1 ≤ K i / (2 * C) := by
    rw [le_div_iff₀ (mul_pos two_pos hC₀), one_mul]
    exact ((lt_div_iff₀ hC₀).mp (hK i)).le
  have hΛ := memLp_bracket_fourier_toLp s
  have hd := norm_projected_scalarTransport_slice_le b s st hBd hv hb hs hst
    hH (hK₀ i) hC₁ m
  dsimp only at hd
  refine ⟨hd.1, ?_⟩
  let bracketW := (Lp.fourierTransformₗᵢ Space ℂ).symm (hΛ.toLp W)
  have hPl : ‖P bracketW‖ = norm₂ ((enlargedAnnularBand H (K i) C).indicator W) :=
    norm_projected_bracket w hΛ
  have hproj (u : L²) : ‖G u‖ ≤ ‖P u‖ := norm_annular_projection_le_enlarged (hK₀ i) hC₁ u
  have hρ : 0 < K i / (2 * C) / 2 :=
    div_pos (div_pos (hK₀ i) (mul_pos two_pos (zero_lt_one.trans_le hC₁))) two_pos
  have hN : 0 ≤ N := by
    dsimp only [N]
    exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _)
      (mul_nonneg two_pos.le (integral_nonneg fun z ↦
        mul_nonneg (projectedTransportDensity_nonneg b z) (pow_nonneg (japaneseBracket_pos z).le _))))
      (pow_nonneg hH.le _)
  let base := H⁻¹ * ‖P w‖ + ‖P dw‖ + ‖P U‖
  let mass := annularTailMass (T w) (T dw) (T U)
  let tail := N * (H ^ (levels.card + 5) * mass)
  have htransport : H⁻¹ * ‖G w‖ + ‖G (D.toLp 2)‖ + ‖G U‖ ≤
      base + M * ‖P bracketW‖ + tail := by
    have hdt : ‖G (D.toLp 2)‖ ≤ ‖G dw‖ + M *
      norm₂ ((enlargedAnnularBand H (K i) C).indicator W) +
      (H / (K i / (2 * C) / 2)) ^ m *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) *
        norm₂ W := hd.2
    rw [← hPl, div_eq_mul_inv, mul_pow] at hdt
    have htail : H ^ m * (K i / (2 * C) / 2)⁻¹ ^ m *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) *
        norm₂ W ≤ tail := by
      calc
        _ = N * (H ^ (levels.card + 5) * norm₂ W) := by
          dsimp only [N]
          have hsplit : H ^ m = H ^ (levels.card + 5) * H ^ extra :=
            pow_add _ _ _
          rw [hsplit]
          ring
        _ ≤ tail := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by dsimp only [mass, annularTailMass, W]; exact le_add_of_nonneg_right lpNorm_nonneg |>.trans (le_add_of_nonneg_right lpNorm_nonneg)) (pow_nonneg hH.le _)) hN
    have hgw := mul_le_mul_of_nonneg_left (hproj w) (inv_nonneg.mpr hH.le)
    have hgd := hproj dw
    have hgu := hproj U
    dsimp only [base]
    linarith only [hdt, htail, hgw, hgd, hgu]
  have hbd := scheduled_gap_bracket_sum_sq ht hA hB hC hK hsep
    hh hh₁ hδ ha hL γ i w dw U hΛ
  let bracketMass := ‖P bracketW‖ + ‖P dw‖ + ‖P U‖
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * bracketMass ^ 2 ≤
    16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) at hbd
  have hbbase : base ≤ bracketMass := add_le_add (add_le_add
    (invScale_mul_norm_enlargedThresholdProjection_le hH hK₁ w hΛ) le_rfl) le_rfl
  have hbracket : ‖P bracketW‖ ≤ bracketMass :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hweight₀ : 0 ≤ Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) := by positivity
  have hbase := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ base by dsimp only [base]; positivity) hbbase 2) hweight₀).trans hbd
  have hlocal := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) hbracket 2) hweight₀).trans hbd
  have hΔ (j : ℕ) := smoothStageIncrement_bounds (ht j) (hA j) hh hh₁ hδ ha
  have hF : γ * a ≤ F := by
    have hm : Monotone (fun j ↦ smoothLevel γ (δ / 32) A t j a) :=
      monotone_smoothLevel (by positivity) ht a
    have he := hm (Nat.zero_le i)
    change smoothLevel γ (δ / 32) A t 0 a ≤ F at he
    rwa [smoothLevel_zero] at he
  have htail₂ := projected_transport_reweighted_tail (levels := levels) (K := K)
    (C := C) hH hsmall hL hF (fun j ↦ (hΔ j).1) (fun j _ ↦ (hΔ j).2.2)
    hN hΛ (Lp.memLp (T dw)) (Lp.memLp (T U))
  change Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * tail ^ 2 ≤
    8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2) at htail₂
  have hAlg (M N h₀ h₂ d : ℝ) :
      3 * (16 * (h₀ * d) + M ^ 2 * (16 * (h₀ * d)) + 8 * N ^ 2 * h₂ * d) =
        (48 * (1 + M ^ 2) * h₀ + 24 * N ^ 2 * h₂) * d := by ring
  let weight := Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ)
  calc
    _ ≤ weight * (base + M * ‖P bracketW‖ + tail) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htransport 2) hweight₀
    _ ≤ weight * (3 * (base ^ 2 + (M * ‖P bracketW‖) ^ 2 + tail ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (base - M * ‖P bracketW‖), sq_nonneg (base - tail), sq_nonneg (M * ‖P bracketW‖ - tail)])
        hweight₀
    _ = 3 * (weight * base ^ 2 + M ^ 2 * (weight * ‖P bracketW‖ ^ 2) + weight * tail ^ 2) := by ring
    _ ≤ 3 * (16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) +
        M ^ 2 * (16 * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2))) +
        8 * N ^ 2 * H ^ 2 * (X ^ 2 + Y ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hbase
        (mul_le_mul_of_nonneg_left hlocal (sq_nonneg _))) htail₂) (by norm_num)
    _ = _ := hAlg M N _ _ _

/-- The compact physical test and its adjoint output supply the actual
Schwartz rows of the projected bound at the graph scheduler's separation. -/
theorem exists_scheduled_physical_gap_projected_slice_cost
    {A widths K : ℕ → ℝ}
    (ht : ∀ j, 0 < widths j) (hA : ∀ j, 0 ≤ A j)
    (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
    {C h δ a : ℝ} (hC : 1 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hL : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
    (γ : ℝ) (i : ℕ)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (c : ℝ) (hBc : ∀ j, HasCompactSupport (fun y ↦ B j (a, y))) :
    ∃ (b : Fin 3 → Sc) (s st U : Sc),
      (∀ j y, b j y = (B j (a, y) : ℂ)) ∧
      (∀ y, s y = (w (a, y) : ℂ)) ∧
      (∀ y, st y = scalarTimeDeriv (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates)
        (scalarSliceMap a y)) ∧
      (∀ y, U y = (physicalLevelOperator B g V c w (a, y) : ℂ)) ∧
      (∀ y, (st + adjointSpatialDriftSlice b s) y =
        (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
          (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) ∧
      let H : ℝ := sourceScheduleScale h δ a
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i a
      let G : L² → L² := l2FourierProjection (annularBand H (K i) C)
        (measurableSet_annularBand H (K i) C)
      let D : Sc := st + adjointSpatialDriftSlice b s
      let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H (T (U.toLp 2 volume))
      let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
      let m := levels.card + 5 + (levels.card + 8)
      let N := (K i / (2 * C) / 2)⁻¹ ^ m *
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m + 1)) *
        H ^ (levels.card + 8)
      Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) *
          (H⁻¹ * ‖G (s.toLp 2 volume)‖ + ‖G (D.toLp 2 volume)‖ + ‖G (U.toLp 2 volume)‖) ^ 2 ≤
        (48 * (1 + M ^ 2) * H ^ (1 / 4 : ℝ) + 24 * N ^ 2 * H ^ 2) * (X ^ 2 + Y ^ 2) := by
  obtain ⟨hv, b, s, st, U, hb, hs, hst, hU, hD⟩ :=
    exists_projectedTransport_compact_test_data hB hg hV hw hwc c a hBc
  refine ⟨b, s, st, U, hb, hs, hst, hU, hD, ?_⟩
  let n := delayedLevelCount A hsched a
  exact (scheduled_gap_projected_transport_squared_cost ht hA hsched hC hK hsep
    hh hh₁ hδ ha hL γ i (n + 8) b s st (U.toLp 2 volume) hB hv hb hs hst).2


/-- The renormalized projected-transport moment is uniform on the
entire graph tail at a given active count. Its derivative order is
chosen to offset exactly the half-scale growth of the drift moments. -/
theorem exists_scheduled_gap_projected_transport_moment_budget
    {t₀ C : ℝ} {H : ℝ → ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hH : ∀ t > t₀, H t ∈ Ioc (0 : ℝ) 1)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀ (fun t ↦ H t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (K : ℕ → ℝ) (hK : ∀ i, 0 < K i) (hC : 0 < C) :
    ∃ (M : ℝ) (D : ℕ → ℕ → ℝ), 0 ≤ M ∧ (∀ i n, 0 ≤ D i n) ∧
      ∀ t > t₀, ∀ b : Fin 3 → Sc, (∀ i y, b i y = (B i (t, y) : ℂ)) →
        (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z) ≤ M ∧
        ∀ i n : ℕ,
          (K i / (2 * C) / 2)⁻¹ ^ (2 * n + 13) *
            (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (2 * n + 14)) *
            H t ^ (n + 8) ≤ D i n := by
  obtain ⟨M, J, hM, hJ, hMb⟩ :=
    exists_level_gap_lower_drift_moment_constants hS hExt hH hlow hhigh
  let ρ (i : ℕ) := K i / (2 * C) / 2
  have hρ (i : ℕ) : 0 < ρ i := div_pos (div_pos (hK i) (mul_pos two_pos hC)) two_pos
  let D (i n : ℕ) := (ρ i)⁻¹ ^ (2 * n + 13) * J (2 * n + 13)
  refine ⟨M, D, hM, fun i n ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (hρ i).le) _) (hJ _),
    fun t ht b hb ↦ ?_⟩
  obtain ⟨hMb, hJb⟩ := hMb t ht b hb
  refine ⟨hMb, fun i n ↦ ?_⟩
  have hP : 0 < H t := (hH t ht).1
  have hm : -((((2 * n + 13 + 3 : ℕ) : ℝ)) / 2) = -((n + 8 : ℕ) : ℝ) := by push_cast; ring
  have hj := hJb (2 * n + 13)
  rw [hm, Real.rpow_neg hP.le, Real.rpow_natCast] at hj
  have hp : H t ^ (n + 8) ≠ 0 := pow_ne_zero _ hP.ne'
  calc
    _ ≤ (ρ i)⁻¹ ^ (2 * n + 13) * (J (2 * n + 13) * (H t ^ (n + 8))⁻¹) * H t ^ (n + 8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj
        (pow_nonneg (inv_nonneg.mpr (hρ i).le) _)) (pow_nonneg hP.le _)
    _ = D i n := by
      dsimp only [D]
      rw [mul_assoc ((ρ i)⁻¹ ^ (2 * n + 13)), mul_assoc (J _), inv_mul_cancel₀ hp, mul_one]


/-- A single stage budget absorbs both moments in the physical
projected-transport estimate. The budget is chosen independently of the
compact test and the ramp times. -/
theorem exists_scheduled_gap_projection_stage_budget
    {t₀ C : ℝ} {H : ℝ → ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hH : ∀ t > t₀, H t ∈ Ioc (0 : ℝ) 1)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀ (fun t ↦ H t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (K : ℕ → ℝ) (hK : ∀ i, 0 < K i) (hC : 0 < C) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ D i n) ∧
      ∀ t > t₀, ∀ b : Fin 3 → Sc, (∀ i y, b i y = (B i (t, y) : ℂ)) →
        ∀ i n : ℕ,
          let M := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
          let N := (K i / (2 * C) / 2)⁻¹ ^ (n + 5 + (n + 8)) *
            (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (n + 5 + (n + 8) + 1)) *
            H t ^ (n + 8)
          48 * (1 + M ^ 2) * (H t) ^ (1 / 4 : ℝ) + 24 * N ^ 2 * (H t) ^ 2 ≤
            D i n * (H t) ^ (1 / 4 : ℝ) := by
  obtain ⟨M₀, N₀, hM₀, hN₀, hcost⟩ :=
    exists_scheduled_gap_projected_transport_moment_budget hS hExt hH hlow hhigh K hK hC
  refine ⟨fun i n ↦ 48 * (1 + M₀ ^ 2) + 24 * N₀ i n ^ 2, fun i n ↦ by positivity, ?_⟩
  intro t ht b hb i n M N
  obtain ⟨hM, hN⟩ := hcost t ht b hb
  have hMpos : 0 ≤ M := mul_nonneg two_pos.le
    (integral_nonneg fun z ↦ mul_nonneg (projectedTransportDensity_nonneg b z) (japaneseBracket_pos z).le)
  have hNpos : 0 ≤ N := by
    dsimp only [N]
    have hρ := div_pos (div_pos (hK i) (mul_pos two_pos hC)) two_pos
    exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _)
      (mul_nonneg two_pos.le (integral_nonneg fun z ↦
        mul_nonneg (projectedTransportDensity_nonneg b z)
          (pow_nonneg (japaneseBracket_pos z).le _)))) (pow_nonneg (hH t ht).1.le _)
  have hNle : N ≤ N₀ i n := by
    dsimp only [N]
    rw [show n + 5 + (n + 8) = 2 * n + 13 by omega,
      show 2 * n + 13 + 1 = 2 * n + 14 by omega]
    exact hN i n
  have hPow : (H t) ^ (2 : ℕ) ≤ (H t) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (hH t ht).1 (hH t ht).2 (by norm_num)
  calc
    _ ≤ 48 * (1 + M₀ ^ 2) * (H t) ^ (1 / 4 : ℝ) + 24 * N₀ i n ^ 2 * (H t) ^ (1 / 4 : ℝ) := by
      have hM₂ := pow_le_pow_left₀ hMpos hM 2
      have hN₂ := pow_le_pow_left₀ hNpos hNle 2
      have hP₀ : 0 ≤ H t ^ (1 / 4 : ℝ) := Real.rpow_nonneg (hH t ht).1.le _
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl hM₂) (by norm_num)) hP₀)
        (mul_le_mul (mul_le_mul_of_nonneg_left hN₂ (by norm_num)) hPow
          (sq_nonneg _) (by positivity))
    _ = _ := by rw [add_mul]


/-- The cutoff mass of the actual physical displacement, covariant
velocity and inhomogeneity is bounded by the scheduled source density
with one budget per annulus and active count. -/
theorem exists_scheduled_physical_gap_projection_cost
    {t₀ C h δ : ℝ} {B : Fin 3 → ST → ℝ}
    {S : Set Space} (hS : IsCompact S) (hExt : ∀ i t y, y ∉ S → B i (t, y) = 0)
    (hlow : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i))
    (hhigh : ∀ i, GraphAdjointGlobalJets t₀
      (fun t ↦ sourceScheduleScale h δ t ^ (-(1 / 2) : ℝ)) ⊤ (B i))
    (hH : ∀ t > t₀, sourceScheduleScale h δ t ∈ Ioc (0 : ℝ) 1)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    {K : ℕ → ℝ} (hC : 1 ≤ C) (hK : ∀ j, 2 < K j / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k) :
    ∃ D : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ D i n) ∧
      ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
        (a : ℝ), t₀ < a → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (γ : ℝ) (i : ℕ) {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ},
      (∀ j k, ContDiff ℝ ∞ (g j k)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w → ∀ c : ℝ,
      ∃ (b : Fin 3 → Sc) (s st U : Sc),
        (∀ j y, b j y = (B j (a, y) : ℂ)) ∧
        (∀ y, s y = (w (a, y) : ℂ)) ∧
        (∀ y, st y = scalarTimeDeriv (Complex.ofRealCLM ∘ w ∘ levelPhysicalCoordinates)
          (scalarSliceMap a y)) ∧
        (∀ y, U y = (physicalLevelOperator B g V c w (a, y) : ℂ)) ∧
        (∀ y, (st + adjointSpatialDriftSlice b s) y =
          (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
            (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ)) ∧
        let H := sourceScheduleScale h δ a
        let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
        let Δ := fun j ↦ smoothStageIncrement A widths δ j a
        let F := smoothLevel γ (δ / 32) A widths i a
        let G : L² → L² := l2FourierProjection (annularBand H (K i) C)
          (measurableSet_annularBand H (K i) C)
        let v : Sc := st + adjointSpatialDriftSlice b s
        let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
        let Y := annularTailY levels K Δ (γ * a) C H (T (U.toLp 2 volume))
        Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) *
            (H⁻¹ * ‖G (s.toLp 2 volume)‖ + ‖G (v.toLp 2 volume)‖ + ‖G (U.toLp 2 volume)‖) ^ 2 ≤
          D i (delayedLevelCount A hsched a) * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hKp (j : ℕ) : 0 < K j := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK j))
  obtain ⟨D, hD, hbudget⟩ :=
    exists_scheduled_gap_projection_stage_budget hS hExt hH hlow hhigh K hKp hCp
  refine ⟨D, hD, fun {A widths} ht hA hsched a hat ha hL γ i {g V w} hg hV hw hwc c ↦ ?_⟩
  have hBc (j : Fin 3) : HasCompactSupport (fun y ↦ B j (a, y)) :=
    HasCompactSupport.intro hS (hExt j a)
  obtain ⟨b, s, st, U, hb, hs, hst, hU, hv, hcost⟩ :=
    exists_scheduled_physical_gap_projected_slice_cost ht hA hsched hC hK hsep
      hh hh₁ hδ ha hL γ i hB hg hV hw hwc c hBc
  refine ⟨b, s, st, U, hb, hs, hst, hU, hv, ?_⟩
  dsimp only
  rw [← mul_assoc]
  exact hcost.trans (mul_le_mul_of_nonneg_right
    (hbudget a hat b hb i (delayedLevelCount A hsched a)) (by positivity))

end NLW
