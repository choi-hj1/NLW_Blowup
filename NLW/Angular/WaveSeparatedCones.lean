module

public import NLW.Angular.SlowAmplitudeCancellation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Separated cone cutoffs for planar wave cancellation -/

public section

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Harmonic" => {l : ℤ // l ≠ 0}
local notation "B[" R "]" => Metric.closedBall (0 : Space) R
local notation "ω[" l "]" => (1 + |(l : ℝ)|)
local notation "T[" k₁ "," k₂ "]" => (WithLp.toLp 2 ![k₁, k₂] : EuclideanSpace ℝ (Fin 2))

private theorem three_mul_lt_norm_waveShiftFrequency (l : Harmonic)
    {s k₁ k₂ R : ℝ} (hR : 0 < R)
    (hgap : 4 * R < (2 * Real.pi)⁻¹ * ‖T[k₁,k₂]‖) :
    3 * R < ‖waveShiftFrequency l.1 s k₁ k₂‖ := by
  have hl : (1 : ℝ) ≤ |(l.1 : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs l.2
  have hnorm : (2 * Real.pi)⁻¹ * ‖T[k₁,k₂]‖ ≤ ‖waveShiftFrequency l.1 s k₁ k₂‖ := by
    rw [waveShiftFrequency, norm_smul_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_transverse_le_norm_waveShiftVector s k₁ k₂).trans
        (le_mul_of_one_le_left (norm_nonneg _) hl)) (inv_nonneg.mpr Real.two_pi_pos.le)
  exact (by linarith only [hR] : 3 * R ≤ 4 * R).trans_lt (hgap.trans_le hnorm)

private theorem cone_counting_coefficient_le (N : ℕ) (hN : 0 < N)
    {A : ℝ} (hA : 0 ≤ A) :
    (1 + 2 * Real.sqrt (4 * (N : ℝ))) * (A / N) ≤ 5 * A / Real.sqrt N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr hn
  have ht₀ : 0 < Real.sqrt (N : ℝ) := zero_lt_one.trans_le ht
  have hcoef : 1 + 2 * Real.sqrt (4 * (N : ℝ)) ≤ 5 * Real.sqrt N := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith only [ht]
  calc
    _ ≤ (5 * Real.sqrt (N : ℝ)) * (A / N) :=
      mul_le_mul_of_nonneg_right hcoef (div_nonneg hA (by positivity))
    _ = _ := by
      rw [← Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)]
      rw [Real.sqrt_sq ht₀.le]
      field_simp

/-- The low Fourier pieces have the cardinality budget. The high pieces have
the squared norm budget of the complementary projection by disjoint support. -/
theorem sum_norm_sq_waveCone_low_high_le {ι : Type*}
    (S : Finset ι) {B : Set Space} (hB : MeasurableSet B) (J : ι → Space → ℝ)
    (hJ : ∀ i, Measurable (J i)) (hJb : ∀ i ξ, |J i ξ| ≤ 1)
    (hdisj : (↑S : Set ι).PairwiseDisjoint (fun i ↦ Function.support (J i) ∩ Bᶜ))
    (U : L²) :
    let P := l2FourierProjection B hB
    let Q (i : ι) : Op := l2FourierCutoffCLM (J i) (hJ i) (hJb i)
    (∑ i ∈ S, ‖Q i (P U)‖ ^ 2) ≤ (S.card : ℝ) * ‖P U‖ ^ 2 ∧
    (∑ i ∈ S, ‖Q i (U - P U)‖ ^ 2) ≤ ‖U - P U‖ ^ 2 := by
  dsimp only
  simp only [l2FourierCutoffCLM_apply]
  constructor
  · calc
      _ ≤ ∑ _i ∈ S, ‖l2FourierProjection B hB U‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
          (norm_l2FourierCutoff_le (J i) (hJ i) (hJb i) _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · let V := U - l2FourierProjection B hB U
    let K := l2FourierBand (F := ℂ) B hB
    have hPV : l2FourierProjection B hB V = 0 := by
      rw [← starProjection_l2FourierBand_apply hB V]
      apply K.eq_starProjection_of_mem_orthogonal K.zero_mem
      simpa only [V, sub_zero, ← starProjection_l2FourierBand_apply hB U] using
        K.sub_starProjection_mem_orthogonal U
    have hcut (i : ι) :
        l2FourierCutoff (J i) (hJ i) (hJb i) V =
          l2FourierCutoff (Bᶜ.indicator (J i)) ((hJ i).indicator hB.compl)
            (abs_indicator_le_one (hJb i)) V := by
      rw [← l2FourierCutoff_sub_projection hB, hPV, sub_zero]
    change (∑ i ∈ S, ‖l2FourierCutoff (J i) (hJ i) (hJb i) V‖ ^ 2) ≤ ‖V‖ ^ 2
    simp_rw [hcut]
    exact sum_norm_sq_l2FourierCutoff_compl_le S hB J hJ hJb hdisj V

/-- The projected radial wave form has a direction-independent inverse-square-root
bound and a slow-amplitude remainder. The latter follows from the separation of
each translated common ball from the doubled ball. -/
theorem exists_norm_sum_inner_wave_cone_le {ι : Type*}
    (S : Finset ι) (N : ℕ) (hN : 0 < N) (hcard : S.card ≤ 4 * N)
    (s k₁ k₂ : ι → ℝ) {R : ℝ} (hR : 0 < R)
    (hgap : ∀ i ∈ S, 4 * R < (2 * Real.pi)⁻¹ * ‖T[k₁ i,k₂ i]‖)
    (J : ι → Space → ℝ) (hJ : ∀ i, Measurable (J i)) (hJb : ∀ i ξ, |J i ξ| ≤ 1)
    (hdisj : (↑S : Set ι).PairwiseDisjoint (fun i ↦ Function.support (J i) ∩ B[R]ᶜ)) :
    ∃ Kball : ℝ, 0 ≤ Kball ∧
      ∀ {ε : ℝ} (_hε : 0 ≤ ε)
        (a : ι → Harmonic → Space → ℂ) (ha : ∀ i l, ContDiff ℝ ∞ (a i l))
        (Damp : ι → ℝ) (_hD : ∀ i, 0 ≤ Damp i)
        (_hd : ∀ i ∈ S, ∀ (l : Harmonic) y,
          ‖fderiv ℝ (a i l) y‖ ≤ (ε ^ (7 / 8 : ℝ) * Damp i) / ω[l.1] ^ 5)
        (b' : ι → Harmonic → ℝ≥0)
        (hb' : ∀ i l y, ‖waveShiftRadialFactor l.1 (s i) * a i l y‖ ≤ b' i l)
        (_hsb' : ∀ i ∈ S, Summable fun l ↦ (b' i l : ℝ))
        (A : ℝ) (_hA : 0 ≤ A)
        (_hW : ∀ i ∈ S, ∀ y,
          ‖∑' l : Harmonic, (waveShiftRadialFactor l.1 (s i) * a i l y) *
            l2ModulationPhase (waveShiftFrequency l.1 (s i) (k₁ i) (k₂ i)) y‖ ≤ A / N)
        (U : L²),
        let Q (i : ι) : Op := l2FourierCutoffCLM (J i) (hJ i) (hJb i)
        let W (i : ι) := ∑' l : Harmonic,
          modulatedCoefficientL2 (waveShiftFrequency l.1 (s i) (k₁ i) (k₂ i))
            (fun y ↦ waveShiftRadialFactor l.1 (s i) * a i l y)
            (measurable_const.mul (ha i l).continuous.measurable) (hb' i l)
        ‖∑ i ∈ S, ⟪Q i (W i (Q i U)), U⟫_ℂ‖ ≤
          (5 * A / Real.sqrt N + ε ^ (7 / 8 : ℝ) *
            (Kball * ∑ i ∈ S, |s i| * Damp i)) * ‖U‖ ^ 2 := by
  obtain ⟨χ, hone, hzero⟩ := exists_schwartz_cutoff_commonBall hR
  let m : ℝ := ∫ z : Space, ‖z‖ * ‖(𝓕⁻ χ : 𝓢(Space, ℂ)) z‖
  let H : ℝ := ∑' l : Harmonic, 1 / ω[l.1] ^ 2
  have hm : 0 ≤ m := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hH : 0 ≤ H := tsum_nonneg fun _ ↦ by positivity
  refine ⟨m * H, mul_nonneg hm hH, ?_⟩
  intro ε hε a ha Damp hD hd b' hb' hsb' A hA hW U
  let w (i : ι) (l : Harmonic) := waveShiftFrequency l.1 (s i) (k₁ i) (k₂ i)
  let c (i : ι) (l : Harmonic) (y : Space) := waveShiftRadialFactor l.1 (s i) * a i l y
  let d (i : ι) (l : Harmonic) : ℝ≥0 :=
    ⟨(|s i| * Damp i) * (1 / ω[l.1] ^ 2),
      mul_nonneg (mul_nonneg (abs_nonneg _) (hD i)) (by positivity)⟩
  have hc (i : ι) (l : Harmonic) : Differentiable ℝ (c i l) :=
    ((ha i l).differentiable (by simp)).const_mul _
  have hds (i : ι) : Summable fun l ↦ (d i l : ℝ) :=
    summable_shift_harmonic_inverse_square.mul_left _
  have hder (i : ι) (hi : i ∈ S) (l : Harmonic) (y : Space) :
      ‖fderiv ℝ (c i l) y‖ ≤ ε ^ (7 / 8 : ℝ) * (d i l : ℝ) := by
    have hw₁ : 1 ≤ ω[l.1] := le_add_of_nonneg_right (abs_nonneg _)
    have hw₀ : 0 < ω[l.1] := zero_lt_one.trans_le hw₁
    have hrad : ‖waveShiftRadialFactor l.1 (s i)‖ ≤ |s i| * ω[l.1] := by
      rw [waveShiftRadialFactor, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm |(l.1 : ℝ)|]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
    change ‖fderiv ℝ (fun y ↦ waveShiftRadialFactor l.1 (s i) * a i l y) y‖ ≤ _
    rw [fderiv_const_mul (((ha i l).differentiable (by simp)) y), norm_smul]
    calc
      _ ≤ (|s i| * ω[l.1]) * ((ε ^ (7 / 8 : ℝ) * Damp i) / ω[l.1] ^ 5) :=
        mul_le_mul hrad (hd i hi l y) (norm_nonneg _) (by positivity)
      _ = (ε ^ (7 / 8 : ℝ) * (|s i| * Damp i)) / ω[l.1] ^ 4 := by
        field_simp
      _ ≤ (ε ^ (7 / 8 : ℝ) * (|s i| * Damp i)) / ω[l.1] ^ 2 :=
        div_le_div_of_nonneg_left
          (mul_nonneg (Real.rpow_nonneg hε _) (mul_nonneg (abs_nonneg _) (hD i)))
          (pow_pos hw₀ _) (pow_le_pow_right₀ hw₁ (by decide))
      _ = _ := by
        change _ = ε ^ (7 / 8 : ℝ) * ((|s i| * Damp i) * (1 / ω[l.1] ^ 2))
        ring
  have hnorm (i : ι) (hi : i ∈ S) :
      ‖∑' l, modulatedCoefficientL2 (w i l) (c i l) (hc i l).continuous.measurable
        (hb' i l)‖ ≤ A / N :=
    norm_tsum_modulatedCoefficientL2_le_of_pointwise (w i) (c i)
      (fun l ↦ (hc i l).continuous.measurable) (b' i) (hb' i) (hsb' i hi) (hW i hi)
  have hform := norm_sum_inner_filtered_modulations_le S N hcard hε
    J hJ hJb hdisj χ hone hzero w
    (fun i hi l ↦ three_mul_lt_norm_waveShiftFrequency l hR (hgap i hi))
    c b' d hc hb' hsb' (fun i _ ↦ hds i) hder U (div_nonneg hA (by positivity)) hnorm
  dsimp only at hform ⊢
  simp only [l2FourierCutoffCLM_apply]
  refine hform.trans (mul_le_mul_of_nonneg_right
    (add_le_add (cone_counting_coefficient_le N hN hA) (le_of_eq ?_)) (sq_nonneg _))
  change (∑ i ∈ S, m * ε ^ (7 / 8 : ℝ) * ∑' l, (d i l : ℝ)) = _
  have hsum (i : ι) : (∑' l, (d i l : ℝ)) = (|s i| * Damp i) * H := tsum_mul_left
  calc
    _ = ∑ i ∈ S, (ε ^ (7 / 8 : ℝ) * (m * H)) * (|s i| * Damp i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hsum]
      ring
    _ = _ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

/-- Distinct transverse slopes give actual separated cone symbols for the planar
slow-amplitude cancellation. The same symbols act in the bounded harmonic expansion
and in the projected form estimate. The exterior has overlap at most one, while
the common low-frequency ball is separated from its nonzero harmonic translates. -/
theorem exists_wave_cancellation_separated_cones {ι : Type*} [Fintype ι]
    (S : Finset ι) (N : ℕ) (hN : 0 < N) (hcard : S.card ≤ 4 * N)
    (n s k₁ k₂ : ι → ℝ) (σ : ℝ)
    (hs : ∀ i, s i ≠ 0) (hdisp : ∀ i, 4 * n i * s i = (k₁ i) ^ 2 + (k₂ i) ^ 2)
    (hk : ∀ i, k₁ i ≠ 0 ∨ k₂ i ≠ 0)
    (hsep : Function.Injective (fun i ↦ (k₁ i / s i, k₂ i / s i))) :
    ∃ (R δ : ℝ) (J : ι → Space → ℝ)
      (hJ : ∀ i, ContDiff ℝ ∞ (J i)) (hJb : ∀ i ξ, J i ξ ∈ Set.Icc (0 : ℝ) 1)
      (hJt : ∀ i, (Complex.ofReal ∘ J i).HasTemperateGrowth)
      (hL : ∀ i, ContDiff ℝ ∞ (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)))
      (CL : ι → ℝ) (hCL : ∀ i, 0 ≤ CL i)
      (hLo : ∀ i (j : ℕ), j ≤ 3 → ∀ ξ,
        ‖iteratedFDeriv ℝ j (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)) ξ‖ ≤
          CL i * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (-2 - (j : ℝ)))
      (K : ι → ℝ) (Kball : ℝ),
      0 < R ∧ 0 < δ ∧ (∀ i, 0 ≤ K i) ∧ 0 ≤ Kball ∧
      (∀ i, 4 * R < (2 * Real.pi)⁻¹ * ‖T[k₁ i,k₂ i]‖) ∧
      (∀ i, Function.Even (J i) ∧ (∀ ξ, ‖ξ‖ ≤ R / 4 → J i ξ = 1) ∧
        (∀ ξ ∈ axisCone (coneUnitAxis (waveShiftSlope (s i) (k₁ i) (k₂ i))) (δ / 2),
          J i ξ = 1) ∧
        (∀ ξ, waveShiftDenominator (s i) (k₁ i) (k₂ i) ξ = 0 → ∀ᶠ η in 𝓝 ξ, J i η = 1) ∧
        tsupport (J i) ∩ {ξ | R ≤ ‖ξ‖} ⊆
          axisCone (coneUnitAxis (waveShiftSlope (s i) (k₁ i) (k₂ i))) (2 * δ)) ∧
      (Pairwise fun i j ↦
        Disjoint (axisCone (coneUnitAxis (waveShiftSlope (s i) (k₁ i) (k₂ i))) (2 * δ))
          (axisCone (coneUnitAxis (waveShiftSlope (s j) (k₁ j) (k₂ j))) (2 * δ))) ∧
      ((↑S : Set ι).PairwiseDisjoint (fun i ↦ Function.support (J i) ∩ B[R]ᶜ)) ∧
      (∀ i (ξ : Space) (t : ℝ), 0 < t → R ≤ ‖ξ‖ → R ≤ ‖t • ξ‖ → J i (t • ξ) = J i ξ) ∧
      (∀ i (j : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ ξ,
        ‖iteratedFDeriv ℝ j (J i) ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(j : ℝ))) ∧
      (∀ i, (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)).HasTemperateGrowth) ∧
      (∀ U : L²,
        let P := l2FourierProjection B[R] Metric.isClosed_closedBall.measurableSet
        let Q (i : ι) : Op := l2FourierCutoffCLM (J i) (hJ i).continuous.measurable
          (abs_wave_cutoff_le (hJb i))
        (∑ i ∈ S, ‖Q i (P U)‖ ^ 2) ≤ 4 * (N : ℝ) * ‖P U‖ ^ 2 ∧
        (∑ i ∈ S, ‖Q i (U - P U)‖ ^ 2) ≤ ‖U - P U‖ ^ 2) ∧
      ∀ {ε : ℝ} (_hε : 0 ≤ ε)
        (a : ι → Harmonic → Space → ℂ)
        (ha : ∀ i l, ContDiff ℝ ∞ (a i l)) (_hc : ∀ i l, HasCompactSupport (a i l))
        (Damp : ι → ℝ) (_hD : ∀ i, 0 ≤ Damp i)
        (_hd : ∀ i (l : Harmonic) (j : ℕ), 1 ≤ j → j ≤ 12 → ∀ y,
          ‖iteratedFDeriv ℝ j (a i l) y‖ ≤ (ε ^ (7 / 8 : ℝ) * Damp i) / ω[l.1] ^ 5)
        (b : ι → Harmonic → ℝ) (hb : ∀ i l y, ‖a i l y‖ ≤ b i l)
        (b' : ι → Harmonic → ℝ≥0)
        (hb' : ∀ i l y, ‖waveShiftRadialFactor l.1 (s i) * a i l y‖ ≤ b' i l)
        (_hsb' : ∀ i ∈ S, Summable fun l ↦ (b' i l : ℝ)),
        let Q (i : ι) : Op := l2FourierCutoffCLM (J i) (hJ i).continuous.measurable
          (abs_wave_cutoff_le (hJb i))
        let W (i : ι) := ∑' l : Harmonic,
          modulatedCoefficientL2 (waveShiftFrequency l.1 (s i) (k₁ i) (k₂ i))
            (fun y ↦ waveShiftRadialFactor l.1 (s i) * a i l y)
            (measurable_const.mul (ha i l).continuous.measurable) (hb' i l)
        let L (i : ι) := boundedFourierMultiplierL2 (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i))
          (hL i).continuous.measurable
          (norm_symbol_le_of_order (by norm_num : (-2 : ℝ) ≤ 0) (hCL i) (hLo i))
        let M (i : ι) := boundedFourierMultiplierL2 (fun ξ ↦ 1 + (J i ξ : ℂ))
          (measurable_of_temperate_symbol ((Function.HasTemperateGrowth.const (1 : ℂ)).add (hJt i)))
          (norm_wave_add_cutoff_le (hJb i))
        (∃ C : ι → Harmonic → Op,
          (∀ i ∈ S, Summable (C i)) ∧
          (∀ i (l : Harmonic) (u : 𝓢(Space, ℂ)), C i l (u.toLp 2) =
            waveCancellationHarmonicSchwartz l.1 (n i) (s i) (k₁ i) (k₂ i) σ
              (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)
              (EuclideanSpace.basisFun (Fin 3) ℝ 2) (J i) (a i l)
              (ha i l).continuous.measurable (hb i l) (L i) (M i) u) ∧
          ‖(∑ i ∈ S, ∑' l, C i l) - ((-2 * σ : ℝ) : ℂ) •
            (∑ i ∈ S, (W i - Q i * W i * Q i))‖ ≤
            ε ^ (7 / 8 : ℝ) * (∑ i ∈ S, K i * Damp i) * ∑' l : Harmonic, 1 / ω[l.1] ^ 2) ∧
        ∀ (A : ℝ), 0 ≤ A →
          (∀ i ∈ S, ∀ y,
            ‖∑' l : Harmonic, (waveShiftRadialFactor l.1 (s i) * a i l y) *
              l2ModulationPhase (waveShiftFrequency l.1 (s i) (k₁ i) (k₂ i)) y‖ ≤ A / N) →
          ∀ U : L², ‖∑ i ∈ S, ⟪Q i (W i (Q i U)), U⟫_ℂ‖ ≤
            (5 * A / Real.sqrt N + ε ^ (7 / 8 : ℝ) *
              (Kball * ∑ i ∈ S, |s i| * Damp i)) * ‖U‖ ^ 2 := by
  obtain ⟨R, hR, hgap⟩ := exists_wave_shift_ball_radius k₁ k₂ hk
  obtain ⟨δ, J, hδ, hgeom, hcones, hsupport, hdil, hsymbol⟩ :=
    exists_wave_shift_cutoffs s k₁ k₂ hsep hR
  choose hJ heven hmeas hJb habs hball hinner hflat hline houter using hgeom
  choose hLreal hJs hLs hJt hLt using hsymbol
  have hL (i : ι) : ContDiff ℝ ∞ (waveCancellationQuotient (s i) (k₁ i) (k₂ i) (J i)) :=
    Complex.ofRealCLM.contDiff.comp (hLreal i)
  choose CL hCL hLo using fun i ↦ exists_complex_symbol_bound_of_real (hLreal i)
    (by norm_num : (-2 : ℝ) ≤ 0) (hLs i)
  obtain ⟨K, hK, hcancel⟩ := exists_norm_sum_wave_cancellation_le S n s k₁ k₂ σ J
    hJ hJb hJt hJs hL hLt hs hdisp hline CL hCL hLo
  have hdisj : (↑S : Set ι).PairwiseDisjoint (fun i ↦ Function.support (J i) ∩ B[R]ᶜ) := by
    intro i _ j _ hij
    have hsub (k : ι) :
        Function.support (J k) ∩ B[R]ᶜ ⊆ tsupport (J k) ∩ {ξ | R ≤ ‖ξ‖} := by
      intro ξ hξ
      refine ⟨subset_closure hξ.1, ?_⟩
      change R ≤ ‖ξ‖
      apply le_of_lt (lt_of_not_ge ?_)
      intro hle
      exact hξ.2 (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
    exact (hsupport hij).mono (hsub i) (hsub j)
  obtain ⟨Kball, hKball, hform⟩ := exists_norm_sum_inner_wave_cone_le S N hN hcard s k₁ k₂
    hR (fun i _ ↦ hgap i) J hmeas habs hdisj
  refine ⟨R, δ, J, hJ, hJb, hJt, hL, CL, hCL, hLo, K, Kball,
    hR, hδ, hK, hKball, hgap, fun i ↦ ⟨heven i, hball i, hinner i, hflat i, houter i⟩,
    hcones, hdisj, hdil, hJs, hLt, ?_, ?_⟩
  · intro U
    have h := sum_norm_sq_waveCone_low_high_le S Metric.isClosed_closedBall.measurableSet
      J hmeas habs hdisj U
    have hcount : (S.card : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hcard
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)), h.2⟩
  · intro ε hε a ha hc Damp hD hd b hb b' hb' hsb'
    refine ⟨hcancel hε a ha hc Damp hD hd b hb b' hb' hsb', ?_⟩
    apply hform hε a ha Damp hD _ b' hb' hsb'
    intro i _ l y
    simpa only [norm_iteratedFDeriv_one] using hd i l 1 le_rfl (by decide) y

end NLW
