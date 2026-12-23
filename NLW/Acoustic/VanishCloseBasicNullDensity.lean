module

public import NLW.Acoustic.VanishCloseBasicNullTerm
public import NLW.Scalar.FreeFrequency

import NLW.Acoustic.VanishCloseRowsEvolution
import NLW.Acoustic.VanishCloseRowsSlices
import NLW.Scalar.AdjointCarrierCycles
import NLW.Scalar.FourierField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The density of the commutator errors

Lemma 8.8: the errors are bounded by the gradient norm and by the truncated velocity norm of Lemma
8.2. This module gives the `L²` norm of the density `Q` of these two norms, and of its convolution
with an integrable weight in the frequency.

* `memLp_basicNullDensity`: the density.
* `memLp_basicNullConvolution`: the convolution, by Young's inequality.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- The mass of the weight `⟨ζ⟩⁻⁴`. -/
@[expose] def basicNullMass : ℝ := ∫ ζ : Space, japaneseBracket ζ ^ (-4 : ℤ)

theorem basicNullMass_nonneg : 0 ≤ basicNullMass :=
  integral_nonneg fun ζ ↦ zpow_nonneg (japaneseBracket_pos ζ).le _

private theorem continuous_bracketFrequency : Continuous (scalarBracketFrequency (n := 3)) := by
  unfold scalarBracketFrequency
  fun_prop

variable {H : ℝ → ℝ} {v : CT → ℂ}

theorem continuous_basicNullDensity (hH : Continuous H) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    Continuous (basicNullDensity H v) := by
  have h₁ := (exists_bracket_pow_norm_scalarSpatialFourier_le hv hc 0).1
  have h₂ := (exists_bracket_pow_norm_scalarSpatialFourier_le (basicNull_smooth_time hv)
    (basicNull_compact_time hc) 0).1
  have h₃ := continuous_bracketFrequency.comp (continuous_snd (X := ℝ) (Y := Space))
  exact (h₃.mul h₁.norm).add ((continuous_const.min ((hH.comp continuous_fst).mul h₃)).mul h₂.norm)

theorem exists_basicNullDensity_le (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∃ M, ∀ p, basicNullDensity H v p ≤ M := by
  obtain ⟨-, A, hA, h₁⟩ := exists_bracket_pow_norm_scalarSpatialFourier_le hv hc 1
  obtain ⟨-, A', hA', h₂⟩ := exists_bracket_pow_norm_scalarSpatialFourier_le (basicNull_smooth_time hv)
    (basicNull_compact_time hc) 0
  refine ⟨16 * A + A', fun p ↦ add_le_add ?_ ?_⟩
  · have h := h₁ p.1 p.2
    have hJ : scalarBracketFrequency p.2 ≤ 16 * japaneseBracket p.2 := by
      refine (bracketFrequency_le p.2).trans ?_
      linarith only [one_le_japaneseBracket p.2, norm_le_japaneseBracket p.2]
    rw [pow_one] at h
    calc _ ≤ 16 * japaneseBracket p.2 * ‖Fo v p‖ := mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
      _ = 16 * (japaneseBracket p.2 * ‖Fo v (p.1, p.2)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  · have h := h₂ p.1 p.2
    rw [pow_zero, one_mul] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans h

theorem basicNullDensity_nonneg (hH₀ : ∀ t, 0 ≤ H t) (p : ST) : 0 ≤ basicNullDensity H v p := by
  have h₁ := hH₀ p.1
  have h₂ := one_le_bracketFrequency p.2
  unfold basicNullDensity
  positivity

/-- The `L²` norm of the density is at most the sum of the gradient norm and the truncated velocity norm. -/
theorem memLp_basicNullDensity (hH : Continuous H) (hH₀ : ∀ t, 0 ≤ H t) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : MemLp (basicNullDensity H v) 2 MST ∧
      lpNorm (basicNullDensity H v) 2 MST ≤ adjointBracketNorm v + adjointTruncatedTimeNorm H v := by
  have hvt := basicNull_smooth_time hv
  have hct := basicNull_compact_time hc
  have hcont₁ := (exists_bracket_pow_norm_scalarSpatialFourier_le hv hc 0).1
  have hcont₂ := (exists_bracket_pow_norm_scalarSpatialFourier_le hvt hct 0).1
  have h₃ := continuous_bracketFrequency.comp (continuous_snd (X := ℝ) (Y := Space))
  let f (p : ST) : ℂ := scalarBracketFrequency p.2 • Fo v p
  let k (p : ST) : ℂ := min 1 (H p.1 * scalarBracketFrequency p.2) • Fo (scalarTimeDeriv v) p
  have hf : Continuous f := h₃.smul hcont₁
  have hk : Continuous k := (continuous_const.min ((hH.comp continuous_fst).mul h₃)).smul hcont₂
  have hf₂ : MemLp f 2 MST := by
    rw [← Measure.volume_eq_prod]
    exact (scalarBracketFrequency_plancherel hv hc).1
  have hk₂ : MemLp k 2 MST := by
    refine (memLp_scalarSpatialFourier_of_continuous hvt.continuous hct).2.2.1.mono hk.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have h := one_le_bracketFrequency p.2
    have := hH₀ p.1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  have he : basicNullDensity H v = fun p ↦ ‖f p‖ + ‖k p‖ := by
    funext p
    have h := one_le_bracketFrequency p.2
    have := hH₀ p.1
    simp only [f, k, norm_smul]
    rw [Real.norm_of_nonneg (zero_le_one.trans h), Real.norm_of_nonneg (by positivity)]
    rfl
  have hnf : lpNorm (fun p ↦ ‖f p‖) 2 MST = adjointBracketNorm v := by
    rw [lpNorm_norm hf₂.aestronglyMeasurable, ← Measure.volume_eq_prod,
      ← scalarL2Norm_eq_lpNorm hf.aestronglyMeasurable]
    rfl
  have hnk : lpNorm (fun p ↦ ‖k p‖) 2 MST = adjointTruncatedTimeNorm H v := by
    rw [lpNorm_norm hk₂.aestronglyMeasurable, ← Measure.volume_eq_prod,
      ← scalarL2Norm_eq_lpNorm hk.aestronglyMeasurable]
    rfl
  rw [he]
  refine ⟨hf₂.norm.add hk₂.norm, (lpNorm_add_le hf₂.norm (by norm_num)).trans_eq ?_⟩
  rw [hnf, hnk]

/-- The slices of the convolution are absolutely convergent integrals. -/
theorem integrable_basicNullConvolution (hH : Continuous H) (hH₀ : ∀ t, 0 ≤ H t) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (t : ℝ) (ξ : Space) :
    Integrable fun ζ : Space ↦ japaneseBracket ζ ^ (-4 : ℤ) * basicNullDensity H v (t, ξ - ζ) := by
  obtain ⟨M, hM⟩ := exists_basicNullDensity_le (H := H) hv hc
  refine integrable_japaneseBracket_neg_four.mul_bdd (c := M)
    ((continuous_basicNullDensity hH hv hc).comp (by fun_prop :
      Continuous fun ζ : Space ↦ (t, ξ - ζ))).aestronglyMeasurable (.of_forall fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (basicNullDensity_nonneg hH₀ _)]
  exact hM _

/-- Young's inequality for the convolution. -/
theorem memLp_basicNullConvolution (hH : Continuous H) (hH₀ : ∀ t, 0 ≤ H t) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) : MemLp (basicNullConvolution (basicNullDensity H v)) 2 MST ∧
      lpNorm (basicNullConvolution (basicNullDensity H v)) 2 MST ≤
        basicNullMass * (adjointBracketNorm v + adjointTruncatedTimeNorm H v) := by
  let Q := basicNullDensity H v
  have hQ := continuous_basicNullDensity hH hv hc
  obtain ⟨hQ₂, hQn⟩ := memLp_basicNullDensity hH hH₀ hv hc
  let q (z : ℝ × Space × Space) : ℂ := ((japaneseBracket z.2.1 ^ (-4 : ℤ) : ℝ) : ℂ)
  let u (p : ST) : ℂ := ((Q p : ℝ) : ℂ)
  have hum : Measurable u := Complex.measurable_ofReal.comp hQ.measurable
  have hu₂ : MemLp u 2 MST := hQ₂.ofReal
  have hun : lpNorm u 2 MST = lpNorm Q 2 MST := by
    rw [← lpNorm_norm hu₂.aestronglyMeasurable, ← lpNorm_norm hQ₂.aestronglyMeasurable]
    simp only [u, Complex.norm_real]
    rfl
  have hzc : Continuous fun ζ : Space ↦ japaneseBracket ζ ^ (-4 : ℤ) :=
    lipschitzWith_japaneseBracket.continuous.zpow₀ _ fun ζ ↦ Or.inl (japaneseBracket_pos ζ).ne'
  have hqm : Measurable q :=
    Complex.measurable_ofReal.comp (hzc.measurable.comp (measurable_fst.comp measurable_snd))
  have h := memLp_timeWeylShiftIntegral (τ := (volume : Measure ℝ)) (ν := (volume : Measure Space))
    (q := q) (u := u) (A := fun ζ ↦ japaneseBracket ζ ^ (-4 : ℤ)) 0 0 hqm hum
    (.of_forall fun t ↦ .of_forall fun z x ↦ by
      simp only [q, Complex.norm_real, Real.rpow_zero, mul_one]
      exact (Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos z).le _)).le)
    (by simpa using integrable_japaneseBracket_neg_four) (C := basicNullMass) basicNullMass_nonneg
    (by simp [basicNullMass]) (by simpa only [spatialFourierWeight_zero] using hu₂)
  simp only [sub_zero, spatialFourierWeight_zero] at h
  have he : timeWeylShiftIntegral volume q u = fun p ↦ ((basicNullConvolution Q p : ℝ) : ℂ) := by
    funext p
    change ∫ z : Space, q (p.1, z, p.2 - (1 / 2 : ℝ) • z) * u (p.1, p.2 - z) = _
    simp only [q, u, basicNullConvolution, ← Complex.ofReal_mul]
    exact integral_ofReal
  rw [he] at h
  have hr : MemLp (basicNullConvolution Q) 2 MST := by
    have := h.1.re
    simpa using this
  refine ⟨hr, ?_⟩
  have hrn : lpNorm (basicNullConvolution Q) 2 MST =
      lpNorm (fun p ↦ ((basicNullConvolution Q p : ℝ) : ℂ)) 2 MST := by
    rw [← lpNorm_norm hr.aestronglyMeasurable, ← lpNorm_norm h.1.aestronglyMeasurable]
    simp only [Complex.norm_real]
  rw [hrn]
  refine h.2.trans (mul_le_mul_of_nonneg_left ?_ basicNullMass_nonneg)
  rw [hun]
  exact hQn

end NLW
