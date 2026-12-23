module

public import NLW.Scalar.MeanBracket
public import NLW.Scalar.ThresholdMonotone

/-! # The fixed-time input weight at an averaged frequency

For the convolution step in Section 9.4, the weight on a sum of `n` frequencies is `𝒲_{4 C_b} ϖ₄`
evaluated at the Japanese bracket of their vector mean.
-/

public section

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed-time weight `W_o d₄` at the bracket of the mean of `n` frequencies
whose sum is `ξ`. -/
@[expose] noncomputable def meanWeight (levels : Finset ℕ) (K Δ : ℕ → ℝ)
    (F₀ C H : ℝ) (n : ℕ) (ξ : E) : ℝ :=
  let freq := japaneseBracket ((n : ℝ)⁻¹ • ξ)
  thresholdWeightOut levels K Δ F₀ C H freq * thresholdD4 H freq

/-- At one input, the mean weight is the original weight at the input bracket. -/
theorem meanWeight_one (levels : Finset ℕ) (K Δ : ℕ → ℝ) (F₀ C H : ℝ) (ξ : E) :
    meanWeight levels K Δ F₀ C H 1 ξ =
      thresholdWeightOut levels K Δ F₀ C H (japaneseBracket ξ) *
        thresholdD4 H (japaneseBracket ξ) := by
  simp only [meanWeight, Nat.cast_one, inv_one, one_smul]

/-- The mean weight is strictly positive, in particular for every positive input count. -/
theorem meanWeight_pos (levels : Finset ℕ) (K Δ : ℕ → ℝ) (F₀ C H : ℝ) (n : ℕ) (ξ : E) :
    0 < meanWeight levels K Δ F₀ C H n ξ :=
  thresholdWeightOut_mul_thresholdD4_pos levels K Δ F₀ C H _

/-- For each fixed input count, the mean weight is measurable in the summed frequency. -/
theorem measurable_meanWeight [MeasurableSpace E] [OpensMeasurableSpace E]
    (levels : Finset ℕ) (K Δ : ℕ → ℝ) (F₀ C H : ℝ) (n : ℕ) :
    Measurable (meanWeight levels K Δ F₀ C H n : E → ℝ) :=
  (measurable_thresholdWeightOut_mul_thresholdD4 levels K Δ F₀ C H).comp
    ((lipschitzWith_japaneseBracket (E := E)).continuous.comp
      (continuous_id.const_smul (n : ℝ)⁻¹)).measurable

/-- Adding one frequency to a nonempty group bounds the new mean weight by the
larger of the old mean weight and the weight on the new frequency. -/
theorem meanWeight_succ_le_max {levels : Finset ℕ} {K Δ : ℕ → ℝ} {F₀ C H : ℝ}
    (hH : 0 ≤ H) (hΔ : ∀ i ∈ levels, 0 ≤ Δ i) (x y : E) {n : ℕ} (hn : 0 < n) :
    meanWeight levels K Δ F₀ C H (n + 1) (x + y) ≤
      max (meanWeight levels K Δ F₀ C H n x) (meanWeight levels K Δ F₀ C H 1 y) := by
  rw [meanWeight_one]
  let V := fun freq ↦ thresholdWeightOut levels K Δ F₀ C H freq * thresholdD4 H freq
  have hV : MonotoneOn V (Set.Ici 0) := monotoneOn_thresholdWeightOut_mul_thresholdD4 hH hΔ
  let u := japaneseBracket (((n + 1 : ℕ) : ℝ)⁻¹ • (x + y))
  let v := japaneseBracket ((n : ℝ)⁻¹ • x)
  let w := japaneseBracket y
  change V u ≤ max (V v) (V w)
  have hu : u ∈ Set.Ici 0 := (japaneseBracket_pos _).le
  have hv : v ∈ Set.Ici 0 := (japaneseBracket_pos _).le
  have hw : w ∈ Set.Ici 0 := (japaneseBracket_pos _).le
  rcases le_max_iff.mp (japaneseBracket_mean_succ_le_max x y hn) with huv | huw
  · exact (hV hu hv huv).trans (le_max_left _ _)
  · exact (hV hu hw huw).trans (le_max_right _ _)

end NLW
