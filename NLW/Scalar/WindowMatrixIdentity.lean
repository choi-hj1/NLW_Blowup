module

public import NLW.Scalar.WindowMatrixPositive
public import NLW.Scalar.WindowPairingIdentity
public import NLW.Scalar.WindowConstantPair

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fourier representation of the matrix window form

The center average at width `√H` pairs the Fourier transform of the test
against the row sums of the normalized compression. Spatial constants enter
through the zero-shift atom.
-/

public section

namespace NLW

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate Topology

local notation "V" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 V
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Joint measurability, almost-everywhere continuity in the center, and an
integrable shift envelope give a continuous family of frozen amplitudes in L¹. -/
theorem continuous_toL1_windowMultiplier_slice
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hc : ∀ᵐ l ∂V, Continuous (q l)) (hAi : Integrable A)
    (hA : ∀ᵐ l ∂V, ∀ z, ‖q l z‖ ≤ A l) :
    Continuous (fun z ↦ (integrable_windowMultiplier_slice hq hAi hA z).toL1
      (fun l ↦ q l z)) := by
  let hi := integrable_windowMultiplier_slice hq hAi hA
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun w : Space ↦ ∫ l, ‖q l w - q l z‖) (𝓝 z) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := V) (l := 𝓝 z) (F := fun w l ↦ ‖q l w - q l z‖) (f := fun _ ↦ (0 : ℝ))
      (fun l ↦ 2 * A l)
      (Eventually.of_forall fun w ↦ ((hi w).sub (hi z)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ hA.mono fun l hl ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hl w) (hl z)))
      (hAi.const_mul 2) (hc.mono fun l hl ↦ by
        have hw : ContinuousAt (fun w ↦ ‖q l w - q l z‖) z :=
          (hl.sub continuous_const).norm.continuousAt
        change Tendsto _ _ (𝓝 ‖q l z - q l z‖) at hw
        simpa only [sub_self, norm_zero] using hw)
    rwa [integral_zero] at h
  convert hlim using 1
  funext w
  change ‖(hi w).toL1 _ - (hi z).toL1 _‖ = _
  rw [← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm]
  exact (integral_norm_eq_lintegral_eNorm ((hi w).sub (hi z)).aestronglyMeasurable).symm

/-- The single-entry pairing with a shift density and a spatial constant is
integrable on both sides of the compression identity. -/
theorem integral_inner_window_entry_eq_compression
    {q : Space → Space → ℂ} {p : Space → ℂ} {A : Space → ℝ} {A₀ H : ℝ}
    (hH : 0 < H) (hq : Measurable (Function.uncurry q)) (hAi : Integrable A)
    (hA : ∀ᵐ l ∂V, ∀ z, ‖q l z‖ ≤ A l)
    (hp : Continuous p) (hpA : ∀ z, ‖p z‖ ≤ A₀) (u v : L²) :
    let P (z : Space) := ⟪fourierWindow H (Real.sqrt H) z u,
      windowMultiplier (fun l ↦ q l z) (integrable_windowMultiplier_slice hq hAi hA z)
        (fourierWindow H (Real.sqrt H) z v) + p z • fourierWindow H (Real.sqrt H) z v⟫_ℂ
    let K (ξ : Space) := conj ((𝓕 u : L²) ξ) *
      (windowCompressionFourierOp V q H (𝓕 v : L²) ξ +
        windowCompressionFourierOp (Measure.dirac 0) (fun _ ↦ p) H (𝓕 v : L²) ξ)
    Integrable P (windowCenterMeasure (Real.sqrt H)) ∧ Integrable K V ∧
      (∫ z, P z ∂windowCenterMeasure (Real.sqrt H)) = ∫ ξ, K ξ := by
  dsimp only
  obtain ⟨hqP, hqK, hqeq⟩ :=
    integral_inner_fourierWindow_windowMultiplier_eq_compression hH hq hAi hA v u
  obtain ⟨hpP, hpK⟩ := integrable_window_constant_pairings hH hp hpA u v
  simp only [RCLike.inner_apply'] at hqK hqeq
  simp only [inner_add_right, inner_smul_right, mul_add]
  refine ⟨hqP.add hpP, hqK.add hpK, ?_⟩
  rw [integral_add hqP hpP, integral_add hqK hpK, hqeq,
    integral_window_constant_pairing_eq_compression hH hp hpA u v]

section Matrix

variable {H M : ℝ} {A : Fin 2 → Fin 2 → Space → ℝ} {A₀ : Fin 2 → Fin 2 → ℝ}
  (q : Space → Fin 2 → Fin 2 → Space → ℂ) (p : Space → Mat₂)
  (hq : ∀ i j, Measurable (Function.uncurry (fun l z ↦ q z i j l)))
  (hAi : ∀ i j, Integrable (A i j))
  (hA : ∀ i j, ∀ᵐ l ∂V, ∀ z, ‖q z i j l‖ ≤ A i j l)
  (hp : ∀ i j, Continuous (fun z ↦ p z i j))
  (hpA : ∀ i j z, ‖p z i j‖ ≤ A₀ i j)
  (hH : 0 < H) (hM : 0 ≤ M)

local notation "slices" "⟪" a ", " b ", " c "⟫" =>
  (fun z i j ↦ integrable_windowMultiplier_slice (a i j) (b i j) (c i j) z)

variable
  (hqp : ∀ i j, AEStronglyMeasurable
    (fun z ↦ (slices⟪hq, hAi, hA⟫ z i j).toL1 (q z i j)) (windowCenterMeasure (Real.sqrt H)))
  (hbound : ∀ᵐ z ∂windowCenterMeasure (Real.sqrt H), ∀ᵐ x ∂V,
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (windowMatrixSymbol (q z) (p z) x)‖ ≤ M)

/-- The entrywise L¹ measurability required by the matrix form follows from an
integrable shift envelope and almost-everywhere continuity of the center slices. -/
theorem aestronglyMeasurable_windowMatrixAmplitude_toL1
    (hc : ∀ i j, ∀ᵐ l ∂V, Continuous (fun z ↦ q z i j l)) (δ : ℝ) :
    ∀ i j, AEStronglyMeasurable (fun z ↦ (slices⟪hq, hAi, hA⟫ z i j).toL1 (q z i j))
      (windowCenterMeasure δ) :=
  fun i j ↦ (continuous_toL1_windowMultiplier_slice (hq i j) (hc i j)
    (hAi i j) (hA i j)).aestronglyMeasurable

include hpA in
/-- The usual test-first matrix pairing equals the sum of the actual Fourier
compression row pairings. The existing form evaluates the frozen multiplier
in its conjugate-linear slot, so the test-first pairing is its conjugate with
arguments exchanged. -/
theorem conj_windowMatrixForm_swap_eq_fourierCompression (u v : PairL²) :
    conj (windowMatrixForm (H := H) q p slices⟪hq, hAi, hA⟫ hqp
      (fun i j ↦ (hp i j).aestronglyMeasurable) (Real.sqrt_pos.2 hH) hM hbound v u) =
      ∑ i, ∫ ξ, conj ((𝓕 (u i) : L²) ξ) * ∑ j,
        (windowCompressionFourierOp V (fun l z ↦ q z i j l) H (𝓕 (v j) : L²) ξ +
          windowCompressionFourierOp (Measure.dirac 0) (fun _ z ↦ p z i j)
            H (𝓕 (v j) : L²) ξ) := by
  let P (i j : Fin 2) (z : Space) := ⟪fourierWindow H (Real.sqrt H) z (u i),
    windowMultiplier (q z i j) (slices⟪hq, hAi, hA⟫ z i j) (fourierWindow H (Real.sqrt H) z (v j)) +
      p z i j • fourierWindow H (Real.sqrt H) z (v j)⟫_ℂ
  let K (i j : Fin 2) (ξ : Space) := conj ((𝓕 (u i) : L²) ξ) *
    (windowCompressionFourierOp V (fun l z ↦ q z i j l) H (𝓕 (v j) : L²) ξ +
      windowCompressionFourierOp (Measure.dirac 0) (fun _ z ↦ p z i j) H (𝓕 (v j) : L²) ξ)
  have h (i j : Fin 2) :
      Integrable (P i j) (windowCenterMeasure (Real.sqrt H)) ∧
      Integrable (K i j) V ∧
      (∫ z, P i j z ∂windowCenterMeasure (Real.sqrt H)) = ∫ ξ, K i j ξ :=
    integral_inner_window_entry_eq_compression hH (hq i j) (hAi i j) (hA i j)
      (hp i j) (hpA i j) (u i) (v j)
  rw [windowMatrixForm_apply, ← integral_conj]
  simp only [map_sum, inner_conj_symm, inner_sum]
  change (∫ z, ∑ i, ∑ j, P i j z ∂windowCenterMeasure (Real.sqrt H)) = _
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (h i j).1)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Finset.mul_sum]
  change (∫ z, ∑ j, P i j z ∂windowCenterMeasure (Real.sqrt H)) = ∫ ξ, ∑ j, K i j ξ
  rw [integral_finsetSum _ (fun j _ ↦ (h i j).1), integral_finsetSum _ (fun j _ ↦ (h i j).2.1)]
  exact Finset.sum_congr rfl fun j _ ↦ (h i j).2.2

include hpA in
/-- For an almost-everywhere Hermitian frozen matrix, the matrix form itself
equals the test-first Fourier compression pairing. The second argument is
the input to each compression row. -/
theorem windowMatrixForm_eq_fourierCompression_of_isHermitian
    (hherm : ∀ᵐ z ∂windowCenterMeasure (Real.sqrt H), ∀ᵐ x ∂V,
      (windowMatrixSymbol (q z) (p z) x).IsHermitian) (u v : PairL²) :
    windowMatrixForm (H := H) q p slices⟪hq, hAi, hA⟫ hqp
      (fun i j ↦ (hp i j).aestronglyMeasurable) (Real.sqrt_pos.2 hH) hM hbound u v =
      ∑ i, ∫ ξ, conj ((𝓕 (u i) : L²) ξ) * ∑ j,
        (windowCompressionFourierOp V (fun l z ↦ q z i j l) H (𝓕 (v j) : L²) ξ +
          windowCompressionFourierOp (Measure.dirac 0) (fun _ z ↦ p z i j)
            H (𝓕 (v j) : L²) ξ) := by
  rw [← conj_windowMatrixForm_swap_eq_fourierCompression
    q p hq hAi hA hp hpA hH hM hqp hbound u v]
  simp only [windowMatrixForm_eq_integral, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hherm] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  let U (i : Fin 2) := fourierWindow H (Real.sqrt H) z (u i) x
  let W (i : Fin 2) := fourierWindow H (Real.sqrt H) z (v i) x
  let a := windowMatrixSymbol (q z) (p z) x
  have hpair (f g : Fin 2 → ℂ) :
      ⟪(WithLp.toLp 2 f : EuclideanSpace ℂ (Fin 2)),
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a (WithLp.toLp 2 g)⟫_ℂ =
        star f ⬝ᵥ a.mulVec g := by
    simp only [Matrix.toEuclideanCLM_toLp, PiLp.inner_apply, RCLike.inner_apply',
      dotProduct, Pi.star_apply]
    rfl
  rw [inner_conj_symm]
  change ⟪Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a (WithLp.toLp 2 U),
      (WithLp.toLp 2 W : EuclideanSpace ℂ (Fin 2))⟫_ℂ =
    ⟪(WithLp.toLp 2 U : EuclideanSpace ℂ (Fin 2)),
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a (WithLp.toLp 2 W)⟫_ℂ
  rw [← inner_conj_symm, hpair, hpair]
  exact hx.star_dotProduct_mulVec_comm W U

end Matrix

end NLW
