module

public import NLW.Scalar.WindowChoice
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import NLW.Angular.CommutatorLimit
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Compression by integrated window forms

An exact square-integral resolution gives a contractive bound on compression of a
uniformly bounded operator family. Measurability is imposed on individual orbits.
-/

public section

namespace NLW

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology

variable {Z E : Type*} [MeasurableSpace Z] {μ : Measure Z}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {W q : Z → E →L[ℂ] E} {M : ℝ}

private theorem aestronglyMeasurable_apply_orbits
    (hq : ∀ x, AEStronglyMeasurable (fun z ↦ q z x) μ)
    {f : Z → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun z ↦ q z (f z)) μ := by
  have hsimple (s : SimpleFunc Z E) : AEStronglyMeasurable (fun z ↦ q z (s z)) μ := by
    classical
    induction s using SimpleFunc.induction with
    | const c hs =>
      have hp := AEStronglyMeasurable.piecewise hs.nullMeasurableSet (hq c).restrict
        (aestronglyMeasurable_const (b := (0 : E)))
      simp only [SimpleFunc.coe_piecewise, Set.piecewise, SimpleFunc.const_apply, apply_ite,
        map_zero]
      exact hp
    | add _ hf hg =>
      simp only [add_apply, map_add]
      exact hf.add hg
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hsimple (hf.stronglyMeasurable_mk.approx n)) ?_
  filter_upwards [hf.ae_eq_mk] with z hz
  rw [hz]
  exact (q z).continuous.continuousAt.tendsto.comp (hf.stronglyMeasurable_mk.tendsto_approx z)

private theorem memLp_window_orbit
    (hW : ∀ u, AEStronglyMeasurable (fun z ↦ W z u) μ)
    (hiso : ∀ u, (∫ z, ‖W z u‖ ^ 2 ∂μ) = ‖u‖ ^ 2) (u : E) :
    MemLp (fun z ↦ W z u) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (hW u)).2
  by_cases hu : u = 0
  · simp [hu]
  · by_contra hn
    exact (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)) ((hiso u).symm.trans (integral_undef hn))

private theorem norm_window_pairing_le (hqM : ∀ᵐ z ∂μ, ‖q z‖ ≤ M) (u v : E) :
    ∀ᵐ z ∂μ, ‖⟪q z (W z u), W z v⟫_ℂ‖ ≤ M * (‖W z u‖ * ‖W z v‖) := by
  filter_upwards [hqM] with z hz
  calc
    ‖⟪q z (W z u), W z v⟫_ℂ‖ ≤ ‖q z (W z u)‖ * ‖W z v‖ := norm_inner_le_norm _ _
    _ ≤ (M * ‖W z u‖) * ‖W z v‖ :=
      mul_le_mul_of_nonneg_right ((q z).le_of_opNorm_le hz _) (norm_nonneg _)
    _ = M * (‖W z u‖ * ‖W z v‖) := mul_assoc _ _ _

private theorem integrable_window_norm_product
    (hW : ∀ u, AEStronglyMeasurable (fun z ↦ W z u) μ)
    (hiso : ∀ u, (∫ z, ‖W z u‖ ^ 2 ∂μ) = ‖u‖ ^ 2) (u v : E) :
    Integrable (fun z ↦ ‖W z u‖ * ‖W z v‖) μ :=
  memLp_one_iff_integrable.mp
    ((memLp_window_orbit hW hiso u).norm.fun_mul (memLp_window_orbit hW hiso v).norm)

/-- Window compression pairings are integrable under orbit measurability, exact resolution
of the squared norm, and an almost-everywhere uniform operator bound. -/
theorem integrable_window_pairing
    (hW : ∀ u, AEStronglyMeasurable (fun z ↦ W z u) μ)
    (hq : ∀ u, AEStronglyMeasurable (fun z ↦ q z u) μ)
    (hiso : ∀ u, (∫ z, ‖W z u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    (hqM : ∀ᵐ z ∂μ, ‖q z‖ ≤ M) (u v : E) :
    Integrable (fun z ↦ ⟪q z (W z u), W z v⟫_ℂ) μ :=
  ((integrable_window_norm_product hW hiso u v).const_mul M).mono'
    ((aestronglyMeasurable_apply_orbits hq (hW u)).inner (hW v))
    (norm_window_pairing_le hqM u v)

private theorem norm_integral_window_pairing_le
    (hW : ∀ u, AEStronglyMeasurable (fun z ↦ W z u) μ)
    (hiso : ∀ u, (∫ z, ‖W z u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
    (hM : 0 ≤ M) (hqM : ∀ᵐ z ∂μ, ‖q z‖ ≤ M) (u v : E) :
    ‖∫ z, ⟪q z (W z u), W z v⟫_ℂ ∂μ‖ ≤ M * ‖u‖ * ‖v‖ := by
  have hCS :
      (∫ z, ‖W z u‖ * ‖W z v‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
    have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (htwo.symm ▸ memLp_window_orbit hW hiso u) (htwo.symm ▸ memLp_window_orbit hW hiso v)
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hiso,
      Real.sqrt_sq (norm_nonneg _)] using h
  calc
    _ ≤ ∫ z, ‖⟪q z (W z u), W z v⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * (‖W z u‖ * ‖W z v‖) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_window_norm_product hW hiso u v).const_mul M)
        (norm_window_pairing_le hqM u v)
    _ = M * (∫ z, ‖W z u‖ * ‖W z v‖ ∂μ) := integral_const_mul _ _
    _ ≤ M * ‖u‖ * ‖v‖ := (mul_le_mul_of_nonneg_left hCS hM).trans_eq (mul_assoc _ _ _).symm

variable (hW : ∀ u, AEStronglyMeasurable (fun z ↦ W z u) μ)
  (hq : ∀ u, AEStronglyMeasurable (fun z ↦ q z u) μ)
  (hiso : ∀ u, (∫ z, ‖W z u‖ ^ 2 ∂μ) = ‖u‖ ^ 2)
  (hM : 0 ≤ M) (hqM : ∀ᵐ z ∂μ, ‖q z‖ ≤ M)

private noncomputable def windowLinearForm : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun u v ↦ ∫ z, ⟪q z (W z u), W z v⟫_ℂ ∂μ)
    (fun u v w ↦ by
      simp only [map_add, inner_add_left]
      exact integral_add (integrable_window_pairing hW hq hiso hqM u w)
        (integrable_window_pairing hW hq hiso hqM v w))
    (fun c u v ↦ by
      simp only [map_smul, inner_smul_left, smul_eq_mul]
      exact integral_const_mul _ _)
    (fun u v w ↦ by
      simp only [map_add, inner_add_right]
      exact integral_add (integrable_window_pairing hW hq hiso hqM u v)
        (integrable_window_pairing hW hq hiso hqM u w))
    (fun c u v ↦ by
      simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
      exact integral_const_mul _ _)

/-- The bounded sesquilinear form obtained by integrating the localized pairings. -/
noncomputable def windowForm : E →L⋆[ℂ] E →L[ℂ] ℂ :=
  (windowLinearForm hW hq hiso hqM).mkContinuous₂ M
    (norm_integral_window_pairing_le hW hiso hM hqM)

/-- Evaluation of the continuous form is the integral of the pointwise pairing. -/
theorem windowForm_apply (u v : E) :
    windowForm hW hq hiso hM hqM u v = ∫ z, ⟪q z (W z u), W z v⟫_ℂ ∂μ := by
  rfl

/-- Compression bounds the form norm by the uniform bound on the symbols. -/
theorem norm_windowForm_le : ‖windowForm hW hq hiso hM hqM‖ ≤ M := by
  unfold windowForm
  exact LinearMap.mkContinuous₂_norm_le _ hM _

variable [CompleteSpace E]

/-- The Riesz operator representing the integrated window form. -/
noncomputable def windowCompression : E →L[ℂ] E :=
  InnerProductSpace.continuousLinearMapOfBilin (windowForm hW hq hiso hM hqM)

/-- The compressed operator has the integrated pairing against each test vector. -/
theorem inner_windowCompression (u v : E) :
    ⟪windowCompression hW hq hiso hM hqM u, v⟫_ℂ =
      ∫ z, ⟪q z (W z u), W z v⟫_ℂ ∂μ := by
  unfold windowCompression
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply, windowForm_apply]

/-- The integrated pairings uniquely determine the compressed operator. -/
theorem eq_windowCompression_of_inner (T : E →L[ℂ] E)
    (hT : ∀ u v, ⟪T u, v⟫_ℂ = ∫ z, ⟪q z (W z u), W z v⟫_ℂ ∂μ) :
    T = windowCompression hW hq hiso hM hqM := by
  ext u : 1
  apply ext_inner_right ℂ
  intro v
  rw [hT, inner_windowCompression]

/-- Riesz representation preserves the compression bound in operator norm. -/
theorem norm_windowCompression_le : ‖windowCompression hW hq hiso hM hqM‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro u
  change ‖(InnerProductSpace.toDual ℂ E).symm (windowForm hW hq hiso hM hqM u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (windowForm hW hq hiso hM hqM).le_of_opNorm_le (norm_windowForm_le hW hq hiso hM hqM) u

/-- Compression preserves real nonnegative diagonal pairings under almost-everywhere positivity. -/
theorem windowCompression_diagonal_nonneg
    (hpos : ∀ᵐ z ∂μ, ∀ x, 0 ≤ (⟪q z x, x⟫_ℂ).re ∧ (⟪q z x, x⟫_ℂ).im = 0) (u : E) :
    0 ≤ (⟪windowCompression hW hq hiso hM hqM u, u⟫_ℂ).re ∧
      (⟪windowCompression hW hq hiso hM hqM u, u⟫_ℂ).im = 0 := by
  rw [inner_windowCompression]
  have hi := integrable_window_pairing hW hq hiso hqM u u
  constructor
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
    exact integral_nonneg_of_ae (hpos.mono fun z hz ↦ (hz (W z u)).1)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi]
    exact (integral_congr_ae (hpos.mono fun z hz ↦ (hz (W z u)).2)).trans (integral_zero Z ℝ)


section FourierWindow

open FourierTransform
open scoped FourierTransform

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The center measure for a frequency window of width `δ` in three dimensions. -/
noncomputable def windowCenterMeasure (δ : ℝ) : Measure Space :=
  ENNReal.ofReal ((δ ^ (3 : ℕ))⁻¹) • volume

/-- The normalized radial window centered at `z` in the scaled frequency `H • ξ`. -/
noncomputable def fourierWindowSymbol (H δ : ℝ) (z ξ : Space) : ℂ :=
  (windowChoice (δ⁻¹ • (H • ξ - z)) : ℂ)

private theorem continuous_fourierWindowSymbol (H δ : ℝ) :
    Continuous (fun p : Space × Space ↦ fourierWindowSymbol H δ p.1 p.2) := by
  unfold fourierWindowSymbol
  exact Complex.continuous_ofReal.comp (windowChoice_lipschitz.continuous.comp (by fun_prop))

private theorem norm_fourierWindowSymbol_le (H δ : ℝ) (z ξ : Space) :
    ‖fourierWindowSymbol H δ z ξ‖ ≤ windowTentL2Norm⁻¹ := by
  rw [fourierWindowSymbol, Complex.norm_real, Real.norm_of_nonneg (windowChoice_nonneg _),
    windowChoice, windowTent, div_eq_mul_inv]
  nth_rw 2 [← one_mul windowTentL2Norm⁻¹]
  exact mul_le_mul_of_nonneg_right
    (max_le (sub_le_self _ (norm_nonneg (δ⁻¹ • (H • ξ - z) : Space))) zero_le_one)
    (inv_nonneg.2 windowTentL2Norm_pos.le)

/-- The Fourier multiplier associated to the explicit radial window. -/
noncomputable def fourierWindow (H δ : ℝ) (z : Space) : L² →L[ℂ] L² :=
  boundedFourierMultiplierL2 (fourierWindowSymbol H δ z)
    ((continuous_fourierWindowSymbol H δ).comp (continuous_const.prodMk continuous_id)).measurable
    (norm_fourierWindowSymbol_le H δ z)

/-- The Fourier transform of the localized function is multiplication by the window symbol. -/
theorem coeFn_fourier_fourierWindow (H δ : ℝ) (z : Space) (u : L²) :
    ⇑(𝓕 (fourierWindow H δ z u) : L²) =ᵐ[volume]
      fun ξ ↦ fourierWindowSymbol H δ z ξ * (𝓕 u : L²) ξ := by
  unfold fourierWindow
  exact coeFn_fourier_boundedFourierMultiplierL2 _ _ _ _

/-- Each Fourier window orbit is continuous in the center. -/
theorem continuous_fourierWindow (H δ : ℝ) (u : L²) :
    Continuous (fun z : Space ↦ fourierWindow H δ z u) := by
  apply LipschitzWith.continuous (K := ‖windowTentL2Norm⁻¹‖₊ * ‖δ⁻¹‖₊ * ‖u‖₊)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro z w
  have hs (ξ : Space) :
      ‖fourierWindowSymbol H δ z ξ - fourierWindowSymbol H δ w ξ‖ ≤
        ‖windowTentL2Norm⁻¹‖ * ‖δ⁻¹‖ * dist z w := by
    have h := windowChoice_lipschitz.dist_le_mul
      (δ⁻¹ • (H • ξ - z)) (δ⁻¹ • (H • ξ - w))
    rw [dist_eq_norm (δ⁻¹ • (H • ξ - z)) (δ⁻¹ • (H • ξ - w)),
      ← smul_sub, sub_sub_sub_cancel_left, norm_smul,
      ← dist_eq_norm, dist_comm w z, coe_nnNorm, ← mul_assoc] at h
    simpa only [fourierWindowSymbol, ← Complex.ofReal_sub, Complex.norm_real, dist_eq_norm] using h
  have h := Lp.norm_le_mul_norm_of_ae_le_mul
    (f := (𝓕 (fourierWindow H δ z u) : L²) - 𝓕 (fourierWindow H δ w u))
    (g := (𝓕 u : L²)) (c := ‖windowTentL2Norm⁻¹‖ * ‖δ⁻¹‖ * dist z w) (by
      filter_upwards [Lp.coeFn_sub (𝓕 (fourierWindow H δ z u) : L²) (𝓕 (fourierWindow H δ w u)),
        coeFn_fourier_fourierWindow H δ z u, coeFn_fourier_fourierWindow H δ w u] with ξ hab ha hb
      rw [hab, Pi.sub_apply, ha, hb, ← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hs ξ) (norm_nonneg _))
  rw [← fourier_sub, Lp.norm_fourier_eq, Lp.norm_fourier_eq] at h
  simpa only [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_assoc, mul_comm ‖u‖] using h

/-- Fourier window orbits are almost everywhere strongly measurable for the center measure. -/
theorem aestronglyMeasurable_fourierWindow (H δ : ℝ) (u : L²) :
    AEStronglyMeasurable (fun z : Space ↦ fourierWindow H δ z u) (windowCenterMeasure δ) :=
  (continuous_fourierWindow H δ u).aestronglyMeasurable

private theorem integral_fourierWindowSymbol_sq (H : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ : Space) :
    (∫ z, ‖fourierWindowSymbol H δ z ξ‖ ^ 2 ∂windowCenterMeasure δ) = 1 := by
  have hw (z : Space) : ‖fourierWindowSymbol H δ z ξ‖ ^ 2 =
      windowChoice (δ⁻¹ • (z - H • ξ)) ^ 2 := by
    rw [fourierWindowSymbol, Complex.norm_real, Real.norm_of_nonneg (windowChoice_nonneg _),
      ← neg_sub z (H • ξ), smul_neg, windowChoice_even]
  simp_rw [hw]
  rw [windowCenterMeasure, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.2 (pow_nonneg hδ.le _))]
  rw [integral_sub_right_eq_self (fun z : Space ↦ windowChoice (δ⁻¹ • z) ^ 2) (H • ξ)]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z : Space ↦ windowChoice z ^ 2)
    δ⁻¹ (hR := inv_nonneg.2 hδ.le), finrank_euclideanSpace_fin, windowChoice_sq_integral,
    inv_pow, inv_inv, smul_eq_mul, smul_eq_mul, mul_one, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne')]

private theorem integral_sq_norm_L2 (u : L²) : (∫ ξ, ‖u ξ‖ ^ 2) = ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change _ = Complex.re _
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦
    (inner_self_eq_norm_sq (𝕜 := ℂ) (u ξ)).symm)

/-- Plancherel and Tonelli give the exact square-integral resolution for the Fourier windows.
Taking `δ = √H` gives the physical-frequency windows with center measure
`(√H)⁻³ dz`. -/
theorem integral_norm_fourierWindow_sq (H : ℝ) {δ : ℝ} (hδ : 0 < δ) (u : L²) :
    (∫ z, ‖fourierWindow H δ z u‖ ^ 2 ∂windowCenterMeasure δ) = ‖u‖ ^ 2 := by
  let v : L² := 𝓕 u
  let J : Space → Space → ℝ := fun ξ z ↦ ‖fourierWindowSymbol H δ z ξ‖ ^ 2 * ‖v ξ‖ ^ 2
  have hmass (ξ : Space) : (∫ z, J ξ z ∂windowCenterMeasure δ) = ‖v ξ‖ ^ 2 := by
    change (∫ z, ‖fourierWindowSymbol H δ z ξ‖ ^ 2 * ‖v ξ‖ ^ 2 ∂windowCenterMeasure δ) = _
    rw [integral_mul_const, integral_fourierWindowSymbol_sq H hδ ξ, one_mul]
  have hJnonneg (ξ z : Space) : 0 ≤ J ξ z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hJmeas : Measurable (Function.uncurry J) :=
    (((continuous_fourierWindowSymbol H δ).measurable.comp measurable_swap).norm.pow_const 2).mul
      (((Lp.stronglyMeasurable v).measurable.comp measurable_fst).norm.pow_const 2)
  let : SigmaFinite (windowCenterMeasure δ) := by
    change SigmaFinite (((δ ^ (3 : ℕ))⁻¹).toNNReal • (volume : Measure Space))
    infer_instance
  have hJ : Integrable (Function.uncurry J) (volume.prod (windowCenterMeasure δ)) := by
    refine (integrable_prod_iff hJmeas.aestronglyMeasurable).2 ⟨Eventually.of_forall fun ξ ↦ ?_, ?_⟩
    · have hi : Integrable (fun z ↦ ‖fourierWindowSymbol H δ z ξ‖ ^ 2)
          (windowCenterMeasure δ) := by
        by_contra hn
        exact one_ne_zero ((integral_fourierWindowSymbol_sq H hδ ξ).symm.trans (integral_undef hn))
      change Integrable (J ξ) (windowCenterMeasure δ)
      exact hi.mul_const (‖v ξ‖ ^ 2)
    · change Integrable (fun ξ ↦ ∫ z, ‖J ξ z‖ ∂windowCenterMeasure δ) volume
      simp_rw [Real.norm_of_nonneg (hJnonneg _ _), hmass]
      exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v))
  have houter (z : Space) : (∫ ξ, J ξ z) = ‖fourierWindow H δ z u‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq (fourierWindow H δ z u), ← integral_sq_norm_L2]
    apply integral_congr_ae
    filter_upwards [coeFn_fourier_fourierWindow H δ z u] with ξ hξ
    simp only [hξ, J, v, norm_mul, mul_pow]
  calc
    _ = ∫ z, (∫ ξ, J ξ z) ∂windowCenterMeasure δ := by
      exact integral_congr_ae (μ := windowCenterMeasure δ)
        (Eventually.of_forall fun z ↦ (houter z).symm)
    _ = ∫ ξ, (∫ z, J ξ z ∂windowCenterMeasure δ) := (integral_integral_swap hJ).symm
    _ = ∫ ξ, ‖v ξ‖ ^ 2 := integral_congr_ae (Eventually.of_forall hmass)
    _ = ‖u‖ ^ 2 := by rw [integral_sq_norm_L2, show v = 𝓕 u from rfl, Lp.norm_fourier_eq]

/-- The resolution by Fourier windows of width `√H`. It is used here for Lemma B.8(i), where the
paper uses Gaussian wave packets. -/
theorem integral_norm_fourierWindow_sqrt_sq {H : ℝ} (hH : 0 < H) (u : L²) :
    (∫ z, ‖fourierWindow H (Real.sqrt H) z u‖ ^ 2 ∂windowCenterMeasure (Real.sqrt H)) =
      ‖u‖ ^ 2 :=
  integral_norm_fourierWindow_sq H (Real.sqrt_pos.2 hH) u

end FourierWindow

end NLW

end
