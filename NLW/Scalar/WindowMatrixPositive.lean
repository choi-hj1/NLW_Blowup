module

public import NLW.Scalar.WindowForms
public import NLW.Scalar.WindowMultiplier
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import NLW.Angular.CommutatorLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Physical-space matrix multiplication and its localized form

The scalar frozen multipliers assemble into pointwise matrix multiplication
on pairs of complex (L²) fields. Its bounds use the Euclidean matrix operator
norm and pass to the integrated form via the Fourier window resolution.
-/

public section

noncomputable section

namespace NLW

open MeasureTheory Filter FourierTransform WithLp
open scoped ENNReal InnerProductSpace FourierTransform ComplexOrder

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The physical-space matrix whose entries are an inverse Fourier integral
plus a constant. -/
def windowMatrixSymbol (q : Fin 2 → Fin 2 → Space → ℂ) (p : Mat₂) (x : Space) :
    Mat₂ := fun i j ↦ 𝓕⁻ (q i j) x + p i j

/-- The frozen matrix operator assembled from scalar spatial multipliers
and constant matrix entries. -/
def windowMatrixMultiplier (q : Fin 2 → Fin 2 → Space → ℂ)
    (hq : ∀ i j, Integrable (q i j)) (p : Mat₂) :
    PairL² →L[ℂ] PairL² :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ L²)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ∑ j,
      ((windowMultiplier (q i j) (hq i j) + p i j • ContinuousLinearMap.id ℂ L²).comp
        (PiLp.proj 2 (fun _ : Fin 2 ↦ L²) j)))

/-- Each output coordinate is the sum of the scalar frozen multipliers acting on
the input coordinates, including the constant coefficient contribution. -/
theorem windowMatrixMultiplier_apply (q : Fin 2 → Fin 2 → Space → ℂ)
    (hq : ∀ i j, Integrable (q i j)) (p : Mat₂) (u : PairL²) (i : Fin 2) :
    windowMatrixMultiplier q hq p u i =
      ∑ j, (windowMultiplier (q i j) (hq i j) (u j) + p i j • u j) := by
  simp [windowMatrixMultiplier]

private def pairAt (u : PairL²) (x : Space) : EuclideanSpace ℂ (Fin 2) :=
  toLp 2 fun i ↦ u i x

private theorem pairAt_windowMatrixMultiplier (q : Fin 2 → Fin 2 → Space → ℂ)
    (hq : ∀ i j, Integrable (q i j)) (p : Mat₂) (u : PairL²) :
    (fun x ↦ pairAt (windowMatrixMultiplier q hq p u) x) =ᵐ[volume]
      fun x ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (windowMatrixSymbol q p x) (pairAt u x) := by
  have h (i : Fin 2) : ∀ᵐ x : Space, (windowMatrixMultiplier q hq p u) i x =
      ∑ j, windowMatrixSymbol q p x i j * u j x := by
    rw [windowMatrixMultiplier_apply]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hterm (j : Fin 2) : ∀ᵐ x : Space,
        (windowMultiplier (q i j) (hq i j) (u j) + p i j • u j) x =
          windowMatrixSymbol q p x i j * u j x := by
      filter_upwards [Lp.coeFn_add (windowMultiplier (q i j) (hq i j) (u j)) (p i j • u j),
        coeFn_windowMultiplier (q i j) (hq i j) (u j), Lp.coeFn_smul (p i j) (u j)]
        with x hadd hmul hsmul
      rw [hadd, Pi.add_apply, hmul, hsmul, Pi.smul_apply, smul_eq_mul,
        windowMatrixSymbol, add_mul]
    filter_upwards [ae_all_iff.2 hterm] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hx j
  filter_upwards [ae_all_iff.2 h] with x hx
  rw [pairAt, Matrix.toEuclideanCLM_toLp]
  congr 1
  funext i
  exact hx i

private theorem integrable_inner_pairAt (u v : PairL²) :
    Integrable (fun x ↦ ⟪pairAt u x, pairAt v x⟫_ℂ) volume := by
  simp only [PiLp.inner_apply, pairAt]
  exact integrable_finsetSum _ fun i _ ↦ L2.integrable_inner (𝕜 := ℂ) (u i) (v i)

private theorem inner_eq_integral_pairAt (u v : PairL²) :
    ⟪u, v⟫_ℂ = ∫ x, ⟪pairAt u x, pairAt v x⟫_ℂ := by
  simp only [PiLp.inner_apply, pairAt, L2.inner_def]
  exact (integral_finsetSum _ fun i _ ↦ L2.integrable_inner (𝕜 := ℂ) (u i) (v i)).symm

private theorem integral_sq_norm_pairAt (u : PairL²) :
    (∫ x, ‖pairAt u x‖ ^ 2) = ‖u‖ ^ 2 := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (∫ x, Complex.re ⟪pairAt u x, pairAt u x⟫_ℂ) = Complex.re ⟪u, u⟫_ℂ
  rw [inner_eq_integral_pairAt, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_inner_pairAt u u)]
  rfl

private theorem integrable_sq_norm_pairAt (u : PairL²) :
    Integrable (fun x ↦ ‖pairAt u x‖ ^ 2) volume := by
  simp only [EuclideanSpace.norm_sq_eq, pairAt]
  exact integrable_finsetSum _ fun i _ ↦
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u i))).1 (Lp.memLp (u i))

/-- The physical-space integral of the pointwise matrix pairing equals the Hilbert
space pairing of the frozen matrix operator. -/
theorem inner_windowMatrixMultiplier (q : Fin 2 → Fin 2 → Space → ℂ)
    (hq : ∀ i j, Integrable (q i j)) (p : Mat₂) (u v : PairL²) :
    ⟪windowMatrixMultiplier q hq p u, v⟫_ℂ =
      ∫ x, ⟪Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (windowMatrixSymbol q p x)
        (toLp 2 fun i ↦ u i x), (toLp 2 fun i ↦ v i x : EuclideanSpace ℂ (Fin 2))⟫_ℂ := by
  rw [inner_eq_integral_pairAt]
  apply integral_congr_ae
  filter_upwards [pairAt_windowMatrixMultiplier q hq p u] with x hx
  rw [hx]
  rfl

/-- The frozen operator is bounded by the essential bound on the Euclidean
operator norm of its physical-space matrix. -/
theorem norm_windowMatrixMultiplier_le (q : Fin 2 → Fin 2 → Space → ℂ)
    (hq : ∀ i j, Integrable (q i j)) (p : Mat₂) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂(volume : Measure Space),
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (windowMatrixSymbol q p x)‖ ≤ M) :
    ‖windowMatrixMultiplier q hq p‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).1
  rw [mul_pow, ← integral_sq_norm_pairAt (windowMatrixMultiplier q hq p u),
    ← integral_sq_norm_pairAt u, ← integral_const_mul]
  apply integral_mono_ae (integrable_sq_norm_pairAt _) ((integrable_sq_norm_pairAt u).const_mul _)
  filter_upwards [pairAt_windowMatrixMultiplier q hq p u, hbound] with x hx hb
  rw [← mul_pow, hx]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).2
    ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (windowMatrixSymbol q p x)).le_of_opNorm_le hb _)

/-- A positive semidefinite physical-space matrix gives a real nonnegative
frozen diagonal pairing. -/
theorem windowMatrixMultiplier_diagonal_nonneg (q : Fin 2 → Fin 2 → Space → ℂ)
    (hq : ∀ i j, Integrable (q i j)) (p : Mat₂)
    (hpos : ∀ᵐ x ∂(volume : Measure Space), (windowMatrixSymbol q p x).PosSemidef)
    (u : PairL²) :
    0 ≤ ⟪windowMatrixMultiplier q hq p u, u⟫_ℂ := by
  rw [inner_eq_integral_pairAt]
  have hi := integrable_inner_pairAt (windowMatrixMultiplier q hq p u) u
  have hp : ∀ᵐ x ∂(volume : Measure Space),
      0 ≤ ⟪pairAt (windowMatrixMultiplier q hq p u) x, pairAt u x⟫_ℂ := by
    filter_upwards [pairAt_windowMatrixMultiplier q hq p u, hpos] with x hx hpx
    rw [hx, ← inner_conj_symm]
    have h := hpx.dotProduct_mulVec_nonneg (fun i ↦ u i x)
    have heq : ⟪pairAt u x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (windowMatrixSymbol q p x) (pairAt u x)⟫_ℂ =
        star (fun i ↦ u i x) ⬝ᵥ (windowMatrixSymbol q p x).mulVec (fun i ↦ u i x) := by
      simp only [pairAt, Matrix.toEuclideanCLM_toLp, PiLp.inner_apply,
        RCLike.inner_apply', dotProduct, Pi.star_apply]
      rfl
    rw [heq, Complex.nonneg_iff] at ⊢
    have hh := Complex.nonneg_iff.mp h
    exact ⟨hh.1, by rw [Complex.conj_im, ← hh.2, neg_zero]⟩
  rw [Complex.nonneg_iff]
  constructor
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
    exact integral_nonneg_of_ae (hp.mono fun _ hx ↦ (Complex.nonneg_iff.1 hx).1)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi]
    exact ((integral_congr_ae (hp.mono fun _ hx ↦ (Complex.nonneg_iff.1 hx).2.symm)).trans
      (integral_zero Space ℝ)).symm

/-- Apply the same scalar Fourier window to both components. -/
def windowMatrixLocalization (H δ : ℝ) (z : Space) : PairL² →L[ℂ] PairL² :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ L²)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      (fourierWindow H δ z).comp (PiLp.proj 2 (fun _ : Fin 2 ↦ L²) i))

/-- The pair localization acts by the scalar window in each coordinate. -/
theorem windowMatrixLocalization_apply (H δ : ℝ) (z : Space) (u : PairL²) (i : Fin 2) :
    windowMatrixLocalization H δ z u i = fourierWindow H δ z (u i) := by
  unfold windowMatrixLocalization
  rfl

private theorem measurable_windowMatrixLocalization (H δ : ℝ) (u : PairL²) :
    AEStronglyMeasurable (fun z ↦ windowMatrixLocalization H δ z u) (windowCenterMeasure δ) := by
  have hc : Continuous (fun z ↦ toLp 2 fun i ↦ fourierWindow H δ z (u i)) :=
    Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ L²))
      (continuous_pi fun i ↦ continuous_fourierWindow H δ (u i))
  exact hc.aestronglyMeasurable.congr (Eventually.of_forall fun z ↦
    PiLp.ext fun i ↦ (windowMatrixLocalization_apply H δ z u i).symm)

/-- The scalar Plancherel window resolution gives the exact resolution on pairs. -/
theorem integral_norm_windowMatrixLocalization_sq (H : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (u : PairL²) :
    (∫ z, ‖windowMatrixLocalization H δ z u‖ ^ 2 ∂windowCenterMeasure δ) = ‖u‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, windowMatrixLocalization_apply]
  rw [integral_finsetSum]
  · simp only [integral_norm_fourierWindow_sq H hδ]
  · intro i _
    by_cases hui : u i = 0
    · simp [hui]
    · by_contra hn
      exact (pow_ne_zero _ (norm_ne_zero_iff.mpr hui))
        ((integral_norm_fourierWindow_sq H hδ (u i)).symm.trans (integral_undef hn))

private def boundedCoefficientAction (a : BoundedContinuousFunction Space ℂ) (u : L²) : L² :=
  mulCoefficientL2 a a.continuous.measurable a.norm_coe_le_norm u

private theorem continuous_boundedCoefficientAction (u : L²) :
    Continuous (fun a ↦ boundedCoefficientAction a u) := by
  apply (lipschitzWith_iff_dist_le_mul.mpr ?_ : LipschitzWith ‖u‖₊ _).continuous
  intro a b
  rw [dist_eq_norm, dist_eq_norm, coe_nnNorm, mul_comm ‖u‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := u)
  filter_upwards [Lp.coeFn_sub (boundedCoefficientAction a u) (boundedCoefficientAction b u),
    coeFn_mulCoefficientL2 a a.continuous.measurable a.norm_coe_le_norm u,
    coeFn_mulCoefficientL2 b b.continuous.measurable b.norm_coe_le_norm u] with x hd ha hb
  simp only [boundedCoefficientAction] at hd ⊢
  rw [hd, Pi.sub_apply, ha, hb, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right ((a - b).norm_coe_le_norm x) (norm_nonneg _)

/-- Almost-everywhere strong measurability of an amplitude in (L¹) implies
the corresponding measurability of every frozen scalar multiplier orbit. -/
theorem aestronglyMeasurable_windowMultiplier_of_toL1
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : Z → Space → ℂ) (hq : ∀ z, Integrable (q z))
    (hqa : AEStronglyMeasurable (fun z ↦ (hq z).toL1 (q z)) μ) (u : L²) :
    AEStronglyMeasurable (fun z ↦ windowMultiplier (q z) (hq z) u) μ := by
  have hc : Continuous (fun a : Lp ℂ 1 (volume : Measure Space) ↦
      boundedCoefficientAction (Real.Lp.fourierTransformInvCLM Space ℂ a) u) :=
    (continuous_boundedCoefficientAction u).comp
      (Real.Lp.fourierTransformInvCLM Space ℂ).continuous
  refine (hc.comp_aestronglyMeasurable hqa).congr (Eventually.of_forall fun z ↦ ?_)
  let a := Real.Lp.fourierTransformInvCLM Space ℂ ((hq z).toL1 (q z))
  change boundedCoefficientAction a u = _
  apply Lp.ext
  filter_upwards [coeFn_mulCoefficientL2 a a.continuous.measurable a.norm_coe_le_norm u,
    coeFn_windowMultiplier (q z) (hq z) u] with x ha hb
  change boundedCoefficientAction a u x = _ at ha
  rw [ha, hb]
  congr 1
  change Real.Lp.fourierTransformInvCLM Space ℂ ((hq z).toL1 (q z)) x = 𝓕⁻ (q z) x
  rw [Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply]
  exact Real.fourierInv_congr_ae (hq z).coeFn_toL1 x

section Integrated

variable {H δ M : ℝ}
  (q : Space → Fin 2 → Fin 2 → Space → ℂ) (p : Space → Mat₂)
  (hq : ∀ z i j, Integrable (q z i j))

private theorem measurable_windowMatrixMultiplier
    (hqp : ∀ i j, AEStronglyMeasurable
      (fun z ↦ (hq z i j).toL1 (q z i j)) (windowCenterMeasure δ))
    (hp : ∀ i j, AEStronglyMeasurable (fun z ↦ p z i j) (windowCenterMeasure δ))
    (u : PairL²) :
    AEStronglyMeasurable (fun z ↦ windowMatrixMultiplier (q z) (hq z) (p z) u)
      (windowCenterMeasure δ) := by
  have h (i : Fin 2) : AEStronglyMeasurable
      (fun z ↦ windowMatrixMultiplier (q z) (hq z) (p z) u i) (windowCenterMeasure δ) := by
    simp only [windowMatrixMultiplier_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (aestronglyMeasurable_windowMultiplier_of_toL1 (fun z ↦ q z i j)
        (fun z ↦ hq z i j) (hqp i j) (u j)).add ((hp i j).smul aestronglyMeasurable_const)
  have hc : Continuous (fun a : L² × L² ↦ toLp 2 ((piFinTwoEquiv (fun _ ↦ L²)).symm a)) :=
    Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ L²))
      (continuous_pi <| Fin.forall_fin_two.2
      ⟨continuous_fst, continuous_snd⟩)
  exact (hc.comp_aestronglyMeasurable ((h 0).prodMk (h 1))).congr
    (Eventually.of_forall fun z ↦ congrArg (toLp 2)
      ((piFinTwoEquiv (fun _ ↦ L²)).symm_apply_apply _))

variable (hqp : ∀ i j, AEStronglyMeasurable
      (fun z ↦ (hq z i j).toL1 (q z i j)) (windowCenterMeasure δ))
  (hp : ∀ i j, AEStronglyMeasurable (fun z ↦ p z i j) (windowCenterMeasure δ))
  (hδ : 0 < δ) (hM : 0 ≤ M)
  (hbound : ∀ᵐ z ∂windowCenterMeasure δ, ∀ᵐ x ∂(volume : Measure Space),
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (windowMatrixSymbol (q z) (p z) x)‖ ≤ M)

include hM hbound in
private theorem ae_norm_windowMatrixMultiplier_le :
    ∀ᵐ z ∂windowCenterMeasure δ, ‖windowMatrixMultiplier (q z) (hq z) (p z)‖ ≤ M :=
  hbound.mono fun z hz ↦ norm_windowMatrixMultiplier_le (q z) (hq z) (p z) hM hz

/-- The continuous sesquilinear form of the frequency-window-localized frozen
matrix family. -/
def windowMatrixForm : PairL² →L⋆[ℂ] PairL² →L[ℂ] ℂ :=
  windowForm (measurable_windowMatrixLocalization H δ)
    (measurable_windowMatrixMultiplier q p hq hqp hp)
    (integral_norm_windowMatrixLocalization_sq H hδ)
    hM (ae_norm_windowMatrixMultiplier_le q p hq hM hbound)

/-- The form is the integral of the entrywise scalar multiplier pairings on the
frequency-localized input and test fields. -/
theorem windowMatrixForm_apply (u v : PairL²) :
    windowMatrixForm (H := H) q p hq hqp hp hδ hM hbound u v =
      ∫ z, ∑ i, ⟪∑ j, (windowMultiplier (q z i j) (hq z i j)
          (fourierWindow H δ z (u j)) + p z i j • fourierWindow H δ z (u j)),
        fourierWindow H δ z (v i)⟫_ℂ ∂windowCenterMeasure δ := by
  rw [windowMatrixForm, windowForm_apply]
  simp only [PiLp.inner_apply, windowMatrixMultiplier_apply, windowMatrixLocalization_apply]

/-- The joint form is the iterated integral of the physical-space matrix
pairings of the frequency-localized pairs. -/
theorem windowMatrixForm_eq_integral (u v : PairL²) :
    windowMatrixForm (H := H) q p hq hqp hp hδ hM hbound u v =
      ∫ z, (∫ x, ⟪Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (windowMatrixSymbol (q z) (p z) x) (toLp 2 fun i ↦ fourierWindow H δ z (u i) x),
        (toLp 2 fun i ↦ fourierWindow H δ z (v i) x : EuclideanSpace ℂ (Fin 2))⟫_ℂ)
      ∂windowCenterMeasure δ := by
  rw [windowMatrixForm, windowForm_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    simpa only [windowMatrixLocalization_apply] using
      inner_windowMatrixMultiplier (q z) (hq z) (p z)
        (windowMatrixLocalization H δ z u) (windowMatrixLocalization H δ z v)

/-- The joint form retains the uniform matrix operator norm bound without a
dimension factor. -/
theorem norm_windowMatrixForm_le : ‖windowMatrixForm (H := H) q p hq hqp hp hδ hM hbound‖ ≤ M :=
  norm_windowForm_le (measurable_windowMatrixLocalization H δ)
    (measurable_windowMatrixMultiplier q p hq hqp hp)
    (integral_norm_windowMatrixLocalization_sq H hδ)
    hM (ae_norm_windowMatrixMultiplier_le q p hq hM hbound)

/-- Pointwise positive semidefiniteness of the frozen matrices makes the
joint localized form real and nonnegative on the diagonal. -/
theorem windowMatrixForm_diagonal_nonneg
    (hpos : ∀ᵐ z ∂windowCenterMeasure δ, ∀ᵐ x ∂(volume : Measure Space),
      (windowMatrixSymbol (q z) (p z) x).PosSemidef) (u : PairL²) :
    0 ≤ windowMatrixForm (H := H) q p hq hqp hp hδ hM hbound u u := by
  rw [windowMatrixForm, windowForm_apply]
  have hi := integrable_window_pairing (measurable_windowMatrixLocalization H δ)
    (measurable_windowMatrixMultiplier q p hq hqp hp)
    (integral_norm_windowMatrixLocalization_sq H hδ)
    (ae_norm_windowMatrixMultiplier_le q p hq hM hbound) u u
  have hz := hpos.mono fun z hzx ↦
    windowMatrixMultiplier_diagonal_nonneg (q z) (hq z) (p z) hzx (windowMatrixLocalization H δ z u)
  rw [Complex.nonneg_iff]
  constructor
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
    exact integral_nonneg_of_ae (hz.mono fun _ hx ↦ (Complex.nonneg_iff.mp hx).1)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi]
    exact ((integral_congr_ae (hz.mono fun _ hx ↦ (Complex.nonneg_iff.mp hx).2.symm)).trans
      (integral_zero Space ℝ)).symm

end Integrated

end NLW

end
