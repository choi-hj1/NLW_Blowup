module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Mollification of the weak divergence identity

For the kernel orientation `ρ (x - y)`, differentiating in the output
variable gives the opposite sign from differentiating the translated test
in the integration variable. This converts the weak identity into a
pointwise equality between the coordinate divergence and the mollified source.
-/

public section

namespace NLW

open MeasureTheory Set Filter
open scoped ContDiff

section Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} {ρ : E → ℝ} {w : E → F}

/-- Convolution of the weighted measure `w μ` with a scalar kernel.
The scalar weight constantly equal to one gives the convolution of `μ`. -/
@[expose] noncomputable def mollifiedWeighted (μ : Measure E) (ρ : E → ℝ) (w : E → F)
    (x : E) : F :=
  ∫ y, ρ (x - y) • w y ∂μ

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
/-- At each output point, a continuous compactly supported kernel gives an
integrable convolution integrand for every integrable weight. -/
theorem integrable_mollifiedWeighted (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hw : Integrable w μ) (x : E) : Integrable (fun y => ρ (x - y) • w y) μ := by
  obtain ⟨C, hC⟩ := hρ.bounded_above_of_compact_support hρc
  exact hw.bdd_smul C (hρ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all μ fun y => hC (x - y))

private theorem aestronglyMeasurable_mollifiedWeighted_fderiv
    (hρ : ContDiff ℝ 1 ρ) (hw : Integrable w μ) (x : E) :
    AEStronglyMeasurable (fun y => (fderiv ℝ ρ (x - y)).smulRight (w y)) μ :=
  (StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂
    ((hρ.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable hw.aestronglyMeasurable

/-- The operator-valued integrand obtained by differentiating the kernel is integrable. -/
theorem integrable_mollifiedWeighted_fderiv (hρ : ContDiff ℝ 1 ρ)
    (hρc : HasCompactSupport ρ) (hw : Integrable w μ) (x : E) :
    Integrable (fun y => (fderiv ℝ ρ (x - y)).smulRight (w y)) μ := by
  obtain ⟨C, hC⟩ := (hρ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hρc.fderiv ℝ)
  apply (hw.norm.const_mul C).mono' (aestronglyMeasurable_mollifiedWeighted_fderiv hρ hw x)
  exact ae_of_all μ fun y => by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hC (x - y)) (norm_nonneg _)

/-- The Fréchet derivative of a weighted convolution is the integral of the
kernel derivative applied to the weight. The compact support of the first
derivative provides the uniform bound for differentiation under the integral. -/
theorem hasFDerivAt_mollifiedWeighted (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ)
    (hw : Integrable w μ) (x : E) :
    HasFDerivAt (mollifiedWeighted μ ρ w)
      (∫ y, (fderiv ℝ ρ (x - y)).smulRight (w y) ∂μ) x := by
  obtain ⟨C, hC⟩ := (hρ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hρc.fderiv ℝ)
  unfold mollifiedWeighted
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => ρ (z - y) • w y)
    (F' := fun z y => (fderiv ℝ ρ (z - y)).smulRight (w y))
    (s := univ) (bound := fun y => C * ‖w y‖) univ_mem
  · exact Eventually.of_forall fun z => (integrable_mollifiedWeighted hρ.continuous hρc hw z).1
  · exact integrable_mollifiedWeighted hρ.continuous hρc hw x
  · exact aestronglyMeasurable_mollifiedWeighted_fderiv hρ hw x
  · exact ae_of_all μ fun y z _ => by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hC (z - y)) (norm_nonneg _)
  · exact hw.norm.const_mul C
  · refine ae_of_all μ fun y z _ => ?_
    have h := ((hρ.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z
      (hasFDerivAt_sub_const (𝕜 := ℝ) (x := z) y))
    simpa only [ContinuousLinearMap.comp_id, Function.comp_apply] using h.smul_const (w y)

/-- Convolution with a smooth compactly supported kernel is smooth for any integrable
weight. In particular this applies to the constant unit weight of a finite measure. -/
theorem contDiff_mollifiedWeighted (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hw : Integrable w μ) : ContDiff ℝ ∞ (mollifiedWeighted μ ρ w) := by
  have hbound (i : ℕ) : ∃ C, ∀ z, ‖iteratedFDeriv ℝ i ρ z‖ ≤ C :=
    (hρ.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support (hρc.iteratedFDeriv i)
  choose C hC using hbound
  let p (z y : E) : FormalMultilinearSeries ℝ E F :=
    fun i => (iteratedFDeriv ℝ i ρ (z - y)).smulRight (w y)
  apply contDiffOn_univ.mp
  apply HasFTaylorSeriesUpToOn.contDiffOn (n := ⊤)
  unfold mollifiedWeighted
  apply hasFTaylorSeriesUpToOn_integral_of_le_bound (p := p)
    (bound := fun i y => C i * ‖w y‖) isOpen_univ
  · intro z _ i _
    exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin i => E) F).aestronglyMeasurable_comp₂
      ((hρ.continuous_iteratedFDeriv (by simp)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable hw.aestronglyMeasurable
  · refine ae_of_all μ fun y z _ i _ => ?_
    change ‖(iteratedFDeriv ℝ i ρ (z - y)).smulRight (w y)‖ ≤ C i * ‖w y‖
    rw [ContinuousMultilinearMap.norm_smulRight]
    exact mul_le_mul_of_nonneg_right (hC i (z - y)) (norm_nonneg _)
  · exact fun i _ => hw.norm.const_mul (C i)
  · refine ae_of_all μ fun y => ?_
    have hs : ContDiff ℝ ∞ (fun z : E => ρ (z - y)) :=
      hρ.comp (contDiff_id.sub contDiff_const)
    have hp : (fun z => p z y) = ftaylorSeries ℝ (fun z : E => ρ (z - y) • w y) := by
      funext z i
      have hi : ContDiffAt ℝ i (fun z : E => ρ (z - y)) z :=
        (hs.of_le (by simp)).contDiffAt
      change (iteratedFDeriv ℝ i ρ (z - y)).smulRight (w y) =
        iteratedFDeriv ℝ i (fun z : E => ρ (z - y) • w y) z
      rw [iteratedFDeriv_smul_const_apply hi, iteratedFDeriv_comp_sub]
      ext v
      rfl
    rw [hp, hasFTaylorSeriesUpToOn_univ_iff]
    exact (hs.smul_const (w y)).ftaylorSeries

end Convolution

section Divergence

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {ρ : (Fin n → ℝ) → ℝ}
  {Z : (Fin n → ℝ) → (Fin n → ℝ)} {q : (Fin n → ℝ) → ℝ}

/-- The divergence in standard coordinates is the sum of the diagonal entries
of the Fréchet derivative. -/
@[expose] noncomputable def coordinateDivergence (V : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, fderiv ℝ V x (Pi.single i 1) i

/-- Testing the weak divergence equation with the reflected and translated
kernel gives the pointwise divergence equation for the convolved current. -/
theorem coordinateDivergence_mollifiedWeighted (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hZ : Integrable Z μ) (hq : Integrable q μ)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ y, fderiv ℝ f y (Z y) + q y * f y ∂μ) = 0)
    (x : Fin n → ℝ) :
    coordinateDivergence (mollifiedWeighted μ ρ Z) x = mollifiedWeighted μ ρ q x := by
  classical
  have hρ₁ : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  let f : (Fin n → ℝ) → ℝ := fun y => ρ (x - y)
  have hf : ContDiff ℝ ∞ f := hρ.comp (contDiff_const.sub contDiff_id)
  have hfc : HasCompactSupport f := hρc.comp_homeomorph (Homeomorph.subLeft x)
  have hneg (y : Fin n → ℝ) :
      fderiv ℝ f y (Z y) = -fderiv ℝ ρ (x - y) (Z y) := by
    have h : HasFDerivAt f
        ((fderiv ℝ ρ (x - y)).comp (-ContinuousLinearMap.id ℝ (Fin n → ℝ))) y :=
      ((hρ₁.differentiable one_ne_zero (x - y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x)
    rw [h.fderiv]
    change fderiv ℝ ρ (x - y) (-Z y) = _
    exact map_neg _ _
  have hDi := integrable_mollifiedWeighted_fderiv hρ₁ hρc hZ x
  have hcoord (i : Fin n) :
      Integrable (fun y => ((fderiv ℝ ρ (x - y)).smulRight (Z y)) (Pi.single i 1) i) μ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp
      ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single i 1)).integrable_comp hDi)
  have hsum (y : Fin n → ℝ) :
      (∑ i, ((fderiv ℝ ρ (x - y)).smulRight (Z y)) (Pi.single i 1) i) =
        fderiv ℝ ρ (x - y) (Z y) := by
    have hdecomp : (∑ i, Z y i • Pi.single i (1 : ℝ)) = Z y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
    simp only [ContinuousLinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [← hdecomp, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  have hD : coordinateDivergence (mollifiedWeighted μ ρ Z) x =
      ∫ y, fderiv ℝ ρ (x - y) (Z y) ∂μ := by
    rw [coordinateDivergence, (hasFDerivAt_mollifiedWeighted hρ₁ hρc hZ x).fderiv]
    calc
      _ = ∑ i, ∫ y, ((fderiv ℝ ρ (x - y)).smulRight (Z y)) (Pi.single i 1) i ∂μ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ContinuousLinearMap.integral_apply hDi]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm
          ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single i 1)).integrable_comp hDi)).symm
      _ = _ := by
        rw [← integral_finsetSum _ (fun i _ => hcoord i)]
        apply integral_congr_ae
        exact ae_of_all μ hsum
  have hlin : Integrable (fun y => fderiv ℝ ρ (x - y) (Z y)) μ :=
    (integrable_finsetSum Finset.univ (fun i _ => hcoord i)).congr (ae_of_all μ hsum)
  have hsource : Integrable (fun y => q y * f y) μ := by
    simpa only [f, smul_eq_mul, mul_comm] using
      integrable_mollifiedWeighted hρ.continuous hρc hq x
  have htest := hweak f hf hfc
  simp_rw [hneg] at htest
  have hnegative : Integrable (fun y => -fderiv ℝ ρ (x - y) (Z y)) μ := hlin.neg
  rw [integral_add hnegative hsource, integral_neg] at htest
  rw [hD, mollifiedWeighted]
  symm
  apply eq_of_sub_eq_zero
  simpa only [f, smul_eq_mul, mul_comm, sub_eq_add_neg, add_comm] using htest

/-- For a finite measure and bounded measurable velocity and source, the convolutions
with a smooth compactly supported kernel satisfy the divergence identity at every point. -/
theorem coordinateDivergence_mollifiedWeighted_of_isFiniteMeasure [IsFiniteMeasure μ]
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hZ : Measurable Z) (hq : Measurable q) {MZ Mq : ℝ}
    (hZb : ∀ᵐ y ∂μ, ‖Z y‖ ≤ MZ) (hqb : ∀ᵐ y ∂μ, ‖q y‖ ≤ Mq)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ y, fderiv ℝ f y (Z y) + q y * f y ∂μ) = 0)
    (x : Fin n → ℝ) :
    coordinateDivergence (mollifiedWeighted μ ρ Z) x = mollifiedWeighted μ ρ q x :=
  coordinateDivergence_mollifiedWeighted hρ hρc
    ((integrable_const MZ).mono' hZ.aestronglyMeasurable hZb)
    ((integrable_const Mq).mono' hq.aestronglyMeasurable hqb) hweak x

end Divergence

end NLW
