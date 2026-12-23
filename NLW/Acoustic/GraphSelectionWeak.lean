module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.TimeSobolev
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import NLW.Scalar.BackwardSmoothWeight
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! # Weak time differentiation of the regular Fourier selection

The scalar frequency distribution can be tested against a product of a time
test and a spatial frequency test. Multiplying the latter by the order-three
Sobolev weight gives the pairings needed for the Hilbert-valued identity.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)

private theorem integral_norm_fourier_inner_le (A B : FourierL2) :
    (∫ ξ, ‖inner ℂ (A ξ) (B ξ)‖) ≤ ‖A‖ * ‖B‖ := by
  let a := (Lp.memLp A).norm
  let b := (Lp.memLp B).norm
  let A₀ := a.toLp (fun ξ ↦ ‖A ξ‖)
  let B₀ := b.toLp (fun ξ ↦ ‖B ξ‖)
  have hA : ‖A₀‖ = ‖A‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable A), Lp.norm_def]
  have hB : ‖B₀‖ = ‖B‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable B), Lp.norm_def]
  have heq : (∫ ξ, ‖inner ℂ (A ξ) (B ξ)‖) = inner ℝ A₀ B₀ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [a.coeFn_toLp, b.coeFn_toLp] with ξ hξA hξB
    rw [Real.inner_apply, hξA, hξB, RCLike.inner_apply', norm_mul, RCLike.norm_conj]
  rw [heq, ← hA, ← hB]
  exact (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) A₀ B₀)

private theorem integral_fourier_test
    {t : ℝ} {q : ℝ → Space → ℂ} {P : ℝ → FourierL2}
    (hq : Measurable (uncurry q)) (hP : LocallyIntegrableOn P (Ioi t))
    (hrep : ∀ᵐ a ∂μ[t], P a =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • q a ξ)
    {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ioi t)
    {ψ : Space → ℂ} {A : FourierL2} (hA : A =ᵐ[volume] ψ) :
    Integrable (fun z : ℝ × Space ↦ g z.1 •
      inner ℂ (fourierSobolevWeight z.2 • ψ z.2) (q z.1 z.2)) (sourceTailMeasure t) ∧
    (∫ z : ℝ × Space, g z.1 •
      inner ℂ (fourierSobolevWeight z.2 • ψ z.2) (q z.1 z.2) ∂sourceTailMeasure t) =
      inner ℂ A (∫ a, g a • P a) := by
  let U : ℝ → FourierL2 := fun a ↦ g a • P a
  let f : ℝ × Space → ℂ := fun z ↦ g z.1 •
    inner ℂ (fourierSobolevWeight z.2 • ψ z.2) (q z.1 z.2)
  have hzero {a : ℝ} (ha : a ∉ Ioi t) : g a = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ ha (hgs h)
  have hU : Integrable U := by
    have hi := (hP.integrableOn_compact_subset hgs hgc).continuousOn_smul hg.continuousOn hgc
    exact hi.integrable_of_forall_notMem_eq_zero fun a ha ↦
      by rw [image_eq_zero_of_notMem_tsupport ha, zero_smul]
  have hw : Continuous fourierSobolevWeight := by
    exact (contDiff_japaneseBracket (E := Space)).continuous.pow 3
  have hf : AEStronglyMeasurable f (μ[t].prod volume) := by
    have hψ := (Lp.aestronglyMeasurable A).congr hA
    have hψ' : AEStronglyMeasurable (fun z : ℝ × Space ↦ ψ z.2) (μ[t].prod volume) :=
      hψ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (hg.comp continuous_fst).aestronglyMeasurable.smul
      (((hw.comp continuous_snd).aestronglyMeasurable.smul hψ').inner hq.aestronglyMeasurable)
  have hs : ∀ᵐ a ∂μ[t], (fun ξ ↦ f (a, ξ)) =ᵐ[volume] fun ξ ↦ inner ℂ (A ξ) (U a ξ) := by
    filter_upwards [hrep] with a ha
    filter_upwards [hA, ha, Lp.coeFn_smul (g a) (P a)] with ξ hξA hξP hξU
    dsimp only [f, U]
    rw [hξU, Pi.smul_apply, hξA, hξP]
    have hb := isBoundedBilinearMap_inner (𝕜 := ℂ) (E := ℂ)
    have hleft (r : ℝ) (x y : ℂ) : inner ℂ (r • x) y = r • inner ℂ x y :=
      hb.smul_left r x y
    have hright (r : ℝ) (x y : ℂ) : inner ℂ x (r • y) = r • inner ℂ x y :=
      hb.smul_right r x y
    rw [hleft, hright, hright]
  have hi : Integrable f (μ[t].prod volume) := by
    refine (integrable_prod_iff hf).2 ⟨hs.mono fun a ha ↦
      (L2.integrable_inner (𝕜 := ℂ) A (U a)).congr ha.symm, ?_⟩
    apply ((hU.restrict (s := Ioi t)).norm.const_mul ‖A‖).mono' hf.norm.integral_prod_right'
    filter_upwards [hs] with a ha
    rw [Real.norm_of_nonneg (integral_nonneg fun ξ ↦ norm_nonneg (f (a, ξ)))]
    calc
      (∫ ξ, ‖f (a, ξ)‖) = ∫ ξ, ‖inner ℂ (A ξ) (U a ξ)‖ :=
        integral_congr_ae (ha.mono fun _ h ↦ congrArg norm h)
      _ ≤ ‖A‖ * ‖U a‖ := integral_norm_fourier_inner_le A (U a)
  refine ⟨hi, ?_⟩
  change (∫ z, f z ∂μ[t].prod volume) = inner ℂ A (∫ a, U a)
  have hcomm := (innerSL ℂ A).integral_comp_comm hU
  simp only [innerSL_apply_apply] at hcomm
  rw [integral_prod _ hi, ← hcomm]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi t)
    (f := fun a ↦ inner ℂ A (U a)) (fun a ha ↦
      by rw [show U a = 0 by simp only [U, hzero ha, zero_smul], inner_zero_right])]
  exact integral_congr_ae (hs.mono fun a ha ↦ (integral_congr_ae ha).trans (L2.inner_def A (U a)).symm)

/-- A scalar weak time derivative in frequency variables gives the
GraphRegularSelection Bochner identity for locally integrable order-three
Fourier slices. The scalar input is tested against products of real time
tests and complex frequency tests, with conjugation on the frequency test. -/
theorem graph_selection_weak_derivative_of_frequency_tests
    {t : ℝ} {q q' : ℝ → Space → ℂ} {P P' : ℝ → FourierL2}
    (hq : Measurable (uncurry q)) (hq' : Measurable (uncurry q'))
    (hP : LocallyIntegrableOn P (Ioi t)) (hP' : LocallyIntegrableOn P' (Ioi t))
    (hrep : ∀ᵐ a ∂μ[t], P a =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • q a ξ)
    (hrep' : ∀ᵐ a ∂μ[t], P' a =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • q' a ξ)
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      ∀ (ψ : Space → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ z : ℝ × Space, deriv φ z.1 • inner ℂ (ψ z.2) (q z.1 z.2) ∂sourceTailMeasure t) =
          -(∫ z : ℝ × Space, φ z.1 • inner ℂ (ψ z.2) (q' z.1 z.2) ∂sourceTailMeasure t)) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • P a) = -(∫ a, φ a • P' a) := by
  intro φ hφ hφc hφs
  have hdense : Dense {A : FourierL2 | ∃ ψ : Space → ℂ,
      A =ᵐ[volume] ψ ∧ HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ} :=
    Lp.dense_hasCompactSupport_contDiff (by simp)
  apply hdense.eq_of_inner_right ℂ
  rintro A ⟨ψ, hA, hψc, hψ⟩
  have hw : ContDiff ℝ ∞ fourierSobolevWeight :=
    (contDiff_japaneseBracket (E := Space)).pow 3
  have hwψ : ContDiff ℝ ∞ (fun ξ ↦ fourierSobolevWeight ξ • ψ ξ) := hw.smul hψ
  have hwψc : HasCompactSupport (fun ξ ↦ fourierSobolevWeight ξ • ψ ξ) :=
    hψc.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono (support_smul_subset_right fourierSobolevWeight ψ))
  have hl := (integral_fourier_test hq hP hrep (contDiff_infty_iff_deriv.mp hφ).2.continuous
    hφc.deriv (tsupport_deriv_subset.trans hφs) hA).2
  have hr := (integral_fourier_test hq' hP' hrep' hφ.continuous hφc hφs hA).2
  rw [inner_neg_right, ← hl, ← hr]
  exact hweak φ hφ hφc hφs _ hwψ hwψc

end NLW
