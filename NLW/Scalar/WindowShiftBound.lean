module

public import NLW.Scalar.WeylBound
public import NLW.Scalar.WeylCompose

/-! # Fourier-side L² bounds for window kernel errors

The Weyl kernel is evaluated at the frequency midpoint. An error envelope integrable
in the shift variable controls the difference of the operators, including zero shifts
from spatially constant terms.
-/

public section

namespace NLW

open MeasureTheory
open scoped ENNReal NNReal

/-- An integrable, frequency-independent majorant for a Weyl amplitude gives absolute
integrability of the shift integral at almost every output and an unweighted L² bound. -/
theorem memLp_weylFourierOp_of_norm_le {μ : Measure Space}
    {q : Space → Space → ℂ} {A : Space → ℝ} {v : Space → ℂ}
    (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ η, ‖q z η‖ ≤ A z)
    (hAi : Integrable A μ) (hv : MemLp v 2 volume) :
    (∀ᵐ ξ ∂(volume : Measure Space),
      Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z)) μ) ∧
      MemLp (weylFourierOp μ q v) 2 volume ∧
      lpNorm (weylFourierOp μ q v) 2 volume ≤ (∫ z, A z ∂μ) * lpNorm v 2 volume := by
  have hbound : ∀ᵐ z ∂μ, ∀ η, ‖q z η‖ ≤ A z * japaneseBracket η ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using hA
  have hop : weylShiftIntegral μ q v = weylFourierOp μ q v := rfl
  rw [← hop]
  simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one, one_smul] using
    memLp_weylShiftIntegral 0 0 hq hbound (by simpa only [sub_zero, abs_zero,
      add_zero, Real.rpow_zero, mul_one] using hAi)
      (by simpa only [Real.rpow_zero, one_smul] using hv)

/-- The difference of the midpoint Weyl operator and a jointly measurable kernel operator
with kernel k(ξ,ζ) has L² norm bounded by the shift mass of the pointwise error envelope
times the input norm. The Weyl envelope A and the error envelopes ‖ζ‖² A and B give
absolute integrability of both defining integrals for almost every output.
The shift measure may have an atom at zero. -/
theorem lpNorm_weylFourierOp_sub_kernel_le {μ : Measure Space}
    {q k : Space → Space → ℂ} {A B : Space → ℝ} {v : Space → ℂ} (H C : ℝ)
    (hq : Measurable (Function.uncurry q)) (hk : Measurable (Function.uncurry k))
    (hA : ∀ᵐ z ∂μ, ∀ η, ‖q z η‖ ≤ A z)
    (hAi : Integrable A μ) (hA₂ : Integrable (fun z ↦ ‖z‖ ^ 2 * A z) μ)
    (hBi : Integrable B μ)
    (herr : ∀ᵐ z ∂μ, ∀ ξ,
      ‖q z (ξ - (1 / 2 : ℝ) • z) - k ξ z‖ ≤ H * (C * (‖z‖ ^ 2 * A z) + B z))
    (hv : MemLp v 2 volume) :
    (∀ᵐ ξ ∂(volume : Measure Space),
      Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z)) μ ∧
      Integrable (fun z ↦ k ξ z * v (ξ - z)) μ) ∧
      MemLp (fun ξ ↦ weylFourierOp μ q v ξ - ∫ z, k ξ z * v (ξ - z) ∂μ) 2 volume ∧
      lpNorm (fun ξ ↦ weylFourierOp μ q v ξ - ∫ z, k ξ z * v (ξ - z) ∂μ) 2 volume ≤
        H * (C * (∫ z, ‖z‖ ^ 2 * A z ∂μ) + ∫ z, B z ∂μ) * lpNorm v 2 volume := by
  let e (z η : Space) := q z η - k (η + (1 / 2 : ℝ) • z) z
  have heval (ξ z : Space) : e z (ξ - (1 / 2 : ℝ) • z) =
      q z (ξ - (1 / 2 : ℝ) • z) - k ξ z := by
    simp only [e, sub_add_cancel]
  have he : Measurable (Function.uncurry e) := by
    have hm : Measurable (fun p : Space × Space ↦ (p.2 + (1 / 2 : ℝ) • p.1, p.1)) :=
      (measurable_snd.add (measurable_fst.fun_const_smul _)).prodMk measurable_fst
    exact hq.sub (hk.comp hm)
  have he_bound : ∀ᵐ z ∂μ, ∀ η, ‖e z η‖ ≤ H * (C * (‖z‖ ^ 2 * A z) + B z) := by
    filter_upwards [herr] with z hz η
    simpa only [add_sub_cancel_right, e] using hz (η + (1 / 2 : ℝ) • z)
  have hEi : Integrable (fun z ↦ H * (C * (‖z‖ ^ 2 * A z) + B z)) μ :=
    ((hA₂.const_mul C).add hBi).const_mul H
  obtain ⟨hqi, _, _⟩ := memLp_weylFourierOp_of_norm_le hq hA hAi hv
  obtain ⟨hei, hemem, henorm⟩ := memLp_weylFourierOp_of_norm_le he he_bound hEi hv
  have hki : ∀ᵐ ξ ∂(volume : Measure Space), Integrable (fun z ↦ k ξ z * v (ξ - z)) μ := by
    filter_upwards [hqi, hei] with ξ hξ hε
    refine (hξ.sub hε).congr (.of_forall fun z ↦ ?_)
    change q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z) - e z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z) =
      k ξ z * v (ξ - z)
    rw [heval, sub_mul, sub_sub_cancel]
  have heq : weylFourierOp μ e v =ᵐ[volume]
      (fun ξ ↦ weylFourierOp μ q v ξ - ∫ z, k ξ z * v (ξ - z) ∂μ) := by
    filter_upwards [hqi, hki] with ξ hξ hkξ
    simp only [weylFourierOp, heval, sub_mul, integral_sub hξ hkξ]
  refine ⟨hqi.and hki, hemem.ae_eq heq, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae heq, toReal_eLpNorm]
  rwa [integral_const_mul, integral_add (hA₂.const_mul C) hBi, integral_const_mul] at henorm


private theorem integral_add_smul_dirac_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Space} {f : Space → E} (hf : Integrable f μ) (a : ℝ≥0) :
    (∫ z, f z ∂(μ + (a : ℝ≥0∞) • Measure.dirac 0)) =
      (∫ z, f z ∂μ) + (a : ℝ) • f 0 := by
  have ha : Integrable f ((a : ℝ≥0∞) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hf ha, integral_smul_measure, integral_dirac, ENNReal.coe_toReal]

/-- Adding a finite atom at shift zero adds a Fourier multiplier to the Weyl action.
The continuum shift integral is absolutely integrable for almost every output. -/
theorem weylFourierOp_add_dirac_zero {μ : Measure Space}
    {q : Space → Space → ℂ} {A : Space → ℝ} {v : Space → ℂ} (a : ℝ≥0)
    (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ η, ‖q z η‖ ≤ A z)
    (hAi : Integrable A μ) (hv : MemLp v 2 volume) :
    weylFourierOp (μ + (a : ℝ≥0∞) • Measure.dirac 0) q v =ᵐ[volume]
      (fun ξ ↦ weylFourierOp μ q v ξ + (a : ℝ) • (q 0 ξ * v ξ)) := by
  filter_upwards [(memLp_weylFourierOp_of_norm_le hq hA hAi hv).1] with ξ hξ
  simpa only [weylFourierOp, smul_zero, sub_zero] using integral_add_smul_dirac_zero hξ a

/-- With a finite atom at shift zero, the second-moment term of the error bound comes
entirely from the base measure. The atom contributes its mass times the zero-shift
error envelope H * B(0). -/
theorem lpNorm_weylFourierOp_sub_kernel_add_dirac_zero_le {μ : Measure Space}
    {q k : Space → Space → ℂ} {A B : Space → ℝ} {v : Space → ℂ} (a : ℝ≥0) (H C : ℝ)
    (hq : Measurable (Function.uncurry q)) (hk : Measurable (Function.uncurry k))
    (hA : ∀ᵐ z ∂μ, ∀ η, ‖q z η‖ ≤ A z)
    (hA₀ : ∀ ξ, ‖q 0 ξ‖ ≤ A 0)
    (hAi : Integrable A μ) (hA₂ : Integrable (fun z ↦ ‖z‖ ^ 2 * A z) μ)
    (hBi : Integrable B μ)
    (herr : ∀ᵐ z ∂μ, ∀ ξ,
      ‖q z (ξ - (1 / 2 : ℝ) • z) - k ξ z‖ ≤ H * (C * (‖z‖ ^ 2 * A z) + B z))
    (herr₀ : ∀ ξ, ‖q 0 ξ - k ξ 0‖ ≤ H * B 0)
    (hv : MemLp v 2 volume) :
    lpNorm (fun ξ ↦ weylFourierOp (μ + (a : ℝ≥0∞) • Measure.dirac 0) q v ξ -
      ∫ z, k ξ z * v (ξ - z) ∂(μ + (a : ℝ≥0∞) • Measure.dirac 0)) 2 volume ≤
      H * (C * (∫ z, ‖z‖ ^ 2 * A z ∂μ) + (∫ z, B z ∂μ) + (a : ℝ) * B 0) *
        lpNorm v 2 volume := by
  have hatom {P : Space → Prop} (hP : P 0) : ∀ᵐ z ∂((a : ℝ≥0∞) • Measure.dirac 0), P z :=
    Measure.ae_smul_measure
      ((ae_eq_dirac (fun z : Space ↦ z) (a := 0)).mono fun z hz ↦
        show P z from (show z = 0 from hz).symm ▸ hP) _
  have hi {f : Space → ℝ} (hf : Integrable f μ) :
      Integrable f (μ + (a : ℝ≥0∞) • Measure.dirac 0) :=
    hf.add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)
  have hAz : ∀ᵐ z ∂(μ + (a : ℝ≥0∞) • Measure.dirac 0), ∀ η, ‖q z η‖ ≤ A z :=
    ae_add_measure_iff.mpr ⟨hA, hatom hA₀⟩
  have hez : ∀ᵐ z ∂(μ + (a : ℝ≥0∞) • Measure.dirac 0), ∀ ξ,
      ‖q z (ξ - (1 / 2 : ℝ) • z) - k ξ z‖ ≤ H * (C * (‖z‖ ^ 2 * A z) + B z) :=
    ae_add_measure_iff.mpr ⟨herr, hatom (by
      simpa only [smul_zero, sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_mul, mul_zero, zero_add] using herr₀)⟩
  have hnorm := (lpNorm_weylFourierOp_sub_kernel_le H C hq hk hAz
    (hi hAi) (hi hA₂) (hi hBi) hez hv).2.2
  simpa only [integral_add_smul_dirac_zero hA₂ a, integral_add_smul_dirac_zero hBi a,
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, smul_zero, add_zero,
    smul_eq_mul, mul_zero, add_assoc] using hnorm

end NLW
