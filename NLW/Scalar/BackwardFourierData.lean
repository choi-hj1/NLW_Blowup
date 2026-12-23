module

public import NLW.Statement
public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Spatial inverse Fourier transforms of compact time–frequency data

The inverse Fourier integral of smooth compactly supported data is jointly smooth, with
compact support in time. Its spatial slices are Schwartz and belong to every spatial
`H^s` in the Bessel-potential convention. -/

public section

open Function MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

/-- The pointwise inverse Fourier transform in the spatial variable, with time as a parameter. -/
@[expose] noncomputable def backwardFourierData (F : ℝ × Space → ℂ) (t : ℝ) : Space → ℂ :=
  𝓕⁻ (fun ξ : Space ↦ F (t, ξ))

private theorem backwardFourierData_slice_hasCompactSupport {F : ℝ × Space → ℂ}
    (hF : HasCompactSupport F) (t : ℝ) : HasCompactSupport (fun ξ : Space ↦ F (t, ξ)) :=
  (hF.image continuous_snd).of_isClosed_subset isClosed_closure <|
    closure_minimal
      (fun ξ hξ ↦ ⟨(t, ξ), subset_tsupport F hξ, rfl⟩)
      (hF.image continuous_snd).isClosed

/-- The representative vanishes at every time outside the time projection of the data support. -/
theorem backwardFourierData_eq_zero_of_notMem {F : ℝ × Space → ℂ} {t : ℝ}
    (ht : t ∉ Prod.fst '' tsupport F) : backwardFourierData F t = 0 := by
  funext x
  rw [backwardFourierData, Real.fourierInv_eq]
  simp only [Pi.zero_apply]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall ?_)
  intro ξ
  dsimp only [Pi.zero_apply]
  rw [image_eq_zero_of_notMem_tsupport (f := F) (x := (t, ξ))
    (fun h ↦ ht ⟨(t, ξ), h, rfl⟩), smul_zero]

/-- Compact time–frequency support gives compact time support for the entire inverse family. -/
theorem hasCompactSupport_backwardFourierData {F : ℝ × Space → ℂ}
    (hF : HasCompactSupport F) : HasCompactSupport (backwardFourierData F) :=
  (hF.image continuous_fst).of_isClosed_subset isClosed_closure <|
    closure_minimal
      (fun _ ht ↦ by
        by_contra hout
        exact ht (backwardFourierData_eq_zero_of_notMem hout))
      (hF.image continuous_fst).isClosed

/-- A smooth compactly supported time–frequency profile has a jointly smooth inverse in space. -/
theorem contDiff_backwardFourierData {F : ℝ × Space → ℂ}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (uncurry (backwardFourierData F)) := by
  let K : Set Space := Prod.snd '' tsupport F
  have hK : IsCompact K := hc.image continuous_snd
  let f : (ℝ × Space) → Space → ℂ :=
    fun p ξ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ p.2) * Complex.I) • F (p.1, ξ)
  have hinner : ContDiff ℝ ∞ (fun q : (ℝ × Space) × Space ↦ inner ℝ q.2 q.1.2) :=
    ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun q : (ℝ × Space) × Space ↦ ((2 * Real.pi * inner ℝ q.2 q.1.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hinner)
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    (hphase.mul contDiff_const).cexp.smul (hF.comp (by fun_prop))
  have hEq : uncurry (backwardFourierData F) = fun p ↦ ∫ ξ in K, f p ξ := by
    funext p
    change 𝓕⁻ (fun ξ ↦ F (p.1, ξ)) p.2 = _
    rw [Real.fourierInv_eq']
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).symm
    have hzero : F (p.1, ξ) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hξ ⟨(p.1, ξ), h, rfl⟩)
    simp only [hzero, smul_zero]
  rw [hEq]
  exact hf.parametric_integral hK subset_rfl hK.measure_lt_top.ne

/-- The spatial inverse of a smooth compactly supported Fourier slice, bundled as a Schwartz map. -/
noncomputable def backwardFourierSchwartz (F : ℝ × Space → ℂ)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (t : ℝ) : 𝓢(Space, ℂ) :=
  𝓕⁻ ((backwardFourierData_slice_hasCompactSupport hc t).toSchwartzMap
    (hF.comp (by fun_prop)))

/-- The bundled Schwartz slice agrees pointwise with the spatial inverse Fourier integral. -/
theorem backwardFourierSchwartz_coe (F : ℝ × Space → ℂ)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (t : ℝ) :
    (backwardFourierSchwartz F hF hc t : Space → ℂ) = backwardFourierData F t := by
  rw [backwardFourierSchwartz, SchwartzMap.fourierInv_coe, backwardFourierData]
  rfl

/-- Taking the spatial Fourier transform of the inverse representative recovers the input slice
pointwise. -/
theorem fourier_backwardFourierData {F : ℝ × Space → ℂ}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (t : ℝ) :
    𝓕 (backwardFourierData F t) = fun ξ ↦ F (t, ξ) := by
  rw [← backwardFourierSchwartz_coe F hF hc t, ← SchwartzMap.fourier_coe,
    backwardFourierSchwartz, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- Each inverse spatial slice has finite `H^s` norm for every real order `s`. -/
theorem memSobolev_backwardFourierSchwartz (F : ℝ × Space → ℂ)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (t s : ℝ) :
    TemperedDistribution.MemSobolev s 2
      (backwardFourierSchwartz F hF hc t : 𝓢'(Space, ℂ)) :=
  (backwardFourierSchwartz F hF hc t).memSobolev

/-- The spatial Fourier transform of the representative is square integrable after weighting
by the Bessel-potential multiplier of any real order. -/
theorem memLp_weighted_fourier_backwardFourierData {F : ℝ × Space → ℂ}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (t s : ℝ) :
    MemLp (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • 𝓕 (backwardFourierData F t) ξ)
      2 volume := by
  rw [fourier_backwardFourierData hF hc t]
  have hweight : Continuous (fun ξ : Space ↦ 1 + ‖ξ‖ ^ 2) :=
    continuous_const.add (continuous_norm.pow 2)
  have hpow := hweight.rpow_const (p := s / 2)
    (fun ξ ↦ Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖ξ‖))))
  have hslice : Continuous (fun ξ : Space ↦ F (t, ξ)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  exact (hpow.smul hslice).memLp_of_hasCompactSupport
    (backwardFourierData_slice_hasCompactSupport hc t).smul_left

end NLW
