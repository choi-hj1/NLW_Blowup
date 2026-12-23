module

public import NLW.Acoustic.VanishCloseHighFaceTail

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Scalar.HighSignedReconstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pairings of symbols given on time slices

Appendix B.4, (B.19): symbols of order zero in the position and the radian covector which are
measurable in time and have uniform jets on each time slice. They need no compact support in time
and in the covector.

* `VanishCloseHighSlices`: sequences of such symbols.
* `VanishCloseHighSlices.tendsto_pairing_of_tail`: the pairings tend to zero for symbols which are zero
  at the frequencies below numbers `R n` with the tail property of `exists_frequency_tail`.
* `VanishCloseHighSlices.pairing_add`: the pairings are additive.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate FourierTransform Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ

/-- The amplitude of a real symbol over the common weighted shift measure. -/
@[expose] def vanishCloseHighAmp (f : PT → ℝ) : Slice :=
  fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f (t, y, ξ) : ℂ))

/-- Sequences of real symbols of order zero over a fixed spatial set: measurable, smooth on each
time slice, zero for positions outside `K`, with uniform jets through order fourteen in the position
and the dilated covector. -/
structure VanishCloseHighSlices (K : Set Space) (f : ℕ → PT → ℝ) : Prop where
  measurable : ∀ n, Measurable (f n)
  smooth : ∀ n t, ContDiff ℝ ∞ fun w : Space × Space ↦ f n (t, w)
  exterior : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0
  jets : ∃ C ≥ (0 : ℝ), ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
    (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C

namespace VanishCloseHighSlices

variable {K : Set Space} {f g : ℕ → PT → ℝ}

/-- The amplitudes are uniformly bounded. -/
theorem exists_amp_bound (hK : IsCompact K) (hf : VanishCloseHighSlices K f) :
    ∃ A : ℝ, ∀ n t z ξ, ‖vanishCloseHighAmp (f n) t z ξ‖ ≤ A := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ K := by
    by_contra h
    push Not at h
    exact noncompact_univ Space ((eq_univ_of_forall h) ▸ hK)
  obtain ⟨C, hC, hj⟩ := hf.jets
  have hamp (n : ℕ) (t : ℝ) : highSignedShiftAmplitude (fun _ ↦ ((0 : ℝ) : ℂ))
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ) - ((0 : ℝ) : ℂ)) = vanishCloseHighAmp (f n) t :=
    congrArg₂ highSignedShiftAmplitude (funext fun _ ↦ Complex.ofReal_zero)
      (funext fun y ↦ funext fun ξ ↦ by rw [Complex.ofReal_zero, sub_zero])
  obtain ⟨A, -, hA⟩ := exists_graph_join_signed_real_amplitude_from_jets (I := ℕ × ℝ) hK
    (fun i y ξ ↦ f i.1 (i.2, y, ξ)) (fun _ _ ↦ 0) (j := 0) hC (fun i ↦ hf.smooth i.1 i.2)
    (fun i y hy ↦ funext fun ξ ↦ hf.exterior i.1 i.2 y ξ hy) hy₀
    (fun i m hm y ξ ↦ (hj i.1 i.2 m hm y ξ).trans_eq (by rw [Real.rpow_zero, mul_one]))
  refine ⟨A, fun n t z ξ ↦ ?_⟩
  obtain ⟨W, h₀, -, -⟩ := hA (n, t)
  have h := W.norm_le z ξ
  rw [h₀, Real.rpow_zero, mul_one] at h
  rw [← hamp]
  exact h

theorem measurable_amp (hf : VanishCloseHighSlices K f) (n : ℕ) :
    Measurable fun p : PT ↦ vanishCloseHighAmp (f n) p.1 p.2.1 p.2.2 :=
  GraphJoinFailureSequence.measurable_band_synthesis (f := fun t y ξ ↦ (f n (t, y, ξ) : ℂ))
    (Complex.measurable_ofReal.comp (hf.measurable n))

/-- The midpoint kernels with states in `L²` are integrable. -/
theorem integrable_kernel (hK : IsCompact K) (hf : VanishCloseHighSlices K f) (n : ℕ)
    {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 MFT)
    (hv : MemLp v 2 MFT) :
    Integrable (highPhysicalMidpointKernel id (vanishCloseHighAmp (f n)) u v)
      (Measure.prod νs MFT) := by
  obtain ⟨A, hA⟩ := hf.exists_amp_bound hK
  exact integrable_high_separated_shift_kernel measurable_id (hf.measurable_amp n)
    (integrable_const A) (hA n) hum hvm hu hv

/-- A symbol which is zero on one slice in the position has zero amplitude there. -/
theorem _root_.NLW.vanishCloseHighAmp_eq_zero {f : PT → ℝ} {t : ℝ} {ξ : Space}
    (h : ∀ y, f (t, y, ξ) = 0) (z : Space) : vanishCloseHighAmp f t z ξ = 0 := by
  have hz : 𝓕 (fun y : Space ↦ (f (t, y, ξ) : ℂ)) = 0 := by
    simp only [h, Complex.ofReal_zero]
    funext l
    simp [Real.fourier_eq]
  simp only [vanishCloseHighAmp, highSignedShiftAmplitude, signedAtomShiftAmplitude,
    windowSpatialFourier, hz, Pi.zero_apply, ite_self, smul_zero]

/-- Corollary B.6, part (iii): the pairings tend to zero when the symbols are zero at the
frequencies `J ξ < R n`, where `R` has the tail property `hR` (see `exists_frequency_tail`). -/
theorem tendsto_pairing_of_tail (hK : IsCompact K) (hf : VanishCloseHighSlices K f)
    {u : ℕ → FT → ℂ} {R : ℕ → ℝ}
    (hR : ∀ (q : ℕ → Slice) (A : ℝ),
      (∀ n t z ξ, ‖q n t z ξ‖ ≤ A) → (∀ n t z ξ, J ξ < R n → q n t z ξ = 0) →
        Tendsto (fun n ↦ graphJoinMidpointPairing νs (q n) (u n) (u n)) atTop (𝓝 0))
    (hf₀ : ∀ n t y ξ, J ξ < R n → f n (t, y, ξ) = 0) :
    Tendsto (fun n ↦ graphJoinMidpointPairing νs (vanishCloseHighAmp (f n)) (u n) (u n))
      atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := hf.exists_amp_bound hK
  exact hR _ A hA fun n t z ξ hξ ↦ vanishCloseHighAmp_eq_zero (fun y ↦ hf₀ n t y ξ hξ) z

private theorem amp_add (hK : IsCompact K) (hf : VanishCloseHighSlices K f)
    (hg : VanishCloseHighSlices K g) (n : ℕ) :
    vanishCloseHighAmp (fun p ↦ f n p + g n p) =
      vanishCloseHighAmp (f n) + vanishCloseHighAmp (g n) := by
  have hi {f : ℕ → PT → ℝ} (hf : VanishCloseHighSlices K f) (t : ℝ) (ξ : Space) :
      Integrable fun y ↦ (f n (t, y, ξ) : ℂ) := by
    have hc : Continuous fun y ↦ (f n (t, y, ξ) : ℂ) := Complex.continuous_ofReal.comp
      ((hf.smooth n t).continuous.comp (continuous_id.prodMk continuous_const))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun y hy ↦ by
      rw [hf.exterior n t y ξ hy, Complex.ofReal_zero])
  funext t z ξ
  have hF : 𝓕 (fun y ↦ ((f n (t, y, ξ) + g n (t, y, ξ) : ℝ) : ℂ)) =
      𝓕 (fun y ↦ (f n (t, y, ξ) : ℂ)) + 𝓕 (fun y ↦ (g n (t, y, ξ) : ℂ)) := by
    funext l
    simp only [Complex.ofReal_add, Real.fourier_eq, smul_add, Pi.add_apply]
    exact integral_add ((Real.fourierIntegral_convergent_iff l).2 (hi hf t ξ))
      ((Real.fourierIntegral_convergent_iff l).2 (hi hg t ξ))
  simp only [vanishCloseHighAmp, highSignedShiftAmplitude, signedAtomShiftAmplitude,
    windowSpatialFourier, Pi.add_apply, hF]
  split_ifs
  · simp
  · rw [smul_add]

/-- The pairings are additive in the symbol. -/
theorem pairing_add (hK : IsCompact K) (hf : VanishCloseHighSlices K f)
    (hg : VanishCloseHighSlices K g) (n : ℕ) {u v : FT → ℂ} (hum : Measurable u)
    (hvm : Measurable v) (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    graphJoinMidpointPairing νs (vanishCloseHighAmp (fun p ↦ f n p + g n p)) u v =
      graphJoinMidpointPairing νs (vanishCloseHighAmp (f n)) u v +
        graphJoinMidpointPairing νs (vanishCloseHighAmp (g n)) u v := by
  rw [amp_add hK hf hg]
  unfold graphJoinMidpointPairing
  rw [← integral_add (hf.integrable_kernel hK n hum hvm hu hv)
    (hg.integrable_kernel hK n hum hvm hu hv)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel, Pi.add_apply]
  ring

end VanishCloseHighSlices

end NLW
