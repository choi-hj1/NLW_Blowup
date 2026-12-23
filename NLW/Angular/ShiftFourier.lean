module

public import NLW.Angular.Shift
public import NLW.Angular.ShiftNormalization
public import NLW.Statement

import Mathlib.Tactic.Ring

/-!
# Single-wave cancellation on the chart Fourier space

The chart has one radial and two transverse coordinates. Symbols of spatial
derivatives use angular frequencies, which are `2π` times Mathlib frequencies.
The amplitude and the spatially constant phase are fixed for this identity.
-/

public section

open MeasureTheory

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ Space ℂ

/-- The spatial angular frequency of the fundamental wave in the chart. -/
@[expose] def waveShiftVector (s k₁ k₂ : ℝ) : Space :=
  WithLp.toLp 2 ![-s, k₁, k₂]

/-- The shift of the integer harmonic in Mathlib Fourier coordinates. -/
@[expose] noncomputable def waveShiftFrequency (l : ℤ) (s k₁ k₂ : ℝ) : Space :=
  (2 * Real.pi)⁻¹ • (l : ℝ) • waveShiftVector s k₁ k₂

/-- The normalized modulation phase is the spatial exponential of the harmonic. -/
theorem l2ModulationPhase_waveShiftFrequency (l : ℤ) (s k₁ k₂ : ℝ) (x : Space) :
    l2ModulationPhase (waveShiftFrequency l s k₁ k₂) x =
      Complex.exp (Complex.I * (inner ℝ ((l : ℝ) • waveShiftVector s k₁ k₂) x : ℂ)) :=
  l2ModulationPhase_normalized_shift l (waveShiftVector s k₁ k₂) x

/-- The square `|η + λ' η_i / λ_i|²` in (5.33) at a Mathlib Fourier frequency. -/
@[expose] noncomputable def waveShiftDenominator (s k₁ k₂ : ℝ) (η : Space) : ℝ :=
  shiftTransverseSq s k₁ k₂ ((2 * Real.pi) * η 0) ((2 * Real.pi) * η 1)
    ((2 * Real.pi) * η 2)

private theorem wave_shift_coordinates (l : ℤ) (s k₁ k₂ : ℝ) (η : Space) :
    let ζ := η - waveShiftFrequency l s k₁ k₂
    (2 * Real.pi) * η 0 = (2 * Real.pi) * ζ 0 - (l : ℝ) * s ∧
    (2 * Real.pi) * η 1 = (2 * Real.pi) * ζ 1 + (l : ℝ) * k₁ ∧
    (2 * Real.pi) * η 2 = (2 * Real.pi) * ζ 2 + (l : ℝ) * k₂ := by
  have h (i : Fin 3) :
      (2 * Real.pi) * (waveShiftFrequency l s k₁ k₂) i =
        (l : ℝ) * (waveShiftVector s k₁ k₂) i := by
    simp only [waveShiftFrequency, PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  dsimp only
  simp only [PiLp.sub_apply, mul_sub, h, waveShiftVector, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  constructor
  · ring
  · constructor <;> ring

/-- The transverse denominator is invariant under the normalized shift, including its zero set. -/
theorem wave_shift_denominator_sub (l : ℤ) {s k₁ k₂ : ℝ} (hs : s ≠ 0) (η : Space) :
    waveShiftDenominator s k₁ k₂ η =
      waveShiftDenominator s k₁ k₂ (η - waveShiftFrequency l s k₁ k₂) := by
  obtain ⟨hξ, hq₁, hq₂⟩ := wave_shift_coordinates l s k₁ k₂ η
  exact shift_transverse_sq_eq_of_shift hs hξ hq₁ hq₂

/-- The two multiplier orders applied to one pure wave, evaluated on a frequency
function. The input is translated and the left factors are evaluated at the output.
Real division makes the transverse quotient zero on the line. -/
@[expose] noncomputable def waveShiftFourierProfile (l : ℤ) (n s k₁ k₂ σ : ℝ)
    (a : ℂ) (J : Space → ℝ) (f : Space → ℂ) (η : Space) : ℂ :=
  let ζ := η - waveShiftFrequency l s k₁ k₂
  let symbol := waveShiftSymbol (l : ℝ) n ((2 * Real.pi) * ζ 0) ((2 * Real.pi) * η 0)
    ((2 * Real.pi) * ζ 1) ((2 * Real.pi) * ζ 2) ((2 * Real.pi) * η 1) ((2 * Real.pi) * η 2)
  let L := fun ω ↦ (1 - J ω) / waveShiftDenominator s k₁ k₂ ω
  (-Complex.I * a) *
    (↑((-4 * σ) * symbol * ((1 + J η) * L ζ + L η * (1 + J ζ))) : ℂ) * f ζ

/-- At every output frequency, the two orders reduce to the difference between
the pure shift and the shift with a cutoff on each side. A cutoff equal to one
on the line gives the identity there as well. -/
theorem wave_shift_fourier_profile_apply (l : ℤ) {n s k₁ k₂ : ℝ} (σ : ℝ)
    (a : ℂ) (J : Space → ℝ) (f : Space → ℂ) (η : Space)
    (hs : s ≠ 0) (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2)
    (hline : ∀ ω, waveShiftDenominator s k₁ k₂ ω = 0 → J ω = 1) :
    let ζ := η - waveShiftFrequency l s k₁ k₂
    waveShiftFourierProfile l n s k₁ k₂ σ a J f η =
      (-Complex.I * a) * (↑((-2 * σ) * ((l : ℝ) * s)) : ℂ) *
        (f ζ - (J η : ℂ) * ((J ζ : ℂ) * f ζ)) := by
  obtain ⟨hξ, hq₁, hq₂⟩ := wave_shift_coordinates l s k₁ k₂ η
  let ζ := η - waveShiftFrequency l s k₁ k₂
  have h := wave_shift_cancellation σ 1 (J ζ) (J η) hs hξ hq₁ hq₂ hdisp
    (fun hz ↦ ⟨hline ζ hz, hline η ((wave_shift_denominator_sub l hs η).trans hz)⟩)
  simp only [mul_one] at h
  change (-4 * σ) *
    waveShiftSymbol (l : ℝ) n ((2 * Real.pi) * ζ 0) ((2 * Real.pi) * η 0)
      ((2 * Real.pi) * ζ 1) ((2 * Real.pi) * ζ 2)
      ((2 * Real.pi) * η 1) ((2 * Real.pi) * η 2) *
    ((1 + J η) * ((1 - J ζ) / waveShiftDenominator s k₁ k₂ ζ) +
      ((1 - J η) / waveShiftDenominator s k₁ k₂ η) * (1 + J ζ)) = _ at h
  change _ = (-Complex.I * a) * (↑((-2 * σ) * ((l : ℝ) * s)) : ℂ) *
    (f ζ - (J η : ℂ) * ((J ζ : ℂ) * f ζ))
  unfold waveShiftFourierProfile
  dsimp only
  change (-Complex.I * a) * (↑(_ : ℝ) : ℂ) * f ζ = _
  rw [h]
  push_cast
  ring

/-- The cancelled frequency-space output for a single harmonic. The physical
modulation acts both alone and between copies of the Fourier cutoff. -/
@[expose] noncomputable def waveShiftCancelledL2 (l : ℤ) (s k₁ k₂ σ : ℝ)
    (a : ℂ) (J : Space → ℝ) (hJ : Measurable J) (hb : ∀ η, |J η| ≤ 1) (U : L²) : L² :=
  let u := (𝓕₂).symm U
  let M : L² →L[ℂ] L² := l2Modulation (waveShiftFrequency l s k₁ k₂)
  let P : L² → L² := l2FourierCutoff J hJ hb
  (-Complex.I * a * (↑((-2 * σ) * ((l : ℝ) * s)) : ℂ)) •
    (𝓕₂ (M u) - 𝓕₂ (P (M (P u))))

/-- For any L² Fourier input, the uncancelled pointwise profile represents the
bounded cancelled output almost everywhere. -/
theorem wave_shift_fourier_profile_ae (l : ℤ) {n s k₁ k₂ : ℝ} (σ : ℝ)
    (a : ℂ) (J : Space → ℝ) (hJ : Measurable J) (hb : ∀ η, |J η| ≤ 1) (U : L²)
    (hs : s ≠ 0) (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2)
    (hline : ∀ ω, waveShiftDenominator s k₁ k₂ ω = 0 → J ω = 1) :
    waveShiftFourierProfile l n s k₁ k₂ σ a J U =ᵐ[volume]
      (waveShiftCancelledL2 l s k₁ k₂ σ a J hJ hb U : Space → ℂ) := by
  let u := (𝓕₂).symm U
  let w := waveShiftFrequency l s k₁ k₂
  let M : L² →L[ℂ] L² := l2Modulation w
  let P : L² → L² := l2FourierCutoff J hJ hb
  let c : ℂ := -Complex.I * a * (↑((-2 * σ) * ((l : ℝ) * s)) : ℂ)
  have hu : 𝓕₂ u = U := (𝓕₂).apply_symm_apply U
  have ht : MeasurePreserving (fun η : Space ↦ η - w) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure Space) (-w)
  change waveShiftFourierProfile l n s k₁ k₂ σ a J U =ᵐ[volume]
    ((c • (𝓕₂ (M u) - 𝓕₂ (P (M (P u)))) : L²) : Space → ℂ)
  filter_upwards [Lp.coeFn_smul c (𝓕₂ (M u) - 𝓕₂ (P (M (P u)))),
    Lp.coeFn_sub (𝓕₂ (M u)) (𝓕₂ (P (M (P u)))),
    fourierTransform_l2Modulation_ae w u,
    fourierTransform_l2FourierCutoff_ae J hJ hb (M (P u)),
    fourierTransform_l2Modulation_ae w (P u),
    ht.quasiMeasurePreserving.ae_eq_comp (fourierTransform_l2FourierCutoff_ae J hJ hb u)]
    with η hc hsub hshift hleft hcutshift hright
  change 𝓕₂ (P u) (η - w) = (J (η - w) : ℂ) • 𝓕₂ u (η - w) at hright
  rw [hc, Pi.smul_apply, hsub, Pi.sub_apply, hshift, hleft, hcutshift, hright, hu]
  simpa only [smul_eq_mul, c, w, mul_assoc] using
    wave_shift_fourier_profile_apply l σ a J U η hs hdisp hline

/-- The two multiplier orders, combined pointwise, give a square-integrable
function whose L² class equals the cancelled Fourier output. -/
theorem wave_shift_fourier_cancellation (l : ℤ) {n s k₁ k₂ : ℝ} (σ : ℝ)
    (a : ℂ) (J : Space → ℝ) (hJ : Measurable J) (hb : ∀ η, |J η| ≤ 1) (U : L²)
    (hs : s ≠ 0) (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2)
    (hline : ∀ ω, waveShiftDenominator s k₁ k₂ ω = 0 → J ω = 1) :
    ∃ h : MemLp (waveShiftFourierProfile l n s k₁ k₂ σ a J U) 2 (volume : Measure Space),
      h.toLp _ = waveShiftCancelledL2 l s k₁ k₂ σ a J hJ hb U := by
  have heq := wave_shift_fourier_profile_ae l σ a J hJ hb U hs hdisp hline
  have hm := (Lp.memLp (waveShiftCancelledL2 l s k₁ k₂ σ a J hJ hb U)).ae_eq heq.symm
  exact ⟨hm, Lp.ext (hm.coeFn_toLp.trans heq)⟩

end NLW
