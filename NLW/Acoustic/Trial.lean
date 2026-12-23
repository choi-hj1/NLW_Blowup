module

public import NLW.Acoustic.Current
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import NLW.Acoustic.LeadingWave
import NLW.Oscillator.Normalized
import NLW.Physical.Mixed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Leading profile from a timelike phase -/

public section

open scoped ContDiff

namespace NLW

/-- The Lorentzian square of a phase derivative in physical coordinates. -/
@[expose] noncomputable def phaseLorentzSquare (θ : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  deriv (θ · x) t ^ 2 - ‖gradient (θ t) x‖ ^ 2

/-- The amplitude of the leading profile on the region where the phase is timelike. -/
@[expose] noncomputable def timelikeAmplitude (p : ℕ) (θ : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  phaseLorentzSquare θ t x ^ (1 / ((p : ℝ) - 1))

/-- The explicit leading amplitude is smooth on any open region where the
phase is smooth and timelike. -/
theorem contDiffOn_timelike_amplitude {p : ℕ} {θ : ℝ → Space → ℝ} {U : Set (ℝ × Space)}
    (hU : IsOpen U) (hθ : ContDiffOn ℝ ∞ (Function.uncurry θ) U)
    (htimelike : ∀ t x, (t, x) ∈ U → 0 < phaseLorentzSquare θ t x) :
    ContDiffOn ℝ ∞ (Function.uncurry (timelikeAmplitude p θ)) U := by
  rintro ⟨t, x⟩ hx
  have hθAt := hθ.contDiffAt (hU.mem_nhds hx)
  have hSquare : ContDiffAt ℝ ∞ (Function.uncurry (phaseLorentzSquare θ)) (t, x) :=
    ((contDiffAt_time_deriv hθAt).pow 2).sub ((contDiffAt_spatial_gradient hθAt).norm_sq ℝ)
  exact (hSquare.rpow_const_of_ne (p := 1 / ((p : ℝ) - 1)) (htimelike t x hx).ne').contDiffWithinAt

/-- A smooth timelike phase with vanishing acoustic current determines one
normalized leading oscillation throughout the open region. Its wave residual
is exactly the wave operator on the amplitude times the oscillator. -/
theorem exists_normalized_leading_oscillation {p : ℕ} {θ : ℝ → Space → ℝ} {U : Set (ℝ × Space)}
    (hp : Odd p) (hp5 : 5 < p) (hU : IsOpen U)
    (hθ : ContDiffOn ℝ ∞ (Function.uncurry θ) U)
    (htimelike : ∀ t x, (t, x) ∈ U → 0 < phaseLorentzSquare θ t x)
    (hcurrent : ∀ t x, (t, x) ∈ U → phaseCurrent (timelikeAmplitude p θ) θ t x = 0) :
    let A := timelikeAmplitude p θ
    ContDiffOn ℝ ∞ (Function.uncurry A) U ∧
    (∀ t x, (t, x) ∈ U → A t x ^ 2 = phaseLorentzSquare θ t x ^ (2 / ((p : ℝ) - 1))) ∧
    ∃ P v : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧ 0 < P 0 ∧ v 0 = 0 ∧
      (∀ r, HasDerivAt P (v r) r) ∧ (∀ r, HasDerivAt v (-(P r ^ p)) r) ∧
      Function.Even P ∧ Function.Antiperiodic P Real.pi ∧
      IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) ∧
      (∀ r, |P r| ≤ P 0) ∧
      let u := fun (t : ℝ) (x : Space) => A t x * P (θ t x)
      ContDiffOn ℝ ∞ (Function.uncurry u) U ∧
      ∀ t x, (t, x) ∈ U →
        deriv (deriv (u · x)) t - Laplacian.laplacian (u t) x + u t x ^ p =
          (deriv (deriv (A · x)) t - Laplacian.laplacian (A t) x) * P (θ t x) := by
  have hp1 : 1 < p := (by decide : 1 < 5).trans hp5
  let A := timelikeAmplitude p θ
  have hA : ContDiffOn ℝ ∞ (Function.uncurry A) U := contDiffOn_timelike_amplitude hU hθ htimelike
  have hAprops (t : ℝ) (x : Space) (hx : (t, x) ∈ U) :
      0 < A t x ∧ A t x ^ (p - 1) = phaseLorentzSquare θ t x ∧
        A t x ^ 2 = phaseLorentzSquare θ t x ^ (2 / ((p : ℝ) - 1)) :=
    timelike_amplitude_powers hp1 (htimelike t x hx) rfl
  obtain ⟨P, v, hPdiff, hvdiff, hP0, hv0, hP, hv, heven, hanti, hleast, hmax⟩ :=
    exists_normalized_oscillator hp hp1
  refine ⟨hA, fun t x hx => (hAprops t x hx).2.2,
    P, v, hPdiff, hvdiff, hP0, hv0, hP, hv, heven, hanti, hleast, hmax, ?_, ?_⟩
  · exact hA.mul (hPdiff.comp_contDiffOn hθ)
  · intro t x hx
    have hθAt := hθ.contDiffAt (hU.mem_nhds hx)
    have hAAt := hA.contDiffAt (hU.mem_nhds hx)
    obtain ⟨hApos, heikonal, _⟩ := hAprops t x hx
    have htransport := phase_transport_eq_zero_of_current_eq_zero hAAt hθAt hApos (hcurrent t x hx)
    exact leading_oscillation_wave_cancellation (hAAt.of_le (by simp)) (hθAt.of_le (by simp))
      hP hv hp1.le heikonal htransport

end NLW

end
