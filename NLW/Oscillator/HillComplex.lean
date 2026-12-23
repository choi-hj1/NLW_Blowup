module

public import NLW.Oscillator.HillTransfer
public import NLW.Oscillator.ComplexGenerator

import NLW.Oscillator.PulseContinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The incoming complex Hill solution

Complexifying the two regular real trajectories gives the solution launched in
the positive exponential mode. Its free coefficients are the first column of
the traveling transfer and are constant on each free tail of the pulse.
-/

public section

open Set
open scoped Matrix

namespace NLW

variable {W : ℝ → ℝ} {u a b t : ℝ}

/-- Position of the Hill trajectory launched in the positive exponential mode. -/
@[expose] noncomputable def hillComplexPosition (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a t : ℝ) : ℂ :=
  (hillPosition u hW a (realTransferPhase u a (1, 0)) t : ℂ) +
    ((u : ℂ) * Complex.I) * (hillPosition u hW a (realTransferPhase u a (0, 1)) t : ℂ)

/-- Velocity of the Hill trajectory launched in the positive exponential mode. -/
@[expose] noncomputable def hillComplexVelocity (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a t : ℝ) : ℂ :=
  (hillVelocity u hW a (realTransferPhase u a (1, 0)) t : ℂ) +
    ((u : ℂ) * Complex.I) * (hillVelocity u hW a (realTransferPhase u a (0, 1)) t : ℂ)

/-- The complex position differentiates to the complex velocity. -/
theorem hasDerivAt_hillComplexPosition (hW : Continuous W) :
    HasDerivAt (hillComplexPosition u hW a) (hillComplexVelocity u hW a t) t := by
  exact ((hasDerivAt_hillPosition hW _ t).ofReal_comp).add
    ((hasDerivAt_hillPosition hW _ t).ofReal_comp.const_mul _)

/-- The complex velocity differentiates according to the Hill equation. -/
theorem hasDerivAt_hillComplexVelocity (hW : Continuous W) :
    HasDerivAt (hillComplexVelocity u hW a)
      (-(((u : ℂ) ^ 2 + W t) * hillComplexPosition u hW a t)) t := by
  unfold hillComplexVelocity hillComplexPosition
  refine (((hasDerivAt_hillVelocity hW _ t).ofReal_comp).add
    ((hasDerivAt_hillVelocity hW _ t).ofReal_comp.const_mul _)).congr_deriv ?_
  push_cast
  ring

/-- The traveling coefficient pair of the incoming complex Hill trajectory at time `t`. -/
@[expose] noncomputable def hillComplexCoeffs (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a t : ℝ) : ℂ × ℂ :=
  (freeCoeffA u (hillComplexPosition u hW a) (hillComplexVelocity u hW a) t,
    freeCoeffB u (hillComplexPosition u hW a) (hillComplexVelocity u hW a) t)

/-- The traveling coefficients of the complex Hill solution solve the free-coefficient ODE
at every nonzero frequency. -/
theorem hasDerivAt_hillComplexCoeffs (hW : Continuous W) (hu : u ≠ 0) :
    HasDerivAt (hillComplexCoeffs u hW a)
      (freeCoeffGenerator W u t (hillComplexCoeffs u hW a t)) t := by
  obtain ⟨hA, hB⟩ := hasDerivAt_freeCoeff_system hu
    (hasDerivAt_hillComplexPosition (u := u) (a := a) (t := t) hW)
    (hasDerivAt_hillComplexVelocity hW)
  have hsign : (W t : ℂ) / (2 * ((u : ℂ) * Complex.I)) =
      -((W t : ℂ) / (2 * (u : ℂ))) * Complex.I := by
    rw [← mul_assoc, div_mul_eq_div_div, Complex.div_I]
    ring
  rw [hsign] at hA hB
  rw [freeCoeffGenerator_apply]
  unfold hillComplexCoeffs
  simpa only [neg_mul, neg_neg] using hA.prodMk hB

private theorem exp_hill_phase (hu : u ≠ 0) :
    Complex.exp ((u : ℂ) * Complex.I * t) =
      (regularCos u t : ℂ) + ((u : ℂ) * Complex.I) * (regularSin u t : ℂ) ∧
    Complex.exp (-((u : ℂ) * Complex.I * t)) =
      (regularCos u t : ℂ) - ((u : ℂ) * Complex.I) * (regularSin u t : ℂ) := by
  have harg : (u : ℂ) * Complex.I * t = ((u * t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul]
    ring
  rw [harg, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    regularCos, regularSin_eq_sin_div hu, Complex.ofReal_div]
  have hs : ((u : ℂ) * Complex.I) * ((Real.sin (u * t) : ℂ) / u) =
      (Real.sin (u * t) : ℂ) * Complex.I := calc
    _ = (((Real.sin (u * t) : ℂ) / u) * u) * Complex.I := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hu)]
  rw [hs]
  exact ⟨rfl, by rw [sub_eq_add_neg, neg_mul]⟩

private theorem hill_complex_phase_of_transfer (hW : Continuous W) :
    let M := hillTransfer u hW a b
    let q := (u : ℂ) * Complex.I
    let c := (M 0 0 : ℂ) + q * (M 0 1 : ℂ)
    let d := (M 1 0 : ℂ) + q * (M 1 1 : ℂ)
    hillComplexPosition u hW a b =
      c * (regularCos u b : ℂ) + d * (regularSin u b : ℂ) ∧
    hillComplexVelocity u hW a b =
      c * (-(u : ℂ) ^ 2 * (regularSin u b : ℂ)) + d * (regularCos u b : ℂ) := by
  let p := realTransferPhase u a (1, 0)
  let r := realTransferPhase u a (0, 1)
  let x := (hillPosition u hW a p b, hillVelocity u hW a p b)
  let y := (hillPosition u hW a r b, hillVelocity u hW a r b)
  let cx := realTransferCoords u b x
  let cy := realTransferCoords u b y
  let q := (u : ℂ) * Complex.I
  change (x.1 : ℂ) + q * (y.1 : ℂ) =
      ((cx.1 : ℂ) + q * (cy.1 : ℂ)) * (regularCos u b : ℂ) +
      ((cx.2 : ℂ) + q * (cy.2 : ℂ)) * (regularSin u b : ℂ) ∧
    (x.2 : ℂ) + q * (y.2 : ℂ) =
      ((cx.1 : ℂ) + q * (cy.1 : ℂ)) * (-(u : ℂ) ^ 2 * (regularSin u b : ℂ)) +
      ((cx.2 : ℂ) + q * (cy.2 : ℂ)) * (regularCos u b : ℂ)
  have hx : realTransferPhase u b cx = x := real_transfer_phase_coords u b x
  have hy : realTransferPhase u b cy = y := real_transfer_phase_coords u b y
  constructor
  · conv_lhs => rw [← congrArg Prod.fst hx, ← congrArg Prod.fst hy]
    simp only [realTransferPhase, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  · conv_lhs => rw [← congrArg Prod.snd hx, ← congrArg Prod.snd hy]
    simp only [realTransferPhase, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow]
    ring

/-- At any outgoing time, the complex solution's amplitudes are the transmitted and
reflected coefficients of the Hill transfer from its launch time. -/
theorem hill_complex_coeffs_eq_transfer (hW : Continuous W) (hu : u ≠ 0) :
    hillComplexCoeffs u hW a b =
      (transferA u (hillTransfer u hW a b), transferB u (hillTransfer u hW a b)) := by
  let M := hillTransfer u hW a b
  let q := (u : ℂ) * Complex.I
  have hq : q ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  have hq₂ : q ^ 2 = -(u : ℂ) ^ 2 := by
    rw [show q = (u : ℂ) * Complex.I from rfl, mul_pow, Complex.I_sq, mul_neg_one]
  let c := (M 0 0 : ℂ) + q * (M 0 1 : ℂ)
  let d := (M 1 0 : ℂ) + q * (M 1 1 : ℂ)
  have hdiv : q * (M 1 1 : ℂ) / q = (M 1 1 : ℂ) := by
    rw [mul_comm, mul_div_cancel_right₀ _ hq]
  have hA : transferA u M = (c + d / q) / 2 := by
    unfold transferA
    change ((M 0 0 : ℂ) + M 1 1 + q * M 0 1 + (M 1 0 : ℂ) / q) / 2 = _
    simp only [c, d, add_div, hdiv]
    ring
  have hB : transferB u M = (c - d / q) / 2 := by
    unfold transferB
    change ((M 0 0 : ℂ) - M 1 1 + q * M 0 1 - (M 1 0 : ℂ) / q) / 2 = _
    simp only [c, d, add_div, hdiv]
    ring
  obtain ⟨hX, hV⟩ := hill_complex_phase_of_transfer (u := u) (a := a) (b := b) hW
  obtain ⟨hep, hem⟩ := exp_hill_phase (t := b) hu
  change hillComplexPosition u hW a b =
    c * (regularCos u b : ℂ) + d * (regularSin u b : ℂ) at hX
  change hillComplexVelocity u hW a b =
    c * (-(u : ℂ) ^ 2 * (regularSin u b : ℂ)) + d * (regularCos u b : ℂ) at hV
  change Complex.exp (q * b) = (regularCos u b : ℂ) + q * (regularSin u b : ℂ) at hep
  change Complex.exp (-(q * b)) = (regularCos u b : ℂ) - q * (regularSin u b : ℂ) at hem
  obtain ⟨hfirst, hsecond⟩ := freeCoeff_unique (u := u) (t := b)
    (X := hillComplexPosition u hW a) (V := hillComplexVelocity u hW a)
    (a := transferA u M) (b := transferB u M) hu
    (by
      change transferA u M * Complex.exp (q * b) + transferB u M * Complex.exp (-(q * b)) =
        hillComplexPosition u hW a b
      rw [hX, hA, hB, hep, hem]
      field_simp [hq]
      ring)
    (by
      change q * (transferA u M * Complex.exp (q * b) - transferB u M * Complex.exp (-(q * b))) =
        hillComplexVelocity u hW a b
      rw [hV, hA, hB, hep, hem, ← hq₂]
      field_simp [hq]
      ring)
  exact Prod.ext hfirst hsecond

/-- The launched complex solution has incoming free coefficients `(1, 0)`. -/
theorem hill_complex_coeffs_initial (hW : Continuous W) (hu : u ≠ 0) :
    hillComplexCoeffs u hW a a = (1, 0) := by
  rw [hill_complex_coeffs_eq_transfer hW hu, hill_transfer_initial]
  simp [transferA, transferB]

/-- The traveling coefficients are constant on any convex set where the potential vanishes. -/
theorem hill_complex_coeffs_eq_of_eqOn_zero (hW : Continuous W) (hu : u ≠ 0)
    {s : Set ℝ} (hs : Convex ℝ s) (hzero : EqOn W 0 s) (ht : t ∈ s) (hb : b ∈ s) :
    hillComplexCoeffs u hW a t = hillComplexCoeffs u hW a b := by
  have hd (x : ℝ) (hx : x ∈ s) : HasDerivWithinAt (hillComplexCoeffs u hW a) 0 s x := by
    have hWx : W x = 0 := hzero hx
    change HasDerivWithinAt (hillComplexCoeffs u hW a) (0, 0) s x
    simpa only [freeCoeffGenerator_apply, hWx, Complex.ofReal_zero, zero_div, zero_mul,
      neg_zero] using
      (hasDerivAt_hillComplexCoeffs (u := u) (a := a) (t := x) hW hu).hasDerivWithinAt (s := s)
  have hnorm := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (C := 0) (fun _ _ => by rw [norm_zero]) hb ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using hnorm)
    (norm_nonneg _)))

variable {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}

/-- For the truncated pulse, the incoming and outgoing amplitudes are constant on the
closed left and right tails, respectively. -/
theorem truncated_pulse_hill_complex_coeffs (hu : u ≠ 0)
    (hW : Continuous (truncatedScaledPotential p P η)) :
    let L := Real.pi * η / 2
    let M := hillTransfer u hW (-L) L
    EqOn (hillComplexCoeffs u hW (-L)) (fun _ => (1, 0)) (Iic (-L)) ∧
    EqOn (hillComplexCoeffs u hW (-L)) (fun _ => (transferA u M, transferB u M)) (Ici L) := by
  dsimp only
  let L := Real.pi * η / 2
  constructor
  · intro x hx
    have hzero : EqOn (truncatedScaledPotential p P η) 0 (Iic (-L)) := by
      intro y hy
      have hLy : L ≤ -y := by simpa only [neg_neg] using neg_le_neg (mem_Iic.mp hy)
      exact truncatedScaledPotential_eq_zero (hLy.trans (neg_le_abs y))
    exact (hill_complex_coeffs_eq_of_eqOn_zero hW hu (convex_Iic _) hzero hx
      (mem_Iic.mpr le_rfl)).trans (hill_complex_coeffs_initial hW hu)
  · intro x hx
    have hzero : EqOn (truncatedScaledPotential p P η) 0 (Ici L) := by
      intro y hy
      exact truncatedScaledPotential_eq_zero ((mem_Ici.mp hy).trans (le_abs_self y))
    exact (hill_complex_coeffs_eq_of_eqOn_zero hW hu (convex_Ici _) hzero hx
      (mem_Ici.mpr le_rfl)).trans (hill_complex_coeffs_eq_transfer hW hu)

/-- For a continuous profile vanishing at both quarter-period endpoints, the outgoing
amplitudes on the truncated pulse's right tail are those of `pulseHillTransfer`. -/
theorem pulse_hill_complex_coeffs (hu : u ≠ 0) (hp : 1 < p) (hη : 0 < η)
    (hP : Continuous P) (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) :
    let L := Real.pi * η / 2
    let hW := continuous_truncatedScaledPotential_of_endpoint_zeros hp hη hP hleft hright
    let M := pulseHillTransfer u hp hη hP hleft hright
    EqOn (hillComplexCoeffs u hW (-L)) (fun _ => (1, 0)) (Iic (-L)) ∧
    EqOn (hillComplexCoeffs u hW (-L)) (fun _ => (transferA u M, transferB u M)) (Ici L) :=
  truncated_pulse_hill_complex_coeffs hu _

/-- On the closed normalized oscillator pulse, the truncated trajectory solves the equation
with the original scaled oscillator potential, including at the two endpoints. -/
theorem hasDerivAt_hillComplexVelocity_on_oscillator_pulse
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
    (ht : t ∈ Icc (-(Real.pi * η / 2)) (Real.pi * η / 2)) :
    let hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
    HasDerivAt (hillComplexVelocity u hW (-(Real.pi * η / 2)))
      (-(((u : ℂ) ^ 2 + oscillatorZeroPotential p P η t) *
        hillComplexPosition u hW (-(Real.pi * η / 2)) t)) t := by
  have hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have heq := eqOn_truncatedScaledPotential_oscillatorZeroPotential
    hp hp₁ hη hscale hP hv hP₀ hv₀ hleast ht
  simpa only [heq] using
    (hasDerivAt_hillComplexVelocity (u := u) (a := -(Real.pi * η / 2)) (t := t) hW)

/-- The normalized oscillator pulse has the incoming state `(1, 0)` and the outgoing
state given by its Hill transfer on the respective closed free tails. -/
theorem oscillator_pulse_hill_complex_coeffs (hu : u ≠ 0)
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) :
    let L := Real.pi * η / 2
    let hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
    let M := hillTransfer u hW (-L) L
    EqOn (hillComplexCoeffs u hW (-L)) (fun _ => (1, 0)) (Iic (-L)) ∧
    EqOn (hillComplexCoeffs u hW (-L)) (fun _ => (transferA u M, transferB u M)) (Ici L) :=
  truncated_pulse_hill_complex_coeffs hu _

end NLW
