module

public import NLW.Oscillator.HillFundamental
public import NLW.Oscillator.TransferSolution
public import NLW.Oscillator.PulseTheorem
public import NLW.Oscillator.ZeroTransfer

import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Hill transfer in regular free coordinates

The initial data are the two free modes evaluated at the incoming endpoint.
Their Hill evolutions give a real transfer that also works at zero frequency.
For nonzero frequency a constant change of basis gives the traveling coefficients.
-/

public section

open Set
open scoped Matrix ComplexConjugate

namespace NLW

/-- Evolve the two regular free modes from time `a` and read their regular free
coefficients at time `b`. These outgoing coefficients are the columns. -/
@[expose] noncomputable def hillTransfer (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p := realTransferPhase u a (1, 0)
  let q := realTransferPhase u a (0, 1)
  realSolutionTransfer u b (hillPosition u hW a p) (hillVelocity u hW a p)
    (hillPosition u hW a q) (hillVelocity u hW a q)

variable {W : ℝ → ℝ} {u a b c T : ℝ}

private theorem isHillSolutionOn_hillSolution (hW : Continuous W) (p : ℝ × ℝ) (s : Set ℝ) :
    IsHillSolutionOn (fun t => u ^ 2 + W t) s
      (hillPosition u hW a p) (hillVelocity u hW a p) :=
  ⟨fun t _ => hasDerivAt_hillPosition hW p t, fun t _ => hasDerivAt_hillVelocity hW p t⟩

private theorem hill_transfer_initial_coords (hW : Continuous W) (p : ℝ × ℝ) :
    realTransferCoords u a
      (hillPosition u hW a (realTransferPhase u a p) a,
        hillVelocity u hW a (realTransferPhase u a p) a) = p := by
  simp only [hill_position_initial, hill_velocity_initial, Prod.eta, real_transfer_coords_phase]

/-- The transfer over a zero-length interval is the identity in regular coordinates. -/
@[simp] theorem hill_transfer_initial (hW : Continuous W) :
    hillTransfer u hW a a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hillTransfer, realSolutionTransfer]

/-- The regular transfer has determinant one at all real frequencies and endpoints. -/
@[simp] theorem det_hill_transfer (hW : Continuous W) :
    (hillTransfer u hW a b).det = 1 := by
  let p := realTransferPhase u a (1, 0)
  let q := realTransferPhase u a (0, 1)
  have hw := hill_wronskian_conserved (hasDerivAt_hillPosition (u := u) (a := a) hW p)
    (hasDerivAt_hillVelocity hW p) (hasDerivAt_hillPosition (a := a) hW q)
    (hasDerivAt_hillVelocity hW q) b a
  rw [mul_comm (hillPosition u hW a q b), mul_comm (hillPosition u hW a q a)] at hw
  unfold hillTransfer
  rw [det_real_solution_transfer_eq_wronskian, hw,
    ← det_real_solution_transfer_eq_wronskian u a]
  change (hillTransfer u hW a a).det = 1
  rw [hill_transfer_initial, Matrix.det_one]

/-- The regular transfer gives the outgoing free coefficients of any solution
of the Hill system on the interval, given its incoming free coefficients. -/
theorem hill_transfer_mulVec (hW : Continuous W) (hab : a ≤ b) {X V : ℝ → ℝ}
    (h : IsHillSolutionOn (fun t => u ^ 2 + W t) (Icc a b) X V) :
    let p := realTransferCoords u a (X a, V a)
    let r := realTransferCoords u b (X b, V b)
    hillTransfer u hW a b *ᵥ ![p.1, p.2] = ![r.1, r.2] := by
  unfold hillTransfer
  exact real_solution_transfer_mulVec hab (isHillSolutionOn_hillSolution hW _ _)
    (isHillSolutionOn_hillSolution hW _ _) h
    (hill_transfer_initial_coords hW (1, 0)) (hill_transfer_initial_coords hW (0, 1))

private theorem hill_transfer_mul_of_le (hW : Continuous W) (hbc : b ≤ c) :
    hillTransfer u hW b c * hillTransfer u hW a b = hillTransfer u hW a c := by
  unfold hillTransfer
  exact real_solution_transfer_mul hbc (isHillSolutionOn_hillSolution hW _ _)
    (isHillSolutionOn_hillSolution hW _ _) (isHillSolutionOn_hillSolution hW _ _)
    (isHillSolutionOn_hillSolution hW _ _)
    (hill_transfer_initial_coords hW (1, 0)) (hill_transfer_initial_coords hW (0, 1))

/-- Evolving back from the outgoing endpoint inverts the regular transfer. -/
@[simp] theorem hill_transfer_round_trip (hW : Continuous W) :
    hillTransfer u hW b a * hillTransfer u hW a b = 1 := by
  rcases le_total b a with hba | hab
  · rw [hill_transfer_mul_of_le hW hba, hill_transfer_initial]
  · apply mul_eq_one_comm.mp
    rw [hill_transfer_mul_of_le hW hab, hill_transfer_initial]

/-- Regular transfers compose through any intermediate time. -/
theorem hill_transfer_mul (hW : Continuous W) :
    hillTransfer u hW b c * hillTransfer u hW a b = hillTransfer u hW a c := by
  rcases le_total b c with hbc | hcb
  · exact hill_transfer_mul_of_le hW hbc
  · rw [← hill_transfer_mul_of_le (u := u) (a := a) hW hcb, ← Matrix.mul_assoc,
      hill_transfer_round_trip, Matrix.one_mul]

/-- The matrix evolves an arbitrary vector of initial regular coefficients
to the outgoing regular coefficients at any real time. -/
theorem hill_transfer_mulVec_hillSolution (hW : Continuous W) (z : ℝ × ℝ) :
    let r := realTransferCoords u b (hillSolution u hW a (realTransferPhase u a z) b)
    hillTransfer u hW a b *ᵥ ![z.1, z.2] = ![r.1, r.2] := by
  let p := realTransferPhase u a z
  let X := hillPosition u hW a p
  let V := hillVelocity u hW a p
  let r := realTransferCoords u b (X b, V b)
  change hillTransfer u hW a b *ᵥ ![z.1, z.2] = ![r.1, r.2]
  have hinit := hill_transfer_initial_coords (u := u) (a := a) hW z
  rcases le_total a b with hab | hba
  · have h := hill_transfer_mulVec hW hab (isHillSolutionOn_hillSolution (u := u) (a := a) hW p _)
    dsimp only at h
    rw [hinit] at h
    exact h
  · have h := hill_transfer_mulVec hW hba (isHillSolutionOn_hillSolution (u := u) (a := a) hW p _)
    dsimp only at h
    rw [hinit] at h
    rw [← h, Matrix.mulVec_mulVec, hill_transfer_round_trip, Matrix.one_mulVec]

/-- Each column, as a function of the outgoing time, solves the regular
coefficient equation with the perturbation generator. -/
theorem hasDerivAt_hillTransfer_column (hW : Continuous W) (j : Fin 2) :
    HasDerivAt (fun t => (hillTransfer u hW a t 0 j, hillTransfer u hW a t 1 j))
      (realTransferGenerator u b (W b) (hillTransfer u hW a b 0 j, hillTransfer u hW a b 1 j)) b := by
  fin_cases j
  · exact hasDerivAt_realTransferCoords (hasDerivAt_hillPosition hW (realTransferPhase u a (1, 0)) b)
      (hasDerivAt_hillVelocity hW (realTransferPhase u a (1, 0)) b)
  · exact hasDerivAt_realTransferCoords (hasDerivAt_hillPosition hW (realTransferPhase u a (0, 1)) b)
      (hasDerivAt_hillVelocity hW (realTransferPhase u a (0, 1)) b)

private theorem hill_solution_neg_freq (hW : Continuous W) (r : ℝ × ℝ) :
    hillSolution (-u) hW a r = hillSolution u hW a r := by
  have h : ∀ t, HasDerivAt (hillSolution (-u) hW a r)
      (hillGenerator u (W t) (hillSolution (-u) hW a r t)) t := by
    intro t
    simpa only [hill_generator_apply, neg_sq] using
      hasDerivAt_hillSolution (u := -u) (a := a) hW r t
  simpa only [hill_solution_initial] using eq_hill_solution (a := a) hW h

/-- The regular transfer is an even function of frequency. -/
theorem hill_transfer_even (hW : Continuous W) : Function.Even (fun u => hillTransfer u hW a b) := by
  intro u
  simp only [hillTransfer, realSolutionTransfer, realTransferCoords, hillPosition, hillVelocity,
    realTransferPhase, regularCos_even a u, regularCos_even b u, regularSin_even a u,
    regularSin_even b u, neg_sq, hill_solution_neg_freq]

/-- Reflection in the origin conjugates a centered transfer to its inverse
when the potential is even on the transfer interval. -/
theorem hill_transfer_reflection (hW : Continuous W) (hT : 0 ≤ T)
    (heven : ∀ t ∈ Icc (-T) T, W (-t) = W t) :
    transferReflection * hillTransfer u hW (-T) T * transferReflection =
      (hillTransfer u hW (-T) T)⁻¹ := by
  unfold hillTransfer
  exact real_solution_transfer_reflection hT (isHillSolutionOn_hillSolution hW _ _)
    (isHillSolutionOn_hillSolution hW _ _)
    (hill_transfer_initial_coords hW (1, 0)) (hill_transfer_initial_coords hW (0, 1)) heven

/-- The diagonal entries of a centered transfer for an even potential coincide. -/
theorem hill_transfer_diagonal_eq (hW : Continuous W) (hT : 0 ≤ T)
    (heven : ∀ t ∈ Icc (-T) T, W (-t) = W t) :
    hillTransfer u hW (-T) T 0 0 = hillTransfer u hW (-T) T 1 1 :=
  transfer_diagonal_eq_of_reflection (det_hill_transfer hW) (hill_transfer_reflection hW hT heven)

/-- The traveling transfer has conjugate-paired entries at nonzero frequency. -/
theorem hill_complex_transfer_eq (hW : Continuous W) (hu : u ≠ 0) :
    let M := hillTransfer u hW a b
    complexTransfer u M =
      !![transferA u M, conj (transferB u M); transferB u M, conj (transferA u M)] :=
  complex_transfer_eq hu _

/-- The transfer in traveling coordinates has determinant one at nonzero frequency. -/
theorem det_hill_complex_transfer (hW : Continuous W) (hu : u ≠ 0) :
    (complexTransfer u (hillTransfer u hW a b)).det = 1 := by
  rw [det_complex_transfer hu, det_hill_transfer, Complex.ofReal_one]

/-- The squared modulus of the transmitted entry exceeds that of the reflected
entry by one. -/
theorem hill_complex_transfer_norm_sq_sub (hW : Continuous W) (hu : u ≠ 0) :
    let M := complexTransfer u (hillTransfer u hW a b)
    ‖M 0 0‖ ^ 2 - ‖M 1 0‖ ^ 2 = 1 := by
  dsimp only
  rw [hill_complex_transfer_eq hW hu]
  exact transfer_norm_sq_sub hu (det_hill_transfer hW)

/-- For an even potential the reflected traveling entry belongs to the imaginary axis. -/
theorem hill_complex_transfer_b_mem_imaginary (hW : Continuous W) (hu : u ≠ 0)
    (hT : 0 ≤ T) (heven : ∀ t ∈ Icc (-T) T, W (-t) = W t) :
    ∃ r : ℝ, complexTransfer u (hillTransfer u hW (-T) T) 1 0 = Complex.I * (r : ℂ) := by
  rw [hill_complex_transfer_eq hW hu]
  exact transfer_b_mem_imaginary_of_reflection u
    (det_hill_transfer hW) (hill_transfer_reflection hW hT heven)

variable {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}

private theorem pulse_endpoint_div (hη : 0 < η) :
    (Real.pi * η / 2) / η = Real.pi / 2 := by
  field_simp [hη.ne']

private theorem scaled_profile_zero_at_boundary (hη : 0 < η)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0)
    {t : ℝ} (ht : |t| = Real.pi * η / 2) : P (t / η) = 0 := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    rwa [ht, pulse_endpoint_div hη]
  · rw [abs_of_nonpos h] at ht
    rw [show t = -(Real.pi * η / 2) by rw [← ht, neg_neg], neg_div, pulse_endpoint_div hη]
    exact hleft

/-- Continuity of the zero-extended pulse follows from continuity of the
profile and its vanishing at the two quarter-period endpoints. -/
theorem continuous_truncatedScaledPotential_of_endpoint_zeros
    (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) :
    Continuous (truncatedScaledPotential p P η) := by
  have hraw : Continuous (fun t : ℝ => (p : ℝ) * P (t / η) ^ (p - 1) / η ^ 2) :=
    (continuous_const.mul ((hP.comp (continuous_id.div_const η)).pow _)).div_const _
  unfold truncatedScaledPotential
  apply hraw.if _ continuous_const
  intro t ht
  rw [scaled_profile_zero_at_boundary hη hleft hright
    (frontier_lt_subset_eq continuous_abs continuous_const ht),
    zero_pow (Nat.sub_ne_zero_of_lt hp), mul_zero, zero_div]

/-- The transfer of the actual truncated pulse from the left quarter-period
endpoint to the right quarter-period endpoint in scaled time. -/
@[expose] noncomputable def pulseHillTransfer (u : ℝ)
    (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  hillTransfer u (continuous_truncatedScaledPotential_of_endpoint_zeros hp hη hP hleft hright)
    (-(Real.pi * η / 2)) (Real.pi * η / 2)

/-- The actual truncated pulse has unit transfer determinant at every frequency. -/
@[simp] theorem det_pulse_hill_transfer (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) :
    (pulseHillTransfer u hp hη hP hleft hright).det = 1 :=
  det_hill_transfer _

/-- An even pulse profile gives a transfer conjugate to its inverse by reflection. -/
theorem pulse_hill_transfer_reflection (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) (heven : Function.Even P) :
    transferReflection * pulseHillTransfer u hp hη hP hleft hright * transferReflection =
      (pulseHillTransfer u hp hη hP hleft hright)⁻¹ := by
  unfold pulseHillTransfer
  apply hill_transfer_reflection _ (div_pos (mul_pos Real.pi_pos hη) zero_lt_two).le
  intro t _
  simp only [truncatedScaledPotential, abs_neg, neg_div, heven (t / η)]

/-- The truncated pulse agrees with the untruncated scaled oscillator
potential on the closed transfer interval, including its endpoints. -/
theorem truncatedScaledPotential_eqOn_oscillatorZeroPotential
    (hp : 1 < p) (hη : 0 < η)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) :
    EqOn (truncatedScaledPotential p P η) (oscillatorZeroPotential p P η)
      (Icc (-(Real.pi * η / 2)) (Real.pi * η / 2)) := by
  intro t ht
  rcases (abs_le.mpr ht).eq_or_lt with heq | hlt
  · rw [truncatedScaledPotential_eq_zero heq.ge, oscillatorZeroPotential,
      scaled_profile_zero_at_boundary hη hleft hright heq,
      zero_pow (Nat.sub_ne_zero_of_lt hp), mul_zero, zero_div]
  · exact truncatedScaledPotential_eq_of_abs_lt hlt

/-- The actual pulse matrix at zero frequency is the affine shear obtained
from the translation and scaling modes of the oscillator. -/
theorem pulse_hill_transfer_zero
    (hp : 1 < p) (hη : 0 < η) (hP : ∀ θ, HasDerivAt P (v θ) θ)
    (hv : ∀ θ, HasDerivAt v (-(P θ ^ p)) θ)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0)
    (hvleft : v (-(Real.pi / 2)) = -v (Real.pi / 2)) (hvright : v (Real.pi / 2) ≠ 0) :
    pulseHillTransfer 0 hp hη (continuous_iff_continuousAt.mpr fun θ => (hP θ).continuousAt)
      hleft hright =
    !![-1, Real.pi * η * oscillatorAlpha p / (1 + oscillatorAlpha p); 0, -1] := by
  let L := Real.pi * η / 2
  let hW := continuous_truncatedScaledPotential_of_endpoint_zeros hp hη
    (continuous_iff_continuousAt.mpr fun θ => (hP θ).continuousAt) hleft hright
  have hL : 0 ≤ L := (div_pos (mul_pos Real.pi_pos hη) zero_lt_two).le
  change hillTransfer 0 hW (-L) L = _
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  let r := realTransferPhase 0 (-L) (z 0, z 1)
  let X := hillPosition 0 hW (-L) r
  let V := hillVelocity 0 hW (-L) r
  have hsol : IsHillSolutionOn (fun t => (0 : ℝ) ^ 2 + truncatedScaledPotential p P η t)
      (Icc (-L) L) X V := isHillSolutionOn_hillSolution hW r _
  have hraw := oscillator_zero_transfer hp hη hP hv hleft hright hvleft hvright
    hsol.hasDeriv_position (fun t ht => by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
        truncatedScaledPotential_eqOn_oscillatorZeroPotential hp hη hleft hright ht] using
        hsol.hasDeriv_velocity t ht)
  have hinit : realTransferCoords 0 (-L) (X (-L), V (-L)) = (z 0, z 1) :=
    hill_transfer_initial_coords hW (z 0, z 1)
  have hvec : ![z 0, z 1] = z := by
    funext i
    fin_cases i <;> rfl
  have hreal := hill_transfer_mulVec hW ((neg_nonpos.mpr hL).trans hL) hsol
  dsimp only at hreal
  rw [hinit, hvec] at hreal
  have hcoords (t : ℝ) :
      realTransferCoords 0 t (X t, V t) = (X t - t * V t, V t) := by
    simp [realTransferCoords]
  rw [hcoords] at hreal
  rw [hcoords] at hinit
  change ![X L - L * V L, V L] = _ *ᵥ
    ![X (-L) - (-L) * V (-L), V (-L)] at hraw
  have hfirst : X (-L) - (-L) * V (-L) = z 0 := congrArg Prod.fst hinit
  have hsecond : V (-L) = z 1 := congrArg Prod.snd hinit
  rw [hfirst, hsecond, hvec] at hraw
  exact hreal.trans hraw

end NLW
