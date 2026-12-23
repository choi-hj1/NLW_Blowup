module

public import NLW.Oscillator.PulseHighTransfer
public import NLW.Oscillator.PhaseArgument

import NLW.Oscillator.HillStability
import NLW.Oscillator.LowTransferSmooth
import NLW.Oscillator.Symmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real period transfer in frequency-normalized phase coordinates -/

public section

open scoped ContDiff Matrix

namespace NLW

variable {W : ℝ → ℝ} {u a b T : ℝ}

/-- At nonzero frequency, the Hill transfer from `a` to `b` in coordinates
consisting of position and velocity divided by frequency. -/
@[expose] noncomputable def normalizedHillTransfer (u : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, u⁻¹] * hillFundamentalMatrix u hW a b * !![1, 0; 0, u]

/-- The transfer advances the normalized data of the actual global Hill solution. -/
theorem normalized_hill_transfer_mulVec (hW : Continuous W) (z : ℝ × ℝ) :
    let Y := hillSolution u hW a (z.1, u * z.2)
    normalizedHillTransfer u hW a b *ᵥ ![z.1, z.2] =
      ![(Y b).1, (Y b).2 / u] := by
  have hin : (!![1, 0; 0, u] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![z.1, z.2] =
      ![z.1, u * z.2] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [normalizedHillTransfer, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hin,
    hill_fundamental_matrix_mulVec hW (z.1, u * z.2) b]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]

private noncomputable def normalizedPhaseMatrix (u t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (u * t), Real.sin (u * t); -Real.sin (u * t), Real.cos (u * t)]

private noncomputable def rescaleRegularMatrix (u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 0 0, u * M 0 1; M 1 0 / u, M 1 1]

private theorem normalized_phase_matrix_mulVec (hu : u ≠ 0) (t : ℝ) (z : ℝ × ℝ) :
    normalizedPhaseMatrix u t *ᵥ ![z.1, z.2 / u] =
      ![(realTransferPhase u t z).1, (realTransferPhase u t z).2 / u] := by
  ext i
  fin_cases i <;>
    simp [normalizedPhaseMatrix, realTransferPhase, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, regularCos, regularSin_eq_sin_div hu] <;>
    field_simp [hu]

private theorem rescale_regular_matrix_mulVec (hu : u ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    rescaleRegularMatrix u M *ᵥ ![z.1, z.2 / u] =
      ![(M *ᵥ ![z.1, z.2]) 0, (M *ᵥ ![z.1, z.2]) 1 / u] := by
  -- The regular sine coefficient is divided by frequency in normalized phase data.
  ext i
  fin_cases i <;>
    simp [rescaleRegularMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hu]

private theorem normalized_phase_matrix_mul_neg (u t : ℝ) :
    normalizedPhaseMatrix u t * normalizedPhaseMatrix u (-t) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedPhaseMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← sq,
      Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq, mul_comm]

private theorem normalized_hill_transfer_mul_phase (hW : Continuous W) (hu : u ≠ 0) :
    normalizedHillTransfer u hW a b * normalizedPhaseMatrix u a =
      normalizedPhaseMatrix u b * rescaleRegularMatrix u (hillTransfer u hW a b) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let z : ℝ × ℝ := (v 0, u * v 1)
  have hz : ![z.1, z.2 / u] = v := by
    funext i
    fin_cases i <;> simp [z, hu]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hz,
    normalized_phase_matrix_mulVec hu, rescale_regular_matrix_mulVec hu]
  have hf := normalized_hill_transfer_mulVec (u := u) (a := a) (b := b) hW
    ((realTransferPhase u a z).1, (realTransferPhase u a z).2 / u)
  let Y := hillSolution u hW a (realTransferPhase u a z)
  simp only [mul_div_cancel₀ _ hu, Prod.eta] at hf
  change _ = ![(Y b).1, (Y b).2 / u] at hf
  rw [hf]
  have ht := hill_transfer_mulVec_hillSolution (u := u) (a := a) (b := b) hW z
  change _ = ![(realTransferCoords u b (Y b)).1, (realTransferCoords u b (Y b)).2] at ht
  rw [ht]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, normalized_phase_matrix_mulVec hu,
    real_transfer_phase_coords]

private theorem normalized_hill_transfer_eq_mul (hW : Continuous W) (hu : u ≠ 0) :
    normalizedHillTransfer u hW a b =
      normalizedPhaseMatrix u b * rescaleRegularMatrix u (hillTransfer u hW a b) *
        normalizedPhaseMatrix u (-a) := by
  rw [← normalized_hill_transfer_mul_phase hW hu, Matrix.mul_assoc,
    normalized_phase_matrix_mul_neg, Matrix.mul_one]

private theorem transfer_a_components (u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (transferA u M).re = (M 0 0 + M 1 1) / 2 ∧
      (transferA u M).im = (u * M 0 1 - M 1 0 / u) / 2 := by
  have h := two_mul_transfer_a u M
  constructor
  · have hr := congrArg Complex.re h
    simp [Complex.mul_re, ← Complex.ofReal_div] at hr
    linarith only [hr]
  · have hi := congrArg Complex.im h
    simp [Complex.mul_im, Complex.mul_re, ← Complex.ofReal_div] at hi
    linarith only [hi]

private theorem transfer_b_components (u : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (transferB u M).re = (M 0 0 - M 1 1) / 2 ∧
      (transferB u M).im = (u * M 0 1 + M 1 0 / u) / 2 := by
  have hdiv : (M 1 0 : ℂ) / ((u : ℂ) * Complex.I) =
      -((M 1 0 / u : ℝ) : ℂ) * Complex.I := by
    rw [div_mul_eq_div_div, Complex.div_I, ← Complex.ofReal_div, neg_mul]
  have hb : 2 * transferB u M = (M 0 0 : ℂ) - M 1 1 +
      (u : ℂ) * Complex.I * M 0 1 + ((M 1 0 / u : ℝ) : ℂ) * Complex.I := by
    rw [transferB, hdiv, neg_mul, sub_neg_eq_add]
    ring
  constructor
  · have hr := congrArg Complex.re hb
    simp [Complex.mul_re] at hr
    linarith only [hr]
  · have hi := congrArg Complex.im hb
    simp [Complex.mul_im, Complex.mul_re] at hi
    linarith only [hi]

private theorem normalized_phase_mul_regular_mul_phase (u T : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let A := Complex.exp (((2 * (u * T) : ℝ) : ℂ) * Complex.I) * transferA u M
    let B := transferB u M
    normalizedPhaseMatrix u T * rescaleRegularMatrix u M * normalizedPhaseMatrix u T =
      !![A.re + B.re, A.im + B.im; -A.im + B.im, A.re - B.re] := by
  obtain ⟨har, hai⟩ := transfer_a_components u M
  obtain ⟨hbr, hbi⟩ := transfer_b_components u M
  have htrig := Real.cos_sq_add_sin_sq (u * T)
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [rescaleRegularMatrix, normalizedPhaseMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_two_mul',
      Real.sin_two_mul, har, hai, hbr, hbi]
  · linear_combination ((M 0 0 - M 1 1) / 2) * htrig
  · linear_combination ((u * M 0 1 + M 1 0 / u) / 2) * htrig
  · linear_combination ((u * M 0 1 + M 1 0 / u) / 2) * htrig
  · linear_combination ((M 1 1 - M 0 0) / 2) * htrig

/-- At opposite endpoints only the transmitted amplitude acquires the travel phase.
The reflected amplitude contributes its real part to the diagonal difference and
its imaginary part to the sum of the off-diagonal entries. -/
theorem normalized_hill_transfer_eq_amplitudes (hW : Continuous W) (hu : u ≠ 0) :
    let M := hillTransfer u hW (-T) T
    let A := Complex.exp (((2 * (u * T) : ℝ) : ℂ) * Complex.I) * transferA u M
    let B := transferB u M
    normalizedHillTransfer u hW (-T) T =
      !![A.re + B.re, A.im + B.im; -A.im + B.im, A.re - B.re] := by
  rw [normalized_hill_transfer_eq_mul hW hu, neg_neg]
  exact normalized_phase_mul_regular_mul_phase u T _

variable {p : ℕ} {P : ℝ → ℝ} {η : ℝ}
variable (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
  (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0)

/-- The real one-period transfer of the pulse in the normalized position and velocity
coordinates, from the left quarter-period endpoint to the right endpoint. -/
@[expose] noncomputable def pulsePeriodTransfer (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  normalizedHillTransfer u
    (continuous_truncatedScaledPotential_of_endpoint_zeros hp hη hP hleft hright)
    (-(Real.pi * η / 2)) (Real.pi * η / 2)

/-- The entries of the real period transfer in terms of the two traveling amplitudes. -/
theorem pulse_period_transfer_eq_amplitudes (hu : u ≠ 0) :
    let M := pulseHillTransfer u hp hη hP hleft hright
    let A := Complex.exp (((Real.pi * η * u : ℝ) : ℂ) * Complex.I) * transferA u M
    let B := transferB u M
    pulsePeriodTransfer hp hη hP hleft hright u =
      !![A.re + B.re, A.im + B.im; -A.im + B.im, A.re - B.re] := by
  have h := normalized_hill_transfer_eq_amplitudes (T := Real.pi * η / 2)
    (continuous_truncatedScaledPotential_of_endpoint_zeros hp hη hP hleft hright) hu
  dsimp only at h ⊢
  rw [show 2 * (u * (Real.pi * η / 2)) = Real.pi * η * u by ring] at h
  exact h

/-- Changing from angle to time dilated by `η` preserves the transfer in normalized
phase coordinates when the frequency and potential are rescaled accordingly. -/
theorem normalized_hill_transfer_rescale_time (hW : Continuous W) {k η : ℝ}
    (hk : k ≠ 0) (hη : η ≠ 0) :
    let hscaled : Continuous (fun t : ℝ => W (t / η) / η ^ 2) :=
      (hW.comp (continuous_id.div_const η)).div_const _
    normalizedHillTransfer (k / η) hscaled (η * a) (η * b) =
      normalizedHillTransfer k hW a b := by
  intro hscaled
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let z : ℝ × ℝ := (v 0, v 1)
  have hz : ![z.1, z.2] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hz, normalized_hill_transfer_mulVec, normalized_hill_transfer_mulVec]
  let Y := hillSolution k hW a (z.1, k * z.2)
  let X := hillPosition k hW a (z.1, k * z.2)
  let V := hillVelocity k hW a (z.1, k * z.2)
  have hX (t : ℝ) : HasDerivAt (fun s => X (s / η)) (V (t / η) / η) t := by
    simpa only [Function.comp_def, mul_one_div] using
      (hasDerivAt_hillPosition hW (z.1, k * z.2) (t / η)).comp t
        ((hasDerivAt_id' t).div_const η)
  have hV (t : ℝ) : HasDerivAt (fun s => V (s / η) / η)
      (-(((k / η) ^ 2 + W (t / η) / η ^ 2) * X (t / η))) t := by
    have h := ((hasDerivAt_hillVelocity (u := k) (a := a) hW (z.1, k * z.2) (t / η)).comp t
      ((hasDerivAt_id' t).div_const η)).div_const η
    refine h.congr_deriv ?_
    change -((k ^ 2 + W (t / η)) * X (t / η)) * (1 / η) / η = _
    field_simp [hη]
  have hsol := eq_hill_solution_of_hasDerivAt (a := η * a) hscaled hX hV
  have ha : η * a / η = a := by rw [mul_comm, mul_div_cancel_right₀ _ hη]
  have hb : η * b / η = b := by rw [mul_comm, mul_div_cancel_right₀ _ hη]
  have hinit : (X (η * a / η), V (η * a / η) / η) = (z.1, (k / η) * z.2) := by
    rw [ha]
    simp only [X, V, hill_position_initial, hill_velocity_initial, mul_div_right_comm]
  rw [hinit] at hsol
  have hfinal := congrFun hsol (η * b)
  change (X (η * b / η), V (η * b / η) / η) =
    hillSolution (k / η) hscaled (η * a) (z.1, (k / η) * z.2) (η * b) at hfinal
  change ![_, _] = ![(Y b).1, (Y b).2 / k]
  rw [← hfinal, hb]
  have hdiv : V b / η / (k / η) = V b / k := by field_simp [hk, hη]
  rw [hdiv]
  rfl

/-- The pulse period transfer is the transfer of the original angle equation
with potential `p * P^(p-1)`. The normalized velocities agree under time dilation. -/
theorem pulse_period_transfer_eq_angle {k : ℝ} (hk : k ≠ 0) :
    let hV : Continuous (fun t => (p : ℝ) * P t ^ (p - 1)) :=
      continuous_const.mul (hP.pow _)
    pulsePeriodTransfer hp hη hP hleft hright (k / η) =
      normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2) := by
  intro hV
  let T := Real.pi * η / 2
  let hZ := continuous_oscillatorZeroPotential (p := p) (η := η) hP
  let hW := continuous_truncatedScaledPotential_of_endpoint_zeros hp hη hP hleft hright
  have hT : 0 ≤ T := div_nonneg (mul_nonneg Real.pi_pos.le hη.le) zero_le_two
  have hu := div_ne_zero hk hη.ne'
  have hM : hillTransfer (k / η) hW (-T) T = hillTransfer (k / η) hZ (-T) T :=
    hill_transfer_eq_of_eqOn hW hZ ((neg_nonpos.mpr hT).trans hT)
      (truncatedScaledPotential_eqOn_oscillatorZeroPotential hp hη hleft hright)
  change normalizedHillTransfer (k / η) hW (-T) T = _
  rw [normalized_hill_transfer_eq_mul hW hu, hM, ← normalized_hill_transfer_eq_mul hZ hu]
  have h := normalized_hill_transfer_rescale_time (a := -(Real.pi / 2))
    (b := Real.pi / 2) hV hk hη.ne'
  change normalizedHillTransfer (k / η) hZ (η * -(Real.pi / 2)) (η * (Real.pi / 2)) = _ at h
  rw [mul_neg, show η * (Real.pi / 2) = T by dsimp only [T]; ring] at h
  exact h

/-- For an even pulse and a real phase lift `φ` of the transmitted coefficient,
the integer center equation gives the diagonal sign and the reflected imaginary part
gives both off-diagonal entries. -/
theorem pulse_period_transfer_at_center (hu : u ≠ 0) (heven : Function.Even P)
    {φ : ℝ} {n : ℕ}
    (hphase : let A := transferA u (pulseHillTransfer u hp hη hP hleft hright)
      A = (‖A‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    (hcenter : η * u + φ / Real.pi = n) :
    let B := transferB u (pulseHillTransfer u hp hη hP hleft hright)
    let τ := (-1 : ℝ) ^ n
    pulsePeriodTransfer hp hη hP hleft hright u =
      !![τ * Real.sqrt (1 + ‖B‖ ^ 2), B.im; B.im, τ * Real.sqrt (1 + ‖B‖ ^ 2)] := by
  let M := pulseHillTransfer u hp hη hP hleft hright
  let A := transferA u M
  let B := transferB u M
  have hdet : M.det = 1 := det_pulse_hill_transfer hp hη hP hleft hright
  have hnorm : ‖A‖ = Real.sqrt (1 + ‖B‖ ^ 2) := by
    have hs : 1 + ‖B‖ ^ 2 = ‖A‖ ^ 2 := by
      linarith only [transfer_norm_sq_sub hu hdet]
    rw [hs, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  obtain ⟨r, hr⟩ := transfer_b_mem_imaginary_of_reflection u hdet
    (pulse_hill_transfer_reflection hp hη hP hleft hright heven)
  have hbre : B.re = 0 := by
    change B = Complex.I * (r : ℂ) at hr
    rw [hr]
    simp [Complex.mul_re]
  have hangle : Real.pi * η * u + φ = n * Real.pi := by
    have h := congrArg (fun t : ℝ => t * Real.pi) hcenter
    simp only [add_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at h
    linarith only [h]
  have hexp : Complex.exp (((Real.pi * η * u : ℝ) : ℂ) * Complex.I) * A =
      (((-1 : ℝ) ^ n * ‖A‖ : ℝ) : ℂ) := by
    change A = (‖A‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) at hphase
    nth_rw 1 [hphase]
    rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hangle]
    push_cast
    rw [mul_assoc, Complex.exp_natCast_mul, Complex.exp_pi_mul_I, mul_comm]
  have h := pulse_period_transfer_eq_amplitudes hp hη hP hleft hright hu
  change pulsePeriodTransfer hp hη hP hleft hright u =
    !![_, _; _, _] at h
  rw [hexp, hbre, Complex.ofReal_re, Complex.ofReal_im, add_zero, zero_add, neg_zero,
    sub_zero, hnorm] at h
  simpa only [zero_add] using h

/-- The real Hill potential of the odd-power oscillator has period π when the
oscillator starts at zero velocity and vanishes at the right quarter-period. -/
theorem oscillator_hill_potential_periodic {v : ℝ → ℝ}
    (hodd : Odd p) (hdP : ∀ t, HasDerivAt P (v t) t)
    (hdv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (hv₀ : v 0 = 0)
    (hright : P (Real.pi / 2) = 0) :
    Function.Periodic (fun t => (p : ℝ) * P t ^ (p - 1)) Real.pi := by
  have hanti := oscillator_antiperiodic hdP hdv hodd hv₀ hright
  rw [show 2 * (Real.pi / 2) = Real.pi by ring] at hanti
  have heven : Even (p - 1) := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by rw [hm, Nat.add_sub_cancel, two_mul]⟩
  intro t
  change (p : ℝ) * P (t + Real.pi) ^ (p - 1) = (p : ℝ) * P t ^ (p - 1)
  rw [hanti t, heven.neg_pow]

/-- At an integer center of the integral phase index, the actual angle transfer has the signed
diagonal of (A.25) and the same reflected entry in both off-diagonals. -/
theorem oscillator_period_transfer_at_phase_center {v : ℝ → ℝ} {k : ℝ} {n : ℕ}
    (hodd : Odd p) (hp : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hdP : ∀ t, HasDerivAt P (v t) t) (hdv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
    (hk : 0 < k)
    (hcenter :
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
      let hends := oscillator_zero_at_quarter_period_endpoints hodd hp hη hscale
        hdP hdv hP₀ hv₀ hleast
      let A := fun u => transferA u (pulseHillTransfer u hp hη hPc hends.1 hends.2)
      k + phaseArgument A (k / η) / Real.pi = n) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
    let hends := oscillator_zero_at_quarter_period_endpoints hodd hp hη hscale
      hdP hdv hP₀ hv₀ hleast
    let hV : Continuous (fun t => (p : ℝ) * P t ^ (p - 1)) :=
      continuous_const.mul (hPc.pow _)
    let u := k / η
    let B := transferB u (pulseHillTransfer u hp hη hPc hends.1 hends.2)
    let τ := (-1 : ℝ) ^ n
    normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2) =
      !![τ * Real.sqrt (1 + ‖B‖ ^ 2), B.im; B.im, τ * Real.sqrt (1 + ‖B‖ ^ 2)] := by
  intro hPc hends hV u B τ
  let A := fun w => transferA w (pulseHillTransfer w hp hη hPc hends.1 hends.2)
  obtain ⟨hA, _, hzero, _⟩ := contDiff_pulse_transferA_and_transferB
    hodd hp hη hscale hdP hdv hP₀ hv₀ hleast
  change ContDiff ℝ ∞ A at hA
  change A 0 = -1 at hzero
  have hnz (w : ℝ) : A w ≠ 0 := by
    by_cases hw : w = 0
    · subst w
      rw [hzero]
      norm_num
    · have hn := transfer_norm_sq_sub hw
        (det_pulse_hill_transfer (u := w) hp hη hPc hends.1 hends.2)
      change ‖A w‖ ^ 2 - ‖transferB w (pulseHillTransfer w hp hη hPc hends.1 hends.2)‖ ^ 2 =
        1 at hn
      intro hz
      rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hn
      linarith only [hn, sq_nonneg ‖transferB w (pulseHillTransfer w hp hη hPc hends.1 hends.2)‖]
  have hphase := exp_phaseArgument_eq_div_norm (hA.of_le (by simp)) hnz hzero u
  have hphase' : A u = (‖A u‖ : ℂ) * Complex.exp ((phaseArgument A u : ℂ) * Complex.I) := by
    rw [hphase, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (hnz u)))]
  have hc : η * u + phaseArgument A u / Real.pi = n := by
    change k + phaseArgument A u / Real.pi = n at hcenter
    rw [show η * u = k by dsimp only [u]; field_simp [hη.ne']]
    exact hcenter
  rw [← pulse_period_transfer_eq_angle hp hη hPc hends.1 hends.2 hk.ne']
  exact pulse_period_transfer_at_center hp hη hPc hends.1 hends.2
    (div_ne_zero hk.ne' hη.ne') (oscillator_even hdP hdv hv₀) hphase' hc

end NLW
