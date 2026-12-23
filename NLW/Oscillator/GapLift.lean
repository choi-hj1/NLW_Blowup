module

public import NLW.Oscillator.GapCenters
public import NLW.Oscillator.PhaseArgument
public import NLW.Oscillator.PulseHighTransfer

import NLW.Oscillator.LowTransferSmooth
import NLW.Oscillator.TransferLemma

/-! # The phase index of the actual oscillator pulse

The traveling transfer extends smoothly through frequency zero. Its nonvanishing
transmitted coefficient defines an integral phase and selects positive gap centers.
-/

public section

namespace NLW

/-- At an integer phase index, the free endpoint phase times the unit transmitted
coefficient is the sign of that label. -/
theorem exp_mul_div_norm_eq_neg_one_pow_of_phase_index_eq
    {a : ℝ → ℂ} (ha : ContDiff ℝ 1 a) (hnz : ∀ u, a u ≠ 0) (hzero : a 0 = -1)
    {η k : ℝ} {n : ℕ} (hk : k + phaseArgument a (k / η) / Real.pi = n) :
    Complex.exp ((Real.pi * k : ℝ) * Complex.I) *
      (a (k / η) / (‖a (k / η)‖ : ℂ)) = (-1 : ℂ) ^ n := by
  have hphase : Real.pi * k + phaseArgument a (k / η) = (n : ℝ) * Real.pi := by
    have h := congrArg (fun x : ℝ => x * Real.pi) hk
    rw [add_mul, div_mul_cancel₀ _ Real.pi_ne_zero, mul_comm k Real.pi] at h
    exact h
  calc
    _ = Complex.exp (((Real.pi * k + phaseArgument a (k / η) : ℝ) : ℂ) * Complex.I) := by
      rw [← exp_phaseArgument_eq_div_norm ha hnz hzero, Complex.ofReal_add,
        add_mul, Complex.exp_add]
    _ = (-1 : ℂ) ^ n := by
      rw [hphase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
        Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

/-- The actual transmitted coefficient is continuously differentiable on the entire
frequency line, starts at minus one, and has modulus at least one at every frequency. -/
theorem contDiff_one_pulse_transferA_and_one_le_norm
    {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) :
    let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
      hP hv hP₀ hv₀ hleast
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
    let a := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
    ContDiff ℝ 1 a ∧ a 0 = -1 ∧ ∀ u, 1 ≤ ‖a u‖ := by
  intro hends hPc a
  obtain ⟨ha, _, hzero, _⟩ :=
    contDiff_pulse_transferA_and_transferB hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  refine ⟨ha.of_le (by simp), hzero, ?_⟩
  intro u
  by_cases hu : u = 0
  · rw [hu, show a 0 = -1 from hzero, norm_neg, norm_one]
  · exact (pulse_hill_transfer_norm_a_bounds hu hp₁ hη hPc hends.1 hends.2).1

/-- For the normalized odd-power pulse, the derivative of the integral phase index
differs from one by at most `C / (π * η)` on nonnegative frequencies. At scales
above the absolute threshold, the index has uniform secant bounds and reaches
each integer label at least two at a unique positive frequency. -/
theorem exists_pulse_gap_lift :
    ∃ C > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η) (hlarge : η₀ ≤ η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
        let a := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
        let F := fun k => k + phaseArgument a (k / η) / Real.pi
        ContDiff ℝ 1 a ∧ a 0 = -1 ∧ (∀ u, 1 ≤ ‖a u‖) ∧
        Continuous F ∧ F 0 = 1 ∧
        (∀ k ≥ 0, |deriv F k - 1| ≤ C / (Real.pi * η)) ∧
        (∀ k ≥ 0, 1 / 2 ≤ deriv F k ∧ deriv F k ≤ 3 / 2) ∧
        (∀ x y, 0 ≤ x → x ≤ y →
          (y - x) / 2 ≤ F y - F x ∧ F y - F x ≤ (3 / 2) * (y - x)) ∧
        (∀ n : ℕ, 2 ≤ n → ∃! k : ℝ, 0 < k ∧ F k = n) ∧
        ∀ (n : ℕ) (k : ℝ), F k = n →
          Complex.exp ((Real.pi * k : ℝ) * Complex.I) *
            (a (k / η) / (‖a (k / η)‖ : ℂ)) = (-1 : ℂ) ^ n := by
  obtain ⟨C, _, _, hC, _, _, htransfer⟩ := exists_pulse_hill_transfer_bounds
  refine ⟨C, hC, 2 * C / Real.pi, div_pos (mul_pos zero_lt_two hC) Real.pi_pos, ?_⟩
  intro p P v η hp hp₃ hη hlarge hscale hP hv hP₀ hv₀ hleast hp₁ hends hPc a F
  obtain ⟨ha, hzero, hamp⟩ :=
    contDiff_one_pulse_transferA_and_one_le_norm hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hnz (u : ℝ) : a u ≠ 0 := by
    have h := hamp u
    change 1 ≤ ‖a u‖ at h
    intro heq
    rw [heq, norm_zero] at h
    exact (not_le_of_gt zero_lt_one) h
  have hbound (u : ℝ) (hu : 0 ≤ u) : ‖deriv a u‖ ≤ C := by
    have h := (htransfer hp hp₃ hη hscale hP hv hP₀ hv₀ hleast).2.2.2.2.1 u hu
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
  have hscale' : 2 * C ≤ Real.pi * η := by
    rw [mul_comm Real.pi η]
    exact (div_le_iff₀ Real.pi_pos).mp hlarge
  have hF : Continuous F :=
    (show Differentiable ℝ F from fun k =>
      (hasDerivAt_phase_index ha hnz η k).differentiableAt).continuous
  have hFzero : F 0 = 1 := by
    change 0 + phaseArgument a (0 / η) / Real.pi = 1
    rw [zero_div, phaseArgument_zero, zero_add, div_self Real.pi_ne_zero]
  have hderiv (k : ℝ) (hk : 0 ≤ k) : 1 / 2 ≤ deriv F k ∧ deriv F k ≤ 3 / 2 := by
    have hu := div_nonneg hk hη.le
    exact deriv_phase_index_bounds ha hnz hη hscale' (hamp _) (hbound _ hu)
  have hposderiv (k : ℝ) (hk : 0 < k) := hderiv k hk.le
  refine ⟨ha, hzero, hamp, hF, hFzero, ?_, hderiv,
    fun _ _ => gap_phase_sub_bounds hF hposderiv,
    fun _ hn => existsUnique_gap_center hF hFzero hposderiv hn,
    fun _ _ hk => exp_mul_div_norm_eq_neg_one_pow_of_phase_index_eq ha hnz hzero hk⟩
  intro k hk
  have hu := div_nonneg hk hη.le
  exact abs_deriv_phase_index_sub_one_le ha hnz hη (hamp _) (hbound _ hu)

end NLW
