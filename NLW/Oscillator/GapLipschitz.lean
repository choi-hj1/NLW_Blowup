module

public import NLW.Oscillator.GapBasis

import NLW.Oscillator.LowTransferSmooth
import NLW.Oscillator.TransferLemma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform frequency Lipschitz estimates for the real pulse monodromy -/

public section

open scoped Matrix

namespace NLW

/-- The real transfer matrix in normalized position and velocity coordinates, with the
travel phase incorporated into the transmitted amplitude `A`. -/
@[expose] def gapAmplitudeMatrix (A B : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A.re + B.re, A.im + B.im; -A.im + B.im, A.re - B.re]

private theorem norm_gap_phase_sub_le (k l : ℝ) :
    ‖Complex.exp (((Real.pi * k : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((Real.pi * l : ℝ) : ℂ) * Complex.I)‖ ≤ Real.pi * |k - l| := by
  let phase (x : ℝ) := Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)
  have hd (x : ℝ) : HasDerivAt phase (phase x * ((Real.pi : ℂ) * Complex.I)) x := by
    simpa only [phase, mul_one] using
      (((hasDerivAt_id' x).const_mul Real.pi).ofReal_comp.mul_const Complex.I).cexp
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (C := Real.pi) (fun x _ => by
      simp only [phase, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, one_mul, le_refl])
    (Set.mem_univ l) (Set.mem_univ k)
  simpa only [phase, Real.norm_eq_abs] using h

private theorem norm_rescaled_amplitude_sub_le {f : ℝ → ℂ} {C η k l : ℝ}
    (hf : Differentiable ℝ f) (hC : ∀ x, 0 ≤ x → ‖deriv f x‖ ≤ C)
    (hη : 1 ≤ η) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    ‖f (k / η) - f (l / η)‖ ≤ C * |k - l| := by
  have hη₀ : 0 ≤ η := zero_le_one.trans hη
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf x) (fun x hx => hC x hx)
    (show l / η ∈ Set.Ici 0 from div_nonneg hl hη₀)
    (show k / η ∈ Set.Ici 0 from div_nonneg hk hη₀)
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg hη₀] at h
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hη)
    ((norm_nonneg _).trans (hC 0 le_rfl)))

private theorem abs_gap_amplitude_matrix_sub_le (A B A' B' : ℂ) (i j : Fin 2) :
    |gapAmplitudeMatrix A B i j - gapAmplitudeMatrix A' B' i j| ≤ ‖A - A'‖ + ‖B - B'‖ := by
  have hr (z w : ℂ) : |z.re - w.re| ≤ ‖z - w‖ := Complex.abs_re_le_norm (z - w)
  have hi (z w : ℂ) : |z.im - w.im| ≤ ‖z - w‖ := Complex.abs_im_le_norm (z - w)
  revert i j
  simp only [Fin.forall_fin_two, gapAmplitudeMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [show A.re + B.re - (A'.re + B'.re) =
      (A.re - A'.re) + (B.re - B'.re) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hr A A') (hr B B'))
  · rw [show A.im + B.im - (A'.im + B'.im) =
      (A.im - A'.im) + (B.im - B'.im) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hi A A') (hi B B'))
  · rw [show -A.im + B.im - (-A'.im + B'.im) =
      (B.im - B'.im) - (A.im - A'.im) by ring, add_comm]
    exact (abs_sub _ _).trans (add_le_add (hi B B') (hi A A'))
  · rw [show A.re - B.re - (A'.re - B'.re) =
      (A.re - A'.re) - (B.re - B'.re) by ring]
    exact (abs_sub _ _).trans (add_le_add (hr A A') (hr B B'))

/-- The four real monodromy entries are uniformly Lipschitz on nonnegative frequencies.
Only the modulus of the transmitted amplitude is needed, since the reflected amplitude
carries no travel phase. -/
theorem abs_gap_amplitude_matrix_apply_sub_le {a b : ℝ → ℂ} {C η : ℝ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hda : ∀ x, 0 ≤ x → ‖deriv a x‖ ≤ C) (hdb : ∀ x, 0 ≤ x → ‖deriv b x‖ ≤ C)
    (hbound : ∀ x, 0 ≤ x → ‖a x‖ ≤ C + 1) (hη : 1 ≤ η) {k l : ℝ}
    (hk : 0 ≤ k) (hl : 0 ≤ l) (i j : Fin 2) :
    let A := fun x : ℝ => a (x / η) * Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)
    |gapAmplitudeMatrix (A k) (b (k / η)) i j -
        gapAmplitudeMatrix (A l) (b (l / η)) i j| ≤
      (2 * C + Real.pi * (C + 1)) * |k - l| := by
  intro A
  let phase (x : ℝ) := Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)
  have hA : ‖A k - A l‖ ≤ (C + (C + 1) * Real.pi) * |k - l| := by
    change ‖a (k / η) * phase k - a (l / η) * phase l‖ ≤ _
    rw [show a (k / η) * phase k - a (l / η) * phase l =
      (a (k / η) - a (l / η)) * phase k + a (l / η) * (phase k - phase l) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, show ‖phase k‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
    calc
      _ ≤ C * |k - l| + (C + 1) * (Real.pi * |k - l|) :=
        add_le_add (norm_rescaled_amplitude_sub_le ha hda hη hk hl)
          (mul_le_mul (hbound _ (div_nonneg hl (zero_le_one.trans hη)))
            (norm_gap_phase_sub_le k l) (norm_nonneg _) ((norm_nonneg _).trans (hbound 0 le_rfl)))
      _ = _ := by ring
  exact (abs_gap_amplitude_matrix_sub_le _ _ _ _ i j).trans
    (by
      calc
        _ ≤ (C + (C + 1) * Real.pi) * |k - l| + C * |k - l| :=
          add_le_add hA (norm_rescaled_amplitude_sub_le hb hdb hη hk hl)
        _ = _ := by ring)

/-- A single absolute constant, independent of the odd power and dilation, bounds
the frequency variation of every real monodromy entry of the oscillator pulse. The
amplitude formula extends the entries to zero frequency. -/
theorem exists_pulse_gap_amplitude_matrix_lipschitz :
    ∃ L > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 1 ≤ η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
      let hη₀ : 0 < η := zero_lt_one.trans_le hη
      let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη₀ hscale
        hP hv hP₀ hv₀ hleast
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
      let M := fun u => pulseHillTransfer u hp₁ hη₀ hPc hends.1 hends.2
      let G := fun k : ℝ => gapAmplitudeMatrix
        (transferA (k / η) (M (k / η)) * Complex.exp (((Real.pi * k : ℝ) : ℂ) * Complex.I))
        (transferB (k / η) (M (k / η)))
      ∀ k l, 0 ≤ k → 0 ≤ l → ∀ i j, |G k i j - G l i j| ≤ L * |k - l| := by
  obtain ⟨C, _, _, hC, _, _, htransfer⟩ := exists_pulse_hill_transfer_bounds
  refine ⟨2 * C + Real.pi * (C + 1),
    add_pos (mul_pos zero_lt_two hC) (mul_pos Real.pi_pos (add_pos hC zero_lt_one)), ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hp₁ hη₀ hends hPc M G k l hk hl i j
  let A := fun u => transferA u (M u)
  let B := fun u => transferB u (M u)
  obtain ⟨hA₀, _, _, _, hd, hB, _, _⟩ :=
    htransfer hp hp₃ hη₀ hscale hP hv hP₀ hv₀ hleast
  obtain ⟨ha, hb, _, _⟩ :=
    contDiff_pulse_transferA_and_transferB hp hp₁ hη₀ hscale hP hv hP₀ hv₀ hleast
  have hda (u : ℝ) (hu : 0 ≤ u) : ‖deriv A u‖ ≤ C :=
    (le_add_of_nonneg_right (norm_nonneg (deriv B u))).trans (hd u hu)
  have hdb (u : ℝ) (hu : 0 ≤ u) : ‖deriv B u‖ ≤ C :=
    (le_add_of_nonneg_left (norm_nonneg (deriv A u))).trans (hd u hu)
  have hbound (u : ℝ) (hu : 0 ≤ u) : ‖A u‖ ≤ C + 1 := by
    rcases eq_or_lt_of_le hu with rfl | hu
    · change A 0 = -1 at hA₀
      rw [hA₀, norm_neg, norm_one]
      exact le_add_of_nonneg_left hC.le
    · have hs : pulseExponent p ≤ 1 :=
        div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg p))
      have hmin : min u (1 / u) ≤ 1 := by
        by_cases hu₁ : u ≤ 1
        · exact (min_le_left _ _).trans hu₁
        · exact (min_le_right _ _).trans (div_le_self zero_le_one (le_of_not_ge hu₁))
      have hBbound : ‖B u‖ ≤ C := by
        calc
          _ ≤ C * pulseExponent p * min u (1 / u) := hB u hu
          _ ≤ C * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le) hmin
            (le_min hu.le (div_nonneg zero_le_one hu.le)) (mul_nonneg hC.le zero_le_one)
          _ = _ := by rw [mul_one, mul_one]
      have hdet : ‖A u‖ ^ 2 - ‖B u‖ ^ 2 = 1 :=
        transfer_norm_sq_sub hu.ne' (det_pulse_hill_transfer hp₁ hη₀ hPc hends.1 hends.2)
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hC.le zero_le_one)).mp
      have hBsq := (sq_le_sq₀ (norm_nonneg _) hC.le).mpr hBbound
      nlinarith only [hdet, hBsq, hC]
  exact abs_gap_amplitude_matrix_apply_sub_le (a := A) (b := B)
    (ha.differentiable (by simp)) (hb.differentiable (by simp)) hda hdb hbound hη hk hl i j

/-- At nonzero angle frequency, the actual normalized period transfer is the matrix
of the pulse amplitudes with the travel phase at the angle frequency. -/
theorem normalized_hill_transfer_eq_gap_amplitude_matrix {p : ℕ} {P : ℝ → ℝ} {η k : ℝ}
    (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0) (hk : k ≠ 0) :
    let hV : Continuous (fun t => (p : ℝ) * P t ^ (p - 1)) :=
      continuous_const.mul (hP.pow _)
    let u := k / η
    let M := pulseHillTransfer u hp hη hP hleft hright
    normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2) =
      gapAmplitudeMatrix
        (transferA u M * Complex.exp (((Real.pi * k : ℝ) : ℂ) * Complex.I)) (transferB u M) := by
  intro hV u M
  rw [← pulse_period_transfer_eq_angle hp hη hP hleft hright hk]
  have h := pulse_period_transfer_eq_amplitudes hp hη hP hleft hright
    (div_ne_zero hk hη.ne')
  dsimp only at h
  rw [show Real.pi * η * (k / η) = Real.pi * k by field_simp [hη.ne']] at h
  simpa only [gapAmplitudeMatrix, u, M, mul_comm (Complex.exp _) (transferA _ _)] using h

/-- The entries of the actual angle monodromy are uniformly Lipschitz on positive
frequencies, with one constant for all normalized odd-power oscillator pulses
of dilation at least one. -/
theorem exists_oscillator_period_transfer_lipschitz :
    ∃ L > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (_hp : Odd p) (_hp₃ : 3 ≤ p) (_hη : 1 ≤ η)
      (_hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (_hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (_hP₀ : 0 < P 0) (_hv₀ : v 0 = 0)
      (_hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
      let hV : Continuous (fun t => (p : ℝ) * P t ^ (p - 1)) :=
        continuous_const.mul (hPc.pow _)
      let M := fun k => normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)
      ∀ k l, 0 < k → 0 < l → ∀ i j, |M k i j - M l i j| ≤ L * |k - l| := by
  obtain ⟨L, hL, hbound⟩ := exists_pulse_gap_amplitude_matrix_lipschitz
  refine ⟨L, hL, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast hPc hV M k l hk hl i j
  let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
  let hη₀ : 0 < η := zero_lt_one.trans_le hη
  have hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη₀ hscale
    hP hv hP₀ hv₀ hleast
  dsimp only [M]
  rw [normalized_hill_transfer_eq_gap_amplitude_matrix hp₁ hη₀ hPc hends.1 hends.2 hk.ne',
    normalized_hill_transfer_eq_gap_amplitude_matrix hp₁ hη₀ hPc hends.1 hends.2 hl.ne']
  exact hbound hp hp₃ hη hscale hP hv hP₀ hv₀ hleast k l hk.le hl.le i j

end NLW
