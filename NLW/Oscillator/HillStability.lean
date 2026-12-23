module

public import NLW.Oscillator.HillTransfer
public import NLW.Oscillator.RegularComparison

import NLW.Oscillator.PulseContinuity
import NLW.Oscillator.PulseUniform
import NLW.Oscillator.RealGeneratorBounds
import NLW.Oscillator.IntegralGrowth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the regular Hill transfer

Degree-two absolute moments control the entries and their differences,
uniformly in the real frequency. Where the potential vanishes, the regular
transfer is the identity.
-/

public section

open Set MeasureTheory

namespace NLW

variable {W Z : ℝ → ℝ} {u a b : ℝ}

private def columnData (j : Fin 2) : ℝ × ℝ :=
  if j = 0 then (1, 0) else (0, 1)

private theorem norm_columnData (j : Fin 2) : ‖columnData j‖ = 1 := by
  fin_cases j <;> simp [columnData, Prod.norm_def]

private theorem hill_transfer_column_eq_coords (hW : Continuous W) (j : Fin 2) :
    (hillTransfer u hW a b 0 j, hillTransfer u hW a b 1 j) =
      realTransferCoords u b
        (hillPosition u hW a (realTransferPhase u a (columnData j)) b,
          hillVelocity u hW a (realTransferPhase u a (columnData j)) b) := by
  fin_cases j <;> simp [hillTransfer, realSolutionTransfer, columnData]

private theorem hill_transfer_column_initial (hW : Continuous W) (j : Fin 2) :
    (hillTransfer u hW a a 0 j, hillTransfer u hW a a 1 j) = columnData j := by
  rw [hill_transfer_column_eq_coords, hill_position_initial, hill_velocity_initial,
    Prod.eta, real_transfer_coords_phase]

private theorem abs_hill_transfer_entry_le_column_norm
    (hW : Continuous W) (i j : Fin 2) :
    |hillTransfer u hW a b i j| ≤ ‖(hillTransfer u hW a b 0 j, hillTransfer u hW a b 1 j)‖ := by
  rw [← Real.norm_eq_abs]
  fin_cases i
  · exact norm_fst_le (hillTransfer u hW a b 0 j, hillTransfer u hW a b 1 j)
  · exact norm_snd_le (hillTransfer u hW a b 0 j, hillTransfer u hW a b 1 j)

private theorem abs_sub_hill_transfer_entry_le_column_norm
    (hW : Continuous W) (hZ : Continuous Z) (i j : Fin 2) :
    |hillTransfer u hW a b i j - hillTransfer u hZ a b i j| ≤
      ‖(hillTransfer u hW a b 0 j, hillTransfer u hW a b 1 j) -
        (hillTransfer u hZ a b 0 j, hillTransfer u hZ a b 1 j)‖ := by
  rw [← Real.norm_eq_abs]
  fin_cases i
  · exact norm_fst_le ((hillTransfer u hW a b 0 j, hillTransfer u hW a b 1 j) -
      (hillTransfer u hZ a b 0 j, hillTransfer u hZ a b 1 j))
  · exact norm_snd_le ((hillTransfer u hW a b 0 j, hillTransfer u hW a b 1 j) -
      (hillTransfer u hZ a b 0 j, hillTransfer u hZ a b 1 j))

private theorem norm_sub_hill_transfer_column_le (hW : Continuous W) (hZ : Continuous Z)
    (hab : a ≤ b) (j : Fin 2) :
    ‖(hillTransfer u hW a b 0 j, hillTransfer u hW a b 1 j) -
      (hillTransfer u hZ a b 0 j, hillTransfer u hZ a b 1 j)‖ ≤
      (2 * regularPotentialMoment (W - Z) a b) *
        Real.exp (2 * (regularPotentialMoment W a b + regularPotentialMoment Z a b)) := by
  let q := realTransferPhase u a (columnData j)
  have hpos (t : ℝ) := hasDerivAt_hillPosition (u := u) (a := a) hW q t
  have hvel (t : ℝ) := hasDerivAt_hillVelocity (u := u) (a := a) hW q t
  have hposZ (t : ℝ) := hasDerivAt_hillPosition (u := u) (a := a) hZ q t
  have hvelZ (t : ℝ) := hasDerivAt_hillVelocity (u := u) (a := a) hZ q t
  have h := norm_sub_realTransferCoords_le hW.continuousOn hZ.continuousOn
    (continuous_iff_continuousAt.mpr fun t => ((hpos t).continuousAt.prodMk (hvel t).continuousAt)).continuousOn
    (continuous_iff_continuousAt.mpr fun t => ((hposZ t).continuousAt.prodMk (hvelZ t).continuousAt)).continuousOn
    (fun t _ => ⟨hpos t, hvel t⟩)
    (fun t _ => ⟨hposZ t, hvelZ t⟩) b ⟨hab, le_rfl⟩
  rw [hill_position_initial, hill_velocity_initial, hill_position_initial, hill_velocity_initial,
    Prod.eta] at h
  dsimp only [q] at h
  rw [real_transfer_coords_phase, sub_self, norm_zero, zero_add, norm_columnData, one_mul] at h
  rw [hill_transfer_column_eq_coords, hill_transfer_column_eq_coords]
  refine h.trans_eq ?_
  rw [mul_add, Real.exp_add]
  ring

/-- The absolute difference of two regular Hill transfer entries is at most twice
the weighted moment of the potential difference times the exponential of twice
the sum of the two moments. The estimate holds at every real frequency. -/
theorem abs_sub_hill_transfer_entry_le (hW : Continuous W) (hZ : Continuous Z)
    (hab : a ≤ b) (i j : Fin 2) :
    |hillTransfer u hW a b i j - hillTransfer u hZ a b i j| ≤
      (2 * regularPotentialMoment (W - Z) a b) *
        Real.exp (2 * (regularPotentialMoment W a b + regularPotentialMoment Z a b)) :=
  (abs_sub_hill_transfer_entry_le_column_norm hW hZ i j).trans
    (norm_sub_hill_transfer_column_le hW hZ hab j)

/-- Upper bounds for the two degree-two absolute moments give a Lipschitz constant
for every transfer entry, uniform in frequency and the ordered endpoints. -/
theorem abs_sub_hill_transfer_entry_le_of_moment_le (hW : Continuous W) (hZ : Continuous Z)
    (hab : a ≤ b) {M N D : ℝ} (hM : regularPotentialMoment W a b ≤ M)
    (hN : regularPotentialMoment Z a b ≤ N) (hD : regularPotentialMoment (W - Z) a b ≤ D)
    (i j : Fin 2) :
    |hillTransfer u hW a b i j - hillTransfer u hZ a b i j| ≤
      (2 * D) * Real.exp (2 * (M + N)) :=
  (abs_sub_hill_transfer_entry_le hW hZ hab i j).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hD zero_le_two)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hM hN) zero_le_two))
      (Real.exp_pos _).le
      (mul_nonneg zero_le_two ((regularPotentialMoment_nonneg _ hab).trans hD)))

/-- The regular transfer depends only on the potential on the interval traversed. -/
theorem hill_transfer_eq_of_eqOn (hW : Continuous W) (hZ : Continuous Z)
    (hab : a ≤ b) (heq : EqOn W Z (Icc a b)) : hillTransfer u hW a b = hillTransfer u hZ a b := by
  have hmoment : regularPotentialMoment (W - Z) a b = 0 := by
    rw [regularPotentialMoment, ← intervalIntegral.integral_zero (a := a) (b := b)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro t ht
    simp only [Pi.sub_apply, heq ht, sub_self, abs_zero, mul_zero]
  ext i j
  have h := abs_sub_hill_transfer_entry_le (u := u) hW hZ hab i j
  rw [hmoment, mul_zero, zero_mul] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- Each regular transfer entry is bounded by the exponential of twice the
degree-two absolute moment of the potential, uniformly in real frequency. -/
theorem abs_hill_transfer_entry_le (hW : Continuous W) (hab : a ≤ b) (i j : Fin 2) :
    |hillTransfer u hW a b i j| ≤ Real.exp (2 * regularPotentialMoment W a b) := by
  let Y (t : ℝ) := (hillTransfer u hW a t 0 j, hillTransfer u hW a t 1 j)
  let L (t : ℝ) := realTransferGenerator u t (W t)
  have hY (t : ℝ) : HasDerivAt Y (L t (Y t)) t := hasDerivAt_hillTransfer_column hW j
  have hYcont : Continuous Y := continuous_iff_continuousAt.mpr fun t => (hY t).continuousAt
  have hL : Continuous L := contDiff_realTransferGenerator.continuous.comp
    ((continuous_const.prodMk continuous_id).prodMk hW)
  have h := norm_le_mul_exp_integral_of_hasDerivAt_linear hYcont.continuousOn hL.continuousOn
    (g := fun _ => 0) continuousOn_const (fun t _ => by simpa only [add_zero] using hY t)
    b (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  have hinitial : ‖Y a‖ = 1 := by
    dsimp only [Y]
    rw [hill_transfer_column_initial, norm_columnData]
  simp only [hinitial, norm_zero, intervalIntegral.integral_zero, add_zero, one_mul] at h
  have hmajor : Continuous (fun t : ℝ => 2 * ((1 + |t|) ^ 2 * |W t|)) :=
    continuous_const.mul (((continuous_const.add continuous_abs).pow 2).mul hW.abs)
  have hmoment : (∫ s in a..b, ‖L s‖) ≤ 2 * regularPotentialMoment W a b := by
    rw [regularPotentialMoment, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hL.norm.intervalIntegrable a b)
      (hmajor.intervalIntegrable a b) fun s _ => ?_
    calc
      _ ≤ 2 * |W s| * (1 + |s|) ^ 2 := norm_realTransferGenerator_le u s (W s)
      _ = _ := by ring
  exact (abs_hill_transfer_entry_le_column_norm hW i j).trans
    (h.trans (Real.exp_le_exp.mpr hmoment))

/-- The regular transfer on an interval where the potential vanishes is the identity. -/
theorem hill_transfer_eq_one_of_eqOn_zero (hW : Continuous W) (hab : a ≤ b)
    (hz : EqOn W 0 (Icc a b)) : hillTransfer u hW a b = 1 := by
  ext i j
  let Y (t : ℝ) := (hillTransfer u hW a t 0 j, hillTransfer u hW a t 1 j)
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt Y (0 : ℝ × ℝ) t := by
    have h := hasDerivAt_hillTransfer_column (u := u) (a := a) (b := t) hW j
    have ht0 : W t = 0 := hz ht
    change HasDerivAt Y (0, 0) t
    simpa only [ht0, real_transfer_generator_apply, zero_mul, neg_zero] using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (C := 0) (fun _ _ => le_of_eq (norm_zero : ‖(0 : ℝ × ℝ)‖ = 0))
    b (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  have heq : Y b = Y a := sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using h) (norm_nonneg _)))
  rw [← hill_transfer_initial (u := u) (a := a) hW]
  fin_cases i
  · exact congrArg Prod.fst heq
  · exact congrArg Prod.snd heq

/-- Extending both endpoints through regions where the potential vanishes leaves
the regular transfer exactly unchanged. -/
theorem hill_transfer_eq_of_zero_exteriors (hW : Continuous W) {c d : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) (hleft : EqOn W 0 (Icc a c)) (hright : EqOn W 0 (Icc d b)) :
    hillTransfer u hW a b = hillTransfer u hW c d := by
  rw [← hill_transfer_mul (b := d) hW, ← hill_transfer_mul (b := c) (c := d) hW,
    hill_transfer_eq_one_of_eqOn_zero hW hac hleft,
    hill_transfer_eq_one_of_eqOn_zero hW hdb hright,
    Matrix.mul_one, Matrix.one_mul]

/-- The truncated pulse transfer is independent of how far the endpoints are
extended beyond the closed pulse interval. -/
theorem hill_transfer_truncatedScaledPotential_eq_centered {p : ℕ} {P : ℝ → ℝ} {η : ℝ}
    (hW : Continuous (truncatedScaledPotential p P η))
    (ha : a ≤ -(Real.pi * η / 2)) (hb : Real.pi * η / 2 ≤ b) :
    hillTransfer u hW a b = hillTransfer u hW (-(Real.pi * η / 2)) (Real.pi * η / 2) := by
  apply hill_transfer_eq_of_zero_exteriors hW ha hb
  · intro t ht
    have hh : Real.pi * η / 2 ≤ -t := by simpa only [neg_neg] using neg_le_neg ht.2
    exact truncatedScaledPotential_eq_zero (hh.trans (neg_le_abs t))
  · intro t ht
    exact truncatedScaledPotential_eq_zero (ht.1.trans (le_abs_self t))

/-- Extending the endpoints of the actual pulse transfer across either exterior gives
the same matrix as `pulseHillTransfer`, at every real frequency. -/
theorem hill_transfer_eq_pulseHillTransfer {p : ℕ} {P : ℝ → ℝ} {η : ℝ}
    (hp : 1 < p) (hη : 0 < η) (hP : Continuous P) (hleft : P (-(Real.pi / 2)) = 0)
    (hright : P (Real.pi / 2) = 0)
    (ha : a ≤ -(Real.pi * η / 2)) (hb : Real.pi * η / 2 ≤ b) :
    hillTransfer u (continuous_truncatedScaledPotential_of_endpoint_zeros hp hη hP hleft hright)
      a b = pulseHillTransfer u hp hη hP hleft hright :=
  hill_transfer_truncatedScaledPotential_eq_centered _ ha hb

/-- The scaled oscillator potential is continuous whenever its profile is. -/
theorem continuous_oscillatorZeroPotential {p : ℕ} {P : ℝ → ℝ} {η : ℝ}
    (hP : Continuous P) : Continuous (oscillatorZeroPotential p P η) :=
  (continuous_const.mul ((hP.comp (continuous_id.div_const η)).pow (p - 1))).div_const _

/-- On the closed centered pulse interval, the regular transfer of the normalized
truncated pulse equals that of the scaled oscillator potential. -/
theorem hill_transfer_truncatedScaledPotential_eq_oscillatorZeroPotential
    {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
    (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)) :
    let T := Real.pi * η / 2
    let hZ := continuous_oscillatorZeroPotential (p := p) (η := η)
      (continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt)
    hillTransfer u (continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast)
      (-T) T = hillTransfer u hZ (-T) T := by
  have hT : 0 ≤ Real.pi * η / 2 := (div_pos (mul_pos Real.pi_pos hη) zero_lt_two).le
  exact hill_transfer_eq_of_eqOn _ _ ((neg_nonpos.mpr hT).trans hT)
    (eqOn_truncatedScaledPotential_oscillatorZeroPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast)

/-- The limiting real pulse is continuous on the whole line. -/
theorem continuous_limiting_pulse : Continuous (fun t : ℝ => 2 / Real.cosh t ^ 2) :=
  continuous_const.div (Real.continuous_cosh.pow 2)
    (fun t => pow_ne_zero 2 (Real.cosh_pos t).ne')

private theorem regularPotentialMoment_le_full_integral {W : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hW : Integrable (fun t : ℝ => (1 + |t|) ^ 2 * |W t|)) :
    regularPotentialMoment W a b ≤ ∫ t : ℝ, (1 + |t|) ^ 2 * |W t| := by
  rw [regularPotentialMoment, intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hW (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (abs_nonneg _))

/-- The actual truncated and limiting pulse transfers have uniformly bounded entries
and differ entrywise by at most `C / (p + 1)`. A single constant works for all real
frequencies and all ordered endpoints, including endpoints outside the pulse. -/
theorem exists_hill_transfer_pulse_bounds :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
      (u a b : ℝ), a ≤ b → ∀ i j : Fin 2,
      let hW := continuous_truncatedScaledPotential hp ((by decide : 1 < 3).trans_le hp₃)
        hη hscale hP hv hP₀ hv₀ hleast
      |hillTransfer u hW a b i j| ≤ C ∧
        |hillTransfer u continuous_limiting_pulse a b i j| ≤ C ∧
        |hillTransfer u hW a b i j - hillTransfer u continuous_limiting_pulse a b i j| ≤
          C / ((p : ℝ) + 1) := by
  obtain ⟨M, _, htrunc⟩ := exists_integral_weighted_abs_truncatedScaledPotential_le 2
  obtain ⟨N, _, hZint, hZbound, _⟩ := exists_integral_weighted_abs_limiting_pulse_le 2
  obtain ⟨D, hD, hdiff⟩ := exists_weighted_abs_pulse_difference_tail_and_interval_le 2
  let K := (2 * D) * Real.exp (2 * (M + N))
  let C := max (max (Real.exp (2 * M)) (Real.exp (2 * N))) K
  have hKC : K ≤ C := le_max_right _ _
  refine ⟨C, (mul_pos (mul_pos zero_lt_two hD) (Real.exp_pos _)).trans_le hKC, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast u a b hab i j
  dsimp only
  let hW := continuous_truncatedScaledPotential hp ((by decide : 1 < 3).trans_le hp₃)
    hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨hWint, hWbound, _⟩ := htrunc hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hM : regularPotentialMoment (truncatedScaledPotential p P η) a b ≤ M :=
    (regularPotentialMoment_le_full_integral hab hWint).trans hWbound
  have hN : regularPotentialMoment (fun t : ℝ => 2 / Real.cosh t ^ 2) a b ≤ N :=
    (regularPotentialMoment_le_full_integral hab hZint).trans hZbound
  have hδ : regularPotentialMoment
      (truncatedScaledPotential p P η - fun t : ℝ => 2 / Real.cosh t ^ 2) a b ≤
      D * pulseExponent p :=
    ((hdiff hp hp₃ hη hscale hP hv hP₀ hv₀ hleast).2.2 a b hab).2
  refine ⟨(abs_hill_transfer_entry_le hW hab i j).trans ?_,
    (abs_hill_transfer_entry_le continuous_limiting_pulse hab i j).trans ?_,
    (abs_sub_hill_transfer_entry_le_of_moment_le hW continuous_limiting_pulse hab hM hN hδ i j).trans ?_⟩
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM zero_le_two)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hN zero_le_two)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · calc
      _ = K / ((p : ℝ) + 1) := by rw [pulseExponent, div_eq_mul_inv]; dsimp only [K]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hKC (by positivity)

end NLW
