module

public import NLW.Oscillator.CompactPotential
public import NLW.Oscillator.PoleIntegral
public import NLW.Oscillator.StripLog

import NLW.Oscillator.PoleChart
import NLW.Oscillator.PoleInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact subtraction of the double pole of the pulse potential -/

public section

open Set

namespace NLW

/-- In the pole coordinate (q=\cosh x), the profile potential is the
square of the normalized pole factor divided by the square of the rotated time offset. -/
theorem complexPulseProfilePotential_eq_poleA_sq {s : ℝ} {x q w : ℂ}
    (hs : s < 1 / 2) (hq : q ≠ 0) (hw : w ≠ 0) (hcosh : Complex.cosh x = q)
    (hchart : q ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s q = ((1 - 2 * s : ℝ) : ℂ) * w) :
    complexPulseProfilePotential s x =
      (stripPoleCoefficient s : ℂ) * poleA s q ^ 2 / w ^ 2 := by
  have hscale : ((1 - 2 * s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith only [hs]))
  have hpow : q ^ ((1 - 2 * s : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  have hexponent : (-2 + 4 * (s : ℂ)) =
      -(((1 - 2 * s : ℝ) : ℂ) + ((1 - 2 * s : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [complexPulseProfilePotential, hcosh, hexponent, ← mul_comm (Complex.log q),
    ← Complex.cpow_def_of_ne_zero hq, Complex.cpow_neg, Complex.cpow_add _ _ hq,
    ← pow_two]
  have hA : poleA s q = ((1 - 2 * s : ℝ) : ℂ) * w / q ^ ((1 - 2 * s : ℝ) : ℂ) :=
    (eq_div_iff hpow).mpr (by rw [mul_comm, hchart])
  rw [stripPoleCoefficient, hA]
  push_cast
  field_simp [show 1 - 2 * (s : ℂ) ≠ 0 by exact_mod_cast hscale, hw, hpow]

/-- The actual profile potential minus its double pole, expressed without a
difference of singular terms. Here (w) is the rotated time offset (iz). -/
theorem complexPulseProfilePotential_sub_pole {s : ℝ} {x q w z : ℂ}
    (hs : s < 1 / 2) (hq : q ≠ 0) (hw : w ≠ 0) (hcosh : Complex.cosh x = q)
    (hchart : q ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s q = ((1 - 2 * s : ℝ) : ℂ) * w)
    (hwz : w = Complex.I * z) :
    complexPulseProfilePotential s x - (-(stripPoleCoefficient s : ℂ) / z ^ 2) =
      (stripPoleCoefficient s : ℂ) * (q / w) ^ 2 * poleD s q * (poleA s q + 1) := by
  have hwSq : w ^ 2 = -(z ^ 2) := by
    rw [hwz, mul_pow, Complex.I_sq, neg_one_mul]
  have hlead : -(stripPoleCoefficient s : ℂ) / z ^ 2 =
      (stripPoleCoefficient s : ℂ) / w ^ 2 := by rw [hwSq, div_neg, neg_div]
  have hfactor : poleA s q ^ 2 - 1 = q ^ 2 * poleD s q * (poleA s q + 1) := by
    rw [poleA]
    ring
  rw [complexPulseProfilePotential_eq_poleA_sq hs hq hw hcosh hchart, hlead, ← sub_div,
    show (stripPoleCoefficient s : ℂ) * poleA s q ^ 2 - (stripPoleCoefficient s : ℂ) =
        (stripPoleCoefficient s : ℂ) * (poleA s q ^ 2 - 1) by ring,
    hfactor, div_pow]
  ring

/-- The rational coefficient is uniformly bounded throughout the pole parameter interval. -/
theorem norm_stripPoleCoefficient_le_eight {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    ‖(stripPoleCoefficient s : ℂ)‖ ≤ 8 := by
  have hscale : (1 / 2 : ℝ) ≤ 1 - 2 * s := by linarith only [hs.2]
  have hsq : (1 / 4 : ℝ) ≤ (1 - 2 * s) ^ 2 := by
    simpa only [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hscale 2)
  rw [Complex.norm_real, Real.norm_eq_abs, stripPoleCoefficient,
    abs_of_nonneg (div_nonneg (by linarith only [hs.2]) (sq_nonneg _))]
  apply (div_le_iff₀ (by linarith only [hsq])).mpr
  linarith only [hs.1, hsq]

/-- The exact regular factor is uniformly bounded on the closed pole-coordinate
disk when the inverse-chart ratio has modulus at most two. -/
theorem exists_norm_pole_remainder_factor_le :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ q w : ℂ,
      ‖q‖ ≤ 1 / 4 → ‖q‖ ≤ 2 * ‖w‖ →
      ‖(stripPoleCoefficient s : ℂ) * (q / w) ^ 2 * poleD s q * (poleA s q + 1)‖ ≤ M := by
  obtain ⟨C, hC, hD⟩ := exists_poleD_norm_deriv_bound
  refine ⟨8 * 4 * C * (2 + C / 16), by positivity, ?_⟩
  intro s hs q w hq hratio
  have hDq := (hD s hs q hq).1
  have hsq : ‖q‖ ^ 2 ≤ 1 / 16 := by
    simpa only [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] using
      (pow_le_pow_left₀ (norm_nonneg q) hq 2)
  have hA : ‖poleA s q + 1‖ ≤ 2 + C / 16 := by
    rw [show poleA s q + 1 = 2 + q ^ 2 * poleD s q by rw [poleA]; ring]
    calc
      _ ≤ ‖(2 : ℂ)‖ + ‖q ^ 2 * poleD s q‖ := norm_add_le _ _
      _ = 2 + ‖q‖ ^ 2 * ‖poleD s q‖ := by rw [norm_mul, norm_pow, Complex.norm_two]
      _ ≤ _ := by
        rw [show C / 16 = (1 / 16) * C by ring]
        exact add_le_add_right (mul_le_mul hsq hDq (norm_nonneg _) (by norm_num)) _
  have hdiv : ‖q / w‖ ≤ 2 := by
    rw [norm_div]
    by_cases hw : w = 0
    · rw [hw, norm_zero, div_zero]
      norm_num
    · exact (div_le_iff₀ (norm_pos_iff.mpr hw)).mpr hratio
  have hdivSq : ‖q / w‖ ^ 2 ≤ 4 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      (pow_le_pow_left₀ (norm_nonneg _) hdiv 2)
  rw [norm_mul, norm_mul, norm_mul, norm_pow]
  gcongr
  exact norm_stripPoleCoefficient_le_eight hs

/-- The potential with its leading double pole subtracted is bounded uniformly
at all nonzero chart points with the inverse-chart modulus bound. -/
theorem exists_norm_complexPulseProfilePotential_sub_pole_le :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ x q w z : ℂ,
      q ≠ 0 → w ≠ 0 → Complex.cosh x = q →
      q ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s q = ((1 - 2 * s : ℝ) : ℂ) * w →
      w = Complex.I * z → ‖q‖ ≤ 1 / 4 → ‖q‖ ≤ 2 * ‖w‖ →
      ‖complexPulseProfilePotential s x - (-(stripPoleCoefficient s : ℂ) / z ^ 2)‖ ≤ M := by
  obtain ⟨M, hM, hbound⟩ := exists_norm_pole_remainder_factor_le
  refine ⟨M, hM, ?_⟩
  intro s hs x q w z hq hw hcosh hchart hwz hsmall hratio
  rw [complexPulseProfilePotential_sub_pole (hs.2.trans_lt (by norm_num))
    hq hw hcosh hchart hwz]
  exact hbound s hs q w hsmall hratio

/-- The pole chart gives a holomorphic pulse-time inverse in translated coordinates
on a common lower half-disk. The actual potential composed with this inverse
has the stated double pole and a uniformly bounded regular part. -/
theorem exists_analyticOnNhd_pulse_pole_remainder :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 < M ∧
      ∀ s ∈ Icc (0 : ℝ) (1 / 16),
        let U := {z : ℂ | 0 < (Complex.I * z).re ∧ ‖Complex.I * z‖ < ρ}
        ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧
          AnalyticOnNhd ℂ (complexPulseProfilePotential s ∘ g) U ∧
          ∀ z ∈ U, g z ∈ slitPulseStrip ∧
            complexPulseMap s (g z) = Complex.I * (stripWidth s : ℂ) + z ∧
            (let q := Complex.cosh (g z)
             complexPulseProfilePotential s (g z) -
                 (-(stripPoleCoefficient s : ℂ) / z ^ 2) =
               (stripPoleCoefficient s : ℂ) * (q / (Complex.I * z)) ^ 2 *
                 poleD s q * (poleA s q + 1)) ∧
            ‖complexPulseProfilePotential s (g z) -
              (-(stripPoleCoefficient s : ℂ) / z ^ 2)‖ ≤ M := by
  obtain ⟨r, hr, hr₄, x, hx, _, hcosh, _, hxslit, hxchart⟩ :=
    exists_analyticOnNhd_poleChart
  obtain ⟨R, _, hR, _, _, hinverse⟩ := exists_analyticOnNhd_pole_inverse
  obtain ⟨M, hM, hbound⟩ := exists_norm_complexPulseProfilePotential_sub_pole_le
  let ρ := min (r / 2) (R / 2)
  refine ⟨ρ, M, lt_min (half_pos hr) (half_pos hR), hM, ?_⟩
  intro s hs
  obtain ⟨_, q, hq, hqchart⟩ := hinverse s hs
  let g (z : ℂ) := x (q (Complex.I * z))
  have hs' : s < 1 / 2 := hs.2.trans_lt (by norm_num)
  have hdata {z : ℂ} (hz : 0 < (Complex.I * z).re ∧ ‖Complex.I * z‖ < ρ) :
      q (Complex.I * z) ∈ Metric.ball 0 r ∩ Complex.slitPlane ∧
      ‖q (Complex.I * z)‖ ≤ 2 * ‖Complex.I * z‖ ∧
      q (Complex.I * z) ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s (q (Complex.I * z)) =
        ((1 - 2 * s : ℝ) : ℂ) * (Complex.I * z) := by
    obtain ⟨_, _, _, hratio, _, hne, harg, heq, _⟩ :=
      hqchart _ hz.1 (hz.2.trans_le (min_le_right _ _))
    have hsmall : ‖q (Complex.I * z)‖ < r := by
      have hzr := hz.2.trans_le (min_le_left _ _)
      linarith only [hratio, hzr]
    have harg' : (q (Complex.I * z)).arg < Real.pi :=
      (le_abs_self _).trans_lt (harg.trans (by linarith only [Real.pi_pos]))
    exact ⟨⟨by simpa only [Metric.mem_ball, dist_zero_right] using hsmall,
      Complex.mem_slitPlane_iff_arg.mpr ⟨harg'.ne, hne⟩⟩, hratio, heq⟩
  have hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < (Complex.I * z).re ∧ ‖Complex.I * z‖ < ρ} := by
    intro z hz
    have hrotate : AnalyticAt ℂ (fun y : ℂ => Complex.I * y) z :=
      analyticAt_const.mul analyticAt_id
    have hqz : AnalyticAt ℂ (q ∘ fun y : ℂ => Complex.I * y) z :=
      (hq _ ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩).comp hrotate
    change AnalyticAt ℂ (x ∘ (q ∘ fun y => Complex.I * y)) z
    exact (hx _ (hdata hz).1.1).comp (f := q ∘ fun y => Complex.I * y) hqz
  refine ⟨g, hg, ?_, ?_⟩
  · intro z hz
    exact (analyticOnNhd_complexPulseProfilePotential s (g z)
      (hxslit (hdata hz).1)).comp (hg z hz)
  · intro z hz
    obtain ⟨hmem, hratio, heq⟩ := hdata hz
    have hw : Complex.I * z ≠ 0 := fun h => hz.1.ne' (by rw [h, Complex.zero_re])
    have hscale : ((1 - 2 * s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith only [hs']))
    have htime := hxchart s hs.1 hs' _ hmem
    rw [heq, mul_comm ((1 - 2 * s : ℝ) : ℂ), mul_div_cancel_right₀ _ hscale] at htime
    have htime' := mul_left_cancel₀ Complex.I_ne_zero htime
    have hsmall : ‖q (Complex.I * z)‖ ≤ 1 / 4 := by
      have hlt : ‖q (Complex.I * z)‖ < r := by
        simpa only [Metric.mem_ball, dist_zero_right] using hmem.1
      exact hlt.le.trans hr₄
    have hcosh' : Complex.cosh (g z) = q (Complex.I * z) := (hcosh _ hmem.1).1
    refine ⟨hxslit hmem, ?_, ?_, ?_⟩
    · rw [← sub_eq_iff_eq_add', htime']
    · dsimp only
      rw [hcosh']
      exact complexPulseProfilePotential_sub_pole hs' (Complex.slitPlane_ne_zero hmem.2)
        hw hcosh' heq rfl
    · exact hbound s hs _ _ _ _
        (Complex.slitPlane_ne_zero hmem.2) hw hcosh' heq rfl hsmall hratio

end NLW
