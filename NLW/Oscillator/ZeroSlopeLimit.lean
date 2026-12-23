module

public import NLW.Oscillator.HillTransfer
public import Mathlib.Topology.UniformSpace.UniformConvergence

import NLW.Oscillator.HillParameter
import NLW.Oscillator.PulseContinuity
import NLW.Oscillator.PulseAverage
import NLW.Oscillator.SlopeIdentity
import NLW.Oscillator.TransferSlope
import NLW.Oscillator.Zero
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The lower-left coefficient of the centered pulse transfer at zero frequency -/

public section

open Filter Set
open scoped Topology Interval Matrix

namespace NLW

variable {W : ℝ → ℝ} {a b T : ℝ}

/-- A continuous frequency-dependent incoming phase gives a jointly continuous
Hill trajectory in frequency and time. -/
theorem continuous_hillSolution_joint_of_continuous_initial
    (hW : Continuous W) {z : ℝ → ℝ × ℝ} (hz : Continuous z) :
    Continuous (fun q : ℝ × ℝ => hillSolution q.1 hW a (z q.1) q.2) := by
  simp_rw [hill_solution_eq_basis]
  exact (((continuous_fst.comp hz).comp continuous_fst).smul
    (continuous_hillSolution_joint hW a (1, 0))).add
      (((continuous_snd.comp hz).comp continuous_fst).smul
        (continuous_hillSolution_joint hW a (0, 1)))

private theorem contDiff_realTransferPhase_freq (a : ℝ) (z : ℝ × ℝ) :
    ContDiff ℝ 3 (fun u => realTransferPhase u a z) := by
  have hpair : ContDiff ℝ 3 (fun u : ℝ => (u, a)) := contDiff_id.prodMk contDiff_const
  have hC : ContDiff ℝ 3 (fun u => regularCos u a) := contDiff_regularCos.of_le (by simp) |>.comp hpair
  have hS : ContDiff ℝ 3 (fun u => regularSin u a) := contDiff_regularSin.of_le (by simp) |>.comp hpair
  exact ((contDiff_const.mul hC).add (contDiff_const.mul hS)).prodMk
    ((contDiff_const.mul ((contDiff_id.pow 2).neg.mul hS)).add (contDiff_const.mul hC))

private theorem continuous_hillFirstFree_joint (hW : Continuous W) (a : ℝ) :
    Continuous (fun q : ℝ × ℝ => hillPosition q.1 hW a (realTransferPhase q.1 a (1, 0)) q.2) :=
  continuous_fst.comp (continuous_hillSolution_joint_of_continuous_initial hW
    (contDiff_realTransferPhase_freq a (1, 0)).continuous)

/-- The incoming cosine solution converges uniformly to the zero-frequency trajectory
on any compact time interval. -/
theorem tendstoUniformlyOn_hillPosition_cos_zero (hW : Continuous W) (a : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun u t => hillPosition u hW a (realTransferPhase u a (1, 0)) t)
      (hillPosition 0 hW a (1, 0)) (𝓝 0) K := by
  have hN : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (neg_lt_zero.mpr zero_lt_one) zero_lt_one
  have hU := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.prod hK).uniformContinuousOn_of_continuous
    (continuous_hillFirstFree_joint hW a).continuousOn
  have h := UniformContinuousOn.tendstoUniformlyOn
    (F := fun u t => hillPosition u hW a (realTransferPhase u a (1, 0)) t)
    hU (mem_of_mem_nhds hN)
  rw [nhdsWithin_eq_nhds.mpr hN] at h
  simpa only [realTransferPhase, regularCos_zero_freq, regularSin_zero_freq, zero_pow
    (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_mul, mul_zero, mul_one, add_zero] using h

private theorem hill_transfer_first_column_phase (hW : Continuous W) (u a b : ℝ) :
    realTransferPhase u b (hillTransfer u hW a b 0 0, hillTransfer u hW a b 1 0) =
      hillSolution u hW a (realTransferPhase u a (1, 0)) b := by
  change realTransferPhase u b (realTransferCoords u b
    (hillSolution u hW a (realTransferPhase u a (1, 0)) b)) = _
  exact real_transfer_phase_coords _ _ _

/-- Each regular transfer entry is three times continuously differentiable in frequency.
The initial free phase and the final free coordinate change both vary with frequency. -/
theorem contDiff_three_hillTransfer_entry (hW : Continuous W) (a b : ℝ) (i j : Fin 2) :
    ContDiff ℝ 3 (fun u => hillTransfer u hW a b i j) := by
  have hout (z : ℝ × ℝ) :
      ContDiff ℝ 3 (fun u => realTransferCoords u b
        (hillSolution u hW a (realTransferPhase u a z) b)) := by
    have hp := contDiff_realTransferPhase_freq a z
    have hsol : ContDiff ℝ 3 (fun u => hillSolution u hW a (realTransferPhase u a z) b) := by
      simp_rw [hill_solution_eq_basis]
      exact (hp.fst.smul (contDiff_three_hillSolution_param hW a (1, 0) b)).add
        (hp.snd.smul (contDiff_three_hillSolution_param hW a (0, 1) b))
    have hpair : ContDiff ℝ 3 (fun u : ℝ => (u, b)) := contDiff_id.prodMk contDiff_const
    have hC : ContDiff ℝ 3 (fun u => regularCos u b) :=
      contDiff_regularCos.of_le (by simp) |>.comp hpair
    have hS : ContDiff ℝ 3 (fun u => regularSin u b) :=
      contDiff_regularSin.of_le (by simp) |>.comp hpair
    exact ((hC.mul hsol.fst).sub (hS.mul hsol.snd)).prodMk
      (((contDiff_id.pow 2 |>.mul hS).mul hsol.fst).add (hC.mul hsol.snd))
  fin_cases j <;> fin_cases i
  · exact (hout (1, 0)).fst
  · exact (hout (1, 0)).snd
  · exact (hout (0, 1)).fst
  · exact (hout (0, 1)).snd

/-- For a centered transfer whose incoming constant mode exits as the negative
constant mode, the quadratic lower-left coefficient is its integrated square defect. -/
theorem tendsto_hillTransfer_lower_left_div_sq (hW : Continuous W)
    (hflip : hillSolution 0 hW (-T) (1, 0) T = (-1, 0)) :
    Tendsto (fun u => hillTransfer u hW (-T) T 1 0 / u ^ 2) (𝓝[≠] 0)
      (𝓝 ((∫ t in (-T)..T, hillPosition 0 hW (-T) (1, 0) t ^ 2) - 2 * T)) := by
  let z (u : ℝ) := realTransferPhase u (-T) (1, 0)
  have hphase (u : ℝ) (t : ℝ) (hu : u ≠ 0) (r : ℝ × ℝ) :
      realTransferPhase u t r =
        (r.1 * Real.cos (u * t) + r.2 * (Real.sin (u * t) / u),
          -r.1 * u * Real.sin (u * t) + r.2 * Real.cos (u * t)) := by
    rw [realTransferPhase, regularCos, regularSin_eq_sin_div hu]
    congr 1
    field_simp [hu]
  have hA₀ : hillTransfer 0 hW (-T) T 0 0 = -1 := by
    have h := congrArg (realTransferCoords 0 T) (hill_transfer_first_column_phase hW 0 (-T) T)
    rw [real_transfer_coords_phase] at h
    rw [show realTransferPhase 0 (-T) (1, 0) = (1, 0) by simp [realTransferPhase], hflip] at h
    simpa [realTransferCoords] using congrArg Prod.fst h
  have hunif := tendstoUniformlyOn_hillPosition_cos_zero hW (-T) (K := uIcc (-T) T) isCompact_uIcc
  refine tendsto_oscillator_slope
    (A := fun u => hillTransfer u hW (-T) T 0 0)
    (C := fun u => hillTransfer u hW (-T) T 1 0)
    (Z := fun u => hillPosition u hW (-T) (z u))
    (Q := fun u => hillVelocity u hW (-T) (z u)) le_rfl
    (fun t _ => hasDerivAt_hillPosition hW (1, 0) t)
    (fun t _ => by simpa using hasDerivAt_hillVelocity (u := 0) (a := -T) hW (1, 0) t)
    (hill_solution_initial hW (1, 0)) hflip
    (Eventually.of_forall fun u t _ => hasDerivAt_hillPosition hW (z u) t)
    (Eventually.of_forall fun u t _ => by
      simpa only [add_comm (u ^ 2)] using hasDerivAt_hillVelocity (u := u) (a := -T) hW (z u) t)
    ?_ ?_ ?_ (tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mpr
      (hunif.tendstoUniformlyOnFilter.mono_left nhdsWithin_le_nhds))
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with u hu
    change u ≠ 0 at hu
    change hillSolution u hW (-T) (z u) (-T) = _
    rw [hill_solution_initial]
    dsimp only [z]
    rw [hphase u (-T) hu, mul_neg, Real.cos_neg, Real.sin_neg]
    simp
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with u hu
    change u ≠ 0 at hu
    change hillSolution u hW (-T) (z u) T = _
    rw [← hill_transfer_first_column_phase hW u (-T) T, hphase u T hu]
  · rw [← hA₀]
    exact (contDiff_three_hillTransfer_entry hW (-T) T 0 0).continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds


section Pulse

variable {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
variable (hp : Odd p) (hp₁ : 1 < p) (hη : 0 < η)
  (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
  (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
  (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
  (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))

local notation "L" => (Real.pi * η / 2)
local notation "hW" => continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
local notation "M" => (fun u => hillTransfer u hW (-L) L)

include hp hp₁ hη hscale hP hv hP₀ hv₀ hleast in
private theorem pulse_quarter_data :
    P (-(Real.pi / 2)) = 0 ∧ P (Real.pi / 2) = 0 ∧
      v (-(Real.pi / 2)) = -v (Real.pi / 2) ∧ v (Real.pi / 2) < 0 := by
  have hfirst := oscillator_first_zero_at_pulseEnd hp₁.le hη hscale hP hv hP₀ hv₀
  have hangle : pulseEnd (pulseExponent p) / η = Real.pi / 2 := by
    rw [pulseEnd_eq_pi_mul_div_two hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    field_simp [hη.ne']
  rw [hangle] at hfirst
  obtain ⟨ht, hright, hpos⟩ := hfirst
  obtain ⟨hleft, hvel⟩ := oscillator_zero_transfer_endpoints_of_centered hp hP hv hv₀ hright
  have hanti := oscillator_velocity_strictAntiOn hv
    (fun t (ht' : t ∈ Ioo 0 (Real.pi / 2)) => hpos t ⟨ht'.1.le, ht'.2⟩)
  have hneg := hanti (show (0 : ℝ) ∈ Icc 0 (Real.pi / 2) from ⟨le_rfl, ht.le⟩)
    (show Real.pi / 2 ∈ Icc 0 (Real.pi / 2) from ⟨ht.le, le_rfl⟩) ht
  exact ⟨hleft, hright, hvel, hv₀ ▸ hneg⟩

private theorem centered_pulse_hill_transfer_zero :
    M 0 = !![-1, Real.pi * η * oscillatorAlpha p / (1 + oscillatorAlpha p); 0, -1] := by
  obtain ⟨hl, hr, hrev, hvneg⟩ := pulse_quarter_data hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  exact pulse_hill_transfer_zero hp₁ hη hP hv hl hr hrev hvneg.ne

/-- For the actual zero-extended oscillator pulse the lower-left regular transfer
entry divided by the squared frequency tends to the signed pulse average. -/
theorem tendsto_pulse_hill_transfer_lower_left_div_sq :
    Tendsto (fun u => M u 1 0 / u ^ 2) (𝓝[≠] 0)
      (𝓝 (-(Real.pi * η * oscillatorAlpha p) / (1 + 2 * oscillatorAlpha p))) := by
  have hflip :=
    (hillSolution_zero_truncatedScaledPotential_endpoints hp hp₁ hη hscale hP hv hP₀ hv₀ hleast).2
  have h := tendsto_hillTransfer_lower_left_div_sq hW hflip
  refine h.trans ?_
  apply le_of_eq
  congr 1
  obtain ⟨hl, hr, _, hvneg⟩ := pulse_quarter_data hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hL : -L ≤ L := by
    have h := div_nonneg (mul_nonneg Real.pi_pos.le hη.le) zero_le_two
    exact (neg_nonpos.mpr h).trans h
  have htrans :=
    eqOn_hillSolution_zero_truncatedScaledPotential_translation hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have havg := oscillator_integral_rescaled_normalized_sq_velocity_sub_one hp₁ hP hv hl hr hvneg.ne hη
  have hsq : Continuous (fun t => (v (t / η) / v (Real.pi / 2)) ^ 2) :=
    (((continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt).comp
      (continuous_id.div_const η)).div_const _).pow 2
  rw [intervalIntegral.integral_sub (hsq.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_neg_eq_add, ← two_mul] at havg
  rw [← havg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hL] at ht
  have hpos := congrArg Prod.fst (htrans ht)
  change hillPosition 0 hW (-L) (1, 0) t = v (t / η) / |v (Real.pi / 2)| at hpos
  change hillPosition 0 hW (-L) (1, 0) t ^ 2 = (v (t / η) / v (Real.pi / 2)) ^ 2
  rw [hpos, abs_of_neg hvneg, div_neg, neg_sq]

/-- The lower-left coefficient divided by frequency has a derivative at zero,
computed from the Wronskian limit. -/
theorem hasDerivAt_pulse_hill_transfer_lower_left_div :
    HasDerivAt (fun u => M u 1 0 / u)
      (-(Real.pi * η * oscillatorAlpha p) / (1 + 2 * oscillatorAlpha p)) 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (tendsto_pulse_hill_transfer_lower_left_div_sq hp hp₁ hη hscale hP hv hP₀ hv₀ hleast).congr
    fun u => ?_
  simp only [slope_def_field, div_zero, sub_zero, div_div, pow_two]

private theorem hasDerivAt_pulse_hill_transfer_upper_right_mul :
    HasDerivAt (fun u => u * M u 0 1)
      (Real.pi * η * oscillatorAlpha p / (1 + oscillatorAlpha p)) 0 := by
  have h := ((contDiff_three_hillTransfer_entry hW (-L) L 0 1).differentiable
    (by simp) 0).hasDerivAt
  have h01 : M 0 0 1 = Real.pi * η * oscillatorAlpha p / (1 + oscillatorAlpha p) := by
    rw [centered_pulse_hill_transfer_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    rfl
  simpa only [id_eq, one_mul, zero_mul, add_zero, h01] using (hasDerivAt_id' (0 : ℝ)).fun_mul h

private theorem pulse_transfer_diagonal (u : ℝ) :
    M u 0 0 = M u 1 1 :=
  hill_transfer_diagonal_eq hW (div_nonneg (mul_nonneg Real.pi_pos.le hη.le) zero_le_two)
    (fun t _ => (even_truncatedScaledPotential_of_oscillator hP hv hv₀) t)

private theorem complex_div_mul_I (u x : ℝ) :
    (x : ℂ) / ((u : ℂ) * Complex.I) = -Complex.I * ((x / u : ℝ) : ℂ) := by
  rw [Complex.ofReal_div]
  simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  ring

/-- The reflected traveling coefficient extends across zero with the exact
slope obtained by adding the zero-frequency shear and the quadratic coefficient. -/
theorem hasDerivAt_pulse_transferB_zero :
    HasDerivAt (fun u => transferB u (M u))
      (Complex.I * ((Real.pi * η * oscillatorAlpha p ^ 2 /
        (2 * (1 + oscillatorAlpha p) * (1 + 2 * oscillatorAlpha p)) : ℝ) : ℂ)) 0 := by
  have hupper := hasDerivAt_pulse_hill_transfer_upper_right_mul hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hlower := hasDerivAt_pulse_hill_transfer_lower_left_div hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have h := (((hupper.add hlower).div_const 2).ofReal_comp).const_smul Complex.I
  change HasDerivAt (fun u => Complex.I *
    (((u * M u 0 1 + M u 1 0 / u) / 2 : ℝ) : ℂ)) _ 0 at h
  have heq : (fun u => Complex.I * (((u * M u 0 1 + M u 1 0 / u) / 2 : ℝ) : ℂ)) =
      (fun u => transferB u (M u)) := by
    funext u
    rw [transferB, pulse_transfer_diagonal hp hp₁ hη hscale hP hv hP₀ hv₀ hleast,
      sub_self, zero_add, complex_div_mul_I, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [heq] at h
  refine h.congr_deriv ?_
  change Complex.I * ((((Real.pi * η * oscillatorAlpha p / (1 + oscillatorAlpha p) +
      -(Real.pi * η * oscillatorAlpha p) / (1 + 2 * oscillatorAlpha p)) / 2 : ℝ) : ℂ)) = _
  congr 1
  apply congrArg ((↑) : ℝ → ℂ)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp₁
  have hα : 0 < oscillatorAlpha p := div_pos zero_lt_two (sub_pos.mpr hp')
  have h₁ := (add_pos zero_lt_one hα).ne'
  have h₂ := (add_pos zero_lt_one (mul_pos zero_lt_two hα)).ne'
  field_simp [h₁, h₂]
  ring


/-- The transmitted traveling coefficient takes value minus one at zero and
is differentiable there in the real frequency. -/
theorem pulse_transferA_zero_and_differentiable :
    transferA 0 (M 0) = -1 ∧
      DifferentiableAt ℝ (fun u => transferA u (M u)) 0 := by
  constructor
  · rw [centered_pulse_hill_transfer_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast]
    simp [transferA]
  · have hupper := hasDerivAt_pulse_hill_transfer_upper_right_mul hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
    have hlower := hasDerivAt_pulse_hill_transfer_lower_left_div hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
    have hdiag := ((contDiff_three_hillTransfer_entry hW (-L) L 0 0).differentiable
      (by simp) 0).hasDerivAt.ofReal_comp
    have hcorr := ((hupper.sub hlower).div_const 2).ofReal_comp.const_smul Complex.I
    have heq : (fun u => (M u 0 0 : ℂ) +
        Complex.I * (((u * M u 0 1 - M u 1 0 / u) / 2 : ℝ) : ℂ)) =
        (fun u => transferA u (M u)) := by
      funext u
      rw [transferA, ← pulse_transfer_diagonal hp hp₁ hη hscale hP hv hP₀ hv₀ hleast,
        complex_div_mul_I, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [← heq]
    exact (hdiag.add hcorr).differentiableAt

/-- The magnitude of the reflected slope is between one and four pulse exponents
for a normalized oscillator of power at least three. -/
theorem norm_deriv_pulse_transferB_zero_bounds (hp₃ : 3 ≤ p) :
    pulseExponent p ≤ ‖deriv (fun u => transferB u (M u)) 0‖ ∧
      ‖deriv (fun u => transferB u (M u)) 0‖ ≤ 4 * pulseExponent p := by
  rw [(hasDerivAt_pulse_transferB_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast).deriv]
  have hscale' := oscillator_scale_eq_pulseScale hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have h := pulse_transfer_factor_comparison hp₃
  dsimp only at h
  rw [← hscale'] at h
  let K := η * oscillatorAlpha p ^ 2 / ((1 + oscillatorAlpha p) * (1 + 2 * oscillatorAlpha p))
  have hK : 0 ≤ K := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp₁
    have hα : 0 < oscillatorAlpha p := div_pos zero_lt_two (sub_pos.mpr hp')
    exact div_nonneg (mul_nonneg hη.le (sq_nonneg _))
      (mul_nonneg (add_pos zero_lt_one hα).le
        (add_pos zero_lt_one (mul_pos zero_lt_two hα)).le)
  have hnorm : ‖Complex.I * ((Real.pi * η * oscillatorAlpha p ^ 2 /
        (2 * (1 + oscillatorAlpha p) * (1 + 2 * oscillatorAlpha p)) : ℝ) : ℂ)‖ =
      (Real.pi / 2) * K := by
    rw [show Real.pi * η * oscillatorAlpha p ^ 2 /
        (2 * (1 + oscillatorAlpha p) * (1 + 2 * oscillatorAlpha p)) =
      (Real.pi / 2) * K by
        dsimp only [K]
        rw [mul_assoc (2 : ℝ), ← div_div]
        ring,
      norm_mul, Complex.norm_I, one_mul,
      Complex.norm_of_nonneg (mul_nonneg (div_nonneg Real.pi_pos.le zero_le_two) hK)]
  rw [hnorm]
  have hπ := div_nonneg Real.pi_pos.le zero_le_two
  constructor
  · have hlo := mul_le_mul_of_nonneg_left h.1 hπ
    rwa [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero],
      one_mul] at hlo
  · have hhi := mul_le_mul_of_nonneg_left h.2 hπ
    have hfour : Real.pi / 2 * (8 / Real.pi) = 4 := by
      field_simp [Real.pi_ne_zero]
      norm_num
    rwa [← mul_assoc, hfour] at hhi

end Pulse

end NLW
