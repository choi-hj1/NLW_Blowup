module

public import NLW.Oscillator.HillTransfer
public import NLW.Oscillator.PulseTheorem
public import NLW.Oscillator.RegularDerivativeBounds
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Oscillator.EvenRemainder
import NLW.Oscillator.PulseTransferJet
import NLW.Oscillator.ZeroSlopeLimit
import NLW.Oscillator.PulseContinuity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth low-frequency transfer of the oscillator pulse

The lower-left entry of the regular transfer has an integral divided difference.
Its differentiated integral gives uniform estimates across zero.
-/

public section

open Set
open scoped ContDiff Interval

namespace NLW

private theorem contDiffAt_nat_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (j : ℕ) (u : ℝ) : ContDiffAt ℝ j f u :=
  (hf.of_le (by simp)).contDiffAt

private theorem contDiff_iteratedDeriv_of_smooth {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j f) :=
  by rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv j hf

/-- The divided difference at zero is the average derivative along the segment from zero. -/
theorem dslope_zero_eq_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (u : ℝ) :
    dslope f 0 u = ∫ t in (0 : ℝ)..1, deriv f (t * u) := by
  by_cases hu : u = 0
  · subst u
    simp [dslope_same]
  · rw [dslope_of_ne _ hu, slope_def_field, sub_zero,
      intervalIntegral.integral_comp_mul_right _ hu, zero_mul, one_mul, smul_eq_mul,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable one_ne_zero x)
        ((hf.continuous_deriv le_rfl).intervalIntegrable 0 u)]
    ring

private theorem contDiff_weighted_segment_jet {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) : ContDiff ℝ ∞
      (fun q : ℝ × ℝ => q.2 ^ j * iteratedDeriv (j + 1) f (q.2 * q.1)) :=
  (contDiff_snd.pow j).mul
    ((contDiff_iteratedDeriv_of_smooth hf (j + 1)).comp (contDiff_snd.mul contDiff_fst))

private theorem hasDerivAt_weighted_segment_jet {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (u t : ℝ) :
    HasDerivAt (fun x => t ^ j * iteratedDeriv (j + 1) f (t * x))
      (t ^ (j + 1) * iteratedDeriv (j + 2) f (t * u)) u := by
  have hd := ((contDiff_iteratedDeriv_of_smooth hf (j + 1)).differentiable
    (by simp) (t * u)).hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  refine (hd.comp u ((hasDerivAt_id u).const_mul t) |>.const_mul (t ^ j)).congr_deriv ?_
  rw [pow_succ]
  ring

private theorem hasDerivAt_integral_weighted_segment_jet {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) (u : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1, t ^ j * iteratedDeriv (j + 1) f (t * x))
      (∫ t in (0 : ℝ)..1, t ^ (j + 1) * iteratedDeriv (j + 2) f (t * u)) u := by
  have hJ := contDiff_weighted_segment_jet hf j
  have hD (t : ℝ) :
      fderiv ℝ (fun x => t ^ j * iteratedDeriv (j + 1) f (t * x)) u =
        (1 : ℝ →L[ℝ] ℝ).smulRight
          (t ^ (j + 1) * iteratedDeriv (j + 2) f (t * u)) :=
    (hasDerivAt_weighted_segment_jet hf j u t).hasFDerivAt.fderiv
  have hcont : Continuous (fun t : ℝ =>
      fderiv ℝ (fun x => t ^ j * iteratedDeriv (j + 1) f (t * x)) u) := by
    simp_rw [hD]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      ((contDiff_weighted_segment_jet hf (j + 1)).continuous.comp
        (continuous_const.prodMk continuous_id))
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := fun x t => t ^ j * iteratedDeriv (j + 1) f (t * x))
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) (x₀ := u) (u := univ) Filter.univ_mem
    (hJ.of_le (by simp)).contDiffOn).hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 1)] at h
  simpa only [hD, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    using h

/-- Every derivative of the divided difference has a weighted segment formula,
including at zero. -/
theorem iteratedDeriv_dslope_zero_eq_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) :
    iteratedDeriv j (dslope f 0) =
      fun u => ∫ t in (0 : ℝ)..1, t ^ j * iteratedDeriv (j + 1) f (t * u) := by
  induction j with
  | zero =>
    funext u
    simpa only [iteratedDeriv_zero, pow_zero, one_mul, Nat.zero_add, iteratedDeriv_one] using
      dslope_zero_eq_intervalIntegral (hf.of_le (by simp)) u
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun u => (hasDerivAt_integral_weighted_segment_jet hf j u).deriv

/-- The divided difference of a smooth real function is smooth on the full line. -/
theorem contDiff_dslope_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dslope f 0) := by
  have h := (contDiff_weighted_segment_jet hf 0).parametric_intervalIntegral
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
  rw [← iteratedDeriv_zero (f := dslope f 0), iteratedDeriv_dslope_zero_eq_intervalIntegral hf 0]
  exact h

/-- A bound for the next derivative bounds the divided-difference derivative on
the same unit frequency interval. -/
theorem abs_iteratedDeriv_dslope_zero_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) {K u : ℝ} (hu : |u| ≤ 1)
    (hK : ∀ x, |x| ≤ 1 → |iteratedDeriv (j + 1) f x| ≤ K) :
    |iteratedDeriv j (dslope f 0) u| ≤ K := by
  rw [iteratedDeriv_dslope_zero_eq_intervalIntegral hf j]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := K)
    (f := fun t => t ^ j * iteratedDeriv (j + 1) f (t * u)) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1.le]; exact ht.2
      have htu : |t * u| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans (by simpa only [one_mul] using hu)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg t) ht')).trans (hK _ htu))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

/-- Evenness makes the zero value in Mathlib's total division match the
derivative value in the divided difference. -/
theorem div_eq_dslope_zero_of_even {f : ℝ → ℝ} (he : Function.Even f) (h₀ : f 0 = 0) :
    (fun u => f u / u) = dslope f 0 := by
  funext u
  by_cases hu : u = 0
  · subst u
    rw [div_zero, dslope_same]
    simpa only [iteratedDeriv_one] using
      (iteratedDeriv_eq_zero_of_even_of_odd he (n := 1) (by decide)).symm
  · rw [dslope_of_ne _ hu, slope_def_field, h₀, sub_zero, sub_zero]

private theorem iteratedDeriv_succ_mul_id {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv (j + 1) (fun x => x * f x) =
      fun u => u * iteratedDeriv (j + 1) f u + (j + 1 : ℝ) * iteratedDeriv j f u := by
  have hD (i : ℕ) (u : ℝ) :
      HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f u) u := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv i (by simp) u).hasDerivAt
  induction j with
  | zero =>
    funext u
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    simpa only [iteratedDeriv_zero, id_eq, one_mul, Nat.cast_zero, zero_add, add_comm] using
      ((hasDerivAt_id u).fun_mul (hD 0 u)).deriv
  | succ j ih =>
    rw [iteratedDeriv_succ (n := j + 1), ih]
    funext u
    refine (((hasDerivAt_id u).fun_mul (hD (j + 1) u)).add
      ((hD j u).const_mul (j + 1 : ℝ))).deriv.trans ?_
    simp only [id_eq, one_mul, Nat.cast_succ]
    ring

private theorem abs_iteratedDeriv_mul_id_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) {K u : ℝ} (hu : |u| ≤ 1)
    (hK : ∀ i ≤ j, |iteratedDeriv i f u| ≤ K) :
    |iteratedDeriv j (fun x => x * f x) u| ≤ (j + 1 : ℝ) * K := by
  have hmain (i : ℕ) (hi : i ≤ j) : |u * iteratedDeriv i f u| ≤ K := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hK i hi)
  cases j with
  | zero =>
    simpa only [iteratedDeriv_zero, Nat.cast_zero, zero_add, one_mul] using hmain 0 le_rfl
  | succ j =>
    rw [iteratedDeriv_succ_mul_id hf j]
    have hj : 0 ≤ (j + 1 : ℝ) := add_nonneg (Nat.cast_nonneg j) zero_le_one
    have hb : |(j + 1 : ℝ) * iteratedDeriv j f u| ≤ (j + 1 : ℝ) * K := by
      rw [abs_mul, abs_of_nonneg hj]
      exact mul_le_mul_of_nonneg_left (hK j (Nat.le_succ j)) hj
    refine (abs_add_le _ _).trans ((add_le_add (hmain (j + 1) le_rfl) hb).trans ?_)
    rw [Nat.cast_succ]
    linarith only []

private theorem transferA_eq_components (M : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    transferA u M =
      (((M 0 0 + M 1 1 : ℝ) : ℂ) + Complex.I * ((u * M 0 1 - M 1 0 / u : ℝ) : ℂ)) / 2 := by
  simp only [transferA, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, div_mul_eq_div_div, Complex.div_I]
  ring

private theorem transferB_eq_components (M : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    transferB u M =
      (((M 0 0 - M 1 1 : ℝ) : ℂ) + Complex.I * ((u * M 0 1 + M 1 0 / u : ℝ) : ℂ)) / 2 := by
  simp only [transferB, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, div_mul_eq_div_div, Complex.div_I]
  ring

private theorem contDiff_complex_components {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => ((f x : ℂ) + Complex.I * (g x : ℂ)) / 2) :=
  ((Complex.ofRealCLM.contDiff.comp hf).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg))).div_const _

private theorem iteratedDeriv_ofReal_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (u : ℝ) :
    iteratedDeriv j (fun x => (f x : ℂ)) u = (↑(iteratedDeriv j f u) : ℂ) := by
  change iteratedDeriv j (Complex.ofRealCLM ∘ f) u = _
  rw [iteratedDeriv, Complex.ofRealCLM.iteratedFDeriv_comp_left
    (contDiffAt_nat_of_smooth hf j u) le_rfl]
  rfl

private theorem norm_iteratedDeriv_complex_components_le {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : ℕ) (u : ℝ) :
    ‖iteratedDeriv j (fun x => ((f x : ℂ) + Complex.I * (g x : ℂ)) / 2) u‖ ≤
      (|iteratedDeriv j f u| + |iteratedDeriv j g u|) / 2 := by
  have hfC : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hgC : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_add (contDiffAt_nat_of_smooth hfC j u)
    (contDiffAt_nat_of_smooth (contDiff_const.mul hgC) j u),
    iteratedDeriv_const_mul _ (contDiffAt_nat_of_smooth hgC j u),
    iteratedDeriv_ofReal_of_smooth hf, iteratedDeriv_ofReal_of_smooth hg,
    norm_div, ← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ zero_le_two
  simpa only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul] using
    norm_add_le (↑(iteratedDeriv j f u) : ℂ) (Complex.I * (↑(iteratedDeriv j g u) : ℂ))

section MatrixFamily

variable {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

private theorem lower_left_div_eq_dslope (he : Function.Even M) (h₀ : M 0 1 0 = 0) :
    (fun u => M u 1 0 / u) = dslope (fun u => M u 1 0) 0 :=
  div_eq_dslope_zero_of_even (fun u => congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ =>
    N 1 0) (he u)) h₀

/-- An entrywise bound through order `j + 1` controls the order `j` derivatives
of both traveling coefficients on the closed unit frequency interval. -/
theorem norm_iteratedDeriv_transferA_and_transferB_le (he : Function.Even M)
    (h₀ : M 0 1 0 = 0) (hs : ∀ i l, ContDiff ℝ ∞ (fun x => M x i l))
    (j : ℕ) {K u : ℝ} (hu : |u| ≤ 1)
    (hK : ∀ n ≤ j + 1, ∀ x : ℝ, |x| ≤ 1 → ∀ i l,
      |iteratedDeriv n (fun y => M y i l) x| ≤ K) :
    ‖iteratedDeriv j (fun x => transferA x (M x)) u‖ ≤ ((j : ℝ) + 4) * K / 2 ∧
      ‖iteratedDeriv j (fun x => transferB x (M x)) u‖ ≤ ((j : ℝ) + 4) * K / 2 := by
  let m := fun x => x * M x 0 1
  let q := fun x => M x 1 0 / x
  have hqeq : q = dslope (fun x => M x 1 0) 0 := lower_left_div_eq_dslope he h₀
  have hq : ContDiff ℝ ∞ q := hqeq ▸ contDiff_dslope_zero (hs 1 0)
  have hm : ContDiff ℝ ∞ m := contDiff_id.mul (hs 0 1)
  have hbq : |iteratedDeriv j q u| ≤ K := by
    rw [hqeq]
    exact abs_iteratedDeriv_dslope_zero_le (hs 1 0) j hu
      (fun x hx => hK (j + 1) le_rfl x hx 1 0)
  have hbm := abs_iteratedDeriv_mul_id_le (hs 0 1) j hu
    (fun n hn => hK n (hn.trans (Nat.le_succ j)) u hu 0 1)
  have h₀₀ := hK j (Nat.le_succ j) u hu 0 0
  have h₁₁ := hK j (Nat.le_succ j) u hu 1 1
  have hA := norm_iteratedDeriv_complex_components_le ((hs 0 0).add (hs 1 1))
    (hm.sub hq) j u
  have hB := norm_iteratedDeriv_complex_components_le ((hs 0 0).sub (hs 1 1))
    (hm.add hq) j u
  rw [iteratedDeriv_fun_add (contDiffAt_nat_of_smooth (hs 0 0) j u)
    (contDiffAt_nat_of_smooth (hs 1 1) j u),
    iteratedDeriv_fun_sub (contDiffAt_nat_of_smooth hm j u)
      (contDiffAt_nat_of_smooth hq j u)] at hA
  rw [iteratedDeriv_fun_sub (contDiffAt_nat_of_smooth (hs 0 0) j u)
    (contDiffAt_nat_of_smooth (hs 1 1) j u),
    iteratedDeriv_fun_add (contDiffAt_nat_of_smooth hm j u)
      (contDiffAt_nat_of_smooth hq j u)] at hB
  constructor
  · simp_rw [transferA_eq_components]
    apply hA.trans
    have hd := abs_add_le (iteratedDeriv j (fun x => M x 0 0) u)
      (iteratedDeriv j (fun x => M x 1 1) u)
    have hi := abs_sub (iteratedDeriv j m u) (iteratedDeriv j q u)
    change |iteratedDeriv j m u| ≤ (j + 1 : ℝ) * K at hbm
    linarith only [hd, hi, h₀₀, h₁₁, hbm, hbq]
  · simp_rw [transferB_eq_components]
    apply hB.trans
    have hd := abs_sub (iteratedDeriv j (fun x => M x 0 0) u)
      (iteratedDeriv j (fun x => M x 1 1) u)
    have hi := abs_add_le (iteratedDeriv j m u) (iteratedDeriv j q u)
    change |iteratedDeriv j m u| ≤ (j + 1 : ℝ) * K at hbm
    linarith only [hd, hi, h₀₀, h₁₁, hbm, hbq]

end MatrixFamily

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

/-- The normalized translation mode gives a vanishing lower-left entry in the
regular pulse transfer at zero. -/
theorem pulse_hill_transfer_lower_left_zero : M 0 1 0 = 0 := by
  have hflip := (hillSolution_zero_truncatedScaledPotential_endpoints
    hp hp₁ hη hscale hP hv hP₀ hv₀ hleast).2
  have hphase : realTransferPhase 0 (-L) (1, 0) = (1, 0) := by
    simp [realTransferPhase]
  have hcol := congrFun (hill_transfer_mulVec_hillSolution (u := 0) (a := -L) (b := L)
    hW (1, 0)) (1 : Fin 2)
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hphase, hflip, realTransferCoords] using hcol

/-- Every derivative of the actual lower-left quotient is a weighted average
of the next derivative of the regular transfer entry, including at zero. -/
theorem iteratedDeriv_pulse_hill_transfer_lower_left_div_eq_intervalIntegral (j : ℕ) :
    iteratedDeriv j (fun u => M u 1 0 / u) =
      fun u => ∫ t in (0 : ℝ)..1, t ^ j * iteratedDeriv (j + 1) (fun w => M w 1 0) (t * u) := by
  have hzero := pulse_hill_transfer_lower_left_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hL : 0 ≤ L := div_nonneg (mul_nonneg Real.pi_pos.le hη.le) zero_le_two
  rw [lower_left_div_eq_dslope (hill_transfer_even hW) hzero]
  exact iteratedDeriv_dslope_zero_eq_intervalIntegral
    (contDiff_hillTransfer_entry hW ((neg_nonpos.mpr hL).trans hL) 1 0) j

/-- The actual transmitted and reflected coefficients are globally smooth.
Their values at zero are minus one and zero, respectively. -/
theorem contDiff_pulse_transferA_and_transferB :
    ContDiff ℝ ∞ (fun u => transferA u (M u)) ∧
      ContDiff ℝ ∞ (fun u => transferB u (M u)) ∧
      transferA 0 (M 0) = -1 ∧ transferB 0 (M 0) = 0 := by
  have hL : 0 ≤ L := div_nonneg (mul_nonneg Real.pi_pos.le hη.le) zero_le_two
  have hzero := pulse_hill_transfer_lower_left_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨ha, hb⟩ := contDiff_transferA_and_transferB (hill_transfer_even hW) hzero
    (contDiff_hillTransfer_entry hW ((neg_nonpos.mpr hL).trans hL))
  have hdiag : M 0 0 0 = M 0 1 1 := hill_transfer_diagonal_eq hW hL
    (fun t _ => even_truncatedScaledPotential_of_oscillator hP hv hv₀ t)
  exact ⟨ha, hb,
    (pulse_transferA_zero_and_differentiable hp hp₁ hη hscale hP hv hP₀ hv₀ hleast).1,
    by simp [transferB, hdiag]⟩

end Pulse

/-- For every maximum order, one constant bounds all frequency derivatives up
to that order of both actual pulse coefficients on `|u| ≤ 1`, uniformly over
normalized oscillators of odd power at least three. -/
theorem exists_pulse_transfer_low_jet_bounds (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
      (hp : Odd p) (hp₃ : 3 ≤ p) (hη : 0 < η)
      (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
      (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
      (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi)),
      ∀ j ≤ k, ∀ u : ℝ, |u| ≤ 1 →
        let hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
        let L := Real.pi * η / 2
        let hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
        let M := fun x => hillTransfer x hW (-L) L
        ‖iteratedDeriv j (fun x => transferA x (M x)) u‖ ≤ C ∧
          ‖iteratedDeriv j (fun x => transferB x (M x)) u‖ ≤ C := by
  obtain ⟨K, hK, hjet⟩ := exists_pulseHillTransfer_jet_bounds (k + 1)
  refine ⟨((k : ℝ) + 4) * K / 2,
    div_pos (mul_pos (by linarith only [Nat.cast_nonneg (α := ℝ) k]) hK) zero_lt_two, ?_⟩
  intro p P v η hp hp₃ hη hscale hP hv hP₀ hv₀ hleast j hj u hu
  let hp₁ : 1 < p := (by decide : 1 < 3).trans_le hp₃
  let L := Real.pi * η / 2
  let hW := continuous_truncatedScaledPotential hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  let M := fun x => hillTransfer x hW (-L) L
  have hL : 0 ≤ L := div_nonneg (mul_nonneg Real.pi_pos.le hη.le) zero_le_two
  have hzero := pulse_hill_transfer_lower_left_zero hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hentry (n : ℕ) (hn : n ≤ j + 1) (x : ℝ) (_ : |x| ≤ 1) (i l : Fin 2) :
      |iteratedDeriv n (fun y => M y i l) x| ≤ K :=
    (hjet hp hp₃ hη hscale hP hv hP₀ hv₀ hleast L le_rfl n
      (hn.trans (Nat.succ_le_succ hj)) x i l).1
  obtain ⟨ha, hb⟩ := norm_iteratedDeriv_transferA_and_transferB_le
    (M := M) (hill_transfer_even hW) hzero
    (contDiff_hillTransfer_entry hW ((neg_nonpos.mpr hL).trans hL)) j hu hentry
  have hle : ((j : ℝ) + 4) * K / 2 ≤ ((k : ℝ) + 4) * K / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hj) 4) hK.le) zero_le_two
  exact ⟨ha.trans hle, hb.trans hle⟩

end NLW
