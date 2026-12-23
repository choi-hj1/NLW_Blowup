module

public import NLW.Oscillator.HighScatter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The transmitted mode on the shifted line

The complex hyperbolic tangent gives an explicit solution of the shifted
limiting oscillator. Its free coordinates identify the incoming and
transmitted waves directly.
-/

public section

open Complex (I)
open Filter
open scoped Topology

namespace NLW

/-- The complex argument along the shifted line in the rescaled coordinate. -/
@[expose] noncomputable def shiftedReflectionlessArgument (u x : ℝ) : ℂ :=
  I * (Real.pi : ℂ) / 2 + ((x : ℂ) - I) / (u : ℂ)

/-- The limiting shifted potential in the unit-frequency equation. -/
@[expose] noncomputable def shiftedReflectionlessPotential (u x : ℝ) : ℂ :=
  2 / (u : ℂ) ^ 2 / Complex.cosh (shiftedReflectionlessArgument u x) ^ 2

/-- The positive-frequency mode normalized to have incoming forward amplitude one. -/
@[expose] noncomputable def shiftedReflectionlessMode (u x : ℝ) : ℂ :=
  Complex.exp (I * (x : ℂ)) *
    (((u : ℂ) * I - Complex.tanh (shiftedReflectionlessArgument u x)) / ((u : ℂ) * I + 1))

/-- The constant used to normalize the incoming wave is nonzero. -/
theorem shiftedReflectionlessMode_denominator_ne_zero (u : ℝ) :
    (u : ℂ) * I + 1 ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [Complex.add_re, Complex.mul_re] at hr

private theorem shiftedReflectionlessArgument_eq (u x : ℝ) :
    shiftedReflectionlessArgument u x = ((x / u : ℝ) : ℂ) +
      ((Real.pi / 2 - 1 / u : ℝ) : ℂ) * I := by
  simp only [shiftedReflectionlessArgument, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

/-- The shifted line lies strictly between adjacent zeros in imaginary height. -/
theorem cosh_shiftedReflectionlessArgument_ne_zero {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    Complex.cosh (shiftedReflectionlessArgument u x) ≠ 0 := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have hdiv : 1 / u ≤ 1 := (div_le_iff₀ hu_pos).2 (by simpa only [one_mul] using hu)
  have hcos : 0 < Real.cos (Real.pi / 2 - 1 / u) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi],
      sub_lt_self _ (div_pos one_pos hu_pos)⟩
  have h : 0 < (Complex.cosh (shiftedReflectionlessArgument u x)).re := by
    rw [shiftedReflectionlessArgument_eq, Complex.cosh_add, Complex.cosh_mul_I,
      Complex.sinh_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simpa only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      sub_self, add_zero] using mul_pos (Real.cosh_pos (x / u)) hcos
  intro hz
  simp only [hz, Complex.zero_re, lt_irrefl] at h

local notation "τ" => fun (u x : ℝ) => Complex.tanh (shiftedReflectionlessArgument u x)
local notation "d" => fun (u : ℝ) => (u : ℂ) * I + 1

private theorem one_sub_tanh_sq {z : ℂ} (h : Complex.cosh z ≠ 0) :
    1 - Complex.tanh z ^ 2 = 1 / Complex.cosh z ^ 2 := by
  rw [Complex.tanh_eq_sinh_div_cosh]
  field_simp [h]
  linear_combination Complex.cosh_sq_sub_sinh_sq z

private theorem hasDerivAt_shifted_tanh {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    HasDerivAt (τ u) ((1 - (τ u x) ^ 2) / (u : ℂ)) x := by
  let z := shiftedReflectionlessArgument u x
  have hz : HasDerivAt (shiftedReflectionlessArgument u) (1 / (u : ℂ)) x :=
    ((Complex.ofRealCLM.hasDerivAt.sub_const I).div_const (u : ℂ)).const_add
      (I * (Real.pi : ℂ) / 2)
  have hc : Complex.cosh z ≠ 0 := cosh_shiftedReflectionlessArgument_ne_zero hu x
  have ht : HasDerivAt Complex.tanh (1 - Complex.tanh z ^ 2) z := by
    rw [one_sub_tanh_sq hc, show Complex.tanh = Complex.sinh / Complex.cosh from
      funext Complex.tanh_eq_sinh_div_cosh]
    simpa only [← pow_two, Complex.cosh_sq_sub_sinh_sq] using
      (Complex.hasDerivAt_sinh z).div (Complex.hasDerivAt_cosh z) hc
  change HasDerivAt (Complex.tanh ∘ shiftedReflectionlessArgument u)
    ((1 - Complex.tanh z ^ 2) / (u : ℂ)) x
  rw [div_eq_mul_one_div]
  exact ht.comp x hz

private theorem hasDerivAt_shifted_plane_wave (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (I * (t : ℂ))) (Complex.exp (I * (x : ℂ)) * I) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  simpa only [mul_one] using (h.const_mul I).cexp

local notation "A" => fun (u x : ℝ) => ((u : ℂ) * I - τ u x) / d u
local notation "B" => fun (u x : ℝ) => (1 - (τ u x) ^ 2) / (u : ℂ) / d u

private theorem hasDerivAt_shifted_amplitude {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    HasDerivAt (A u) (-(B u x)) x := by
  simpa only [neg_div] using
    ((hasDerivAt_shifted_tanh hu x).const_sub ((u : ℂ) * I)).div_const (d u)

/-- The first derivative of the transmitted mode on the real parameter line. -/
theorem hasDerivAt_shiftedReflectionlessMode {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    HasDerivAt (shiftedReflectionlessMode u)
      (Complex.exp (I * (x : ℂ)) *
        (I * A u x - B u x)) x := by
  have h := (hasDerivAt_shifted_plane_wave x).mul (hasDerivAt_shifted_amplitude hu x)
  unfold shiftedReflectionlessMode
  convert h using 1
  ring

private theorem hasDerivAt_shifted_correction {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    HasDerivAt (B u) (-(2 * τ u x / (u : ℂ) * B u x)) x := by
  have h := ((((hasDerivAt_shifted_tanh hu x).fun_pow 2).const_sub 1).div_const
    (u : ℂ)).div_const (d u)
  convert h using 1
  push_cast
  ring

/-- The derivative of the velocity satisfies the shifted oscillator equation. -/
theorem hasDerivAt_deriv_shiftedReflectionlessMode {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    HasDerivAt (deriv (shiftedReflectionlessMode u))
      (-(1 + shiftedReflectionlessPotential u x) * shiftedReflectionlessMode u x) x := by
  have hvel : deriv (shiftedReflectionlessMode u) = fun t : ℝ =>
      Complex.exp (I * (t : ℂ)) * (I * A u t - B u t) :=
    funext fun t => (hasDerivAt_shiftedReflectionlessMode hu t).deriv
  have h := (hasDerivAt_shifted_plane_wave x).mul
    (((hasDerivAt_shifted_amplitude hu x).const_mul I).sub (hasDerivAt_shifted_correction hu x))
  have hpot : shiftedReflectionlessPotential u x = 2 * (1 - (τ u x) ^ 2) / (u : ℂ) ^ 2 := by
    rw [shiftedReflectionlessPotential,
      one_sub_tanh_sq (cosh_shiftedReflectionlessArgument_ne_zero hu x)]
    ring
  have hbase : shiftedReflectionlessPotential u x * A u x =
      2 * (I - τ u x / (u : ℂ)) * B u x := by
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hu).ne'
    rw [hpot]
    field_simp [hu', shiftedReflectionlessMode_denominator_ne_zero u]
  rw [hvel]
  convert h using 1
  change -(1 + shiftedReflectionlessPotential u x) * (Complex.exp (I * (x : ℂ)) * A u x) = _
  simp only [Pi.sub_apply]
  linear_combination
    -Complex.exp (I * (x : ℂ)) * hbase -
    (Complex.exp (I * (x : ℂ)) * A u x) * Complex.I_sq

/-- The normalized mode solves the unit-frequency oscillator equation everywhere on the line. -/
theorem shiftedReflectionlessMode_ode {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    deriv (deriv (shiftedReflectionlessMode u)) x +
      (1 + shiftedReflectionlessPotential u x) * shiftedReflectionlessMode u x = 0 := by
  rw [(hasDerivAt_deriv_shiftedReflectionlessMode hu x).deriv, neg_mul, neg_add_cancel]

private theorem re_shiftedReflectionlessArgument (u x : ℝ) :
    (shiftedReflectionlessArgument u x).re = x / u := by
  rw [shiftedReflectionlessArgument_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, zero_mul, sub_self, add_zero]

private theorem tendsto_exp_shifted_atBot {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x => Complex.exp (shiftedReflectionlessArgument u x)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const hu)).congr fun x => ?_
  change Real.exp (x / u) = ‖Complex.exp (shiftedReflectionlessArgument u x)‖
  rw [Complex.norm_exp, re_shiftedReflectionlessArgument]

private theorem tendsto_exp_neg_shifted_atTop {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x => Complex.exp (-shiftedReflectionlessArgument u x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hx : Tendsto (fun x : ℝ => x / u) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hu).2 tendsto_id
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hx).congr fun x => ?_
  change Real.exp (-(x / u)) = ‖Complex.exp (-shiftedReflectionlessArgument u x)‖
  rw [Complex.norm_exp, Complex.neg_re, re_shiftedReflectionlessArgument]

/-- The shifted hyperbolic tangent tends to minus one at the incoming end. -/
theorem tendsto_tanh_shiftedReflectionlessArgument_atBot {u : ℝ} (hu : 0 < u) :
    Tendsto (τ u) atBot (𝓝 (-1)) := by
  have he := (tendsto_exp_shifted_atBot hu).pow 2
  have h := (he.sub (tendsto_const_nhds (x := (1 : ℂ)))).div
    (he.add (tendsto_const_nhds (x := (1 : ℂ)))) (by norm_num)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_sub, div_one] at h
  refine h.congr fun x => ?_
  let z := shiftedReflectionlessArgument u x
  have hexp : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  change (Complex.exp z ^ 2 - 1) / (Complex.exp z ^ 2 + 1) = Complex.tanh z
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0)]
  calc
    _ = ((Complex.exp z - Complex.exp (-z)) * Complex.exp z) /
        ((Complex.exp z + Complex.exp (-z)) * Complex.exp z) := by
      rw [sub_mul, add_mul, hexp, pow_two]
    _ = _ := mul_div_mul_right _ _ (Complex.exp_ne_zero z)

/-- The shifted hyperbolic tangent tends to one at the outgoing end. -/
theorem tendsto_tanh_shiftedReflectionlessArgument_atTop {u : ℝ} (hu : 0 < u) :
    Tendsto (τ u) atTop (𝓝 1) := by
  have he := (tendsto_exp_neg_shifted_atTop hu).pow 2
  have h := ((tendsto_const_nhds (x := (1 : ℂ))).sub he).div
    ((tendsto_const_nhds (x := (1 : ℂ))).add he) (by norm_num)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sub_zero, div_one] at h
  refine h.congr fun x => ?_
  let z := shiftedReflectionlessArgument u x
  have hexp : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  change (1 - Complex.exp (-z) ^ 2) / (1 + Complex.exp (-z) ^ 2) = Complex.tanh z
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0)]
  calc
    _ = ((Complex.exp z - Complex.exp (-z)) * Complex.exp (-z)) /
        ((Complex.exp z + Complex.exp (-z)) * Complex.exp (-z)) := by
      rw [sub_mul, add_mul, hexp, pow_two]
    _ = _ := mul_div_mul_right _ _ (Complex.exp_ne_zero (-z))

private theorem freeCoeffPair_shiftedReflectionlessMode {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    freeCoeffPair 1 (shiftedReflectionlessMode u) (deriv (shiftedReflectionlessMode u)) x =
      (A u x - B u x / (2 * I), Complex.exp (2 * (I * (x : ℂ))) * (B u x / (2 * I))) := by
  have hcancel : Complex.exp (I * (x : ℂ)) * Complex.exp (-(I * (x : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [freeCoeffPair, freeCoeffA, freeCoeffB, (hasDerivAt_shiftedReflectionlessMode hu x).deriv,
    shiftedReflectionlessMode]
  simp only [Complex.ofReal_one, one_mul]
  apply Prod.ext
  · change (_ + _) / 2 * _ = _
    calc
      _ = (A u x - B u x / (2 * I)) *
          (Complex.exp (I * (x : ℂ)) * Complex.exp (-(I * (x : ℂ)))) := by
        field_simp [Complex.I_ne_zero]
        ring
      _ = _ := by rw [hcancel, mul_one]
  · change (_ - _) / 2 * _ =
      Complex.exp (2 * (I * (x : ℂ))) * (B u x / (2 * I))
    rw [show Complex.exp (2 * (I * (x : ℂ))) =
      Complex.exp (I * (x : ℂ)) * Complex.exp (I * (x : ℂ)) by rw [two_mul, Complex.exp_add]]
    field_simp [Complex.I_ne_zero]
    ring

private theorem tendsto_freeCoeffPair_shiftedReflectionlessMode {u : ℝ} (hu : 1 ≤ u)
    {l : Filter ℝ} {a : ℂ} (ht : Tendsto (τ u) l (𝓝 a)) (ha : a ^ 2 = 1) :
    Tendsto (freeCoeffPair 1 (shiftedReflectionlessMode u) (deriv (shiftedReflectionlessMode u)))
      l (𝓝 (((u : ℂ) * I - a) / d u, 0)) := by
  have hA := (ht.const_sub ((u : ℂ) * I)).div_const (d u)
  have hB : Tendsto (fun x => B u x / (2 * I)) l (𝓝 0) := by
    simpa only [ha, sub_self, zero_div] using
      ((((ht.pow 2).const_sub (1 : ℂ)).div_const (u : ℂ)).div_const (d u)).div_const (2 * I)
  have hBack : Tendsto (fun x : ℝ => Complex.exp (2 * (I * (x : ℂ))) * (B u x / (2 * I)))
      l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hB ⊢
    refine hB.congr fun x => ?_
    rw [norm_mul, show (2 : ℂ) * (I * (x : ℂ)) = I * ((2 * x : ℝ) : ℂ) by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul]
  have hFront := hA.sub hB
  rw [sub_zero] at hFront
  exact (hFront.prodMk_nhds hBack).congr fun x => (freeCoeffPair_shiftedReflectionlessMode hu x).symm

/-- The incoming free amplitudes are one in the forward direction and zero in reverse. -/
theorem tendsto_freeCoeffPair_shiftedReflectionlessMode_atBot {u : ℝ} (hu : 1 ≤ u) :
    Tendsto (freeCoeffPair 1 (shiftedReflectionlessMode u) (deriv (shiftedReflectionlessMode u)))
      atBot (𝓝 (1, 0)) := by
  simpa only [sub_neg_eq_add, div_self (shiftedReflectionlessMode_denominator_ne_zero u)] using
    tendsto_freeCoeffPair_shiftedReflectionlessMode hu
      (tendsto_tanh_shiftedReflectionlessArgument_atBot (zero_lt_one.trans_le hu)) (by norm_num)

/-- The outgoing amplitudes consist of the transmission coefficient and zero reflection. -/
theorem tendsto_freeCoeffPair_shiftedReflectionlessMode_atTop {u : ℝ} (hu : 1 ≤ u) :
    Tendsto (freeCoeffPair 1 (shiftedReflectionlessMode u) (deriv (shiftedReflectionlessMode u)))
      atTop (𝓝 (((u : ℂ) * I - 1) / ((u : ℂ) * I + 1), 0)) :=
  tendsto_freeCoeffPair_shiftedReflectionlessMode hu
    (tendsto_tanh_shiftedReflectionlessArgument_atTop (zero_lt_one.trans_le hu)) (by norm_num)

/-- The transmitted amplitude has unit norm. -/
theorem norm_shiftedReflectionlessMode_transmission (u : ℝ) :
    ‖((u : ℂ) * I - 1) / ((u : ℂ) * I + 1)‖ = 1 := by
  have hconj : (u : ℂ) * I - 1 = -star ((u : ℂ) * I + 1) := by
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_one]
    ring
  rw [hconj, norm_div, norm_neg, Complex.star_def, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (shiftedReflectionlessMode_denominator_ne_zero u))]

end NLW
