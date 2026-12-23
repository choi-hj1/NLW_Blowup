module

public import NLW.Scalar.SmoothLevels

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Terminal time weights

Superlinear growth of the smooth level limit absorbs powers of time and of
the inverse scale. The reciprocal exponential weight then gives integrable
polynomially weighted functions on positive half-lines.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace NLW

variable {γ ν h δ : ℝ} {A t : ℕ → ℝ}

local notation "H" => (fun a : ℝ ↦ h * Real.exp (-δ * a))
local notation "f" => (smoothLevelLimit γ ν A t)

/-- Any real powers of time and of the inverse scale lie below the level
exponential on a tail, with an arbitrary linear margin in the exponent. -/
theorem eventually_rpow_mul_inv_scale_rpow_le_exp_smoothLevelLimit
    (hh : 0 < h) (hν : 0 < ν) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (p q r : ℝ) :
    ∀ᶠ a in atTop, a ^ p * (H a)⁻¹ ^ q ≤ Real.exp (f a - r * a) := by
  let C := max p 0 + q * δ + |q * Real.log h|
  have hs := (tendsto_smoothLevelLimit_div_atTop (γ := γ) hν ht hA).eventually_ge_atTop (C + r)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs] with a ha hfa
  have ha₀ := zero_lt_one.trans_le ha
  have hH : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hlog : Real.log (H a)⁻¹ = δ * a - Real.log h := by
    change Real.log (h * Real.exp (-δ * a))⁻¹ = _
    rw [Real.log_inv, Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [Real.rpow_def_of_pos ha₀, Real.rpow_def_of_pos (inv_pos.mpr hH),
    ← Real.exp_add, hlog, Real.exp_le_exp]
  have hp : Real.log a * p ≤ a * max p 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left p 0) (Real.log_nonneg ha)).trans
      (mul_le_mul_of_nonneg_right (Real.log_le_self ha₀.le) (le_max_right p 0))
  have hq : -(q * Real.log h) ≤ |q * Real.log h| * a :=
    (neg_le_abs (q * Real.log h)).trans
      (le_mul_of_one_le_right (abs_nonneg _) ha)
  have hf := (le_div_iff₀ ha₀).mp hfa
  dsimp only [C] at hf
  linarith only [hp, hq, hf]

/-- A finite linear combination of mixed powers of time and the inverse
scale is dominated in absolute value by the level exponential on a tail.
The exponent may be reduced by any fixed linear function of time. -/
theorem eventually_abs_sum_rpow_mul_inv_scale_rpow_le_exp_smoothLevelLimit
    (hh : 0 < h) (hν : 0 < ν) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    {ι : Type*} (s : Finset ι) (c p q : ι → ℝ) (r : ℝ) :
    ∀ᶠ a in atTop, |∑ i ∈ s, c i * (a ^ p i * (H a)⁻¹ ^ q i)| ≤
      Real.exp (f a - r * a) := by
  have hb := (Finset.eventually_all s).2 fun i _ ↦
    eventually_rpow_mul_inv_scale_rpow_le_exp_smoothLevelLimit (δ := δ) (γ := γ)
      hh hν ht hA (p i) (q i) (r + 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (∑ i ∈ s, |c i|), hb]
    with a ha hc hbound
  calc
    |∑ i ∈ s, c i * (a ^ p i * (H a)⁻¹ ^ q i)| ≤
        ∑ i ∈ s, |c i * (a ^ p i * (H a)⁻¹ ^ q i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |c i| * Real.exp (f a - (r + 1) * a) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (zero_le_one.trans ha) _) (Real.rpow_nonneg
          (inv_nonneg.mpr (mul_pos hh (Real.exp_pos _)).le) _))]
      exact mul_le_mul_of_nonneg_left (hbound i hi) (abs_nonneg _)
    _ ≤ Real.exp a * Real.exp (f a - (r + 1) * a) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hc.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp a)))
        (Real.exp_pos _).le
    _ = Real.exp (f a - r * a) := by rw [← Real.exp_add]; congr 1; ring

private theorem integrableOn_pow_mul_exp_neg_smoothLevelLimit
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) {b : ℝ}
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ici b))
    (hbound : ∀ᶠ a in atTop, |w a| ≤ Real.exp (f a - a))
    {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun a ↦ (w a * Real.exp (-f a)) ^ n) (Ici b) := by
  have hexp : Continuous (fun a ↦ Real.exp (-f a)) :=
    Real.continuous_exp.comp (contDiff_smoothLevelLimit γ ν ht hA).continuous.neg
  have hcont : ContinuousOn (fun a ↦ (w a * Real.exp (-f a)) ^ n) (Ici b) :=
    (hw.mul hexp.continuousOn).pow n
  apply (hcont.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    (g := fun a : ℝ ↦ Real.exp (-a))
  · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ), hbound] with a ha hb
    have hdecay : |w a * Real.exp (-f a)| ≤ Real.exp (-a) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (f a - a) * Real.exp (-f a) :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = Real.exp (-a) := by rw [← Real.exp_add]; congr 1; ring
    rw [one_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ |w a * Real.exp (-f a)| :=
        pow_le_of_le_one (abs_nonneg _)
          (hdecay.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))) hn.ne'
      _ ≤ Real.exp (-a) := hdecay
  · refine ⟨Ici b, Ici_mem_atTop b, ?_⟩
    simpa only [IntegrableOn, restrict_Ioi_eq_restrict_Ici] using integrableOn_exp_neg_Ioi b

private theorem continuousOn_rpow_mul_inv_scale_rpow (hh : 0 < h) {b : ℝ}
    (hb : 0 < b) (p q : ℝ) :
    ContinuousOn (fun a : ℝ ↦ a ^ p * (H a)⁻¹ ^ q) (Ici b) := by
  have hscale : Continuous H :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  exact (continuous_id.continuousOn.rpow_const fun a ha ↦
    Or.inl (hb.trans_le ha).ne').mul
      (((hscale.inv₀ fun a ↦ (hpos a).ne').continuousOn).rpow_const fun a _ ↦
        Or.inl (inv_pos.mpr (hpos a)).ne')

/-- A monomial in time and the inverse scale, multiplied by the reciprocal
level exponential, has integrable positive integer powers on any positive
half-line. This includes the function itself and its square. -/
theorem integrableOn_rpow_mul_inv_scale_rpow_mul_exp_neg_smoothLevelLimit
    (hh : 0 < h) (hν : 0 < ν) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    {b : ℝ} (hb : 0 < b) (p q : ℝ) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun a ↦ (a ^ p * (H a)⁻¹ ^ q * Real.exp (-f a)) ^ n) (Ici b) := by
  refine integrableOn_pow_mul_exp_neg_smoothLevelLimit ht hA
    (continuousOn_rpow_mul_inv_scale_rpow (δ := δ) hh hb p q) ?_ hn
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_rpow_mul_inv_scale_rpow_le_exp_smoothLevelLimit (δ := δ) (γ := γ)
      hh hν ht hA p q 1] with a ha hbound
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ha) _)
    (Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hh (Real.exp_pos _)).le) _))]
  simpa only [one_mul] using hbound

/-- A finite linear combination of mixed powers multiplied by the reciprocal
level exponential has integrable positive integer powers on any positive half-line. -/
theorem integrableOn_sum_rpow_mul_inv_scale_rpow_mul_exp_neg_smoothLevelLimit
    (hh : 0 < h) (hν : 0 < ν) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    {b : ℝ} (hb : 0 < b) {ι : Type*} (s : Finset ι) (c p q : ι → ℝ)
    {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun a ↦ ((∑ i ∈ s, c i * (a ^ p i * (H a)⁻¹ ^ q i)) *
      Real.exp (-f a)) ^ n) (Ici b) := by
  apply integrableOn_pow_mul_exp_neg_smoothLevelLimit ht hA _ _ hn
  · exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
      (continuousOn_rpow_mul_inv_scale_rpow hh hb (p i) (q i))
  · simpa only [one_mul] using
      eventually_abs_sum_rpow_mul_inv_scale_rpow_le_exp_smoothLevelLimit
        (δ := δ) (γ := γ) hh hν ht hA s c p q 1

end NLW
