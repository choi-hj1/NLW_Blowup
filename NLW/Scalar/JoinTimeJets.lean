module

public import NLW.Scalar.JoinSymbol
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time jets of the logarithmic joining symbol

The affine logarithmic scale gives an inverse-logarithmic factor at each
time differentiation. The remaining profiles share the transition of the
original cutoff.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The order-zero profile is the joining cutoff. The successor profile
collects the derivatives of the scale factor and of the cutoff argument. -/
@[expose] noncomputable def joinTimeProfile : ℕ → ℝ → ℝ
  | 0 => joinCutoff
  | i + 1 => fun s => -(i : ℝ) * joinTimeProfile i s -
      (s + 4) * deriv (joinTimeProfile i) s

/-- The recursive time profiles are smooth at every order. -/
theorem contDiff_joinTimeProfile (i : ℕ) : ContDiff ℝ ∞ (joinTimeProfile i) := by
  induction i with
  | zero => exact contDiff_joinCutoff
  | succ i hi =>
    exact (contDiff_const.mul hi).sub
      ((contDiff_id.add contDiff_const).mul (contDiff_infty_iff_deriv.mp hi).2)

private theorem joinTimeProfile_tails (i : ℕ) :
    (∀ s : ℝ, s < 0 → joinTimeProfile i s = if i = 0 then 1 else 0) ∧
    (∀ s : ℝ, 1 < s → joinTimeProfile i s = 0) := by
  induction i with
  | zero =>
    exact ⟨fun _ hs => joinCutoff_eq_one hs.le, fun _ hs => joinCutoff_eq_zero hs.le⟩
  | succ i hi =>
    constructor
    · intro s hs
      have he : joinTimeProfile i =ᶠ[𝓝 s] fun _ => if i = 0 then 1 else 0 :=
        (gt_mem_nhds hs).mono fun t ht => hi.1 t ht
      have hd : deriv (joinTimeProfile i) s = 0 := he.deriv_eq.trans (deriv_const _ _)
      change -(i : ℝ) * joinTimeProfile i s - (s + 4) * deriv (joinTimeProfile i) s = _
      rw [hi.1 s hs, hd]
      cases i <;> simp
    · intro s hs
      have he : joinTimeProfile i =ᶠ[𝓝 s] fun _ => 0 :=
        (lt_mem_nhds hs).mono fun t ht => hi.2 t ht
      have hd : deriv (joinTimeProfile i) s = 0 := he.deriv_eq.trans (deriv_const _ _)
      change -(i : ℝ) * joinTimeProfile i s - (s + 4) * deriv (joinTimeProfile i) s = 0
      rw [hi.2 s hs, hd, mul_zero, mul_zero, sub_zero]

/-- At and below the lower endpoint the original profile is one and all higher
time profiles vanish. -/
theorem joinTimeProfile_eq_of_nonpos (i : ℕ) {s : ℝ} (hs : s ≤ 0) :
    joinTimeProfile i s = if i = 0 then 1 else 0 := by
  have hc : IsClosed {t | joinTimeProfile i t = if i = 0 then 1 else 0} :=
    isClosed_eq (contDiff_joinTimeProfile i).continuous continuous_const
  have hsub : Iio (0 : ℝ) ⊆ {t | joinTimeProfile i t = if i = 0 then 1 else 0} :=
    fun t ht => (joinTimeProfile_tails i).1 t ht
  exact closure_minimal hsub hc (by rwa [closure_Iio])

/-- At and above the upper endpoint all time profiles vanish. -/
theorem joinTimeProfile_eq_zero_of_one_le (i : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    joinTimeProfile i s = 0 := by
  have hc : IsClosed {t | joinTimeProfile i t = 0} :=
    isClosed_eq (contDiff_joinTimeProfile i).continuous continuous_const
  have hsub : Ioi (1 : ℝ) ⊆ {t | joinTimeProfile i t = 0} :=
    fun t ht => (joinTimeProfile_tails i).2 t ht
  exact closure_minimal hsub hc (by rwa [closure_Ioi])

/-- Every derivative of every time profile has a global bound depending only
on the two derivative orders. -/
theorem exists_norm_iteratedDeriv_joinTimeProfile_le (i j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖iteratedDeriv j (joinTimeProfile i) s‖ ≤ C := by
  have hF := (contDiff_joinTimeProfile i).continuous_iteratedDeriv j (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max C 1, zero_le_one.trans (le_max_right _ _), fun s => ?_⟩
  have htail (c : ℝ) (hc : ‖c‖ ≤ 1)
      (he : joinTimeProfile i =ᶠ[𝓝 s] fun _ => c) :
      ‖iteratedDeriv j (joinTimeProfile i) s‖ ≤ max C 1 := by
    rw [he.iteratedDeriv_eq j, iteratedDeriv_const]
    split
    · exact hc.trans (le_max_right _ _)
    · rw [norm_zero]
      exact zero_le_one.trans (le_max_right _ _)
  rcases lt_or_ge s 0 with hs | hs
  · refine htail (if i = 0 then 1 else 0) ?_ ?_
    · split <;> simp
    · exact (gt_mem_nhds hs).mono fun t ht => (joinTimeProfile_tails i).1 t ht
  · rcases le_or_gt s 1 with hs' | hs'
    · exact (hC s ⟨hs, hs'⟩).trans (le_max_left _ _)
    · exact htail 0 (by simp)
        ((lt_mem_nhds hs').mono fun t ht => (joinTimeProfile_tails i).2 t ht)

variable {h δ : ℝ}

local notation "L" => (fun a : ℝ => Real.log (sourceScheduleScale h δ a)⁻¹)

private theorem hasDerivAt_join_time_log {a : ℝ} (ha : L a ≠ 0) : HasDerivAt L δ a := by
  have hh : h ≠ 0 := by
    intro hz
    simp [hz, sourceScheduleScale] at ha
  have he (t : ℝ) : L t = δ * t + Real.log h⁻¹ := by
    change Real.log (sourceScheduleScale h δ t)⁻¹ = _
    rw [sourceScheduleScale, Real.log_inv, Real.log_inv,
      Real.log_mul hh (Real.exp_pos _).ne', Real.log_exp]
    ring
  simp_rw [he]
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id a).const_mul δ).add_const (Real.log h⁻¹))

private theorem hasDerivAt_join_time_profile {a : ℝ} (ha : L a ≠ 0)
    (i : ℕ) (u : ℝ) :
    HasDerivAt (fun t => (δ / L t) ^ i * joinTimeProfile i (u / L t - 4))
      ((δ / L a) ^ (i + 1) * joinTimeProfile (i + 1) (u / L a - 4)) a := by
  let w (t : ℝ) := δ / L t
  let q (t : ℝ) := u / L t - 4
  have hL := hasDerivAt_join_time_log ha
  have hw : HasDerivAt w (-(w a) ^ 2) a := by
    have hd := (hasDerivAt_const a δ).div hL ha
    convert hd using 1
    simp only [w, zero_mul, zero_sub]
    rw [div_pow]
    ring
  have hq : HasDerivAt q (-(q a + 4) * w a) a := by
    have hd := ((hasDerivAt_const a u).div hL ha).sub_const 4
    convert hd using 1
    simp only [w, q, zero_mul, zero_sub]
    field_simp [ha]
    ring
  have hp : HasDerivAt (fun t => w t ^ i) (-(i : ℝ) * w a ^ (i + 1)) a := by
    convert hw.fun_pow i using 1
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.succ_sub_one, pow_succ' (w a) (i + 1), pow_succ' (w a) i]
      ring
  have hc := ((contDiff_joinTimeProfile i).differentiable (by simp) (q a)).hasDerivAt.comp a hq
  change HasDerivAt (fun t => w t ^ i * joinTimeProfile i (q t))
    (w a ^ (i + 1) * joinTimeProfile (i + 1) (q a)) a
  convert hp.mul hc using 1
  · rfl
  · change w a ^ (i + 1) * (-(i : ℝ) * joinTimeProfile i (q a) -
      (q a + 4) * deriv (joinTimeProfile i) (q a)) = _
    simp only [Function.comp_apply, pow_succ]
    ring

/-- The actual time derivative of order `i` is the order-`i` profile at the
logarithmic cutoff argument, times the `i`-th power of the logarithmic slope
divided by the logarithmic scale. -/
theorem iteratedDeriv_joinSymbol_eq (i : ℕ) (ξ : Space) {a : ℝ} (ha : L a ≠ 0) :
    iteratedDeriv i (fun t => joinSymbol h δ (t, ξ)) a =
      (δ / L a) ^ i * joinTimeProfile i (Real.log (japaneseBracket ξ) / L a - 4) := by
  induction i generalizing a with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul, joinTimeProfile, joinSymbol]
  | succ i hi =>
    let u := Real.log (japaneseBracket ξ)
    have hL := hasDerivAt_join_time_log ha
    have he : iteratedDeriv i (fun t => joinSymbol h δ (t, ξ)) =ᶠ[𝓝 a]
        (fun t => (δ / L t) ^ i * joinTimeProfile i (u / L t - 4)) :=
      (hL.continuousAt.eventually_ne ha).mono fun _ ht => hi ht
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hasDerivAt_join_time_profile ha i u).deriv

/-- For each order there is one smooth profile for all times and frequencies.
Its lower tail is constant and its upper tail is zero. -/
theorem exists_joinSymbol_time_profile (i : ℕ) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧
      (∀ s ≤ 0, P s = if i = 0 then 1 else 0) ∧ (∀ s ≥ 1, P s = 0) ∧
      ∀ (h δ a : ℝ) (ξ : Space), 0 < Real.log (sourceScheduleScale h δ a)⁻¹ →
        iteratedDeriv i (fun t => joinSymbol h δ (t, ξ)) a =
          (δ / Real.log (sourceScheduleScale h δ a)⁻¹) ^ i *
            P (Real.log (japaneseBracket ξ) / Real.log (sourceScheduleScale h δ a)⁻¹ - 4) :=
  ⟨joinTimeProfile i, contDiff_joinTimeProfile i,
    fun _ hs => joinTimeProfile_eq_of_nonpos i hs,
    fun _ hs => joinTimeProfile_eq_zero_of_one_le i hs,
    fun _ _ _ ξ ha => iteratedDeriv_joinSymbol_eq i ξ ha.ne'⟩

/-- Every positive time derivative vanishes at and beyond the frequency
endpoints of the transition. -/
theorem iteratedDeriv_joinSymbol_eq_zero_of_outside (i : ℕ) (hi : 0 < i) (ξ : Space)
    (hh : 0 < h) {a : ℝ} (ha : 0 < L a)
    (hξ : japaneseBracket ξ ≤ (sourceScheduleScale h δ a ^ 4)⁻¹ ∨
      (sourceScheduleScale h δ a ^ 5)⁻¹ ≤ japaneseBracket ξ) :
    iteratedDeriv i (fun t => joinSymbol h δ (t, ξ)) a = 0 := by
  have hlog (n : ℕ) :
      Real.log (sourceScheduleScale h δ a ^ n)⁻¹ = (n : ℝ) * L a := by
    rw [← inv_pow, Real.log_pow]
  rw [iteratedDeriv_joinSymbol_eq i ξ ha.ne']
  rcases hξ with hlo | hhi
  · have hlow := Real.log_le_log (japaneseBracket_pos ξ) hlo
    rw [hlog] at hlow
    have hs : Real.log (japaneseBracket ξ) / L a - 4 ≤ 0 :=
      sub_nonpos.mpr ((div_le_iff₀ ha).2 (by simpa only [Nat.cast_ofNat] using hlow))
    rw [joinTimeProfile_eq_of_nonpos i hs, ite_eq_right hi.ne', mul_zero]
  · have hpos : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
    have hhigh := Real.log_le_log (inv_pos.mpr (pow_pos hpos 5)) hhi
    rw [hlog] at hhigh
    have hq : 5 ≤ Real.log (japaneseBracket ξ) / L a :=
      (le_div_iff₀ ha).2 (by simpa only [Nat.cast_ofNat] using hhigh)
    have hs : 1 ≤ Real.log (japaneseBracket ξ) / L a - 4 := by linarith only [hq]
    rw [joinTimeProfile_eq_zero_of_one_le i hs, mul_zero]

/-- The bound retains the full inverse-logarithmic power on the tail
`1 ≤ L`, with a constant depending only on the time derivative order. -/
theorem exists_norm_iteratedDeriv_joinSymbol_le (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h δ a : ℝ) (ξ : Space),
      1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
        ‖iteratedDeriv i (fun t => joinSymbol h δ (t, ξ)) a‖ ≤
          C * (‖δ‖ / Real.log (sourceScheduleScale h δ a)⁻¹) ^ i := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedDeriv_joinTimeProfile_le i 0
  refine ⟨C, hC, fun h δ a ξ ha => ?_⟩
  have hp : 0 < Real.log (sourceScheduleScale h δ a)⁻¹ := zero_lt_one.trans_le ha
  rw [iteratedDeriv_joinSymbol_eq i ξ hp.ne', norm_mul, norm_pow, norm_div,
    Real.norm_of_nonneg hp.le, mul_comm C]
  exact mul_le_mul_of_nonneg_left (by simpa only [iteratedDeriv_zero] using hb _)
    (pow_nonneg (div_nonneg (norm_nonneg _) hp.le) _)

end NLW
