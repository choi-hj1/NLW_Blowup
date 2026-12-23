module

public import NLW.Acoustic.VanishCloseRayGeomPath
public import NLW.Acoustic.VanishCloseRayGeomStop

import NLW.Scalar.RayTangency
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The stopping argument near a direction copy

Lemma 7.5 for class (ii) with `k(0) < c₅`. Over a parameter length `A₅ α` the magnitude stays below
the threshold, the quantity `u = 1 + n` stays above a positive constant, and `κ` decreases at a rate
`≥ c / α`. Hence `κ` leaves every interval `[-1/4, 3]`. The lower bound of `u` follows from the
monotone combination `log u - Q² κ`, as in step 1 of the proof of Lemma 7.5.

* `exitFloor`, `exitTime`, `exitSmall`: the constants `u₀`, `A₅`, `c₅`.
* `false_of_exit_rates`: the contradiction for functions with these rates.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NLW

/-- The lower bound of `1 + n` during the stopping argument. -/
@[expose] def exitFloor (Q : ℝ) : ℝ := Real.exp (-(3 * Q ^ 2 + 1))

/-- The parameter length of the stopping argument in units of `α`. -/
@[expose] def exitTime (Q : ℝ) : ℝ := 4 * Q / exitFloor Q

/-- The magnitudes for which the stopping argument applies. -/
@[expose] def exitSmall (Q : ℝ) : ℝ := Real.exp (-(Q * exitTime Q)) / 32

theorem exitFloor_pos (Q : ℝ) : 0 < exitFloor Q := Real.exp_pos _

theorem exitTime_pos {Q : ℝ} (hQ : 0 < Q) : 0 < exitTime Q :=
  div_pos (by positivity) (exitFloor_pos Q)

theorem exitSmall_pos (Q : ℝ) : 0 < exitSmall Q := div_pos (Real.exp_pos _) (by norm_num)

variable {κ u k : ℝ → ℝ} {α Q s : ℝ}

/-- The rates of `RayGeomPhaseData.exit_rates` at a parameter. -/
@[expose] def exitRates (α Q : ℝ) (κ u k : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ k' u' κ' : ℝ, HasDerivAt k k' t ∧ |k'| ≤ Q / α * k t ∧ HasDerivAt u u' t ∧
    -(Q / α * u t ^ 2) - Q / √α ≤ u' ∧ HasDerivAt κ κ' t ∧ κ' ≤ -(u t / (Q * α)) + Q / √α

/-- On an interval where the rates hold and `u ≥ u₀`, the magnitude grows at most
exponentially. -/
private theorem magnitude_le (hs : 0 ≤ s)
    (hk : ∀ t, 0 < k t) (hkac : AbsolutelyContinuousOnInterval k 0 s)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 s), exitRates α Q κ u k t) :
    k s ≤ k 0 * Real.exp (Q / α * s) := by
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ Real.log (k t)) 0 s :=
    absolutelyContinuousOnInterval_comp_of_contDiffAt hkac fun t _ ↦
      Real.contDiffAt_log.mpr (hk t).ne'
  have h := sub_le_mul_of_ae_deriv_le hs hac (rate := Q / α) (hr.mono fun t ht ↦ by
    obtain ⟨k', -, -, d, hb, -⟩ := ht
    rw [(HasDerivAt.log d (hk t).ne').deriv, div_le_iff₀ (hk t)]
    exact (le_abs_self k').trans hb)
  rw [sub_zero] at h
  have h₁ : Real.log (k s) ≤ Real.log (k 0) + Q / α * s := by linarith only [h]
  have h₂ := Real.exp_le_exp.mpr h₁
  rwa [Real.exp_add, Real.exp_log (hk s), Real.exp_log (hk 0)] at h₂

/-- The combination `log u - Q² κ` decreases at most at the rate `(Q / u₀ + Q³) / √α`. -/
private theorem log_ge (hα : 0 < α) (hQ : 0 < Q) (hs : 0 ≤ s) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hu : ∀ t ∈ Icc 0 s, u₀ ≤ u t) (huac : AbsolutelyContinuousOnInterval u 0 s)
    (hκac : AbsolutelyContinuousOnInterval κ 0 s)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 s), exitRates α Q κ u k t) :
    Real.log (u 0) + Q ^ 2 * (κ s - κ 0) - (Q / u₀ + Q ^ 3) / √α * s ≤ Real.log (u s) := by
  have ha : 0 < √α := Real.sqrt_pos.mpr hα
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ Real.log (u t)) 0 s :=
    absolutelyContinuousOnInterval_comp_of_contDiffAt huac fun t ht ↦
      Real.contDiffAt_log.mpr (hu₀.trans_le (hu t (by rwa [uIcc_of_le hs] at ht))).ne'
  have hac' : AbsolutelyContinuousOnInterval (fun t ↦ Q ^ 2 * κ t - Real.log (u t)) 0 s :=
    (hκac.const_mul (Q ^ 2)).sub hac
  have h := sub_le_mul_of_ae_deriv_le hs hac' (rate := (Q / u₀ + Q ^ 3) / √α) (by
    filter_upwards [hr, ae_restrict_mem measurableSet_Icc] with t ht hts
    obtain ⟨-, u', κ', -, -, d₁, h₁, d₂, h₂⟩ := ht
    have hut : 0 < u t := hu₀.trans_le (hu t hts)
    have hd : HasDerivAt (fun t ↦ Q ^ 2 * κ t - Real.log (u t)) (Q ^ 2 * κ' - u' / u t) t :=
      (HasDerivAt.const_mul (Q ^ 2) d₂).sub (HasDerivAt.log d₁ hut.ne')
    rw [hd.deriv]
    have g₁ : Q ^ 2 * κ' ≤ -(Q / α * u t) + Q ^ 3 / √α := by
      refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg Q)).trans_eq ?_
      field_simp
    have g₂ : -(Q / α * u t) - Q / u₀ / √α ≤ u' / u t := by
      rw [le_div_iff₀ hut]
      refine le_trans ?_ h₁
      have g₃ : Q / √α ≤ Q / u₀ / √α * u t := by
        have e : Q / u₀ / √α * u t = Q / √α * (u t / u₀) := by ring
        rw [e]
        exact le_mul_of_one_le_right (by positivity) ((one_le_div hu₀).2 (hu t hts))
      have e : (-(Q / α * u t) - Q / u₀ / √α) * u t =
          -(Q / α * u t ^ 2) - Q / u₀ / √α * u t := by ring
      linarith only [g₃, e]
    have e : (Q / u₀ + Q ^ 3) / √α = Q / u₀ / √α + Q ^ 3 / √α := by ring
    linarith only [g₁, g₂, e])
  rw [sub_zero] at h
  linarith only [h]

/-- There are no functions with the rates near a direction copy which stay in `κ ≥ -1/4` over a
parameter length `A₅ α`, with `κ(0) ≤ 2`, `u(0) ≥ 7/8` and `k(0) ≤ c₅`. The rates are used only
on the initial intervals where `κ ≤ 3` and `k < 1/8`. This assumes the smallness `hsmall` of `α`,
a positive continuous `k`, a continuous `κ` and the stated absolute continuity. -/
theorem false_of_exit_rates (hα : 0 < α) (hQ : 1 ≤ Q)
    (hsmall : (Q / exitFloor Q + Q ^ 3) * exitTime Q * √α ≤ 1 / 4)
    (hκc : Continuous κ) (hkc : Continuous k) (hk : ∀ t, 0 < k t)
    (hκac : ∀ s, 0 ≤ s → AbsolutelyContinuousOnInterval κ 0 s)
    (hkac : ∀ s, 0 ≤ s → AbsolutelyContinuousOnInterval k 0 s)
    (huac : ∀ s, 0 ≤ s → (∀ t ∈ Icc 0 s, κ t ≤ 3) → AbsolutelyContinuousOnInterval u 0 s)
    (hκ₀ : κ 0 ≤ 2) (hu₀ : 7 / 8 ≤ u 0) (hk₀ : k 0 ≤ exitSmall Q)
    (hlow : ∀ t ∈ Icc 0 (exitTime Q * α), -(1 / 4 : ℝ) ≤ κ t)
    (hr : ∀ s, 0 ≤ s → (∀ t ∈ Icc 0 s, κ t ≤ 3 ∧ k t < 1 / 8) →
      ∀ᵐ t ∂volume.restrict (Icc 0 s), exitRates α Q κ u k t) : False := by
  have hQ₀ : 0 < Q := one_pos.trans_le hQ
  have ha : 0 < √α := Real.sqrt_pos.mpr hα
  have ha₂ : √α * √α = α := Real.mul_self_sqrt hα.le
  set w := exitFloor Q with hw
  have hw₀ : 0 < w := exitFloor_pos Q
  have hA₀ : 0 < exitTime Q := exitTime_pos hQ₀
  set T := exitTime Q * α with hT
  have hT₀ : 0 ≤ T := by positivity
  -- the bound of the remainders on `[0, T]`
  have hrem {s : ℝ} (hs : s ∈ Icc 0 T) : (Q / w + Q ^ 3) / √α * s ≤ 1 / 4 := by
    refine le_trans ?_ hsmall
    calc (Q / w + Q ^ 3) / √α * s ≤ (Q / w + Q ^ 3) / √α * T := by
          gcongr
          exact hs.2
      _ = (Q / w + Q ^ 3) * exitTime Q * (α / √α) := by rw [hT]; ring
      _ = _ := by rw [Real.div_sqrt]
  have hremQ {s : ℝ} (hs : s ∈ Icc 0 T) : Q / √α * s ≤ 1 / 4 := by
    refine le_trans ?_ (hrem hs)
    have h₁ : Q ≤ Q ^ 3 := le_self_pow₀ hQ (by norm_num)
    have h₂ : 0 ≤ Q / w := by positivity
    have := hs.1
    gcongr
    linarith only [h₁, h₂]
  -- the first exit
  obtain ⟨s₁, hs₁, hslab, hexit⟩ := exists_first_slab_exit hκc hT₀ (by linarith only [hκ₀])
    (A := 3)
  have hu₁ := huac s₁ hs₁.1 hslab
  let ũ : ℝ → ℝ := fun t ↦ u (rayGeomClamp s₁ t)
  have hũ : Continuous ũ := by
    have h := hu₁.continuousOn
    rw [uIcc_of_le hs₁.1] at h
    exact h.comp_continuous (continuous_rayGeomClamp s₁) (rayGeomClamp_mem hs₁.1)
  have hk₁ : k 0 ≤ 1 / 32 := by
    refine hk₀.trans ?_
    rw [exitSmall]
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hQ₀ hA₀).le)
    linarith only [this]
  have hw₁ : w ≤ 1 / 2 := by
    have h₁ : w ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [sq_nonneg Q])
    have h₂ : Real.exp (-1) ≤ 1 / 2 := by
      have h₃ := Real.add_one_le_exp (1 : ℝ)
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith only [h₃])
    exact h₁.trans h₂
  have hφ₀ : max (k 0 - 1 / 16) (w - ũ 0) ≤ 0 := by
    refine max_le (by linarith only [hk₁]) ?_
    have : ũ 0 = u 0 := congrArg u (rayGeomClamp_eq ⟨le_rfl, hs₁.1⟩)
    rw [this]
    linarith only [hw₁, hu₀]
  obtain ⟨s, hs, hin, hout⟩ := exists_first_slab_exit
    (κ := fun t ↦ max (k t - 1 / 16) (w - ũ t)) ((hkc.sub continuous_const).max
      (continuous_const.sub hũ)) hs₁.1 hφ₀
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hs₁.2⟩
  have hκs (t : ℝ) (ht : t ∈ Icc 0 s) : κ t ≤ 3 := hslab t ⟨ht.1, ht.2.trans hs.2⟩
  have hũt (t : ℝ) (ht : t ∈ Icc 0 s) : ũ t = u t :=
    congrArg u (rayGeomClamp_eq ⟨ht.1, ht.2.trans hs.2⟩)
  have hus (t : ℝ) (ht : t ∈ Icc 0 s) : w ≤ u t := by
    have h := (le_max_right _ _).trans (hin t ht)
    rw [hũt t ht] at h
    linarith only [h]
  have hks (t : ℝ) (ht : t ∈ Icc 0 s) : k t ≤ 1 / 16 := by
    have h := (le_max_left _ _).trans (hin t ht)
    linarith only [h]
  have hrs := hr s hs.1 fun t ht ↦ ⟨hκs t ht, (hks t ht).trans_lt (by norm_num)⟩
  have hsm : s ∈ Icc 0 s := ⟨hs.1, le_rfl⟩
  -- the magnitude
  have h₁ : k s ≤ 1 / 32 := by
    refine (magnitude_le hs.1 hk (hkac s hs.1) hrs).trans ?_
    have g₁ : Q / α * s ≤ Q * exitTime Q := by
      have := hsT.2
      calc Q / α * s ≤ Q / α * T := by gcongr
        _ = Q * exitTime Q := by rw [hT]; field_simp
    calc k 0 * Real.exp (Q / α * s) ≤ exitSmall Q * Real.exp (Q * exitTime Q) := by
          gcongr
          exact (exitSmall_pos Q).le
      _ = 1 / 32 := by
        rw [exitSmall, div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- the cosine
  have h₂ : w < u s := by
    have g₁ := log_ge hα hQ₀ hs.1 hw₀ hus (huac s hs.1 hκs) (hκac s hs.1) hrs
    have g₂ := hrem hsT
    have g₃ := hlow s hsT
    have g₄ : -(1 / 7 : ℝ) ≤ Real.log (u 0) := by
      have h₀ : 0 < u 0 := by linarith only [hu₀]
      have g := Real.one_sub_inv_le_log_of_pos h₀
      have g' : (u 0)⁻¹ ≤ (7 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu₀
      norm_num at g'
      linarith only [g, g']
    have g₅ : Q ^ 2 * (-(9 / 4)) ≤ Q ^ 2 * (κ s - κ 0) := by
      gcongr
      linarith only [g₃, hκ₀]
    have g₆ : -(3 * Q ^ 2 + 1) < Real.log (u s) := by
      linarith only [g₁, g₂, g₄, g₅, sq_nonneg Q]
    exact (Real.lt_log_iff_exp_lt (hw₀.trans_le (hus s hsm))).mp g₆
  have hs₁' : s = s₁ := by
    by_contra hne
    have h := hout (lt_of_le_of_ne hs.2 hne)
    have h' : max (k s - 1 / 16) (w - ũ s) < 0 :=
      max_lt (by linarith only [h₁]) (by rw [hũt s hsm]; linarith only [h₂])
    exact h'.ne h
  -- the coordinate `κ`
  have h₃ : κ s ≤ κ 0 + (-(w / (Q * α)) + Q / √α) * s := by
    have h := sub_le_mul_of_ae_deriv_le hs.1 (hκac s hs.1) (rate := -(w / (Q * α)) + Q / √α) (by
      filter_upwards [hrs, ae_restrict_mem measurableSet_Icc] with t ht hts
      obtain ⟨-, -, κ', -, -, -, -, d₂, h₂⟩ := ht
      rw [d₂.deriv]
      refine h₂.trans ?_
      have : w / (Q * α) ≤ u t / (Q * α) := by
        gcongr
        exact hus t hts
      linarith only [this])
    rw [sub_zero] at h
    linarith only [h]
  have h₄ := hremQ hsT
  have e₁ : (-(w / (Q * α)) + Q / √α) * s = -(w / (Q * α) * s) + Q / √α * s := by ring
  have h₅ : 0 ≤ w / (Q * α) * s := mul_nonneg (by positivity) hs.1
  have hsT' : s = T := by
    by_contra hne
    have h := hexit (by rw [← hs₁']; exact lt_of_le_of_ne hsT.2 hne)
    rw [← hs₁'] at h
    linarith only [h, h₃, h₄, h₅, e₁, hκ₀]
  have h₆ : w / (Q * α) * s = 4 := by
    rw [hsT', hT, exitTime, ← hw]
    field_simp
  linarith only [hlow s hsT, h₃, h₄, h₆, e₁, hκ₀]

end NLW
