module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrated estimates for the sphere tangency argument -/

public section

open MeasureTheory Set

namespace NLW

/-- An almost-everywhere lower bound on the derivative of an absolutely continuous
scalar function gives a lower bound on its increment. -/
theorem sub_ge_mul_of_ae_deriv_ge {f : ℝ → ℝ} {a b rate : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), rate ≤ deriv f s) :
    rate * (b - a) ≤ f b - f a := by
  have hInt := intervalIntegral.integral_mono_ae_restrict hab
    (intervalIntegrable_const (c := rate)) hf.intervalIntegrable_deriv h
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a),
    hf.integral_deriv_eq_sub] using hInt

/-- An almost-everywhere upper bound on the derivative of an absolutely continuous
scalar function gives an upper bound on its increment. -/
theorem sub_le_mul_of_ae_deriv_le {f : ℝ → ℝ} {a b rate : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ s ∂volume.restrict (Icc a b), deriv f s ≤ rate) :
    f b - f a ≤ rate * (b - a) := by
  have hInt := intervalIntegral.integral_mono_ae_restrict hab hf.intervalIntegrable_deriv
    (intervalIntegrable_const (c := rate)) h
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a),
    hf.integral_deriv_eq_sub] using hInt

/-- The radial momentum gains at least half its leading-order rate on an outside
subarc. Here `etaNorm` is the angular momentum norm and `err` is the sum of the
two lower-order terms of the radial momentum equation. -/
theorem ray_tangency_tau_gain {τ Cr etaNorm k err : ℝ → ℝ}
    {a b α ε cA c₁ kMax errorBound : ℝ} (hab : a ≤ b)
    (hτ : AbsolutelyContinuousOnInterval τ a b)
    (hα : 0 < α) (hcA : 0 < cA) (hc₁ : 0 < c₁) (hkMax : 0 < kMax)
    (hsmall : errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax))
    (hray : ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt τ (-Cr s * etaNorm s ^ 2 / (2 * k s) + err s) s ∧
        Cr s ≤ -(cA * ε ^ 2 / α) ∧ c₁ ≤ etaNorm s ∧
        0 < k s ∧ k s ≤ kMax ∧ |err s| ≤ errorBound / √α) :
    cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax * α) * (b - a) ≤ τ b - τ a := by
  have hsqrt : 0 < √α := Real.sqrt_pos.2 hα
  have herror : errorBound / √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax * α) := by
    apply (le_div_iff₀ (show 0 < 4 * kMax * α by positivity)).2
    calc
      errorBound / √α * (4 * kMax * α) =
          errorBound / √α * (4 * kMax * (√α * √α)) := by
        rw [Real.mul_self_sqrt hα.le]
      _ = errorBound * √α * (4 * kMax) := by field_simp [hsqrt.ne']
      _ ≤ cA * ε ^ 2 * c₁ ^ 2 := (le_div_iff₀ (by positivity)).1 hsmall
  apply sub_ge_mul_of_ae_deriv_ge hab hτ
  filter_upwards [hray] with s hs
  obtain ⟨hderiv, hCr, hη, hk, hkUpper, herr⟩ := hs
  rw [hderiv.deriv]
  have hsq : c₁ ^ 2 ≤ etaNorm s ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hη) (add_nonneg (hc₁.le.trans hη) hc₁.le)]
  have hCrNeg : cA * ε ^ 2 / α ≤ -Cr s := by linarith only [hCr]
  have hCrNonneg : 0 ≤ -Cr s :=
    (div_nonneg (mul_nonneg hcA.le (sq_nonneg _)) hα.le).trans hCrNeg
  have hnum : cA * ε ^ 2 / α * c₁ ^ 2 ≤ -Cr s * etaNorm s ^ 2 :=
    mul_le_mul hCrNeg hsq (sq_nonneg _) hCrNonneg
  have hmain : 2 * (cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax * α)) ≤
      -Cr s * etaNorm s ^ 2 / (2 * k s) := by
    calc
      2 * (cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax * α)) =
          cA * ε ^ 2 / α * c₁ ^ 2 / (2 * kMax) := by
        field_simp [hα.ne', hkMax.ne']
        ring
      _ ≤ -Cr s * etaNorm s ^ 2 / (2 * k s) :=
        div_le_div₀
          (mul_nonneg hCrNonneg (sq_nonneg _))
          hnum (mul_pos (by norm_num) hk) (mul_le_mul_of_nonneg_left hkUpper (by norm_num))
  have herrLower := (abs_le.mp herr).1
  linarith only [hmain, herrLower, herror]

/-- A subarc outside the packets, as in step 3 of the proof of Lemma 7.5, cannot have angular length
at least `d / 10` while the endpoint radial momenta stay bounded by `tauMax`. The derivative of the
accumulated angular arclength is bounded above by `speedMax / √α`. The two parameter inequalities
respectively absorb the lower-order force and make the resulting momentum increment exceed `2 *
tauMax`. -/
theorem ray_tangency_outside_subarc_false {τ arc Cr etaNorm k err : ℝ → ℝ}
    {a b α ε cA c₁ kMax errorBound speedMax d tauMax : ℝ}
    (hab : a ≤ b) (hτ : AbsolutelyContinuousOnInterval τ a b)
    (harc : AbsolutelyContinuousOnInterval arc a b)
    (hα : 0 < α) (hcA : 0 < cA) (hc₁ : 0 < c₁) (hkMax : 0 < kMax)
    (hspeed : 0 < speedMax)
    (hsmall : errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax))
    (hseparation : 80 * kMax * speedMax * tauMax * √α < cA * ε ^ 2 * c₁ ^ 2 * d)
    (hstart : |τ a| ≤ tauMax) (hend : |τ b| ≤ tauMax)
    (hlength : d / 10 ≤ arc b - arc a)
    (harcDeriv : ∀ᵐ s ∂volume.restrict (Icc a b), deriv arc s ≤ speedMax / √α)
    (hray : ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt τ (-Cr s * etaNorm s ^ 2 / (2 * k s) + err s) s ∧
        Cr s ≤ -(cA * ε ^ 2 / α) ∧ c₁ ≤ etaNorm s ∧
        0 < k s ∧ k s ≤ kMax ∧ |err s| ≤ errorBound / √α) :
    False := by
  have hsqrt : 0 < √α := Real.sqrt_pos.2 hα
  have htime : d * √α / (10 * speedMax) ≤ b - a := by
    have h := hlength.trans (sub_le_mul_of_ae_deriv_le hab harc harcDeriv)
    apply (div_le_iff₀ (mul_pos (by norm_num) hspeed)).2
    have h' := (le_div_iff₀ hsqrt).1 (show d / 10 ≤ speedMax * (b - a) / √α by
      simpa only [div_mul_eq_mul_div] using h)
    linarith only [h']
  have hgain := ray_tangency_tau_gain hab hτ hα hcA hc₁ hkMax hsmall hray
  have hrate : 0 ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax * α) := by positivity
  have hlower := (mul_le_mul_of_nonneg_left htime hrate).trans hgain
  have hbound : τ b - τ a ≤ 2 * tauMax := by
    linarith only [(abs_le.mp hstart).1, (abs_le.mp hend).2]
  have hnormalized :
      cA * ε ^ 2 * c₁ ^ 2 * d / (40 * kMax * speedMax * √α) =
        cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax * α) * (d * √α / (10 * speedMax)) := by
    calc
      _ = cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax * (√α * √α)) *
          (d * √α / (10 * speedMax)) := by
        field_simp [hkMax.ne', hspeed.ne', hsqrt.ne']
        ring
      _ = _ := by rw [Real.mul_self_sqrt hα.le]
  have hstrict : 2 * tauMax <
      cA * ε ^ 2 * c₁ ^ 2 * d / (40 * kMax * speedMax * √α) := by
    apply (lt_div_iff₀ (by positivity)).2
    convert hseparation using 1
    ring
  exact (not_lt_of_ge (hlower.trans hbound)) (hnormalized ▸ hstrict)

/-- In the small-momentum branch, a direction cosine separated from `-1` and a
control close to `-1` force exit below `κ = -1/8`. The bounds on `drift` and
`control` quantify their closeness to `1` and `-1`, respectively. The estimate
applies on any interval on which the direction gap and the coefficient bounds
persist. -/
theorem ray_tangency_radial_exit {r κ n drift control R : ℝ → ℝ}
    {a b α gap driftError controlError phaseError RMax : ℝ}
    (hab : a ≤ b) (hκ : AbsolutelyContinuousOnInterval κ a b)
    (hα : 0 < α) (hgap : 0 < gap) (hRMax : 0 < RMax)
    (hDriftSmall : driftError ≤ 1) (hMotionSmall : 2 * driftError + 2 * controlError ≤ gap / 2)
    (hPhaseSmall : phaseError * √α ≤ gap / 4)
    (hstart : κ a ≤ 2) (hduration : 17 * (α * RMax) < 2 * gap * (b - a))
    (hray : ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt r ((2 - drift s) * n s - control s * drift s) s ∧
        |n s| ≤ 1 ∧ -1 + gap ≤ n s ∧
        |drift s - 1| ≤ driftError ∧ |control s + 1| ≤ controlError ∧
        0 < R s ∧ R s ≤ RMax ∧
        |deriv r s + α * R s * deriv κ s| ≤ phaseError * √α) :
    κ b < -(1 / 8) := by
  have hdαR : 0 < α * RMax := mul_pos hα hRMax
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc a b), deriv κ s ≤ -(gap / 4) / (α * RMax) := by
    filter_upwards [hray] with s hs
    obtain ⟨hMotion, hn, hnGap, hDrift, hControl, hR, hRUpper, hPhase⟩ := hs
    have hnRange := abs_le.mp hn
    have hbRange := abs_le.mp hDrift
    have hDriftProd : -(2 * driftError) ≤ (drift s - 1) * (1 - n s) := by
      have hlo := mul_le_mul_of_nonneg_right hbRange.1 (sub_nonneg.mpr hnRange.2)
      have hh := mul_le_mul_of_nonneg_left (show 1 - n s ≤ 2 by linarith only [hnRange.1])
        ((abs_nonneg _).trans hDrift)
      linarith only [hlo, hh]
    have hControlProd : drift s * (control s + 1) ≤ 2 * controlError := by
      have hbNonneg : 0 ≤ drift s := by linarith only [hbRange.1, hDriftSmall]
      have hbUpper : drift s ≤ 2 := by linarith only [hbRange.2, hDriftSmall]
      calc
        drift s * (control s + 1) ≤ drift s * controlError :=
          mul_le_mul_of_nonneg_left (abs_le.mp hControl).2 hbNonneg
        _ ≤ 2 * controlError :=
          mul_le_mul_of_nonneg_right hbUpper ((abs_nonneg _).trans hControl)
    have hrLower : gap / 2 ≤ deriv r s := by
      rw [hMotion.deriv]
      nlinarith only [hnGap, hDriftProd, hControlProd, hMotionSmall]
    have hUpper : deriv κ s * (α * R s) ≤ -(gap / 4) := by
      linarith only [hrLower, (abs_le.mp hPhase).2, hPhaseSmall]
    have hLocal := (le_div_iff₀ (mul_pos hα hR)).2 hUpper
    have hCompare := div_le_div_of_nonneg_left (show 0 ≤ gap / 4 by positivity)
      (mul_pos hα hR) (mul_le_mul_of_nonneg_left hRUpper hα.le)
    rw [neg_div] at hLocal ⊢
    exact hLocal.trans (neg_le_neg hCompare)
  have hκUpper := sub_le_mul_of_ae_deriv_le hab hκ hderiv
  have hDrop : (17 : ℝ) / 8 < gap / 4 * (b - a) / (α * RMax) := by
    apply (lt_div_iff₀ hdαR).2
    nlinarith only [hduration]
  rw [neg_div, neg_mul, div_mul_eq_mul_div] at hκUpper
  linarith only [hκUpper, hDrop, hstart]

end NLW
