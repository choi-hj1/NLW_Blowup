module

public import NLW.Radial.PrincipalSmallWidth

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed second derivatives with a central derivative

Lemma 5.6, (5.38). The bound for the test `S (Y_r F)` contains the commutator `[Y_i, Y_r] F`. For
the derivatives `∂ₓ` and `∂_Ω`, whose flows commute with all the others and with the density, the
two mixed second derivatives agree, so this commutator is zero.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The increment along the flow is the integral of the translated derivative. -/
theorem act_sub_eq_integral {T : AcousticTranslationFlow H} {u u' : H}
    (hu : HasDerivAt (fun t => T.act t u) u' 0) (t : ℝ) :
    T.act t u - u = ∫ s in (0 : ℝ)..t, T.act s u' := by
  have hc : Continuous fun s => T.act s u' :=
    T.continuous_act.comp (continuous_id.prodMk continuous_const)
  have hd (s : ℝ) : HasDerivAt (fun r => T.act r u) (T.act s u') s := by
    have h₀ : HasDerivAt (fun r => T.act r u) u' (s - s) := by rwa [sub_self]
    have h₁ := (T.act s).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (h₀.comp_sub_const s s)
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    change T.act r u = T.act s (T.act (r - s) u)
    rw [← T.act_add, add_sub_cancel]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t), T.act_zero]

/-- The derivative along a flow is a closed relation. -/
theorem hasDerivAt_act_of_tendsto {T : AcousticTranslationFlow H} {β : Type*} {l : Filter β}
    [l.NeBot] {p p' : β → H} {u u' : H} (hp : ∀ n, HasDerivAt (fun t => T.act t (p n)) (p' n) 0)
    (hu : Tendsto p l (𝓝 u)) (hu' : Tendsto p' l (𝓝 u')) :
    HasDerivAt (fun t => T.act t u) u' 0 := by
  have hc (z : H) : Continuous fun s => T.act s z :=
    T.continuous_act.comp (continuous_id.prodMk continuous_const)
  have hinc (t : ℝ) : T.act t u - u = ∫ s in (0 : ℝ)..t, T.act s u' := by
    refine tendsto_nhds_unique (((T.act t).continuous.tendsto u).comp hu |>.sub hu) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n => ‖p' n - u'‖ * |t - 0|) l (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.1 hu').mul_const |t - 0|
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    rw [Function.comp_apply, act_sub_eq_integral (hp n) t,
      ← intervalIntegral.integral_sub ((hc _).intervalIntegrable 0 t)
        ((hc _).intervalIntegrable 0 t)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
    rw [← map_sub, (T.act s).norm_map]
  have hder := (intervalIntegral.integral_hasDerivAt_right ((hc u').intervalIntegrable 0 0)
    ((hc u').stronglyMeasurableAtFilter _ _) (hc u').continuousAt).const_add u
  rw [T.act_zero] at hder
  refine hder.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change T.act t u = u + ∫ s in (0 : ℝ)..t, T.act s u'
  rw [← hinc t, add_sub_cancel]

/-- The two mixed second derivatives with a central derivative agree. -/
theorem SmallFrame.Central.mixed_eq {Y : SmallFrame ι H} {r : ι} (hr : Y.Central r) {F : H}
    {u : ι → H} {w : ι → ι → H} (hj : SmallJet Y.deriv F u w) (i : ι) : w i r = w r i := by
  have h₀ {z z' : H} (h : Y.deriv r z z') :
      Tendsto (fun s : ℝ => s⁻¹ • ((Y.flow r).act s z - z)) (𝓝[≠] 0) (𝓝 z') := by
    have h' := hasDerivAt_iff_tendsto_slope_zero.1 h
    simpa only [zero_add, (Y.flow r).act_zero, hr.weight_eq_zero, zero_apply, add_zero] using h'
  have hF := h₀ (hj.first r)
  have hi := (h₀ (hj.second r i)).add (((Y.weight i).continuous.tendsto _).comp hF)
  have hder (s : ℝ) : HasDerivAt
      (fun t => (Y.flow i).act t (s⁻¹ • ((Y.flow r).act s F - F)))
      (s⁻¹ • ((Y.flow r).act s (u i) - u i) +
        Y.weight i (s⁻¹ • ((Y.flow r).act s F - F))) 0 := by
    have h₁ : HasDerivAt (fun t => (Y.flow i).act t F) (u i + Y.weight i F) 0 := hj.first i
    have h₂ := (((Y.flow r).act s).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h₁).sub h₁
      |>.const_smul s⁻¹
    refine (h₂.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · change s⁻¹ • ((Y.flow r).act s (u i + Y.weight i F) - (u i + Y.weight i F)) = _
      rw [map_smul, map_sub, map_add, hr.comm_weight, ← smul_add]
      congr 1
      abel
    · change (Y.flow i).act t (s⁻¹ • ((Y.flow r).act s F - F)) =
        s⁻¹ • ((Y.flow r).act s ((Y.flow i).act t F) - (Y.flow i).act t F)
      rw [map_smul, map_sub, hr.comm_flow]
  have h₃ := hasDerivAt_act_of_tendsto hder hF hi
  have h₄ : HasDerivAt (fun t => (Y.flow i).act t (u r)) (w i r + Y.weight i (u r)) 0 :=
    hj.second i r
  exact add_right_cancel (h₄.unique h₃)

end NLW
