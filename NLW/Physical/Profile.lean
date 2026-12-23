module

public import NLW.Physical.Axis
public import NLW.Statement
import NLW.Scalar.Decay
import Mathlib.Tactic.Linarith

/-! # Axis growth of a local oscillating profile -/

public section

open Filter
open scoped Topology

namespace NLW

/-- An error bounded by the sum of the quadratic scale and the axis correction
tends to zero at late logarithmic times. -/
theorem tendsto_axis_error_of_bound {h δ C : ℝ} {error : ℝ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h)
    (herror : ∀ᶠ a in atTop, |error a| ≤
      C * ((h * Real.exp (-δ * a)) ^ 2 +
        (h * Real.exp (-δ * a)) ^ (-20 : ℝ) * Real.exp (-100 * δ * a))) :
    Tendsto error atTop (𝓝 0) := by
  have hexp : Tendsto (fun a : ℝ ↦ Real.exp (-δ * a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have hscale : Tendsto (fun a : ℝ ↦ h * Real.exp (-δ * a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hexp.const_mul h
  have hsquare : Tendsto (fun a : ℝ ↦ (h * Real.exp (-δ * a)) ^ 2) atTop (𝓝 0) := by
    simpa only [pow_two, mul_zero] using hscale.mul hscale
  have hsum : Tendsto (fun a : ℝ ↦ (h * Real.exp (-δ * a)) ^ 2 +
      (h * Real.exp (-δ * a)) ^ (-20 : ℝ) * Real.exp (-100 * δ * a)) atTop (𝓝 0) := by
    simpa only [add_zero] using hsquare.add (tendsto_axis_correction hh hδ)
  have hbound : Tendsto (fun a : ℝ ↦ C * ((h * Real.exp (-δ * a)) ^ 2 +
      (h * Real.exp (-δ * a)) ^ (-20 : ℝ) * Real.exp (-100 * δ * a))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsum.const_mul C
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [herror, hbound.eventually_lt_const hε] with a hea hba
  simpa only [Real.dist_eq, sub_zero] using hea.trans_lt hba

/-- A local profile with the axis amplitude formula and a decaying error has
arbitrarily large absolute axis values arbitrarily close to its physical endpoint. -/
theorem unbounded_axis_of_local_profile
    {T : ℝ} {f : ℝ → Space → ℝ} {δ h α c τ Cs C : ℝ} {P m error s : ℝ → ℝ}
    (hT : 0 < T)
    (hδ : 0 < δ) (hh : 0 < h) (hα : 0 < α) (hc : 0 < c) (hτ : 0 < τ)
    (hperiod : Function.Periodic P τ) (hP : 0 < P 0)
    (hm : ∀ᶠ a in atTop, c * Real.exp a ≤ m a)
    (_hC : 0 ≤ C)
    (herror : ∀ᶠ a in atTop, |error a| ≤
      C * ((h * Real.exp (-δ * a)) ^ 2 +
        (h * Real.exp (-δ * a)) ^ (-20 : ℝ) * Real.exp (-100 * δ * a)))
    (hs : ∀ᶠ a in atTop, a - Cs ≤ s a)
    (hrealized : ∀ᶠ a in atTop, f (T - Real.exp (-s a)) 0 =
      (m a / (h * Real.exp (-δ * a))) ^ α *
        (P (1 / (δ * (h * Real.exp (-δ * a)))) + error a)) :
    ∀ M η : ℝ, 0 < η → ∃ t ∈ Set.Ico 0 T, T - η < t ∧ M < |f t 0| := by
  let profile := fun a : ℝ ↦ (m a / (h * Real.exp (-δ * a))) ^ α *
    (P (1 / (δ * (h * Real.exp (-δ * a)))) + error a)
  have hprofile : ∀ A M : ℝ, ∃ a, A < a ∧ M < profile a :=
    exists_late_large_axis_value hδ hh hα hc hτ hperiod hP hm
      (tendsto_axis_error_of_bound hδ hh herror)
  have htranslated : ∀ᶠ a in atTop, f (T + -Real.exp (-s a)) 0 = profile a := by
    simpa only [sub_eq_add_neg, profile] using hrealized
  intro M η hη
  obtain ⟨r, hrnear, hrneg, hlarge⟩ := exists_large_value_near_physical_endpoint
    (u := fun r ↦ f (T + r) 0) hs htranslated hprofile M (min η T) (lt_min hη hT)
  have hrT : -T < r := (neg_le_neg (min_le_right η T)).trans_lt hrnear
  have hrη : -η < r := (neg_le_neg (min_le_left η T)).trans_lt hrnear
  refine ⟨T + r, ⟨?_, ?_⟩, ?_, hlarge.trans_le (le_abs_self _)⟩
  · linarith only [hrT]
  · linarith only [hrneg]
  · linarith only [hrη]

end NLW

end
