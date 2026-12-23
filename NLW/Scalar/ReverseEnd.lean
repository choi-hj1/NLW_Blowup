module

public import NLW.Scalar.RayPositive
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Reversal of scalar ray ends

Reflection in time preserves the magnitude and expansion rate at the reflected time
and changes the sign of the control. The reflected primitives have terminal time
`-T` in the original parameter and the averaging length remains `T`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

variable {a b c δ : ℝ} {k e v : ℝ → ℝ}

private theorem measurePreserving_reverse :
    MeasurePreserving (fun t : ℝ ↦ -t) volume volume := by
  refine ⟨continuous_neg.measurable, ?_⟩
  simpa using Real.map_volume_mul_left (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))

/-- An almost-everywhere condition on a closed interval pulls back to the reflected interval. -/
theorem ae_uIcc_reverse_iff {P : ℝ → Prop} :
    (∀ᵐ t ∂volume.restrict (uIcc a b), P (-t)) ↔
      ∀ᵐ t ∂volume.restrict (uIcc (-a) (-b)), P t := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' uIcc (-a) (-b) = uIcc a b := by
    rw [← Set.image_neg_uIcc]
    exact neg_injective.preimage_image _
  have hneg := (Homeomorph.neg ℝ).measurableEmbedding
  have hmap := hneg.restrict_map (volume : Measure ℝ) (uIcc (-a) (-b))
  change (Measure.map (fun t : ℝ ↦ -t) volume).restrict (uIcc (-a) (-b)) =
    Measure.map (fun t : ℝ ↦ -t) (volume.restrict ((fun t : ℝ ↦ -t) ⁻¹' uIcc (-a) (-b))) at hmap
  rw [measurePreserving_reverse.map_eq, hpre] at hmap
  rw [hmap]
  exact hneg.ae_map_iff.symm

/-- A time shift by `h` in the reflected parameter corresponds to a shift by `-h`
in an almost-everywhere condition on the original interval. -/
theorem ae_uIcc_reverse_shift_iff {P : ℝ → ℝ → Prop} (h : ℝ) :
    (∀ᵐ t ∂volume.restrict (uIcc a b), P (-t) (-(t + h))) ↔
      ∀ᵐ t ∂volume.restrict (uIcc (-a) (-b)), P t (t - h) := by
  simpa only [neg_add, sub_eq_add_neg] using
    (ae_uIcc_reverse_iff (a := a) (b := b) (P := fun t ↦ P t (t - h)))

/-- An almost-everywhere bound on the distance of the control from a fixed
choice is preserved, with the choice negated on the reflected interval. -/
theorem ae_uIcc_reverse_control_abs_sub_iff {m ε : ℝ} :
    (∀ᵐ t ∂volume.restrict (uIcc a b), |-v (-t) - (-m)| ≤ ε) ↔
      ∀ᵐ t ∂volume.restrict (uIcc (-a) (-b)), |v t - m| ≤ ε := by
  have hsign (t : ℝ) : -v t - (-m) = -(v t - m) := by
    simp only [sub_eq_add_neg, neg_add, neg_neg]
  simpa only [hsign, abs_neg] using
    (ae_uIcc_reverse_iff (a := a) (b := b) (P := fun t ↦ |v t - m| ≤ ε))

/-- A bound or other pointwise condition on the backward tail becomes eventual
on the forward tail after reflection. -/
theorem eventually_atTop_reverse_iff {P : ℝ → Prop} :
    (∀ᶠ t in atTop, P (-t)) ↔ ∀ᶠ t in atBot, P t := by
  rw [← Filter.map_neg_atTop (G := ℝ)]
  rfl

/-- A backward upper bound on the control becomes a forward lower bound on the
sign-reversed control. -/
theorem eventually_le_reverse_control {m : ℝ}
    (h : ∀ᶠ t in atBot, v t ≤ -m) : ∀ᶠ t in atTop, m ≤ -v (-t) :=
  eventually_atTop_reverse_iff.mpr (h.mono fun _ ht ↦ le_neg_of_le_neg ht)

/-- Reflecting the magnitude and rate and negating the reflected control preserves
the multiplicative ray equation almost everywhere on the reflected interval. -/
theorem ae_hasDerivAt_ray_reverse
    (h : ∀ᵐ t ∂volume.restrict (uIcc (-a) (-b)),
      HasDerivAt k ((δ + e t) * v t * k t) t) :
    ∀ᵐ t ∂volume.restrict (uIcc a b),
      HasDerivAt (fun s ↦ k (-s)) ((δ + e (-t)) * (-v (-t)) * k (-t)) t := by
  filter_upwards [ae_uIcc_reverse_iff.mpr h] with t ht
  simpa only [Function.comp_def, mul_neg_one, mul_neg, neg_mul, mul_one] using
    ht.comp t (hasDerivAt_neg' t)

/-- The oriented integral of a sign-reversed integrand is the original integral
between the reflected endpoints, in the same endpoint order. -/
theorem intervalIntegral_signed_reverse (f : ℝ → ℝ) :
    (∫ s in a..b, -f (-s)) = ∫ s in (-a)..(-b), f s := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg,
    intervalIntegral.integral_symm, neg_neg]

/-- Reflection preserves absolute continuity on the corresponding closed interval. -/
theorem absolutelyContinuousOnInterval_reverse {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f (-a) (-b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (-t)) a b := by
  have hint : IntervalIntegrable (fun t ↦ -deriv f (-t)) volume a b := by
    simpa only [neg_one_mul, neg_neg] using
      ((IntervalIntegrable.iff_comp_neg).mp hf.intervalIntegrable_deriv).const_mul (-1)
  have hprim := hint.absolutelyContinuousOnInterval_intervalIntegral
    (left_mem_uIcc (a := a) (b := b))
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ f (-a)) a b :=
    LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) (by simp [LipschitzOnWith])
  refine (hprim.add hconst).congr ?_
  intro t ht
  have hmem : -t ∈ uIcc (-a) (-b) := by
    rw [← Set.image_neg_uIcc]
    exact ⟨t, ht, rfl⟩
  have hft : AbsolutelyContinuousOnInterval f (-a) (-t) :=
    hf.mono (uIcc_subset_uIcc (left_mem_uIcc) hmem)
  change (∫ s in a..t, -deriv f (-s)) + f (-a) = f (-t)
  rw [intervalIntegral_signed_reverse, hft.integral_deriv_eq_sub, sub_add_cancel]

/-- Local absolute continuity of the magnitude is preserved by time reversal. -/
theorem locally_absolutelyContinuousOnInterval_reverse {f : ℝ → ℝ}
    (hf : ∀ a b, a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    ∀ a b, a ≤ b → AbsolutelyContinuousOnInterval (fun t ↦ f (-t)) a b :=
  fun _ _ hab ↦ absolutelyContinuousOnInterval_reverse (hf _ _ (neg_le_neg hab)).symm

/-- The magnitude and expansion bounds and the absolute control bound on the
backward half-line hold with the same constants on the reflected half-line. -/
theorem ray_bounds_reverse {K E V : ℝ}
    (h : ∀ t ≤ 0, 0 ≤ k t ∧ k t ≤ K ∧ |e t| ≤ E ∧ |v t| ≤ V) :
    ∀ t ≥ 0, 0 ≤ k (-t) ∧ k (-t) ≤ K ∧ |e (-t)| ≤ E ∧ |-v (-t)| ≤ V := by
  intro t ht
  simpa only [abs_neg] using h (-t) (neg_nonpos.mpr ht)

/-- The signed control average in backward orientation uses the negative terminal
time and the positive averaging length. -/
theorem reverse_control_average (T : ℝ) :
    (∫ s in 0..T, -v (-s)) / T = (∫ s in 0..(-T), v s) / T := by
  rw [intervalIntegral_signed_reverse, neg_zero]

/-- The weighted average in backward orientation has the same endpoint and length
convention as the signed control average. -/
theorem reverse_weighted_average (T : ℝ) :
    (∫ s in 0..T, (2 * c + e (-s)) * (-v (-s))) / T =
      (∫ s in 0..(-T), (2 * c + e s) * v s) / T := by
  simp only [mul_neg]
  exact reverse_control_average (v := fun s ↦ (2 * c + e s) * v s) T

/-- On a positive bounded backward end that does not converge to zero, positivity
of the backward signed control liminf implies positivity of the backward weighted limsup. -/
theorem backward_ray_weighted_average_limsup_pos_of_absolutelyContinuousOnInterval
    {K V : ℝ} (hkpos : ∀ s ≤ 0, 0 < k s) (hkbound : ∀ s ≤ 0, k s ≤ K)
    (hknz : ¬ Tendsto k atBot (𝓝 0))
    (hvmeas : AEStronglyMeasurable v volume) (hvbound : ∀ s ≤ 0, |v s| ≤ V)
    (hkac : ∀ s ≤ 0, AbsolutelyContinuousOnInterval k 0 s)
    (hkd : ∀ s ≤ 0, ∀ᵐ r ∂volume.restrict (uIcc 0 s),
      HasDerivAt k ((δ + e r) * v r * k r) r)
    (hc : 3 / 4 ≤ c) (hδ : δ < 1)
    (havg : 0 < liminf (fun T ↦ (∫ s in 0..(-T), v s) / T) atTop) :
    0 < limsup (fun T ↦ (∫ s in 0..(-T), (2 * c + e s) * v s) / T) atTop := by
  have hrev_nz : ¬ Tendsto (fun t : ℝ ↦ k (-t)) atTop (𝓝 0) := by
    intro ht
    apply hknz
    simpa only [Function.comp_def, neg_neg] using ht.comp tendsto_neg_atBot_atTop
  have hrev_meas : AEStronglyMeasurable (fun t : ℝ ↦ -v (-t)) volume :=
    (hvmeas.comp_quasiMeasurePreserving
      measurePreserving_reverse.quasiMeasurePreserving).neg
  have hrev_ac (T : ℝ) (hT : 0 ≤ T) :
      AbsolutelyContinuousOnInterval (fun t ↦ k (-t)) 0 T :=
    absolutelyContinuousOnInterval_reverse (by simpa only [neg_zero] using hkac (-T) (neg_nonpos.mpr hT))
  have hrev_d (T : ℝ) (hT : 0 ≤ T) : ∀ᵐ t ∂volume.restrict (uIcc 0 T),
      HasDerivAt (fun r ↦ k (-r)) ((δ + e (-t)) * (-v (-t)) * k (-t)) t :=
    ae_hasDerivAt_ray_reverse (by simpa only [neg_zero] using hkd (-T) (neg_nonpos.mpr hT))
  have h := ray_weighted_average_limsup_pos_of_absolutelyContinuousOnInterval
    (e := fun t ↦ e (-t)) (v := fun t ↦ -v (-t))
    (fun T hT ↦ hkpos (-T) (neg_nonpos.mpr hT))
    (fun T hT ↦ hkbound (-T) (neg_nonpos.mpr hT))
    hrev_nz hrev_meas (fun T hT ↦ by simpa only [abs_neg] using hvbound (-T) (neg_nonpos.mpr hT))
    hrev_ac hrev_d hc hδ (by simpa only [reverse_control_average] using havg)
  simpa only [reverse_weighted_average] using h

end NLW
