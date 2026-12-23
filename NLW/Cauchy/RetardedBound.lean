module

public import NLW.Cauchy.Retarded
public import NLW.Cauchy.Sphere
import NLW.Cauchy.ExpWeight

/-! # Exponential bounds for the retarded Duhamel integral -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace NLW

private theorem retarded_integral_exp_bound (g : (ℝ × Space) →ᵇ ℝ) {d c M t : ℝ}
    (ht : t ∈ Icc 0 d) (hc : 0 < c) (hM : 0 ≤ M)
    (hbound : ∀ τ ∈ Icc 0 d, ∀ y : Space, |g (τ, y)| ≤ M * Real.exp (c * τ))
    (x : Space) :
    Real.exp (-c * t) * |t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
      ∫ ω : UnitSphere, g (s * t, x + ((1 - s) * t) • (ω : Space)) ∂sphereProb| ≤
      M * (d / c) := by
  let mean (s : ℝ) :=
    ∫ ω : UnitSphere, g (s * t, x + ((1 - s) * t) • (ω : Space)) ∂sphereProb
  have hmean (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : |mean s| ≤ M * Real.exp (c * (s * t)) := by
    have hst : s * t ∈ Icc 0 d :=
      ⟨mul_nonneg hs.1.le ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
    have hsample (ω : UnitSphere) :
        ‖g (s * t, x + ((1 - s) * t) • (ω : Space))‖ ≤ M * Real.exp (c * (s * t)) := by
      rw [Real.norm_eq_abs]
      exact hbound (s * t) hst _
    simpa only [mean, Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
      using (norm_integral_le_of_norm_le_const (μ := sphereProb) (Filter.Eventually.of_forall hsample))
  change Real.exp (-c * t) * |t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) * mean s| ≤ _
  rw [abs_mul, abs_of_nonneg (sq_nonneg t), ← mul_assoc]
  have hlen : volume.real (Ioc (0 : ℝ) 1) = 1 := by
    simp only [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  calc
    _ = ‖∫ s in Ioc (0 : ℝ) 1, (Real.exp (-c * t) * t ^ 2) * ((1 - s) * mean s)‖ := by
      rw [integral_const_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg t))]
    _ ≤ M * (d / c) * volume.real (Ioc (0 : ℝ) 1) := by
      refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun s hs => ?_
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_mul,
        abs_of_nonneg (sq_nonneg t), abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2),
        ← mul_assoc (t ^ 2) (1 - s) |mean s|]
      exact exp_volterra_mul_abs_le ht hc (Ioc_subset_Icc_self hs) hM (hmean s hs)
    _ = _ := by rw [hlen, mul_one]

/-- The retarded Duhamel value at any real time obeys the exponential bound with
weight evaluated at the clamped time `max 0 (min b t)`. -/
theorem retarded_exp_bound_clamped (g : (ℝ × Space) →ᵇ ℝ) {b c M : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 b, ∀ x : Space, |g (t, x)| ≤ M * Real.exp (c * t)) :
    ∀ (t : ℝ) (x : Space), Real.exp (-c * max 0 (min b t)) *
      |retardedDuhamel sphereProb (fun z : UnitSphere => (z : Space))
        continuous_subtypeVal hb g (t, x)| ≤ M * (b / c) := by
  intro t x
  rw [retardedDuhamel_apply]
  exact retarded_integral_exp_bound g
    ⟨le_max_left _ _, max_le hb (min_le_left _ _)⟩ hc hM hbound x

/-- On an initial subinterval of the time slab, the exponential bound uses only
the source values on that subinterval and its length `d`. -/
theorem retarded_exp_bound_restricted (g : (ℝ × Space) →ᵇ ℝ) {b d c M : ℝ}
    (hb : 0 ≤ b) (hsub : Icc 0 d ⊆ Icc 0 b) (hc : 0 < c) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 d, ∀ x : Space, |g (t, x)| ≤ M * Real.exp (c * t)) :
    ∀ t ∈ Icc 0 d, ∀ x : Space, Real.exp (-c * t) *
      |retardedDuhamel sphereProb (fun z : UnitSphere => (z : Space))
        continuous_subtypeVal hb g (t, x)| ≤ M * (d / c) := by
  intro t ht x
  rw [retardedDuhamel_apply_of_mem_Icc _ _ _ _ _ (hsub ht)]
  exact retarded_integral_exp_bound g ht hc hM hbound x

/-- An exponential envelope on the source yields the weighted retarded Duhamel
bound `M * (b / c)` throughout the time slab. -/
theorem retarded_exp_bound (g : (ℝ × Space) →ᵇ ℝ) {b c M : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc 0 b, ∀ x : Space, |g (t, x)| ≤ M * Real.exp (c * t)) :
    ∀ t ∈ Icc 0 b, ∀ x : Space, Real.exp (-c * t) *
      |retardedDuhamel sphereProb (fun z : UnitSphere => (z : Space))
        continuous_subtypeVal hb g (t, x)| ≤ M * (b / c) :=
  retarded_exp_bound_restricted g hb Subset.rfl hc hM hbound

end NLW
