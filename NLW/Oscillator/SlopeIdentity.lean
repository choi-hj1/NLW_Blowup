module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The zero-frequency slope identity

A Wronskian comparison between the zero-frequency solution and a real solution
at frequency `u` gives the quadratic coefficient of the outgoing sine mode.
-/

public section

namespace NLW

open Filter Set
open scoped Topology Interval

/-- Integrating the Wronskian derivative compares two real oscillators with the same potential
and squared frequencies differing by `u ^ 2`. -/
theorem oscillator_wronskian_sub {a b u : ℝ} {W Y V Z Q : ℝ → ℝ}
    (hY : ∀ t ∈ uIcc a b, HasDerivAt Y (V t) t)
    (hV : ∀ t ∈ uIcc a b, HasDerivAt V (-(W t * Y t)) t)
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z (Q t) t)
    (hQ : ∀ t ∈ uIcc a b, HasDerivAt Q (-((W t + u ^ 2) * Z t)) t) :
    (Y b * Q b - Z b * V b) - (Y a * Q a - Z a * V a) =
      -(u ^ 2) * (∫ t in a..b, Y t * Z t) := by
  have hderiv (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => Y s * Q s - Z s * V s) (-(u ^ 2) * (Y t * Z t)) t := by
    convert (((hY t ht).mul (hQ t ht)).sub ((hZ t ht).mul (hV t ht))) using 1
    ring
  have hcont : ContinuousOn (fun t => -(u ^ 2) * (Y t * Z t)) (uIcc a b) :=
    continuousOn_const.mul ((HasDerivAt.continuousOn hY).mul (HasDerivAt.continuousOn hZ))
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm

/-- The Wronskian identity with the incoming cosine and the outgoing cosine and
normalized sine coefficients from the pulse transfer. -/
theorem oscillator_slope_identity {T u A C : ℝ} {W Y V Z Q : ℝ → ℝ}
    (hY : ∀ t ∈ uIcc (-T) T, HasDerivAt Y (V t) t)
    (hV : ∀ t ∈ uIcc (-T) T, HasDerivAt V (-(W t * Y t)) t)
    (hZ : ∀ t ∈ uIcc (-T) T, HasDerivAt Z (Q t) t)
    (hQ : ∀ t ∈ uIcc (-T) T, HasDerivAt Q (-((W t + u ^ 2) * Z t)) t)
    (hleft : (Y (-T), V (-T)) = (1, 0))
    (hright : (Y T, V T) = (-1, 0))
    (hleft_u : (Z (-T), Q (-T)) = (Real.cos (u * T), u * Real.sin (u * T)))
    (hright_u : (Z T, Q T) =
      (A * Real.cos (u * T) + C * (Real.sin (u * T) / u),
        -A * u * Real.sin (u * T) + C * Real.cos (u * T))) :
    (A - 1) * u * Real.sin (u * T) - C * Real.cos (u * T) =
      -(u ^ 2) * (∫ t in (-T)..T, Y t * Z t) := by
  have h := oscillator_wronskian_sub hY hV hZ hQ
  have ⟨hyLeft, hvLeft⟩ := Prod.mk.inj hleft
  have ⟨hyRight, hvRight⟩ := Prod.mk.inj hright
  have ⟨_, hqLeft⟩ := Prod.mk.inj hleft_u
  have ⟨_, hqRight⟩ := Prod.mk.inj hright_u
  rw [hyLeft, hvLeft, hyRight, hvRight, hqLeft, hqRight] at h
  convert h using 1
  ring

/-- Uniform convergence on a compact interval gives convergence of integrals against a
fixed continuous weight. -/
theorem tendsto_intervalIntegral_mul_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {a b : ℝ} {Y Z : ℝ → ℝ} {F : ι → ℝ → ℝ}
    (hY : ContinuousOn Y (uIcc a b)) (hZ : ContinuousOn Z (uIcc a b))
    (hF : ∀ᶠ i in l, ContinuousOn (F i) (uIcc a b))
    (hunif : TendstoUniformlyOn F Z l (uIcc a b)) :
    Tendsto (fun i => ∫ t in a..b, Y t * F i t) l (𝓝 (∫ t in a..b, Y t * Z t)) := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.bddAbove_image hY.norm
  let K := max M 1 * max |b - a| 1
  have hMpos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hlenpos : 0 < max |b - a| 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hK : 0 < K := mul_pos hMpos hlenpos
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 2 / K := div_pos (half_pos hε) hK
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp hunif _ hδ] with i hi hclose
  have hi' : IntervalIntegrable (fun t => Y t * F i t) MeasureTheory.volume a b :=
    (hY.mul hi).intervalIntegrable
  have hz' : IntervalIntegrable (fun t => Y t * Z t) MeasureTheory.volume a b :=
    (hY.mul hZ).intervalIntegrable
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hi' hz']
  calc
    ‖∫ t in a..b, Y t * F i t - Y t * Z t‖ ≤ (max M 1 * (ε / 2 / K)) * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht' := uIoc_subset_uIcc ht
      have hbound : ‖Y t‖ ≤ max M 1 :=
        (hM (mem_image_of_mem _ ht')).trans (le_max_left _ _)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul hbound
        (by simpa only [dist_eq_norm, norm_sub_rev] using (hclose t ht').le)
        (norm_nonneg _) hMpos.le
    _ ≤ (max M 1 * (ε / 2 / K)) * max |b - a| 1 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hMpos.le hδ.le)
    _ = ε / 2 := by
      rw [show max M 1 * (ε / 2 / K) * max |b - a| 1 = (ε / 2 / K) * K by unfold K; ring,
        div_mul_cancel₀ _ hK.ne']
    _ < ε := half_lt_self hε

private theorem tendsto_sin_mul_div (T : ℝ) :
    Tendsto (fun u : ℝ => Real.sin (u * T) / u) (𝓝[≠] 0) (𝓝 T) := by
  have harg : HasDerivAt (fun u : ℝ => u * T) T 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const T
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (u * T)) T 0 := by
    simpa only [zero_mul, Real.cos_zero, one_mul] using harg.sin
  exact hsin.tendsto_slope.congr fun u => by
    simp only [slope_def_field, zero_mul, Real.sin_zero, sub_zero]

/-- The outgoing normalized sine coefficient divided by `u ^ 2` tends to the
integral of the zero-frequency solution squared minus the interval length.
The filter can be either the punctured neighborhood of zero or a one-sided approach. -/
theorem tendsto_oscillator_slope {l : Filter ℝ} {T : ℝ} {W Y V A C : ℝ → ℝ}
    {Z Q : ℝ → ℝ → ℝ} (hl : l ≤ 𝓝[≠] (0 : ℝ))
    (hY : ∀ t ∈ uIcc (-T) T, HasDerivAt Y (V t) t)
    (hV : ∀ t ∈ uIcc (-T) T, HasDerivAt V (-(W t * Y t)) t)
    (hleft : (Y (-T), V (-T)) = (1, 0))
    (hright : (Y T, V T) = (-1, 0))
    (hZ : ∀ᶠ u in l, ∀ t ∈ uIcc (-T) T, HasDerivAt (Z u) (Q u t) t)
    (hQ : ∀ᶠ u in l, ∀ t ∈ uIcc (-T) T, HasDerivAt (Q u) (-((W t + u ^ 2) * Z u t)) t)
    (hleft_u : ∀ᶠ u in l, (Z u (-T), Q u (-T)) = (Real.cos (u * T), u * Real.sin (u * T)))
    (hright_u : ∀ᶠ u in l, (Z u T, Q u T) =
      (A u * Real.cos (u * T) + C u * (Real.sin (u * T) / u),
        -A u * u * Real.sin (u * T) + C u * Real.cos (u * T)))
    (hA : Tendsto A l (𝓝 (-1)))
    (hunif : TendstoUniformlyOn Z Y l (uIcc (-T) T)) :
    Tendsto (fun u => C u / u ^ 2) l (𝓝 ((∫ t in (-T)..T, Y t ^ 2) - 2 * T)) := by
  have hI := tendsto_intervalIntegral_mul_of_tendstoUniformlyOn
    (HasDerivAt.continuousOn hY) (HasDerivAt.continuousOn hY)
    (hZ.mono fun _ => HasDerivAt.continuousOn) hunif
  have hcos0 : ContinuousAt (fun u : ℝ => Real.cos (u * T)) 0 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousAt
  have hcos : Tendsto (fun u => Real.cos (u * T)) l (𝓝 1) := by
    simpa only [zero_mul, Real.cos_zero] using hcos0.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)
  have hquot := (hI.add ((hA.sub_const 1).mul ((tendsto_sin_mul_div T).mono_left hl))).div hcos
    (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlimit : ((∫ t in (-T)..T, Y t * Y t) + (-1 - 1) * T) / 1 =
      (∫ t in (-T)..T, Y t ^ 2) - 2 * T := by
    simp only [pow_two, div_one]
    ring
  rw [hlimit] at hquot
  refine hquot.congr' ?_
  have hu_ne : ∀ᶠ u in l, u ≠ 0 := hl self_mem_nhdsWithin
  have hcos_ne : ∀ᶠ u in l, Real.cos (u * T) ≠ 0 :=
    hcos.eventually (eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0))
  filter_upwards [hZ, hQ, hleft_u, hright_u, hu_ne, hcos_ne] with u hz hq hleft' hright' hu hc
  have h := oscillator_slope_identity hY hV hz hq hleft hright hleft' hright'
  change ((∫ t in (-T)..T, Y t * Z u t) + (A u - 1) * (Real.sin (u * T) / u)) /
    Real.cos (u * T) = C u / u ^ 2
  apply (div_eq_iff hc).2
  apply mul_right_cancel₀ (pow_ne_zero 2 hu)
  calc
    _ = (∫ t in (-T)..T, Y t * Z u t) * u ^ 2 + (A u - 1) * u * Real.sin (u * T) := by
      field_simp [hu]
    _ = C u * Real.cos (u * T) := by linarith only [h]
    _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hu)]

end NLW
