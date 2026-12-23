module

public import NLW.Angular.ZonalPowers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The probability law of a unit-axis projection of the sphere -/

public section

open Filter MeasureTheory Set
open scoped BigOperators Polynomial

namespace NLW

/-- Probability measures supported on a common compact real interval
are equal if all their monomial integrals agree. -/
theorem probabilityMeasure_eq_of_moments_of_ae_mem_Icc {a b : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hmoment : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) :
    μ = ν := by
  have hintegrable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Icc a b)
      {g : ℝ → ℝ} (hg : Continuous g) : Integrable g ρ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hρ]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hpoly (P : ℝ[X]) : (∫ x, P.eval x ∂μ) = ∫ x, P.eval x ∂ν := by
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ (fun i _ => (hintegrable hμ (continuous_pow i)).const_mul _),
      integral_finsetSum _ (fun i _ => (hintegrable hν (continuous_pow i)).const_mul _)]
    simp only [integral_const_mul, hmoment]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨P, hP⟩ :=
    exists_polynomial_near_of_continuousOn a b f f.continuous.continuousOn (ε / 2) (half_pos hε)
  have hclose {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Icc a b) :
      |(∫ x, P.eval x ∂ρ) - (∫ x, f x ∂ρ)| ≤ ε / 2 := by
    rw [← integral_sub (hintegrable hρ P.continuous) (hintegrable hρ f.continuous)]
    have hnorm : ∀ᵐ x ∂ρ, ‖P.eval x - f x‖ ≤ ε / 2 :=
      hρ.mono fun x hx => by simpa only [Real.norm_eq_abs] using (hP x hx).le
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hnorm
  rw [Real.dist_eq]
  calc
    _ ≤ |(∫ x, f x ∂μ) - (∫ x, P.eval x ∂μ)| + |(∫ x, P.eval x ∂μ) - (∫ x, f x ∂ν)| :=
      abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := by
      apply add_le_add
      · rw [abs_sub_comm]
        exact hclose hμ
      · rw [hpoly P]
        exact hclose hν
    _ = ε := add_halves ε

private theorem integral_uniform_Icc_pow (n : ℕ) :
    (∫ x, x ^ n ∂(ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1 : ℝ) 1))) =
      (1 - (-1 : ℝ) ^ (n + 1)) / (2 * ((n : ℝ) + 1)) := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_pow, one_pow]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

/-- Projection of the normalized sphere measure onto any unit axis gives
uniform probability measure on `[-1, 1]`. -/
theorem map_inner_sphereProb_eq_uniform (u : Space) (hu : ‖u‖ = 1) :
    Measure.map (fun w : UnitSphere => inner ℝ u (w : Space)) sphereProb =
      ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1 : ℝ) 1) := by
  let π := fun w : UnitSphere => inner ℝ u (w : Space)
  let μ := Measure.map π sphereProb
  let ν : Measure ℝ := ENNReal.ofReal (1 / 2) • volume.restrict (Icc (-1 : ℝ) 1)
  have hπ : Continuous π := (innerSL ℝ u).continuous.comp continuous_subtypeVal
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hπ.measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩
  have hμ : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1 := by
    apply (ae_map_iff hπ.measurable.aemeasurable measurableSet_Icc).mpr
    apply Eventually.of_forall
    intro w
    have hw : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    have h := abs_real_inner_le_norm u (w : Space)
    rw [hu, hw, one_mul] at h
    exact abs_le.mp h
  have hν : ∀ᵐ x ∂ν, x ∈ Icc (-1 : ℝ) 1 :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  apply probabilityMeasure_eq_of_moments_of_ae_mem_Icc hμ hν
  intro n
  change (∫ x, x ^ n ∂Measure.map π sphereProb) = ∫ x, x ^ n ∂ν
  rw [integral_map hπ.measurable.aemeasurable (continuous_pow n).aestronglyMeasurable,
    integral_uniform_Icc_pow]
  exact integral_zonal_pow u hu n

end NLW
