module

public import NLW.Oscillator.OscillatorCurrent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A localized weight for weak covariance currents

A fixed smooth cutoff near the oscillator's quarter period gives a smooth
periodic primitive for the difference between the constant and localized
weights. This primitive can be used directly in the weak current equation.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff Matrix Topology

namespace NLW

private noncomputable def covarianceBump : ContDiffBump (Real.pi / 2) :=
  ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

/-- The fixed real cutoff centered at the quarter period. -/
noncomputable def covarianceCutoff (t : ℝ) : ℝ := covarianceBump t

/-- The cutoff is smooth on the whole real line. -/
theorem contDiff_covarianceCutoff : ContDiff ℝ ∞ covarianceCutoff :=
  covarianceBump.contDiff

/-- The cutoff has compact support. -/
theorem hasCompactSupport_covarianceCutoff : HasCompactSupport covarianceCutoff :=
  covarianceBump.hasCompactSupport

/-- The closed support of the cutoff is the interval of radius one sixteenth. -/
theorem tsupport_covarianceCutoff :
    tsupport covarianceCutoff =
      Icc (Real.pi / 2 - 1 / 16) (Real.pi / 2 + 1 / 16) := by
  change tsupport (⇑covarianceBump) = _
  rw [covarianceBump.tsupport_eq, Real.closedBall_eq_Icc]
  rfl

/-- The support of the cutoff lies strictly inside the chosen period. -/
theorem tsupport_covarianceCutoff_subset_period :
    tsupport covarianceCutoff ⊆ Ioo 0 (2 * Real.pi) := by
  rw [tsupport_covarianceCutoff]
  intro t ht
  exact ⟨by linarith only [ht.1, Real.one_le_pi_div_two],
    by linarith only [ht.2, Real.one_le_pi_div_two]⟩

/-- The cutoff takes value one on an interval about the oscillator zero. -/
theorem covarianceCutoff_eq_one {t : ℝ} (ht : |t - Real.pi / 2| ≤ 1 / 32) :
    covarianceCutoff t = 1 :=
  covarianceBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |t - Real.pi / 2| ≤ 1 / 32
    exact ht)

/-- The cutoff is nonzero, since it equals one at the quarter period. -/
theorem covarianceCutoff_ne_zero : covarianceCutoff ≠ 0 := by
  intro h
  have hcenter := covarianceCutoff_eq_one (t := Real.pi / 2) (by norm_num)
  rw [h, Pi.zero_apply] at hcenter
  exact zero_ne_one hcenter

/-- The cutoff takes values in the unit interval. -/
theorem covarianceCutoff_mem_Icc (t : ℝ) : covarianceCutoff t ∈ Icc 0 1 :=
  ⟨covarianceBump.nonneg, covarianceBump.le_one⟩

/-- A single numerical constant bounds the cutoff and its first derivative globally. -/
theorem exists_covarianceCutoff_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ t, |covarianceCutoff t| ≤ C ∧ |deriv covarianceCutoff t| ≤ C := by
  have hc := hasCompactSupport_covarianceCutoff.deriv
  have hd := contDiff_covarianceCutoff.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := hc.isCompact.bddAbove_image hd.abs.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t => ⟨?_, ?_⟩⟩
  · rw [abs_of_nonneg (covarianceCutoff_mem_Icc t).1]
    exact (covarianceCutoff_mem_Icc t).2.trans (le_max_left _ _)
  · by_cases ht : t ∈ tsupport (deriv covarianceCutoff)
    · exact (hM ⟨t, ht, rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact zero_le_one.trans (le_max_left _ _)

/-- The Hill potential is bounded by one throughout the closed cutoff support. -/
theorem covarianceCutoff_hill_potential_bound {p : ℕ} {P v : ℝ → ℝ}
    (hp : Odd p) (hp₃ : 3 ≤ p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi))
    {t : ℝ} (ht : t ∈ tsupport covarianceCutoff) : |(p : ℝ) * P t ^ (p - 1)| ≤ 1 := by
  rw [tsupport_covarianceCutoff] at ht
  exact oscillator_hill_potential_abs_le_one_near_quarter hp hp₃ hP hv hP₀ hv₀ hleast ht

/-- The square of the cutoff has strictly positive mass over a full period. -/
theorem covarianceCutoff_mass_pos :
    0 < ∫ t in 0..(2 * Real.pi), covarianceCutoff t ^ 2 := by
  apply intervalIntegral.integral_pos (by positivity)
    (contDiff_covarianceCutoff.continuous.pow 2).continuousOn (fun t _ => sq_nonneg _)
  refine ⟨Real.pi / 2, ⟨by positivity, ?_⟩, ?_⟩
  · linarith only [Real.pi_pos]
  · change 0 < covarianceCutoff (Real.pi / 2) ^ 2
    rw [covarianceCutoff_eq_one (t := Real.pi / 2) (by norm_num)]
    norm_num

/-- The weight normalization that makes the weighted cutoff square have mass two pi. -/
noncomputable def covarianceWeightScale : ℝ :=
  (2 * Real.pi) / ∫ t in 0..(2 * Real.pi), covarianceCutoff t ^ 2

/-- The cutoff normalization is strictly positive. -/
theorem covarianceWeightScale_pos : 0 < covarianceWeightScale :=
  div_pos (by positivity) covarianceCutoff_mass_pos

/-- The normalized compact cutoff square has the mass of the constant weight. -/
theorem integral_covarianceWeightScale_mul_cutoff_sq :
    (∫ t in 0..(2 * Real.pi), covarianceWeightScale * covarianceCutoff t ^ 2) = 2 * Real.pi := by
  rw [intervalIntegral.integral_const_mul, covarianceWeightScale,
    div_mul_cancel₀ _ covarianceCutoff_mass_pos.ne']

/-- The periodization of the fixed cutoff by integer shifts of two pi. -/
noncomputable def periodicCovarianceCutoff (t : ℝ) : ℝ :=
  ∑' k : ℤ, covarianceCutoff (t + k • (2 * Real.pi))

/-- The periodized cutoff is two-pi periodic. -/
theorem periodic_periodicCovarianceCutoff :
    Periodic periodicCovarianceCutoff (2 * Real.pi) := by
  intro t
  unfold periodicCovarianceCutoff
  simpa only [Equiv.coe_addRight, add_one_zsmul, add_assoc,
    add_comm (2 * Real.pi) (_ • (2 * Real.pi))] using
    (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun k : ℤ => covarianceCutoff (t + k • (2 * Real.pi)))

private theorem periodicCovarianceCutoff_eq_of_mem_extended_period {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 2)) (2 * Real.pi + 1 / 2)) :
    periodicCovarianceCutoff t = covarianceCutoff t := by
  unfold periodicCovarianceCutoff
  rw [tsum_eq_single (0 : ℤ), zero_zsmul, add_zero]
  intro k hk
  apply image_eq_zero_of_notMem_tsupport
  rw [tsupport_covarianceCutoff]
  have hT : 0 < 2 * Real.pi := by positivity
  rw [zsmul_eq_mul]
  rcases lt_or_gt_of_ne hk with hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_right hk' hT.le
    exact fun h => by linarith only [h.1, ht.2, hm, Real.one_le_pi_div_two]
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_right hk' hT.le
    exact fun h => by linarith only [h.2, ht.1, hm, Real.one_le_pi_div_two]

/-- The periodization agrees with the compact cutoff on the closed fundamental interval. -/
theorem periodicCovarianceCutoff_eq {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    periodicCovarianceCutoff t = covarianceCutoff t :=
  periodicCovarianceCutoff_eq_of_mem_extended_period
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

/-- The periodization is smooth, including at the boundaries of each period. -/
theorem contDiff_periodicCovarianceCutoff : ContDiff ℝ ∞ periodicCovarianceCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hT : 0 < 2 * Real.pi := by positivity
  let k := toIcoDiv hT 0 t
  have ht : t - k • (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
    rw [self_sub_toIcoDiv_zsmul]
    exact toIcoMod_mem_Ico' hT t
  have hshift : ContDiff ℝ ∞ (fun x : ℝ => x - k • (2 * Real.pi)) :=
    contDiff_id.sub contDiff_const
  apply (contDiff_covarianceCutoff.comp hshift).contDiffAt.congr_of_eventuallyEq
  have hext : t - k • (2 * Real.pi) ∈ Ioo (-(1 / 2)) (2 * Real.pi + 1 / 2) :=
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  filter_upwards [hshift.continuous.continuousAt.eventually_mem (Ioo_mem_nhds hext.1 hext.2)]
    with x hx
  calc
    periodicCovarianceCutoff x = periodicCovarianceCutoff (x - k • (2 * Real.pi)) := by
      rw [← (periodic_periodicCovarianceCutoff.zsmul k) (x - k • (2 * Real.pi)),
        sub_add_cancel]
    _ = covarianceCutoff (x - k • (2 * Real.pi)) :=
      periodicCovarianceCutoff_eq_of_mem_extended_period hx

/-- The periodic derivative weight with its constant and localized contributions. -/
noncomputable def covarianceWeightDerivative (t : ℝ) : ℝ :=
  1 - covarianceWeightScale * periodicCovarianceCutoff t ^ 2

/-- The weight derivative agrees with the compact-cutoff formula on the fundamental interval. -/
theorem covarianceWeightDerivative_eq {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    covarianceWeightDerivative t = 1 - covarianceWeightScale * covarianceCutoff t ^ 2 := by
  rw [covarianceWeightDerivative, periodicCovarianceCutoff_eq ht]

/-- The weight derivative has zero integral over a period. -/
theorem integral_covarianceWeightDerivative :
    ∫ t in 0..(2 * Real.pi), covarianceWeightDerivative t = 0 := by
  have hT : 0 ≤ 2 * Real.pi := by positivity
  rw [intervalIntegral.integral_congr (fun t ht => covarianceWeightDerivative_eq
    (by rwa [uIcc_of_le hT] at ht))]
  have hi : IntervalIntegrable (fun x => covarianceWeightScale * covarianceCutoff x ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((contDiff_covarianceCutoff.continuous.pow 2).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hi,
    integral_covarianceWeightScale_mul_cutoff_sq, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_one, sub_self]

/-- The weight derivative is smooth, including at the endpoints of each period. -/
theorem contDiff_covarianceWeightDerivative : ContDiff ℝ ∞ covarianceWeightDerivative :=
  contDiff_const.sub (contDiff_const.mul (contDiff_periodicCovarianceCutoff.pow 2))

/-- The weight derivative is two-pi periodic. -/
theorem periodic_covarianceWeightDerivative :
    Periodic covarianceWeightDerivative (2 * Real.pi) := by
  intro t
  rw [covarianceWeightDerivative, covarianceWeightDerivative, periodic_periodicCovarianceCutoff t]

/-- The primitive vanishing at zero of the periodized weight derivative. -/
noncomputable def covarianceWeightPrimitive (t : ℝ) : ℝ :=
  ∫ s in 0..t, covarianceWeightDerivative s

/-- The primitive has value zero at its chosen base point. -/
theorem covarianceWeightPrimitive_zero : covarianceWeightPrimitive 0 = 0 :=
  intervalIntegral.integral_same

/-- The primitive differentiates to the weight at every real time. -/
theorem hasDerivAt_covarianceWeightPrimitive (t : ℝ) :
    HasDerivAt covarianceWeightPrimitive (covarianceWeightDerivative t) t := by
  have h := contDiff_covarianceWeightDerivative.continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- On a full period the primitive has derivative one minus the normalized compact cutoff square. -/
theorem hasDerivAt_covarianceWeightPrimitive_of_mem {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    HasDerivAt covarianceWeightPrimitive (1 - covarianceWeightScale * covarianceCutoff t ^ 2) t :=
  covarianceWeightDerivative_eq ht ▸ hasDerivAt_covarianceWeightPrimitive t

/-- The primitive is smooth on the whole real line. -/
theorem contDiff_covarianceWeightPrimitive : ContDiff ℝ ∞ covarianceWeightPrimitive := by
  have hd : deriv covarianceWeightPrimitive = covarianceWeightDerivative :=
    funext fun t => (hasDerivAt_covarianceWeightPrimitive t).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun t => (hasDerivAt_covarianceWeightPrimitive t).differentiableAt,
    contDiff_covarianceWeightDerivative⟩

/-- The primitive is periodic, since its derivative has zero mean. -/
theorem periodic_covarianceWeightPrimitive : Periodic covarianceWeightPrimitive (2 * Real.pi) := by
  intro t
  unfold covarianceWeightPrimitive
  rw [periodic_covarianceWeightDerivative.intervalIntegral_add_eq_add 0 t
    (fun a b => contDiff_covarianceWeightDerivative.continuous.intervalIntegrable a b),
    zero_add, integral_covarianceWeightDerivative, add_zero]

/-- Every derivative of the primitive matches at the two endpoints of the period. -/
theorem iteratedDeriv_covarianceWeightPrimitive_endpoints (n : ℕ) :
    iteratedDeriv n covarianceWeightPrimitive (2 * Real.pi) =
      iteratedDeriv n covarianceWeightPrimitive 0 := by
  have h : (fun t => covarianceWeightPrimitive (t + 2 * Real.pi)) =
      covarianceWeightPrimitive := funext periodic_covarianceWeightPrimitive
  simpa only [h, zero_add] using
    (congrFun (iteratedDeriv_comp_add_const (n := n) (f := covarianceWeightPrimitive)
      (s := 2 * Real.pi)) 0).symm

/-- Testing a conserved matrix by the primitive yields exactly the difference
between the constant and the normalized localized current tests. -/
theorem covarianceWeightPrimitive_current_test {n : Type*} [Fintype n]
    {A J : Matrix n n ℂ} (hJ : Aᴴ * J + J * A = 0)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    deriv covarianceWeightPrimitive t • J +
      (Aᴴ * (covarianceWeightPrimitive t • J) + (covarianceWeightPrimitive t • J) * A) =
      J - (covarianceWeightScale * covarianceCutoff t ^ 2) • J := by
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hJ, smul_zero, add_zero,
    (hasDerivAt_covarianceWeightPrimitive_of_mem ht).deriv, sub_smul, one_smul]

/-- A weak covariance pairing averages a conserved matrix current with the
localized weight. The angle representatives lie in the closed fundamental
interval. The current and the generator can depend on the slow variables. -/
theorem weak_covariance_current_average {X n : Type*} [Fintype n]
    (L : (X → Matrix n n ℂ) →ₗ[ℝ] ℝ)
    (θ : X → Icc (0 : ℝ) (2 * Real.pi)) (A J : X → Matrix n n ℂ)
    (hJ : ∀ x, (A x)ᴴ * J x + J x * A x = 0)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Periodic ψ (2 * Real.pi) →
      L (fun x => deriv ψ (θ x) • J x +
        ((A x)ᴴ * (ψ (θ x) • J x) + (ψ (θ x) • J x) * A x)) = 0) :
    L J = L (fun x => (covarianceWeightScale * covarianceCutoff (θ x) ^ 2) • J x) := by
  have h := hweak covarianceWeightPrimitive contDiff_covarianceWeightPrimitive
    periodic_covarianceWeightPrimitive
  have htest :
      (fun x => deriv covarianceWeightPrimitive (θ x) • J x +
        ((A x)ᴴ * (covarianceWeightPrimitive (θ x) • J x) +
          (covarianceWeightPrimitive (θ x) • J x) * A x)) =
        J - (fun x => (covarianceWeightScale * covarianceCutoff (θ x) ^ 2) • J x) := by
    funext x
    exact covarianceWeightPrimitive_current_test (hJ x) (θ x).property
  rwa [htest, map_sub, sub_eq_zero] at h

/-- An integrable current with zero weak angle derivative has the same
integral against the constant and normalized localized weights. The ambient
measure can include slow variables and can be arbitrary. -/
theorem integral_current_eq_integral_covarianceWeight
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure X} {θ : X → ℝ} (hθ : Measurable θ)
    (hperiod : ∀ᵐ x ∂μ, θ x ∈ Icc 0 (2 * Real.pi)) {j : X → E} (hj : Integrable j μ)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Periodic ψ (2 * Real.pi) →
      (∫ x, deriv ψ (θ x) • j x ∂μ) = 0) :
    (∫ x, j x ∂μ) = ∫ x, (covarianceWeightScale * covarianceCutoff (θ x) ^ 2) • j x ∂μ := by
  have hw : Integrable (fun x => (covarianceWeightScale * covarianceCutoff (θ x) ^ 2) • j x) μ := by
    apply hj.bdd_smul covarianceWeightScale
    · have hχ := contDiff_covarianceCutoff.continuous.measurable.comp hθ
      exact (measurable_const.mul (hχ.pow_const 2)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg covarianceWeightScale_pos.le (sq_nonneg _))]
        exact mul_le_of_le_one_right covarianceWeightScale_pos.le
          (pow_le_one₀ (covarianceCutoff_mem_Icc _).1 (covarianceCutoff_mem_Icc _).2)
  have h := hweak covarianceWeightPrimitive contDiff_covarianceWeightPrimitive
    periodic_covarianceWeightPrimitive
  have htest : (fun x => deriv covarianceWeightPrimitive (θ x) • j x) =ᵐ[μ]
      j - (fun x => (covarianceWeightScale * covarianceCutoff (θ x) ^ 2) • j x) := by
    filter_upwards [hperiod] with x hx
    rw [(hasDerivAt_covarianceWeightPrimitive_of_mem hx).deriv, sub_smul, one_smul, Pi.sub_apply]
  rw [integral_congr_ae htest] at h
  simpa only [Pi.sub_apply, integral_sub hj hw, sub_eq_zero] using h

end NLW
