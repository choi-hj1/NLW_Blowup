module

public import NLW.Scalar.PathPenalty
public import NLW.Scalar.PathSelection
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.NormNum

/-! # Simultaneous action and defect bounds from weighted marginals

Weighted marginal preservation supplies the action moments and the window penalty
estimate needed to choose one trajectory in a prescribed full-measure set.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem exists_sample_of_penalty_identity
    {X : ℝ → Ω → Ω} {I : ℝ → Ω → ℝ} {p : Ω → ℝ} {Q T : ℝ} {s : Set Ω}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hX : Measurable (fun z : Ω × ℝ => X z.2 z.1)) (hp : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hI : ∀ t x, |I t x| ≤ Q * |t|)
    (hweight : ∀ n : ℤ, Integrable (fun x => Real.exp (I n x)) μ)
    (hmoment : ∀ n : ℤ, (∫ x, Real.exp (I n x) ∂μ) = 1)
    (hmarg : ∀ t, (∫⁻ x, ENNReal.ofReal (Real.exp (I t x) * p (X t x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (p x) ∂μ)
    (hinit : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) ≤ ENNReal.ofReal (pathPenaltyBudget Q T)) :
    ∃ x ∈ s, (∀ n : ℤ, I n x ≤ Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2)) ∧
      IntegrableOn (fun t => p (X t x)) (Icc (-T) T) ∧
      (∫ t in Icc (-T) T, p (X t x)) ≤ 1 / (T + 1) := by
  let bad : Set Ω := {x | ENNReal.ofReal (1 / (T + 1)) < pathPenalty X p T x}
  have hbad : μ bad ≤ ENNReal.ofReal (1 / 4) :=
    measure_pathPenalty_gt_le_quarter hT hQ hX hp hp_nonneg hI hmarg hinit
  have hs_null : μ sᶜ = 0 := mem_ae_iff.mp hs
  have hunion : μ (sᶜ ∪ bad) < ENNReal.ofReal (1 / 2) := calc
    μ (sᶜ ∪ bad) ≤ μ sᶜ + μ bad := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / 4) := by rw [hs_null, zero_add]; exact hbad
    _ < ENNReal.ofReal (1 / 2) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  obtain ⟨x, hx, haction⟩ :=
    exists_sample_forall_int_action_le_log I hweight (fun n => (hmoment n).le) hunion
  have hpenalty : pathPenalty X p T x ≤ ENNReal.ofReal (1 / (T + 1)) :=
    le_of_not_gt fun h => hx (Or.inr h)
  have hfinite : pathPenalty X p T x ≠ ∞ := (hpenalty.trans_lt ENNReal.ofReal_lt_top).ne
  have hmeas : Measurable (fun t => p (X t x)) := (hp.comp hX).comp measurable_prodMk_left
  have hint : IntegrableOn (fun t => p (X t x)) (Icc (-T) T) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (ae_of_all _ fun t => hp_nonneg (X t x))).mp hfinite
  have hthreshold : 0 ≤ 1 / (T + 1) :=
    one_div_nonneg.mpr (add_nonneg hT zero_le_one)
  refine ⟨x, Classical.not_not.mp (fun h => hx (Or.inl h)), haction, hint, ?_⟩
  rw [integral_pathPenalty_eq_toReal T x hX hp hp_nonneg]
  simpa only [ENNReal.toReal_ofReal hthreshold] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hpenalty

/-- A probability starting law with measure-preserving exponential weights at every
signed time has one sample in any full-measure set meeting all signed-integer action
bounds and the real defect-integral bound on `[-T,T]`. The initial defect budget is
`exp (-(Q * T)) / (8 * (T + 1)^2)`. Joint measurability is needed for the trajectory,
while the action only needs measurable spatial slices. -/
theorem exists_sample_action_defect_le_of_measurePreserving
    {X : ℝ → Ω → Ω} {I : ℝ → Ω → ℝ} {p : Ω → ℝ} {Q T : ℝ} {s : Set Ω}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hX : Measurable (fun z : Ω × ℝ => X z.2 z.1)) (hp : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hI_meas : ∀ t, Measurable (I t))
    (hI : ∀ t x, |I t x| ≤ Q * |t|)
    (hmarg : ∀ t, MeasurePreserving (X t)
      (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (I t x)))) μ)
    (hinit : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) ≤ ENNReal.ofReal (pathPenaltyBudget Q T)) :
    ∃ x ∈ s, (∀ n : ℤ, I n x ≤ Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2)) ∧
      IntegrableOn (fun t => p (X t x)) (Icc (-T) T) ∧
      (∫ t in Icc (-T) T, p (X t x)) ≤ 1 / (T + 1) := by
  have hexp (t : ℝ) : Measurable (fun x => Real.exp (I t x)) :=
    Real.continuous_exp.measurable.comp (hI_meas t)
  have htest (t : ℝ) {f : Ω → ℝ} (hf : Measurable f) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (I t x) * f (X t x)) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (f x) ∂μ := calc
    _ = ∫⁻ x, ENNReal.ofReal (f (X t x))
        ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (I t x))) := by
      have hfX : Measurable (fun x => ENNReal.ofReal (f (X t x))) :=
        hf.ennreal_ofReal.comp (hmarg t).measurable
      rw [lintegral_withDensity_eq_lintegral_mul μ (hexp t).ennreal_ofReal hfX]
      exact lintegral_congr fun x => ENNReal.ofReal_mul (Real.exp_nonneg _)
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := (hmarg t).lintegral_comp hf.ennreal_ofReal
  have hone (t : ℝ) : (∫⁻ x, ENNReal.ofReal (Real.exp (I t x)) ∂μ) = 1 := by
    simpa only [mul_one, ENNReal.ofReal_one, lintegral_const, measure_univ, one_mul]
      using htest t (measurable_const (a := (1 : ℝ)))
  have hnonneg (t : ℝ) : ∀ᵐ x ∂μ, 0 ≤ Real.exp (I t x) :=
    ae_of_all μ fun _ => Real.exp_nonneg _
  have hweight (t : ℝ) : Integrable (fun x => Real.exp (I t x)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hexp t).aestronglyMeasurable (hnonneg t)).mp
      ((hone t).trans_ne ENNReal.one_ne_top)
  have hmoment (t : ℝ) : (∫ x, Real.exp (I t x) ∂μ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (hnonneg t) (hweight t).1, hone t, ENNReal.toReal_one]
  exact exists_sample_of_penalty_identity hT hQ hs hX hp hp_nonneg hI
    (fun n => hweight n) (fun n => hmoment n) (fun t => htest t hp) hinit

/-- The constant-one and defect tests of the weighted marginal identity also suffice
for simultaneous path selection. The real-valued defect tests are integrable with
respect to the starting law, so their Bochner identities give the nonnegative
integral identities used in the window estimate. -/
theorem exists_sample_action_defect_le_of_integral_eq
    {X : ℝ → Ω → Ω} {I : ℝ → Ω → ℝ} {p : Ω → ℝ} {Q T : ℝ} {s : Set Ω}
    (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hs : ∀ᵐ x ∂μ, x ∈ s)
    (hX : Measurable (fun z : Ω × ℝ => X z.2 z.1)) (hp : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hI : ∀ t x, |I t x| ≤ Q * |t|)
    (hmass : ∀ t, (∫ x, Real.exp (I t x) ∂μ) = 1)
    (hp_int : Integrable p μ)
    (hw_int : ∀ t, Integrable (fun x => Real.exp (I t x) * p (X t x)) μ)
    (hmarg : ∀ t, (∫ x, Real.exp (I t x) * p (X t x) ∂μ) = ∫ x, p x ∂μ)
    (hinit : (∫ x, p x ∂μ) ≤ pathPenaltyBudget Q T) :
    ∃ x ∈ s, (∀ n : ℤ, I n x ≤ Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2)) ∧
      IntegrableOn (fun t => p (X t x)) (Icc (-T) T) ∧
      (∫ t in Icc (-T) T, p (X t x)) ≤ 1 / (T + 1) := by
  refine exists_sample_of_penalty_identity hT hQ hs hX hp hp_nonneg hI
    (fun n => Integrable.of_integral_ne_zero ((hmass n).trans_ne one_ne_zero))
    (fun n => hmass n)
    (fun t => lintegral_exp_pathPenalty_eq_of_integral_eq hp_nonneg hp_int (hw_int t) (hmarg t))
    ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all μ hp_nonneg)]
  exact ENNReal.ofReal_le_ofReal hinit

end NLW
